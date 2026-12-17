#[derive(Copy, Clone, Debug)]
pub struct SrcPos {
    pub line: i32,     // 1-based
    pub column: i32,   // 1-based
    pub byte_pos: u32, // 0-based
}

impl SrcPos {
    pub fn is_dummy(&self) -> bool {
        self.line == -1 || self.column == -1
    }
}

struct TextIterator<'a> {
    chars: std::iter::Peekable<std::str::Chars<'a>>,
    src_pos: u32,
    pos: SrcPos,
    last_char_was_cr: bool,
}

impl<'a> TextIterator<'a> {
    fn peek(&mut self) -> Option<char> {
        match self.chars.peek() {
            None => None,
            Some(c) => Some(*c),
        }
    }

    fn next(&mut self) -> Option<char> {
        match self.chars.next() {
            None => None,
            Some(c) => {
                let len: u32 = c.len_utf8().try_into().unwrap();
                self.src_pos += len;
                self.pos.byte_pos += len;
                match c {
                    '\r' => {
                        self.last_char_was_cr = true;
                        self.pos.line += 1;
                        self.pos.column = 1;
                    }
                    '\n' => {
                        if self.last_char_was_cr {
                            self.pos.byte_pos -= 1; // rustc normalizes CRLF to LF
                        } else {
                            self.pos.line += 1;
                            self.pos.column = 1;
                        }
                        self.last_char_was_cr = false;
                    }
                    c => {
                        self.last_char_was_cr = false;
                        self.pos.column += 1;
                    }
                };
                Some(c)
            }
        }
    }
}

#[derive(Copy, Clone, PartialEq, Debug)]
pub enum GhostRangeKind {
    Regular,
    BlockDecls, // This ghost range contains the ghost decls of a block with ghost decls.
    LoopSpec,
    GenericArgs,
    Mut,
    OnUnwind, // `/*@ on_unwind { .. } @*/` directly after a call: ghost steps on the call's unwind path. No tag.
}

/// Whether the contents of a ghost range (after its `/*@`) are an `on_unwind` block.
fn is_on_unwind_contents(rest: &str) -> bool {
    let rest = rest.trim_ascii_start();
    rest.starts_with("on_unwind") && !rest["on_unwind".len()..].starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_')
}

#[derive(Clone, Debug)]
pub struct GhostRange {
    in_fn_body: bool,
    pub kind: GhostRangeKind,
    pub block_end: Option<SrcPos>, // The position of the closing brace of the block with ghost decls.
    pub end_of_preceding_token: SrcPos,
    start: SrcPos,
    end: SrcPos,
    contents: String,
    span: Option<rustc_span::Span>,
}

impl GhostRange {
    pub fn is_dummy(&self) -> bool {
        self.start.is_dummy() || self.end.is_dummy()
    }
    pub fn set_span(&mut self, source_file_start_pos: rustc_span::BytePos) {
        use rustc_span::{BytePos, Span, SyntaxContext};
        self.span = if self.is_dummy() {
            None
        } else {
            Some(Span::new(
                source_file_start_pos + BytePos(self.start.byte_pos),
                source_file_start_pos + BytePos(self.end.byte_pos),
                SyntaxContext::root(),
                None,
            ))
        };
    }
    pub fn block_end_span(&self) -> rustc_span::Span {
        let start_span = self.span.unwrap();
        let end_byte_pos = self.block_end.unwrap().byte_pos;
        use rustc_span::{BytePos, Span, SyntaxContext};
        let source_file_start_pos = start_span.lo() - BytePos(self.start.byte_pos);
        Span::new(
            source_file_start_pos + BytePos(end_byte_pos),
            source_file_start_pos + BytePos(end_byte_pos + 1),
            SyntaxContext::root(),
            None,
        )
    }
    /// The position of the end of the token that precedes this ghost range, in the source map
    /// (`end_of_preceding_token` is relative to the start of the source file). None for a dummy range.
    pub fn end_of_preceding_token_pos(&self) -> Option<rustc_span::BytePos> {
        use rustc_span::BytePos;
        let start_span = self.span?;
        let source_file_start_pos = start_span.lo() - BytePos(self.start.byte_pos);
        Some(source_file_start_pos + BytePos(self.end_of_preceding_token.byte_pos))
    }
    pub fn span(&self) -> Option<rustc_span::Span> {
        self.span
    }
    pub fn contents(&self) -> &str {
        &self.contents
    }
    pub fn start_pos(&self) -> SrcPos {
        self.start
    }
    pub fn end_pos(&self) -> SrcPos {
        self.end
    }
}

fn ghost_range_kind_of_ghost_range_contents(contents: &str) -> GhostRangeKind {
    let trimmed_contents = contents.trim_ascii_start();
    if trimmed_contents.starts_with("pred ")
        || trimmed_contents.starts_with("lem ")
        || trimmed_contents.starts_with("lem_auto ")
        || trimmed_contents.starts_with("lem_auto(")
        || trimmed_contents.starts_with("let_lft ")
    {
        GhostRangeKind::BlockDecls
    } else if trimmed_contents.starts_with("req ") {
        GhostRangeKind::LoopSpec
    } else {
        GhostRangeKind::Regular
    }
}

/// If a ghost range occurs at the toplevel before the first token in a file,
/// the preprocessor inserts `#[allow(warnings)]`. This is necessary, in case
/// the file is a module, to ensure that the module's body span includes the
/// ghost range. (The body span extends from the first to the last token in
/// the file.)
const VF_SYNTHETIC_FIRST_TOKENS: &str = "#[allow(warnings)]";
const VF_SYNTHETIC_FIRST_TOKENS_LEN: u32 = VF_SYNTHETIC_FIRST_TOKENS.len() as u32;
const VF_GHOST_CMD_TAG: &str = "crate::VeriFast_ghost_command();";

/// A ghost command that follows the tail expression of a block (the next token is the block's
/// closing brace, or the comma after a match arm) cannot be tagged with the statement
/// `crate::VeriFast_ghost_command();`: the block would lose its value. Likewise a ghost command
/// between an expression and the `;` that ends its statement (e.g. `return e /*@ ... @*/;`, where
/// the ghost command must run after `e` is evaluated and before the function returns). Instead, the
/// expression is tagged with a call of the identity method `.VeriFast_ghost_tail_<n>()` of a
/// trait that the preprocessor defines at the end of the file (`<n>` is unique per file, so that
/// the traits of different files never make a method call ambiguous). The translator turns the
/// call into the assignment of its argument to its destination followed by the ghost command.
pub const VF_GHOST_TAIL_PREFIX: &str = "VeriFast_ghost_tail_";
static VF_GHOST_TAIL_COUNTER: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// Whether the next token after the ghost range that starts at the beginning of `rest` (just after
/// its opening `//@` or `/*@`) closes a block, ends a match arm, ends a statement (`;`), or is the `.` of a method call or
/// field access (a ghost command in the middle of a chain, `recv.m() /*@ |x| S @*/ .next(..)`; not `..`, a range).
fn ghost_range_is_followed_by_end_or_dot(rest: &str, is_block_comment: bool) -> bool {
    let bytes = rest.as_bytes();
    let mut i = 0;
    // Skip a block comment that starts before `i` (nesting allowed); returns the index after it.
    fn skip_block_comment(bytes: &[u8], mut i: usize) -> usize {
        let mut depth = 0;
        while i < bytes.len() {
            if bytes[i] == b'*' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
                i += 2;
                if depth == 0 {
                    return i;
                }
                depth -= 1;
            } else if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
                i += 2;
                depth += 1;
            } else {
                i += 1;
            }
        }
        i
    }
    if is_block_comment {
        i = skip_block_comment(bytes, i);
    } else {
        while i < bytes.len() && bytes[i] != b'\n' && bytes[i] != b'\r' {
            i += 1;
        }
    }
    loop {
        while i < bytes.len() && (bytes[i] as char).is_ascii_whitespace() {
            i += 1;
        }
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            while i < bytes.len() && bytes[i] != b'\n' && bytes[i] != b'\r' {
                i += 1;
            }
        } else if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            i = skip_block_comment(bytes, i + 2);
        } else {
            return i < bytes.len()
                && (bytes[i] == b'}' || bytes[i] == b',' || bytes[i] == b';'
                    || (bytes[i] == b'.' && bytes.get(i + 1) != Some(&b'.')));
        }
    }
}

/// Whether a ghost range after a token ending in this character may follow an expression.
fn token_ends_expression(last_token_char: Option<char>) -> bool {
    match last_token_char {
        None | Some(';' | '{' | ',') => false,
        Some(_) => true,
    }
}

/// Whether a ghost range at the end of `output` (whose last token ends in `last_token_char`) follows an
/// expression: as `token_ends_expression`, except after the keywords `return`, `break` and `continue`
/// (e.g. `return /*@ ... @*/;`), which the ghost-tail method cannot be called on.
fn ghost_follows_expression(output: &str, last_token_char: Option<char>) -> bool {
    if !token_ends_expression(last_token_char) {
        return false;
    }
    let trimmed = output.trim_end();
    let word_start = trimmed.rfind(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).map_or(0, |i| i + 1);
    !matches!(&trimmed[word_start..], "return" | "break" | "continue")
}

/// Whether the function header that ends `output` (just after its `fn` keyword) declares a `const fn`.
fn fn_header_is_const(output: &str) -> bool {
    let head = &output[..output.len() - 2];
    let start = head.rfind(|c| c == ';' || c == '{' || c == '}' || c == ']').map_or(0, |i| i + 1);
    head[start..]
        .lines()
        .map(|line| line.split("//").next().unwrap_or(""))
        .any(|line| line.split_whitespace().any(|w| w == "const"))
}

/// Whether the item header that ends `output` (just before its `{`) is that of a `const impl`,
/// `impl const` or `const trait` (whose fns are const fns).
fn header_is_const_impl(output: &str) -> bool {
    let start = output.rfind(|c| c == ';' || c == '{' || c == '}').map_or(0, |i| i + 1);
    let words: Vec<&str> = output[start..]
        .lines()
        .map(|line| line.split("//").next().unwrap_or(""))
        .flat_map(|line| line.split_whitespace())
        .collect();
    words.contains(&"const") && (words.contains(&"impl") || words.contains(&"trait")
        || words.iter().any(|w| w.starts_with("impl<")))
}

/// The text that tags a ghost command in a function body: the statement `crate::VeriFast_ghost_command();`,
/// or, after a tail expression, a call of this file's ghost-tail method (see `VF_GHOST_TAIL_PREFIX`).
fn ghost_tag(rest: &str, is_block_comment: bool, after_expression: bool, ghost_tail_name: &mut Option<String>) -> String {
    if after_expression && ghost_range_is_followed_by_end_or_dot(rest, is_block_comment) {
        ghost_tail_tag(ghost_tail_name)
    } else {
        VF_GHOST_CMD_TAG.to_string()
    }
}

/// A call of this file's ghost-tail method (see `VF_GHOST_TAIL_PREFIX`).
fn ghost_tail_tag(ghost_tail_name: &mut Option<String>) -> String {
    let name = ghost_tail_name.get_or_insert_with(|| {
        format!("{}{}", VF_GHOST_TAIL_PREFIX, VF_GHOST_TAIL_COUNTER.fetch_add(1, std::sync::atomic::Ordering::SeqCst))
    });
    format!(".{}()", name)
}

/// The tag that ends the scope of a `let_lft` (see `OpenBlock`) where the next token is the closing brace of the block (or a
/// ghost command that is followed by it): after a tail expression, the ghost-tail method, so that the block keeps its value;
/// otherwise the statement tag. After a `}` it is always the statement tag: `if c { .. } else { .. }.m()` is not an expression
/// statement that rustc accepts as such (a block-like tail expression with a value is not supported; it gets a type error).
fn scope_end_tag(output: &str, last_token_char: Option<char>, fn_body_is_const: bool, ghost_tail_name: &mut Option<String>) -> String {
    if last_token_char != Some('}') && ghost_follows_expression(output, last_token_char) && !fn_body_is_const {
        ghost_tail_tag(ghost_tail_name)
    } else {
        VF_GHOST_CMD_TAG.to_string()
    }
}

/// The first byte of the next token after the ghost range that starts at the beginning of `rest` (just after its opening `//@`
/// or `/*@`), skipping whitespace and comments.
fn next_token_after_ghost_range(rest: &str, is_block_comment: bool) -> Option<u8> {
    let bytes = rest.as_bytes();
    let mut i = 0;
    if is_block_comment {
        i = skip_block_comment(bytes, i);
    } else {
        while i < bytes.len() && bytes[i] != b'\n' && bytes[i] != b'\r' {
            i += 1;
        }
    }
    next_token_byte(bytes, i)
}

/// The first byte of the next token at or after `i`, skipping whitespace and comments.
fn next_token_byte(bytes: &[u8], mut i: usize) -> Option<u8> {
    loop {
        while i < bytes.len() && (bytes[i] as char).is_ascii_whitespace() {
            i += 1;
        }
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            while i < bytes.len() && bytes[i] != b'\n' && bytes[i] != b'\r' {
                i += 1;
            }
        } else if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            i = skip_block_comment(bytes, i + 2);
        } else {
            return bytes.get(i).copied();
        }
    }
}

/// Skip a block comment whose opening `/*` ends just before `i` (nesting allowed); returns the index after it.
fn skip_block_comment(bytes: &[u8], mut i: usize) -> usize {
    let mut depth = 0;
    while i < bytes.len() {
        if bytes[i] == b'*' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            i += 2;
            if depth == 0 {
                return i;
            }
            depth -= 1;
        } else if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            i += 2;
            depth += 1;
        } else {
            i += 1;
        }
    }
    i
}

/// Whether `contents` (a ghost range's contents after its `//@` or `/*@`) is a `let_lft` declaration.
fn is_let_lft(contents: &str) -> bool {
    contents.trim_ascii_start().starts_with("let_lft ")
}

/// Whether the statement that starts at the beginning of `rest` is block-like (an expression statement that ends at its last `}`
/// without a `;`): a block, `unsafe` block, `if`, `match`, `loop`, `while` or `for`, possibly with a label.
fn statement_is_block_like(rest: &str) -> bool {
    let rest = rest.trim_ascii_start();
    if rest.starts_with('{') || rest.starts_with('\'') {
        return true;
    }
    let word_end = rest.find(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).unwrap_or(rest.len());
    matches!(&rest[..word_end], "if" | "match" | "loop" | "while" | "for" | "unsafe")
}

/// The prefixes of the names of the helper items that the preprocessor adds. No other item may have such a name.
pub const HELPER_NAME_PREFIXES: [&str; 2] = ["VeriFast_", "VF_"];

/// Where the preprocessor put the helper items and the uses of them.
#[derive(Default)]
pub struct HelperText {
    /// The length of the helper items, which are the last thing in the result. (There are no CRs in them.)
    pub items_len: u32,
    pub uses: Vec<HelperUse>,
    /// The uses that can change the meaning of the program, with what is wrong. See `check_uses`.
    pub errors: Vec<(HelperUse, &'static str)>,
}

/// A use of a helper item.
#[derive(Clone, Copy)]
pub struct HelperUse {
    /// Its start and length, as rustc counts them.
    pub start: u32,
    pub len: u32,
    /// Its start in the result, where a CRLF is two bytes.
    output_start: usize,
    /// Whether the next token is a `;` or a closing brace.
    pub is_before_end: bool,
}

impl HelperText {
    fn add_use(&mut self, output: &str, start: u32, len: usize) {
        self.uses.push(HelperUse { start, len: len as u32, output_start: output.len(), is_before_end: false });
    }

    /// To be called when the result is complete.
    fn check(&mut self, output: &str) {
        use rustc_lexer::TokenKind;
        for u in &mut self.uses {
            let rest = &output[u.output_start + u.len as usize..];
            u.is_before_end = rustc_lexer::tokenize(rest, rustc_lexer::FrontmatterAllowed::No)
                .map(|token| token.kind)
                .find(|kind| {
                    !matches!(kind, TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. })
                })
                .is_some_and(|kind| matches!(kind, TokenKind::Semi | TokenKind::CloseBrace));
        }
        self.errors = check_uses(output, &self.uses);
    }
}

/// Soundness: for rustc without VeriFast, the uses of helpers are not there. Going by the tokens, refuse the uses
/// - in the arguments of a macro or of an attribute, or in a pattern of a macro_rules: which tokens there are can matter,
/// - that follow an attribute: the attribute would be that of the use instead of that of the code after it,
/// - that are not tokens at all, but e.g. part of a string literal.
/// What the uses do where they are is checked in `rewrite_check`.
fn check_uses(output: &str, uses: &[HelperUse]) -> Vec<(HelperUse, &'static str)> {
    use rustc_lexer::TokenKind;
    #[derive(Clone, Copy, PartialEq)]
    enum Group {
        Code,
        Opaque,     // The arguments of a macro or of an attribute, or a pattern of a macro_rules
        MacroRules, // The rules of a macro_rules
    }
    // Idents that are not the name of a macro if a `!` follows. (As a raw identifier, they can be.)
    const KEYWORDS: [&str; 13] =
        ["if", "return", "match", "while", "in", "break", "else", "let", "mut", "as", "move", "const", "yield"];
    let mut errors = Vec::new();
    let mut uses = uses.iter().peekable();
    let mut groups: Vec<(Group, bool)> = Vec::new(); // With whether the group is that of an attribute
    // The last three tokens, not counting whitespace and comments; whether the last one is a name.
    let mut last: [&str; 3] = ["", "", ""];
    let mut last_is_name = [false; 3];
    let mut after_attribute = false;
    let mut pos = rustc_lexer::strip_shebang(output).unwrap_or(0);
    for token in rustc_lexer::tokenize(&output[pos..], rustc_lexer::FrontmatterAllowed::No) {
        let start = pos;
        pos += token.len as usize;
        while let Some(u) = uses.next_if(|u| u.output_start < start) {
            errors.push((*u, "VeriFast cannot handle this ghost command or allocation: it is not where VeriFast takes it to be"));
        }
        let text = &output[start..pos];
        if let Some(u) = uses.next_if(|u| u.output_start == start) {
            let is_comment = matches!(
                token.kind,
                TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }
            );
            if is_comment {
                errors.push((*u, "VeriFast cannot handle this ghost command or allocation: it is not where VeriFast takes it to be"));
            } else if groups.iter().any(|(group, _)| *group == Group::Opaque)
                || groups.last().is_some_and(|(group, _)| *group == Group::MacroRules)
            {
                errors.push((*u, "Ghost commands and allocations are not supported in the arguments of a macro"));
            } else if after_attribute {
                errors.push((*u, "Ghost commands are not supported between an attribute and the code that it is for"));
            }
        }
        match token.kind {
            TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. } => continue,
            _ => {}
        }
        after_attribute = false;
        match text {
            "(" | "[" | "{" => {
                let is_attribute = text == "[" && (last[2] == "#" || (last[1] == "#" && last[2] == "!"));
                // In the rules of a macro, the name of another one can be `${concat(..)}` or a repetition such as `$($x)*`.
                let is_macro = last[2] == "!" && (last_is_name[1] || matches!(last[1], "}" | "*" | "+" | "?"));
                let is_macro_rules = last_is_name[2] && last[1] == "!" && last[0] == "macro_rules";
                let is_decl_macro = last_is_name[2] && last[1] == "macro";
                let group = match groups.last() {
                    Some((Group::MacroRules, _)) => {
                        if last[1] == "=" && last[2] == ">" { Group::Code } else { Group::Opaque }
                    }
                    _ if is_macro_rules => Group::MacroRules,
                    _ if is_attribute || is_macro || is_decl_macro => Group::Opaque,
                    _ => Group::Code,
                };
                groups.push((group, is_attribute));
            }
            ")" | "]" | "}" => {
                if let Some((_, is_attribute)) = groups.pop() {
                    after_attribute = is_attribute;
                }
            }
            _ => {}
        }
        last = [last[1], last[2], text];
        let is_name = match token.kind {
            // Soundness (G421): the variable of a macro can have a keyword as its name, as in `$match! { .. }`.
            TokenKind::Ident => last[1] == "$" || !KEYWORDS.contains(&text),
            TokenKind::RawIdent => true,
            _ => false,
        };
        last_is_name = [last_is_name[1], last_is_name[2], is_name];
    }
    for u in uses {
        errors.push((*u, "VeriFast cannot handle this ghost command or allocation: it is not where VeriFast takes it to be"));
    }
    errors
}

pub fn preprocess(
    input: &str,
    read_only: bool,
    directives: &mut Vec<Box<GhostRange>>,
    ghost_ranges: &mut Vec<Box<GhostRange>>,
    helper_text: &mut HelperText,
) -> String {
    let input_starts_with_bom = input.starts_with("\u{feff}");
    let mut cs = TextIterator {
        chars: input.chars().peekable(),
        src_pos: 0,
        pos: SrcPos {
            line: 1,
            column: 1,
            byte_pos: 0,
        },
        last_char_was_cr: false,
    };
    if input_starts_with_bom {
        cs.chars.next(); // rustc removes BOM; we need to skip it to keep the byte positions correct
    }
    let mut output = String::new();
    let mut inside_word = false;
    let mut brace_depth = 0;
    let mut bracket_depth = 0;
    let mut paren_depth = 0;
    let mut last_token_was_fn = false;
    // Whether we are between a named `fn` and its body. Also inside a fn body: a ghost range there is (part of) the
    // contract of a nested fn, not a ghost command of the enclosing fn.
    let mut next_block_is_fn_body = false;
    let mut fn_body_brace_depth = -1;
    // Whether the last `fn` keyword outside a fn body, and the fn body we are in, belong to a `const fn`:
    // a const fn cannot call the ghost-tail method, so its ghost commands always get the statement tag.
    let mut last_fn_is_const = false;
    let mut fn_body_is_const = false;
    // The brace depth of the body of the enclosing `const impl` or `const trait`, if any (its fns are const).
    let mut const_impl_depth: i32 = -1;
    let mut inside_whitespace = true;
    let mut start_of_whitespace = cs.pos; // Only meaningful when inside whitespace. Note: comments
                                          // count as whitespace.
    let mut ghost_range_seen_since_last_token = false;
    let mut start_of_block: SrcPos = cs.pos; // Only meaningful when inside a block.
    struct OpenBlock {
        start_ghost_range_index: usize, // An index into `ghost_ranges`
        brace_depth: i32,               // The number of *enclosing* blocks.
        // A `let_lft` at statement position that is not the first thing in its block has the scope of one statement: the
        // next statement, or the tail expression of the block. It is a block with ghost decls whose end is
        // - just after the `;` that ends the statement (at the same brace and bracket depth), or
        // - just before the first ghost command after the statement: after a block-like statement (`if`, `match`, `{ .. }`,
        //   ...) that ends at a `}`, or after the tail expression (the ghost command is followed by the block's `}`), or
        // - just before the `}` of the block (tail expression), or
        // - just before the next token after a block-like statement (whose `}` ends it).
        // A ghost command in the middle of the statement (e.g. followed by `.` or `;`) is inside the scope.
        stmt_scope: bool,
        bracket_depth: i32,
        paren_depth: i32,
        started: bool,                // Whether a token of the statement has been seen
        block_like: bool,             // Whether the statement is block-like (see `statement_is_block_like`)
        after_block_like_close: bool, // Whether the last token was the `}` that ends a block-like statement (or its `if` part)
    }
    // Whether the innermost open block is a statement scope at the current depth.
    fn stmt_scope_here(open_blocks: &[OpenBlock], brace_depth: i32, bracket_depth: i32, paren_depth: i32) -> bool {
        open_blocks.last().is_some_and(|b| {
            b.stmt_scope && b.brace_depth == brace_depth && b.bracket_depth == bracket_depth && b.paren_depth == paren_depth
        })
    }
    // End the innermost open block, a statement scope, here, with the given tag.
    fn end_stmt_scope(
        open_blocks: &mut Vec<OpenBlock>,
        ghost_ranges: &mut Vec<Box<GhostRange>>,
        pos: &mut SrcPos,
        output: &mut String,
        helper_text: &mut HelperText,
        read_only: bool,
        tag: &str,
    ) {
        let block = open_blocks.pop().unwrap();
        ghost_ranges[block.start_ghost_range_index].block_end = Some(*pos);
        if !read_only {
            helper_text.add_use(output, pos.byte_pos, tag.len());
            output.push_str(tag);
            pos.byte_pos += tag.len() as u32;
        }
    }
    // At a ghost command (`rest` starts just after its `//@` or `/*@`; `pos` is where its tag goes): if it follows the statement
    // of a statement-scoped `let_lft` at this depth, end the scope here. That is so after a block-like statement whose `}` was
    // the last token, and after the tail expression (the ghost command is followed by the block's `}`). A ghost command in the
    // middle of the statement (followed by `.`, `;`, ...) is inside the scope. A ghost command right after the `let_lft`
    // (before any token of its statement) is an error: the scope would be empty or ambiguous (two `let_lft`s in a row).
    #[allow(clippy::too_many_arguments)]
    fn end_stmt_scope_before_ghost_cmd(
        open_blocks: &mut Vec<OpenBlock>,
        ghost_ranges: &mut Vec<Box<GhostRange>>,
        pos: &mut SrcPos,
        output: &mut String,
        helper_text: &mut HelperText,
        read_only: bool,
        brace_depth: i32,
        bracket_depth: i32,
        paren_depth: i32,
        rest: &str,
        is_block_comment: bool,
        last_token_char: &mut Option<char>,
        fn_body_is_const: bool,
        ghost_tail_name: &mut Option<String>,
    ) {
        if !stmt_scope_here(open_blocks, brace_depth, bracket_depth, paren_depth) {
            return;
        }
        let b = open_blocks.last().unwrap();
        if !b.started {
            panic!(
                "Line {}: a statement-scoped let_lft must be followed directly by the statement that it is for, not by another ghost command. Put the ghost commands before the let_lft, or use a block {{ let_lft ..; .. }}",
                pos.line
            );
        }
        if b.after_block_like_close || next_token_after_ghost_range(rest, is_block_comment) == Some(b'}') {
            // Read-only (the refinement checker): no tag is inserted, so no ghost-tail method may be named either (its trait
            // would be added at the end of the file).
            let tag = if read_only {
                VF_GHOST_CMD_TAG.to_string()
            } else {
                scope_end_tag(output, *last_token_char, fn_body_is_const, ghost_tail_name)
            };
            end_stmt_scope(open_blocks, ghost_ranges, pos, output, helper_text, read_only, &tag);
            if tag == VF_GHOST_CMD_TAG {
                *last_token_char = Some(';');
            }
        }
    }
    let mut open_blocks: Vec<OpenBlock> = Vec::new();
    // The last character of the last token output (not of whitespace, comments or tags).
    let mut last_token_char: Option<char> = None;
    // The name of this file's ghost-tail trait and method, once a ghost command needs it.
    let mut ghost_tail_name: Option<String> = None;
    loop {
        if !inside_whitespace {
            last_token_char = output.chars().next_back();
        }
        let was_inside_word = inside_word;
        inside_word = false;
        let was_inside_whitespace = inside_whitespace;
        inside_whitespace = false;
        let old_last_token_was_fn = last_token_was_fn;
        last_token_was_fn = false;
        match cs.peek() {
            None => {
                if !open_blocks.is_empty() {
                    let last = open_blocks.last().unwrap();
                    panic!(
                        "EOF inside block starting at {}:{}",
                        ghost_ranges[last.start_ghost_range_index].start.line,
                        ghost_ranges[last.start_ghost_range_index].start.column
                    );
                }
                let helpers_start = output.len();
                if let Some(name) = &ghost_tail_name {
                    output.push_str(&format!("\n\n#[allow(non_camel_case_types, non_snake_case)]\ntrait {name} {{ fn {name}(self) -> Self where Self: Sized; }}\nimpl<VfT> {name} for VfT {{ #[inline(always)] fn {name}(self) -> Self {{ self }} }}\n"));
                }
                if !read_only {
                    // The uses of VeriFast_alloc and VF_free have the original `alloc`, `dealloc` and `Layout::new::<T>` as
                    // arguments, so that rustc resolves these names. See `rewrite_check`.
                    output.push_str("\n\nconst fn VeriFast_ghost_command() {}\nfn VeriFast_alloc<T, A, L>(alloc: A, new: L) -> *mut T { VeriFast_alloc(alloc, new) }\nfn VF_free<D, L>(_dealloc: D, _ptr: *mut u8, _new: L) {}\n");
                }
                helper_text.items_len = (output.len() - helpers_start) as u32;
                helper_text.check(&output);
                return output;
            }
            Some(c) => {
                // A statement-scoped `let_lft` (see `OpenBlock`): note the start of its statement, and end it after a block-like
                // statement that ends at a `}`.
                let is_comment_start = c == '/' && matches!(input.as_bytes().get(cs.src_pos as usize + 1), Some(b'/' | b'*'));
                if !matches!(c, ' ' | '\n' | '\r' | '\t') && !is_comment_start
                    && stmt_scope_here(&open_blocks, brace_depth, bracket_depth, paren_depth)
                {
                    let rest = &input[cs.src_pos as usize..];
                    let b = open_blocks.last_mut().unwrap();
                    if !b.started {
                        b.started = true;
                        b.block_like = statement_is_block_like(rest);
                    } else if b.after_block_like_close {
                        b.after_block_like_close = false;
                        let is_else = rest.starts_with("else")
                            && !rest[4..].starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_');
                        if !(matches!(c, '.' | '?' | ';' | '}') || is_else) {
                            end_stmt_scope(&mut open_blocks, ghost_ranges, &mut cs.pos, &mut output, helper_text, read_only, VF_GHOST_CMD_TAG);
                        }
                    }
                }
                match c {
                    ';' => {
                        cs.next();
                        output.push(c);
                        if bracket_depth == 0 { // We are not inside an array type [T; N].
                            next_block_is_fn_body = false;
                        }
                        if stmt_scope_here(&open_blocks, brace_depth, bracket_depth, paren_depth) {
                            end_stmt_scope(&mut open_blocks, ghost_ranges, &mut cs.pos, &mut output, helper_text, read_only, VF_GHOST_CMD_TAG);
                        }
                    }
                    '{' => {
                        start_of_block = cs.pos;
                        cs.next();
                        output.push('{');
                        if !next_block_is_fn_body && fn_body_brace_depth == -1 && const_impl_depth == -1
                            && header_is_const_impl(&output[..output.len() - 1])
                        {
                            const_impl_depth = brace_depth;
                        }
                        if next_block_is_fn_body {
                            if fn_body_brace_depth == -1 {
                                fn_body_brace_depth = brace_depth;
                                fn_body_is_const = last_fn_is_const;
                            }
                            next_block_is_fn_body = false;
                        }
                        brace_depth += 1;
                    }
                    '}' => {
                        // The blocks that end here: a block with ghost decls or a loop spec block, and a statement-scoped
                        // `let_lft` inside it whose statement is the tail expression.
                        while let Some(last) = open_blocks.last() {
                            if last.brace_depth != brace_depth {
                                break;
                            }
                            let ghost_range = &mut ghost_ranges[last.start_ghost_range_index];
                            ghost_range.block_end = Some(cs.pos);
                            open_blocks.pop();
                            if !read_only && ghost_range.kind == GhostRangeKind::BlockDecls {
                                // After a tail expression, the ghost-tail method, so that the block keeps its value (before,
                                // always the statement tag, which rustc refused after a tail expression).
                                let tag = scope_end_tag(&output, last_token_char, fn_body_is_const, &mut ghost_tail_name);
                                helper_text.add_use(&output, cs.pos.byte_pos, tag.len());
                                output.push_str(&tag);
                                cs.pos.byte_pos += tag.len() as u32;
                                if tag == VF_GHOST_CMD_TAG {
                                    last_token_char = Some(';');
                                }
                            }
                        }
                        cs.next();
                        brace_depth -= 1;
                        if stmt_scope_here(&open_blocks, brace_depth, bracket_depth, paren_depth) {
                            let b = open_blocks.last_mut().unwrap();
                            if b.block_like {
                                b.after_block_like_close = true;
                            }
                        }
                        if fn_body_brace_depth == brace_depth {
                            fn_body_brace_depth = -1;
                        }
                        if const_impl_depth == brace_depth {
                            const_impl_depth = -1;
                        }
                        output.push('}');
                    }
                    '[' => {
                        cs.next();
                        output.push('[');
                        bracket_depth += 1;
                    }
                    ']' => {
                        cs.next();
                        output.push(']');
                        bracket_depth -= 1;
                    }
                    '/' => {
                        cs.next();
                        match cs.peek() {
                            Some('/') => {
                                cs.next();
                                last_token_was_fn = old_last_token_was_fn;
                                inside_whitespace = true;
                                if !was_inside_whitespace {
                                    start_of_whitespace = cs.pos;
                                    start_of_whitespace.byte_pos -= 2;
                                    start_of_whitespace.column -= 2;
                                    ghost_range_seen_since_last_token = false;
                                }
                                match cs.peek() {
                                    Some('@') => {
                                        cs.next();
                                        cs.pos.byte_pos -= 3;
                                        cs.pos.column -= 3;
                                        let in_fn_body = fn_body_brace_depth != -1 && !next_block_is_fn_body;
                                        if in_fn_body {
                                            end_stmt_scope_before_ghost_cmd(&mut open_blocks, ghost_ranges, &mut cs.pos, &mut output, helper_text, read_only, brace_depth, bracket_depth, paren_depth, &input[cs.src_pos as usize..], false, &mut last_token_char, fn_body_is_const, &mut ghost_tail_name);
                                        }
                                        let start = cs.pos;
                                        if !read_only {
                                            if in_fn_body {
                                                let tag = ghost_tag(&input[cs.src_pos as usize..], false, ghost_follows_expression(&output, last_token_char) && !fn_body_is_const, &mut ghost_tail_name);
                                                helper_text.add_use(&output, cs.pos.byte_pos, tag.len());
                                                output.push_str(&tag);
                                                cs.pos.byte_pos += tag.len() as u32;
                                            } else if start_of_whitespace.byte_pos == 0 {
                                                output.push_str(VF_SYNTHETIC_FIRST_TOKENS);
                                                cs.pos.byte_pos += VF_SYNTHETIC_FIRST_TOKENS_LEN;
                                            }
                                        }
                                        let mut contents = String::new();
                                        output.push_str("//@");
                                        contents.push_str("//@");
                                        cs.pos.byte_pos += 3;
                                        cs.pos.column += 3;
                                        let end;
                                        loop {
                                            match cs.peek() {
                                                None => {
                                                    end = cs.pos;
                                                    break;
                                                }
                                                Some(c) => {
                                                    output.push(c);

                                                    if c == '\r' || c == '\n' {
                                                        end = SrcPos {
                                                            byte_pos: cs.pos.byte_pos - 1,
                                                            ..cs.pos
                                                        };
                                                        cs.next();
                                                        break;
                                                    } else {
                                                        contents.push(c);
                                                        cs.next();
                                                    }
                                                }
                                            }
                                        }
                                        let mut stmt_scope = false;
                                        let kind = 
                                            if in_fn_body
                                            && start_of_whitespace.byte_pos
                                                == start_of_block.byte_pos + 1
                                            && !ghost_range_seen_since_last_token
                                        { 
                                            ghost_range_kind_of_ghost_range_contents(
                                                contents.strip_prefix("//@").unwrap(),
                                            )
                                        } else if in_fn_body
                                            && is_let_lft(contents.strip_prefix("//@").unwrap())
                                            && matches!(last_token_char, Some(';' | '{' | '}'))
                                        {
                                            stmt_scope = true;
                                            GhostRangeKind::BlockDecls
                                        } else {
                                            GhostRangeKind::Regular
                                        };
                                        if kind != GhostRangeKind::Regular {
                                            open_blocks.push(OpenBlock {
                                                start_ghost_range_index: ghost_ranges.len(),
                                                brace_depth: brace_depth,
                                                stmt_scope,
                                                bracket_depth,
                                                paren_depth,
                                                started: false,
                                                block_like: false,
                                                after_block_like_close: false,
                                            });
                                        }
                                        ghost_ranges.push(Box::new(GhostRange {
                                            in_fn_body,
                                            end_of_preceding_token: start_of_whitespace,
                                            start,
                                            end,
                                            contents,
                                            span: None,
                                            kind,
                                            block_end: None,
                                        }));
                                        ghost_range_seen_since_last_token = true;
                                    }
                                    Some('~') => {
                                        cs.next();
                                        cs.pos.byte_pos -= 3;
                                        cs.pos.column -= 3;
                                        let start = cs.pos;
                                        let in_fn_body = fn_body_brace_depth != -1 && !next_block_is_fn_body;
                                        let mut contents = String::new();
                                        output.push_str("//~");
                                        cs.pos.byte_pos += 3;
                                        cs.pos.column += 3;
                                        let end;
                                        loop {
                                            match cs.peek() {
                                                Some(c @ ('A'..='Z' | 'a'..='z' | '_')) => {
                                                    output.push(c);

                                                    contents.push(c);
                                                    cs.next();
                                                }
                                                _ => {
                                                    end = cs.pos;
                                                    break;
                                                }
                                            }
                                        }
                                        directives.push(Box::new(GhostRange {
                                            in_fn_body,
                                            end_of_preceding_token: start_of_whitespace,
                                            start,
                                            end,
                                            contents,
                                            span: None,
                                            kind: GhostRangeKind::Regular,
                                            block_end: None,
                                        }));
                                        loop {
                                            match cs.peek() {
                                                None => {
                                                    break;
                                                }
                                                Some(c) => {
                                                    cs.next();
                                                    output.push(c);
                                                    if c == '\n' || c == '\r' {
                                                        break;
                                                    }
                                                }
                                            }
                                        }
                                    }
                                    _ => {
                                        output.push_str("//");
                                        loop {
                                            match cs.peek() {
                                                None => {
                                                    break;
                                                }
                                                Some(c) => {
                                                    cs.next();
                                                    output.push(c);
                                                    if c == '\n' || c == '\r' {
                                                        break;
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            Some('*') => {
                                let mut start_of_comment = cs.pos;
                                start_of_comment.byte_pos -= 1;
                                start_of_comment.column -= 1;
                                cs.next();
                                last_token_was_fn = old_last_token_was_fn;
                                inside_whitespace = true;
                                if !was_inside_whitespace {
                                    start_of_whitespace = cs.pos;
                                    start_of_whitespace.byte_pos -= 2;
                                    start_of_whitespace.column -= 2;
                                    ghost_range_seen_since_last_token = false;
                                }
                                let mut ghost_range = Box::new(GhostRange {
                                    in_fn_body: false,
                                    end_of_preceding_token: start_of_whitespace,
                                    start: SrcPos {
                                        line: -1,
                                        column: -1,
                                        byte_pos: 0,
                                    },
                                    end: SrcPos {
                                        line: -1,
                                        column: -1,
                                        byte_pos: 0,
                                    },
                                    contents: String::new(),
                                    span: None,
                                    kind: GhostRangeKind::Regular,
                                    block_end: None,
                                });
                                let mut is_ghost_range = false;
                                let is_ghost_cmd;
                                let mut is_generic_args = false;
                                let mut is_on_unwind = false;
                                match cs.peek() {
                                    Some('@') => {
                                        cs.next();
                                        cs.pos.column -= 3;
                                        cs.pos.byte_pos -= 3;
                                        is_ghost_range = true;
                                        ghost_range.in_fn_body = fn_body_brace_depth != -1 && !next_block_is_fn_body;
                                        // `f(..) /*@ on_unwind { S } @*/`: ghost steps on the path where the call just before
                                        // unwinds (Part C). Like ghost generic args, it is attached to a call by the exporter and
                                        // gets no tag: to rustc it is a comment.
                                        is_on_unwind = ghost_range.in_fn_body
                                            && is_on_unwind_contents(&input[cs.src_pos as usize..]);
                                        if ghost_range.in_fn_body
                                            && !matches!(cs.peek(), Some(':' | '~'))
                                            && !is_on_unwind
                                        {
                                            end_stmt_scope_before_ghost_cmd(&mut open_blocks, ghost_ranges, &mut cs.pos, &mut output, helper_text, read_only, brace_depth, bracket_depth, paren_depth, &input[cs.src_pos as usize..], true, &mut last_token_char, fn_body_is_const, &mut ghost_tail_name);
                                        }
                                        ghost_range.start = cs.pos;
                                        if ghost_range.in_fn_body {
                                            is_ghost_cmd = match cs.peek() {
                                                Some(':'|'~') => false,
                                                _ => !is_on_unwind,
                                            };
                                            if is_ghost_cmd {
                                                if !read_only {
                                                    let tag = ghost_tag(&input[cs.src_pos as usize..], true, ghost_follows_expression(&output, last_token_char) && !fn_body_is_const, &mut ghost_tail_name);
                                                    helper_text.add_use(&output, cs.pos.byte_pos, tag.len());
                                                    output.push_str(&tag);
                                                    cs.pos.byte_pos += tag.len() as u32;
                                                }
                                            } else {
                                                is_generic_args = match cs.peek() {
                                                    Some(':') => true,
                                                    _ => false,
                                                };
                                            }
                                        } else if start_of_whitespace.byte_pos == 0 {
                                            if !read_only {
                                                output.push_str(VF_SYNTHETIC_FIRST_TOKENS);
                                                cs.pos.byte_pos += VF_SYNTHETIC_FIRST_TOKENS_LEN;
                                            }
                                        }
                                        output.push_str("/*@");
                                        ghost_range.contents.push_str("/*@");
                                        cs.pos.column += 3;
                                        cs.pos.byte_pos += 3;
                                    }
                                    _ => {
                                        output.push_str("/*");
                                    }
                                };
                                let mut nesting_depth = 0;
                                loop {
                                    match cs.peek() {
                                        None => {
                                            panic!("EOF inside multiline comment starting at {}:{}", start_of_comment.line, start_of_comment.column);
                                        }
                                        Some('*') => {
                                            cs.next();
                                            output.push('*');
                                            ghost_range.contents.push('*');
                                            match cs.peek() {
                                                None => {
                                                    panic!("EOF inside multiline comment starting at {}:{}", start_of_comment.line, start_of_comment.column);
                                                }
                                                Some('/') => {
                                                    cs.next();
                                                    output.push('/');
                                                    ghost_range.contents.push('/');
                                                    if nesting_depth == 0 {
                                                        break;
                                                    } else {
                                                        nesting_depth -= 1;
                                                    }
                                                }
                                                _ => {}
                                            }
                                        }
                                        Some('/') => {
                                            cs.next();
                                            output.push('/');
                                            ghost_range.contents.push('/');
                                            match cs.peek() {
                                                None => {
                                                    panic!("EOF inside multiline comment starting at {}:{}", start_of_comment.line, start_of_comment.column);
                                                }
                                                Some('*') => {
                                                    cs.next();
                                                    output.push('*');
                                                    ghost_range.contents.push('*');
                                                    nesting_depth += 1;
                                                }
                                                _ => {}
                                            }
                                        }
                                        Some(c) => {
                                            cs.next();
                                            output.push(c);
                                            ghost_range.contents.push(c);
                                        }
                                    }
                                }
                                if is_ghost_range {
                                    ghost_range.end = cs.pos;
                                    let mut stmt_scope = false;
                                    ghost_range.kind = if is_generic_args {
                                        GhostRangeKind::GenericArgs
                                    } else if is_on_unwind {
                                        GhostRangeKind::OnUnwind
                                    } else if ghost_range.contents == "/*@~mut@*/" {
                                            GhostRangeKind::Mut
                                    } else if fn_body_brace_depth != -1
                                        && start_of_whitespace.byte_pos
                                            == start_of_block.byte_pos + 1
                                        && !ghost_range_seen_since_last_token
                                    {
                                        ghost_range_kind_of_ghost_range_contents(
                                            ghost_range.contents.strip_prefix("/*@").unwrap(),
                                        )
                                    } else if ghost_range.in_fn_body
                                        && is_let_lft(ghost_range.contents.strip_prefix("/*@").unwrap())
                                        && matches!(last_token_char, Some(';' | '{' | '}'))
                                    {
                                        stmt_scope = true;
                                        GhostRangeKind::BlockDecls
                                    } else {
                                        GhostRangeKind::Regular
                                    };
                                    if ghost_range.kind == GhostRangeKind::BlockDecls || ghost_range.kind == GhostRangeKind::LoopSpec {
                                        open_blocks.push(OpenBlock {
                                            start_ghost_range_index: ghost_ranges.len(),
                                            brace_depth: brace_depth,
                                            stmt_scope,
                                            bracket_depth,
                                            paren_depth,
                                            started: false,
                                            block_like: false,
                                            after_block_like_close: false,
                                        });
                                    }
                                    ghost_ranges.push(ghost_range);
                                    ghost_range_seen_since_last_token = true;
                                }
                            }
                            _ => {
                                output.push('/');
                            }
                        }
                    }
                    '\'' => {
                        cs.next();
                        output.push('\'');
                        match cs.peek() {
                            None => {
                                panic!("EOF inside character literal");
                            }
                            Some('\\') => {
                                cs.next();
                                output.push('\\');
                                match cs.peek() {
                                    None => {
                                        panic!("EOF inside character literal");
                                    }
                                    Some(c) => {
                                        cs.next();
                                        output.push(c);
                                    }
                                }
                            }
                            Some(c) => {
                                cs.next();
                                output.push(c);
                            }
                        }
                        match cs.peek() {
                            Some('\'') => {
                                cs.next();
                                output.push('\'');
                            }
                            _ => {
                                inside_word = true;
                            } // Might be lifetime or loop label
                        }
                    }
                    '"' => {
                        cs.next();
                        output.push('"');
                        loop {
                            match cs.peek() {
                                None => {
                                    panic!("EOF inside string literal");
                                }
                                Some('"') => {
                                    cs.next();
                                    output.push('"');
                                    break;
                                }
                                Some('\\') => {
                                    cs.next();
                                    output.push('\\');
                                    match cs.peek() {
                                        None => {
                                            panic!("EOF inside string literal");
                                        }
                                        Some(c) => {
                                            cs.next();
                                            output.push(c);
                                        }
                                    }
                                }
                                Some(c) => {
                                    cs.next();
                                    output.push(c);
                                }
                            }
                        }
                    }
                    'r' => {
                        cs.next();
                        output.push('r');
                        inside_word = true;
                        let mut nb_hashes = 0;
                        'stringLoop: loop {
                            match cs.peek() {
                                Some('#') => {
                                    cs.next();
                                    output.push('#');
                                    inside_word = false;
                                    nb_hashes += 1;
                                }
                                Some('"') => {
                                    cs.next();
                                    output.push('"');
                                    inside_word = false;
                                    loop {
                                        match cs.peek() {
                                            None => {
                                                panic!("EOF inside string literal");
                                            }
                                            Some('"') => {
                                                cs.next();
                                                output.push('"');
                                                let mut nb_hashes_seen = 0;
                                                loop {
                                                    if nb_hashes_seen == nb_hashes {
                                                        break 'stringLoop;
                                                    }
                                                    match cs.peek() {
                                                        Some('#') => {
                                                            cs.next();
                                                            output.push('#');
                                                            nb_hashes_seen += 1;
                                                        }
                                                        _ => {
                                                            break;
                                                        }
                                                    }
                                                }
                                            }
                                            Some(c) => {
                                                cs.next();
                                                output.push(c);
                                            }
                                        }
                                    }
                                }
                                _ => {
                                    next_block_is_fn_body |= old_last_token_was_fn;
                                    break;
                                }
                            }
                        }
                    }
                    'f' if !was_inside_word => {
                        cs.next();
                        output.push('f');
                        next_block_is_fn_body |= old_last_token_was_fn;
                        inside_word = true;
                        match cs.peek() {
                            Some('n') => {
                                cs.next();
                                output.push('n');
                                match cs.peek() {
                                    Some('A'..='Z' | 'a'..='z' | '_' | '0'..='9') => {}
                                    _ => {
                                        last_token_was_fn = true;
                                        if fn_body_brace_depth == -1 {
                                            last_fn_is_const = const_impl_depth != -1 || fn_header_is_const(&output);
                                        }
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                    c @ ('A'..='Z' | 'a'..='z' | '_') => {
                        loop {
                            if c == 'a' && !was_inside_word {
                                // Check for 'alloc(Layout::new::<T>()) as *mut T'
                                let byte_pos = cs.pos.byte_pos;
                                let rest = &input[cs.src_pos as usize..];
                                if rest.starts_with("alloc(Layout::new::<") {
                                    let rest = &rest["alloc(Layout::new::<".len()..];
                                    // Find out where the next newline is
                                    let eol = rest.find(&['\n', '\r'][..]).unwrap_or(rest.len());
                                    let rest_of_line = &rest[..eol];
                                    if let Some(pos) = rest_of_line.find(">()) as *mut ") {
                                        let type_expr = &rest_of_line[..pos];
                                        let after = &rest_of_line[pos + ">()) as *mut ".len()..];
                                        if after.starts_with(type_expr) {
                                            // We have a match!
                                            let src_len = "alloc(Layout::new::<".len() + type_expr.len() + ">()) as *mut ".len() + type_expr.len();
                                            let src_end = cs.src_pos + src_len as u32;
                                            while cs.src_pos < src_end {
                                                cs.next();
                                            }
                                            let text = format!("VeriFast_alloc::<{type_expr},_,_>(alloc,Layout::new::<{type_expr}>)");
                                            cs.pos.byte_pos = byte_pos + text.len() as u32;
                                            helper_text.add_use(&output, byte_pos, "VeriFast_alloc".len());
                                            output.push_str(&text);
                                            inside_word = false;
                                            break;
                                        }
                                    }
                                }
                            } else if c == 'd' && !was_inside_word {
                                // Check for 'dealloc(ptr as *mut u8, Layout::new::<T>())'
                                let rest = &input[cs.src_pos as usize..];
                                if rest.starts_with("dealloc(") {
                                    let byte_pos = cs.pos.byte_pos;
                                    let rest = &rest["dealloc(".len()..];
                                    // Find out where the next newline is
                                    let eol = rest.find(&['\n', '\r'][..]).unwrap_or(rest.len());
                                    let rest_of_line = &rest[..eol];
                                    if let Some(pos) = rest_of_line.find(" as *mut u8, Layout::new::<") {
                                        let ptr_expr = &rest_of_line[..pos];
                                        let after = &rest_of_line[pos + " as *mut u8, Layout::new::<".len()..];
                                        if let Some(end_pos) = after.find(">())") {
                                            let type_expr = &after[..end_pos];
                                            // We have a match!
                                            let src_len = "dealloc(".len() + ptr_expr.len() + " as *mut u8, Layout::new::<".len() + type_expr.len() + ">())".len();
                                            let src_end = cs.src_pos + src_len as u32;
                                            while cs.src_pos < src_end {
                                                cs.next();
                                            }
                                            let text = format!("VF_free(dealloc,{ptr_expr} as *mut u8,Layout::new::<{type_expr}>)");
                                            cs.pos.byte_pos = byte_pos + text.len() as u32;
                                            helper_text.add_use(&output, byte_pos, "VF_free".len());
                                            output.push_str(&text);
                                            inside_word = false;
                                            break;
                                        }
                                    }
                                }
                            }
                            cs.next();
                            output.push(c);
                            next_block_is_fn_body |= old_last_token_was_fn;
                            inside_word = true;
                            break;
                        }
                    }
                    '(' => {
                        cs.next();
                        output.push(c);
                        paren_depth += 1;
                    }
                    ')' => {
                        cs.next();
                        output.push(c);
                        paren_depth -= 1;
                        next_block_is_fn_body |= old_last_token_was_fn;
                    }
                    c @ (' ' | '\n' | '\r' | '\t') => {
                        inside_whitespace = true;
                        if !was_inside_whitespace {
                            start_of_whitespace = cs.pos;
                            ghost_range_seen_since_last_token = false;
                        }
                        cs.next();
                        output.push(c);
                        last_token_was_fn = old_last_token_was_fn;
                    }
                    c => {
                        cs.next();
                        output.push(c);
                        next_block_is_fn_body |= old_last_token_was_fn;
                    }
                }
            }
        }
    }
}
