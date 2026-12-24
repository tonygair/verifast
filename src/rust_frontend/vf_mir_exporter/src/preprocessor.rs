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
    /// For an `on_unwind` range: whether it was refused, with an ordinary error, because no call or more than one call ends
    /// just before it (see the exporter's `after_analysis`). It is then attached to no call.
    pub on_unwind_refused: bool,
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

/// The word (identifier or keyword) at the start of `s`, possibly empty.
fn word_at(s: &str) -> &str {
    &s[..s.find(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).unwrap_or(s.len())]
}

/// What must come in the header of a block-like statement before a `{` there can open its body.
#[derive(Clone, Copy, PartialEq)]
enum HeaderSep {
    In, // `for PAT in ..`: the pattern can hold braces
    Eq, // `if let PAT = ..`, `while let PAT = ..`: the same
}

/// How the statement of a statement-scoped `let_lft` starts (see `OpenBlock`).
enum StmtStart {
    /// It ends at its `;`, or it is the tail expression and ends at the block's `}`.
    Plain,
    /// A block-like statement (an expression statement that ends at its last `}` without a `;`): a block, `unsafe` block, `if`,
    /// `match`, `loop`, `while` or `for`, possibly with a label. `header`: whether there is a condition, scrutinee or iterator
    /// before its body (in which a `{ .. }` can be an operand), and what must come first in it.
    BlockLike { header: bool, sep: Option<HeaderSep> },
    /// A statement whose end VeriFast cannot find from the tokens: an item, a macro call with braces, a statement with an
    /// attribute, a `const` block. (Such a statement can end at a `}` that is not followed by a `;`.)
    Refused,
}

const STMT_SCOPE_REFUSED: &str = "A statement-scoped let_lft is not supported before this statement: VeriFast cannot tell from the tokens where it ends (an item, a macro call with braces, a statement with an attribute, or a const block). Supported are a statement that ends at `;`, and an if, match, loop, while, for or block statement. Or put the let_lft first in a block of its own";
const STMT_SCOPE_EMPTY: &str = "A statement-scoped let_lft must be followed by the statement that it is for (here the block ends first)";
const STMT_SCOPE_AFTER_EXPRESSION: &str = "A let_lft is not supported here: it is not at the start of a statement, but follows an expression that ends with `}` (such as a struct literal or a closure). Put it before the statement";
const ON_UNWIND_LINE_FORM: &str = "on_unwind must be written as a block comment directly after the call's closing parenthesis: f(..) /*@ on_unwind { .. } @*/ (or, for the call on the next line, as //@ on_unwind { .. } on a line of its own)";

/// Classifies the statement that starts at the beginning of `rest` (see `StmtStart`).
fn classify_stmt_start(rest: &str) -> StmtStart {
    let mut rest = rest.trim_ascii_start();
    if rest.starts_with('#') {
        return StmtStart::Refused;
    }
    if let Some(after_quote) = rest.strip_prefix('\'') {
        // A label (`'a: loop { .. }`), or else a char literal, which starts an expression.
        let label = word_at(after_quote);
        let after_label = after_quote[label.len()..].trim_ascii_start();
        if label.is_empty() || !after_label.starts_with(':') || after_label.starts_with("::") {
            return StmtStart::Plain;
        }
        rest = after_label[1..].trim_ascii_start();
    }
    if rest.starts_with('{') {
        return StmtStart::BlockLike { header: false, sep: None };
    }
    let word = word_at(rest);
    let after = rest[word.len()..].trim_ascii_start();
    match word {
        "if" | "while" => {
            StmtStart::BlockLike { header: true, sep: if word_at(after) == "let" { Some(HeaderSep::Eq) } else { None } }
        }
        "match" => StmtStart::BlockLike { header: true, sep: None },
        "for" => StmtStart::BlockLike { header: true, sep: Some(HeaderSep::In) },
        "loop" => StmtStart::BlockLike { header: false, sep: None },
        "unsafe" if after.starts_with('{') => StmtStart::BlockLike { header: false, sep: None },
        "unsafe" | "const" | "static" | "fn" | "struct" | "enum" | "impl" | "trait" | "mod" | "use" | "type" | "extern"
        | "pub" | "macro_rules" => StmtStart::Refused,
        "async" if word_at(after) == "fn" => StmtStart::Refused,
        "union" if !word_at(after).is_empty() => StmtStart::Refused,
        _ => {
            // A macro call with braces, `m! { .. }` or `a::m! { .. }`.
            let path_len = rest.find(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == ':')).unwrap_or(rest.len());
            if path_len > 0 {
                if let Some(after_bang) = rest[path_len..].trim_ascii_start().strip_prefix('!') {
                    if after_bang.trim_ascii_start().starts_with('{') {
                        return StmtStart::Refused;
                    }
                }
            }
            StmtStart::Plain
        }
    }
}

/// In the header of a block-like statement, at its depth: whether a `{` opens the body (rather than a block that is an operand,
/// as in `if { c } { .. }`). It does if it follows an operand: a name that is not a keyword, a literal, or a closing bracket.
fn brace_opens_body(output: &str, last_token_char: Option<char>) -> bool {
    match last_token_char {
        Some(c) if c.is_ascii_alphanumeric() || c == '_' => {
            let trimmed = output.trim_end();
            let word_start = trimmed.rfind(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).map_or(0, |i| i + 1);
            !matches!(
                &trimmed[word_start..],
                "if" | "match" | "while" | "in" | "unsafe" | "loop" | "const" | "async" | "move" | "else" | "return" | "break"
                    | "mut" | "let" | "for"
            )
        }
        Some(')' | ']' | '}' | '?' | '"' | '\'') => true,
        _ => false,
    }
}

/// The prefixes of the names of the helper items that the preprocessor adds. No other item may have such a name.
pub const HELPER_NAME_PREFIXES: [&str; 2] = ["VeriFast_", "VF_"];

/// Where the preprocessor put the helper items and the uses of them.
#[derive(Default)]
pub struct HelperText {
    /// The length of the helper items, which are the last thing in the result. (There are no CRs in them.)
    pub items_len: u32,
    pub uses: Vec<HelperUse>,
    /// The uses that can change the meaning of the program, with what is wrong. See `check_uses`. Also the errors that the
    /// preprocessor itself finds (see `add_error`), first.
    pub errors: Vec<(HelperUse, &'static str)>,
    /// Errors found while preprocessing, at a place in the text as rustc sees it. Reported by VeriFast as an ordinary error
    /// at that place (the text still compiles).
    preprocessor_errors: Vec<(HelperUse, &'static str)>,
    /// The ends of the ghost-tail tags of ghost commands with a binder `|x|` (see `rewrite_check`).
    pub binder_tag_ends: Vec<u32>,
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

    /// An error at the text that starts at `start` (as rustc counts) and is `len` bytes long.
    fn add_error(&mut self, start: u32, len: u32, message: &'static str) {
        self.preprocessor_errors.push((HelperUse { start, len, output_start: 0, is_before_end: false }, message));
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
        self.errors = std::mem::take(&mut self.preprocessor_errors);
        self.errors.extend(check_uses(output, &self.uses));
    }
}

/// Soundness: for rustc without VeriFast, the uses of helpers are not there. Going by the tokens, refuse the uses
/// - in the arguments of a macro or of an attribute, or in a pattern of a macro_rules: which tokens there are can matter,
/// - that follow an outer attribute: the attribute would be that of the use instead of that of the code after it,
/// - that are a statement tag (`crate::VeriFast_ghost_command();`) after a token other than `;`, `{`, `}` or the `]` of an
///   inner attribute, except `return`, `break` or `continue` (without a label) right before a `;` or a closing brace:
///   in the body of a macro_rules, the token before the tag can be the end of an attribute that comes in through a
///   variable (`$(#[$a])* //@ assert true;`, or `$h $a` with the tts `#` and `[cfg(kani)]`), which is not seen as an
///   attribute here,
/// - in or right after a `${..}` (a metavariable expression of a macro): `${ignore($x)}` expands to nothing, so in
///   `#[cfg(kani)] ${ignore($x)} //@ assert true;` the attribute is that of the use after expansion, although the token
///   before the use is a `}`. In the body of a macro, every other token is either copied as it is, or is part of a
///   variable (`$x`, `$crate`, `$$`), which ends in a name or a `$`, or of a repetition (`$(..)*`), which ends in `*`,
///   `+` or `?`, and these are refused for a statement tag by the rule above. So the token before a statement tag that
///   is let through is still the token before it after expansion,
/// - in an inline `const { .. }` block or in the length of an array `[x; ..]`: that code is not part of the fn's body,
///   so VeriFast would not run the ghost command at all,
/// - right after `break 'label` or `continue 'label`: the use would be that of the label, after the jump, so VeriFast
///   would not run the ghost command at all,
/// - that are not tokens at all, but e.g. part of a string literal.
/// What the uses do where they are is checked in `rewrite_check`.
fn check_uses(output: &str, uses: &[HelperUse]) -> Vec<(HelperUse, &'static str)> {
    use rustc_lexer::TokenKind;
    #[derive(Clone, Copy, PartialEq)]
    enum Group {
        Code,
        Opaque,     // The arguments of a macro or of an attribute, or a pattern of a macro_rules
        MacroRules, // The rules of a macro_rules
        MetaVarExpr, // `${..}`
        Const,       // An inline `const { .. }`, or an array `[x; ..]` once its `;` is seen
    }
    #[derive(Clone, Copy, PartialEq)]
    enum Attribute {
        No,
        Outer, // `#[..]`
        Inner, // `#![..]`
    }
    // Idents that are not the name of a macro if a `!` follows. (As a raw identifier, they can be.)
    const KEYWORDS: [&str; 13] =
        ["if", "return", "match", "while", "in", "break", "else", "let", "mut", "as", "move", "const", "yield"];
    let mut errors = Vec::new();
    let mut uses = uses.iter().peekable();
    // With the attribute that the group is that of, if any, and whether it is a `[..]`
    let mut groups: Vec<(Group, Attribute, bool)> = Vec::new();
    // The last three tokens, not counting whitespace and comments; whether the last one is a name.
    let mut last: [&str; 3] = ["", "", ""];
    let mut last_is_name = [false; 3];
    // The attribute that the last token ends, if any.
    let mut after_attribute = Attribute::No;
    // Whether the last token ends a `${..}`.
    let mut after_meta_var_expr = false;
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
            let is_statement_tag = output[start..].starts_with(VF_GHOST_CMD_TAG);
            let is_jump = matches!(last[2], "return" | "break" | "continue");
            let is_statement_start = matches!(last[2], ";" | "{" | "}")
                || after_attribute == Attribute::Inner
                || (is_jump && u.is_before_end);
            if is_comment {
                errors.push((*u, "VeriFast cannot handle this ghost command or allocation: it is not where VeriFast takes it to be"));
            } else if groups.iter().any(|(group, _, _)| *group == Group::Opaque)
                || groups.last().is_some_and(|(group, _, _)| *group == Group::MacroRules)
            {
                errors.push((*u, "Ghost commands and allocations are not supported in the arguments of a macro"));
            } else if after_meta_var_expr || groups.iter().any(|(group, _, _)| *group == Group::MetaVarExpr) {
                errors.push((*u, "Ghost commands are not supported in or right after a `${..}` of a macro: it can expand to nothing"));
            } else if groups.iter().any(|(group, _, _)| *group == Group::Const) {
                errors.push((*u, "Ghost commands are not supported in a `const { .. }` block or an array length: VeriFast does not verify that code as part of the function"));
            } else if last[2].starts_with('\'') && matches!(last[1], "break" | "continue") {
                errors.push((*u, "Ghost commands are not supported right after `break 'label` or `continue 'label`: VeriFast would not run them"));
            } else if after_attribute == Attribute::Outer {
                errors.push((*u, "Ghost commands are not supported between an attribute and the code that it is for"));
            } else if is_statement_tag && !is_statement_start {
                errors.push((*u, "Ghost commands are only supported where a statement can start: after `;`, `{`, `}` or an inner attribute"));
            }
        }
        match token.kind {
            TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. } => continue,
            _ => {}
        }
        after_attribute = Attribute::No;
        after_meta_var_expr = false;
        match text {
            "(" | "[" | "{" => {
                let attribute = if text != "[" {
                    Attribute::No
                } else if last[2] == "#" {
                    Attribute::Outer
                } else if last[1] == "#" && last[2] == "!" {
                    Attribute::Inner
                } else {
                    Attribute::No
                };
                // In the rules of a macro, the name of another one can be `${concat(..)}` or a repetition such as `$($x)*`.
                let is_macro = last[2] == "!" && (last_is_name[1] || matches!(last[1], "}" | "*" | "+" | "?"));
                let is_macro_rules = last_is_name[2] && last[1] == "!" && last[0] == "macro_rules";
                let is_decl_macro = last_is_name[2] && last[1] == "macro";
                let group = match groups.last() {
                    Some((Group::MacroRules, _, _)) => {
                        if last[1] == "=" && last[2] == ">" { Group::Code } else { Group::Opaque }
                    }
                    _ if is_macro_rules => Group::MacroRules,
                    _ if attribute != Attribute::No || is_macro || is_decl_macro => Group::Opaque,
                    _ if text == "{" && last[2] == "$" => Group::MetaVarExpr,
                    _ if text == "{" && last[2] == "const" => Group::Const,
                    _ => Group::Code,
                };
                groups.push((group, attribute, text == "["));
            }
            ")" | "]" | "}" => {
                if let Some((group, attribute, _)) = groups.pop() {
                    after_attribute = attribute;
                    after_meta_var_expr = group == Group::MetaVarExpr;
                }
            }
            ";" => {
                // In code, a `;` right in a `[..]` is that of an array `[x; n]`: what follows is the length.
                if let Some(top) = groups.last_mut() {
                    if top.0 == Group::Code && top.2 {
                        top.0 = Group::Const;
                    }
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
        block_like: bool,             // Whether the statement is block-like (see `StmtStart`)
        after_block_like_close: bool, // Whether the last token was the `}` that ends a block-like statement (or its `if` part)
        // In a block-like statement: whether we are in its header (condition, scrutinee or iterator), where a `{ .. }` at the
        // statement's depth can be an operand rather than the body (`if { c } { .. }`); and what must come first there.
        in_header: bool,
        header_sep: Option<HeaderSep>,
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
                        // (A `}` here ends the block first: the scope is empty, an error, see the `}` case.)
                        if c != '}' {
                            b.started = true;
                        }
                        match if c == '}' { StmtStart::Plain } else { classify_stmt_start(rest) } {
                            StmtStart::Plain => b.block_like = false,
                            StmtStart::BlockLike { header, sep } => {
                                b.block_like = true;
                                b.in_header = header;
                                b.header_sep = sep;
                            }
                            StmtStart::Refused => {
                                // An ordinary error at the statement (the text still compiles); the scope is then left as for
                                // a statement that ends at `;`.
                                helper_text.add_error(cs.pos.byte_pos, word_at(rest).len().max(1) as u32, STMT_SCOPE_REFUSED);
                                b.block_like = false;
                            }
                        }
                    } else if b.after_block_like_close {
                        b.after_block_like_close = false;
                        let is_else = word_at(rest) == "else";
                        if !(matches!(c, '.' | '?' | ';' | '}') || is_else) {
                            end_stmt_scope(&mut open_blocks, ghost_ranges, &mut cs.pos, &mut output, helper_text, read_only, VF_GHOST_CMD_TAG);
                        } else if is_else {
                            // `else if ..`: a header again.
                            let after_else = rest[4..].trim_ascii_start();
                            if word_at(after_else) == "if" {
                                b.in_header = true;
                                b.header_sep =
                                    if word_at(after_else[2..].trim_ascii_start()) == "let" { Some(HeaderSep::Eq) } else { None };
                            }
                        }
                    } else if b.in_header {
                        // The header of a block-like statement, at its depth: find the `{` of its body.
                        match b.header_sep {
                            Some(HeaderSep::In) => {
                                if !was_inside_word && word_at(rest) == "in" {
                                    b.header_sep = None;
                                }
                            }
                            Some(HeaderSep::Eq) => {
                                if c == '=' && !rest[1..].starts_with(['=', '>'])
                                    && !output.ends_with(['=', '!', '<', '>'])
                                {
                                    b.header_sep = None;
                                }
                            }
                            None => {
                                if c == '{' && brace_opens_body(&output, last_token_char) {
                                    b.in_header = false;
                                }
                            }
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
                            if last.stmt_scope && !last.started {
                                let start = ghost_ranges[last.start_ghost_range_index].start;
                                helper_text.add_error(start.byte_pos, 3, STMT_SCOPE_EMPTY);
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
                            // Not the `}` of a block that is (part of) the header's condition or scrutinee.
                            if b.block_like && !b.in_header {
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
                                        let rest = &input[cs.src_pos as usize..];
                                        let after_expression = ghost_follows_expression(&output, last_token_char) && !fn_body_is_const;
                                        // A `let_lft` after a `}` that ends an expression, not a statement (`S { .. } //@ let_lft ..`
                                        // followed by `.m()` or `;`): its tag would be a ghost-tail tag, which cannot start a block.
                                        let let_lft_after_expression = in_fn_body
                                            && is_let_lft(rest)
                                            && last_token_char == Some('}')
                                            && after_expression
                                            && ghost_range_is_followed_by_end_or_dot(rest, false);
                                        if !read_only {
                                            if in_fn_body {
                                                let tag = ghost_tag(rest, false, after_expression, &mut ghost_tail_name);
                                                helper_text.add_use(&output, cs.pos.byte_pos, tag.len());
                                                if tag != VF_GHOST_CMD_TAG && rest.trim_ascii_start().starts_with('|') {
                                                    helper_text.binder_tag_ends.push(cs.pos.byte_pos + tag.len() as u32);
                                                }
                                                output.push_str(&tag);
                                                cs.pos.byte_pos += tag.len() as u32;
                                            } else if start_of_whitespace.byte_pos == 0 {
                                                output.push_str(VF_SYNTHETIC_FIRST_TOKENS);
                                                cs.pos.byte_pos += VF_SYNTHETIC_FIRST_TOKENS_LEN;
                                            }
                                        }
                                        if let_lft_after_expression {
                                            helper_text.add_error(cs.pos.byte_pos, 3, STMT_SCOPE_AFTER_EXPRESSION);
                                        }
                                        // Merged release 2026-12-17: `//@ on_unwind { S }` on a line of its own is T5's form (S is for
                                        // the site on the next line; see the translator's State.on_unwind_blocks). After code on the
                                        // same line, or just after a `)`, it would read as if it were for the call before it, so it
                                        // stays refused there.
                                        if in_fn_body && is_on_unwind_contents(rest) {
                                            let line_before = input[..cs.src_pos as usize - 3].rsplit('\n').next().unwrap_or("");
                                            if !line_before.trim_ascii().is_empty() || last_token_char == Some(')') {
                                                helper_text.add_error(cs.pos.byte_pos, 3, ON_UNWIND_LINE_FORM);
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
                                            && !let_lft_after_expression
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
                                                in_header: false,
                                                header_sep: None,
                                            });
                                        }
                                        ghost_ranges.push(Box::new(GhostRange {
                                            in_fn_body,
                                            end_of_preceding_token: start_of_whitespace,
                                            on_unwind_refused: false,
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
                                            on_unwind_refused: false,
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
                                    on_unwind_refused: false,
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
                                let mut let_lft_after_expression = false;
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
                                        // Merged release 2026-12-17: a `/*@ on_unwind { S } @*/` that starts its line and does not
                                        // follow a `)` is the line form instead (T5: S is for the site on the next line; it may span
                                        // lines). After a `)` it is for the call just before, even on the next line (Part C); after
                                        // other code on its line it stays the call form, so it is refused as not directly after a call.
                                        let starts_line = input[..cs.src_pos as usize - 3].rsplit('\n').next().unwrap_or("").trim_ascii().is_empty();
                                        is_on_unwind = ghost_range.in_fn_body
                                            && is_on_unwind_contents(&input[cs.src_pos as usize..])
                                            && !(starts_line && last_token_char != Some(')'));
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
                                                let rest = &input[cs.src_pos as usize..];
                                                let after_expression = ghost_follows_expression(&output, last_token_char) && !fn_body_is_const;
                                                // See the `//@` case.
                                                if is_let_lft(rest)
                                                    && last_token_char == Some('}')
                                                    && after_expression
                                                    && ghost_range_is_followed_by_end_or_dot(rest, true)
                                                {
                                                    let_lft_after_expression = true;
                                                }
                                                if !read_only {
                                                    let tag = ghost_tag(rest, true, after_expression, &mut ghost_tail_name);
                                                    helper_text.add_use(&output, cs.pos.byte_pos, tag.len());
                                                    if tag != VF_GHOST_CMD_TAG && rest.trim_ascii_start().starts_with('|') {
                                                        helper_text.binder_tag_ends.push(cs.pos.byte_pos + tag.len() as u32);
                                                    }
                                                    output.push_str(&tag);
                                                    cs.pos.byte_pos += tag.len() as u32;
                                                }
                                                if let_lft_after_expression {
                                                    helper_text.add_error(cs.pos.byte_pos, 3, STMT_SCOPE_AFTER_EXPRESSION);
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
                                        && !let_lft_after_expression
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
                                            in_header: false,
                                            header_sep: None,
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
                                // The rest of a longer escape, `\x41` or `\u{41}`, up to the closing quote. (Before, the
                                // rest was taken for a lifetime, and its closing quote for the start of another char
                                // literal, which swallowed the next character, e.g. the `;` that ends a statement.)
                                while let Some(c) = cs.peek() {
                                    if c == '\'' || c == '\n' || c == '\r' {
                                        break;
                                    }
                                    cs.next();
                                    output.push(c);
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
