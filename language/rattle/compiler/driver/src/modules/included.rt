// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The files that a source includes. They are read with it, before any macro is expanded.

use super::paths::{folder_of, within};
use super::read_source;
use files::Files;
use resolve::Surroundings;
use syntax::TokenKind::{OpenBrace, OpenBracket, OpenParen};
use syntax::{escapes, token_after};

/// `top` is the folder of the crate's root. A file that can't be read is left out, since only a call that
/// is expanded needs its file.
pub(super) fn surroundings<F: Files>(files: &F, top: &str, path: &str, text: &str) -> Surroundings {
    let (mut included, mut included_paths, mut rest) = (Vec::new(), Vec::new(), text);
    while let Some((before, after)) = rest.split_once('!') {
        if before.trim_end().ends_with("include_str")
            && let Some(written) = literal_argument(after)
            && let Some(full) = within(top, folder_of(path), written.as_str())
            && let Ok(source) = &read_source(files, full.as_str())
        {
            included.push((written.clone(), String::from(source.as_str())));
            included_paths.push(full.clone());
        }
        rest = after;
    }
    Surroundings {
        path: String::from(path),
        included,
        included_paths,
    }
}

/// `call` follows the `!`.
fn literal_argument(call: &str) -> Option<String> {
    let (start, Some((OpenBrace | OpenBracket | OpenParen, _))) = token_after(call, 0) else {
        return None;
    };
    let (_, argument) = token_after(call, start.saturating_add(1)).1?;
    escapes::string_of(argument)
}
