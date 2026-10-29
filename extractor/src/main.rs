//! `bc-extract`: extract a Rust crate (a single file) to the BC crate syntax.
//!
//! ```text
//! bc-extract [--charon PATH] [--name NAME] [--out FILE] [--keep-llbc]
//!            [--source-url URL] (INPUT.rs | --llbc FILE.llbc) [-- RUSTC_ARGS…]
//! ```
//!
//! The header comment of the generated file contains the Rust source, and the
//! URL given by `--source-url` (e.g. its GitHub permalink).
//!
//! Exit codes: 0 extracted; 2 unsupported features (all of them are printed,
//! one per line, `error[BCX-… name]: …`); 3 Charon failed; 1 usage errors.
//! Unless Charon fails, `info: N functions` (the functions with a body
//! translated, supported or not) is printed on the error output.

mod bc;
mod errors;
mod translate;

use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

/// The Charon options: the Aeneas preset (`options.rs`) without
/// `reconstruct_fallible_operations` (the overflow checks stay explicit, as BC
/// operations do not panic), on the MIR after drop elaboration, with precise
/// drops, the deallocations of locals explicit (`StorageDead`, translated to
/// `storage_dead`, also before the exits: `translate.rs`), without Charon's
/// borrow-checking (the tests accepted by Polonius only are extracted too).
/// Charon drops the items it fails to translate: the
/// extractor reports the local ones (`translate.rs`).
const CHARON_OPTIONS: &[&str] = &[
    "--lift-associated-types",
    "*",
    "--treat-box-as-builtin",
    "--ops-to-function-calls",
    "--index-to-function-calls",
    "--reconstruct-panic-calls",
    "--reconstruct-asserts",
    "--reconstruct-matches",
    "--hide-marker-traits",
    "--hide-allocator",
    "--remove-unused-self-clauses",
    "--remove-adt-clauses",
    "--unbind-item-vars",
    "--deallocate-all-locals",
    "--no-gen-tuple-structs",
    "--mir",
    "elaborated",
    "--precise-drops",
    "--skip-borrow-check",
];

struct Args {
    charon: PathBuf,
    name: String,
    out: Option<PathBuf>,
    keep_llbc: bool,
    source_url: Option<String>,
    input: Option<PathBuf>,
    llbc: Option<PathBuf>,
    rustc_args: Vec<String>,
}

fn usage() -> ExitCode {
    eprintln!(
        "usage: bc-extract [--charon PATH] [--name NAME] [--out FILE] [--keep-llbc] \
         [--source-url URL] (INPUT.rs | --llbc FILE.llbc) [-- RUSTC_ARGS…]"
    );
    ExitCode::from(1)
}

fn parse_args() -> Option<Args> {
    let default_charon =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("charon/charon/target/release/charon");
    let mut a = Args {
        charon: default_charon,
        name: "Extracted".to_owned(),
        out: None,
        keep_llbc: false,
        source_url: None,
        input: None,
        llbc: None,
        rustc_args: vec![],
    };
    let mut it = std::env::args().skip(1);
    while let Some(x) = it.next() {
        match x.as_str() {
            "--charon" => a.charon = it.next()?.into(),
            "--name" => a.name = it.next()?,
            "--out" => a.out = Some(it.next()?.into()),
            "--keep-llbc" => a.keep_llbc = true,
            "--source-url" => a.source_url = Some(it.next()?),
            "--llbc" => a.llbc = Some(it.next()?.into()),
            "--" => a.rustc_args.extend(it.by_ref()),
            _ if x.starts_with("--") => return None,
            _ => a.input = Some(x.into()),
        }
    }
    if a.input.is_some() == a.llbc.is_some() {
        return None;
    }
    Some(a)
}

/// Runs Charon; returns whether it succeeded and its translation errors: the
/// first line of each of its warnings and errors (Charon drops the items it
/// fails to translate, with a warning; rustc's lints are silenced).
fn run_charon(a: &Args, input: &Path, dest: &Path) -> (bool, Vec<String>) {
    let mut cmd = Command::new(&a.charon);
    cmd.arg("rustc").args(CHARON_OPTIONS).arg("--dest-file").arg(dest);
    // rustc's lints silenced: the remaining warnings are Charon's
    cmd.arg("--").arg(input).arg("--crate-type=lib").arg("-Awarnings").args(&a.rustc_args);
    match cmd.output() {
        Ok(o) => {
            let err = String::from_utf8_lossy(&o.stderr);
            if !o.status.success() {
                eprint!("{err}");
            }
            let errors = err
                .lines()
                .filter(|l| l.starts_with("error") || l.starts_with("warning"))
                .filter(|l| !l.contains("The extraction generated"))
                .map(|l| l.to_owned())
                .collect();
            (o.status.success(), errors)
        }
        Err(e) => {
            eprintln!("bc-extract: cannot run Charon ({}): {e}", a.charon.display());
            (false, vec![])
        }
    }
}

/// Text for the header comment: Lean block comments nest, so `/-` and `-/`
/// are written `/ -` and `- /`.
fn escape_comment(text: &str) -> String {
    text.replace("/-", "/ -").replace("-/", "- /")
}

/// The Rust source, for the header comment (`escape_comment`).
fn rust_source(p: &Path) -> String {
    let Ok(text) = std::fs::read_to_string(p) else { return String::new() };
    let escaped = escape_comment(&text);
    let note = if escaped != text { " (`/-` and `-/` written `/ -` and `- /`)" } else { "" };
    let mut out = format!("\n  Rust source{note}:\n\n```rust\n{escaped}");
    if !out.ends_with('\n') {
        out.push('\n');
    }
    out.push_str("```\n");
    out
}

fn main() -> ExitCode {
    let Some(mut a) = parse_args() else { return usage() };
    // the edition is explicit (rustc's default otherwise), and recorded
    if !a.rustc_args.iter().any(|x| x.starts_with("--edition")) {
        a.rustc_args.push("--edition=2015".to_owned());
    }
    let mut charon_errors = vec![];
    let llbc = match (&a.llbc, &a.input) {
        (Some(l), _) => l.clone(),
        (None, Some(input)) => {
            // next to the input with `--keep-llbc`, in a temporary directory otherwise
            let dest = if a.keep_llbc {
                input.with_extension("llbc")
            } else {
                let stem = input.file_stem().map(|s| s.to_string_lossy()).unwrap_or_default();
                std::env::temp_dir().join(format!("bc-extract-{stem}-{}.llbc", std::process::id()))
            };
            let (ok, errors) = run_charon(&a, input, &dest);
            if !ok {
                eprintln!("error[BCX-023 charon-error]: Charon failed on {}", input.display());
                return ExitCode::from(3);
            }
            charon_errors = errors;
            dest
        }
        (None, None) => return usage(),
    };
    let krate = match charon_lib::deserialize_llbc(&llbc) {
        Ok(k) => k,
        Err(e) => {
            eprintln!("error[BCX-023 charon-error]: cannot read {}: {e}", llbc.display());
            return ExitCode::from(3);
        }
    };
    if a.input.is_some() && !a.keep_llbc {
        let _ = std::fs::remove_file(&llbc);
    }
    let (c, mut errs) = translate::Translator::new(&krate).translate(&a.name);
    // the number of functions with a body (also when some are unsupported)
    let n = c.items.iter().filter(|it| matches!(it, bc::Item::Fun(f) if f.body.is_some())).count();
    eprintln!("info: {n} functions");
    for e in charon_errors {
        errs.insert(0, errors::Unsupported {
            code: errors::Code::CharonError,
            item: "Charon".to_owned(),
            message: e.trim_start_matches("error: ").trim_start_matches("warning: ").to_owned(),
        });
    }
    if !errs.is_empty() {
        // each distinct occurrence once, in order
        let mut seen = std::collections::HashSet::new();
        for e in &errs {
            let line = e.to_string();
            if seen.insert(line.clone()) {
                eprintln!("{line}");
            }
        }
        return ExitCode::from(2);
    }
    let source = a.input.as_ref().unwrap_or(&llbc);
    let file_name = source.file_name().map(|s| s.to_string_lossy()).unwrap_or_default();
    let source = match &a.source_url {
        Some(url) => format!("\n  Source: {}", escape_comment(url)),
        None => String::new(),
    };
    let source = if a.input.is_some() {
        format!("{source}\n  rustc arguments: {}", escape_comment(&a.rustc_args.join(" ")))
    } else {
        source
    };
    let header = format!(
        "/-\n  Extracted by `bc-extract` from `{file_name}` (Charon {}).{source}\n{}-/\n",
        charon_lib::VERSION,
        a.input.as_ref().map(|p| rust_source(p)).unwrap_or_default()
    );
    let text = bc::crate_file(&c, &header);
    match &a.out {
        Some(p) => {
            if let Err(e) = std::fs::write(p, text) {
                eprintln!("bc-extract: cannot write {}: {e}", p.display());
                return ExitCode::from(1);
            }
        }
        None => print!("{text}"),
    }
    ExitCode::SUCCESS
}
