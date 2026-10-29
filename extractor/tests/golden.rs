//! Golden tests: every `tests/golden/NAME.rs` is extracted, and the output is
//! compared with `NAME.lean` (extraction succeeds) or the error report with
//! `NAME.err` (unsupported features). `UPDATE_GOLDEN=1 cargo test` rewrites the
//! expected files. `make test-extractor` also elaborates the `.lean` files.

use std::path::Path;
use std::process::Command;

fn camel(s: &str) -> String {
    s.split('_')
        .map(|w| {
            let mut c = w.chars();
            c.next().map(|f| f.to_ascii_uppercase().to_string() + c.as_str()).unwrap_or_default()
        })
        .collect()
}

#[test]
fn golden() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/golden");
    let update = std::env::var("UPDATE_GOLDEN").is_ok();
    let mut inputs: Vec<_> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "rs"))
        .collect();
    inputs.sort();
    assert!(!inputs.is_empty());
    let mut failures = vec![];
    for input in inputs {
        let stem = input.file_stem().unwrap().to_string_lossy().to_string();
        let out = Command::new(env!("CARGO_BIN_EXE_bc-extract"))
            .arg(&input)
            .args(["--name", &format!("Golden.{}", camel(&stem))])
            .output()
            .unwrap();
        let (ext, actual) = match out.status.code() {
            Some(0) => ("lean", String::from_utf8(out.stdout).unwrap()),
            Some(2) => ("err", String::from_utf8(out.stderr).unwrap()),
            c => panic!("{stem}: unexpected exit code {c:?}: {}", String::from_utf8_lossy(&out.stderr)),
        };
        let expected_path = dir.join(format!("{stem}.{ext}"));
        if update {
            std::fs::write(&expected_path, &actual).unwrap();
            continue;
        }
        match std::fs::read_to_string(&expected_path) {
            Ok(expected) if expected == actual => {}
            Ok(_) => failures.push(format!("{stem}: output differs from {stem}.{ext}")),
            Err(_) => failures.push(format!("{stem}: missing {stem}.{ext}")),
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
