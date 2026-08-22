//! ce5 battery output formatting — the Python-`repr`/`str` shapes the batteries
//! print, reproduced exactly so `crosscheck.sh` can diff them.  `decl_str` is
//! shared by three batteries; the list/tuple reprs appear in every per-line
//! summary.

use super::core::*;
use super::decl::TypeDecl;
use super::lft::LftCtx;

/// `str([...])` of a Python list of already-rendered elements: `[]`, `[a]`,
/// `[a, b]` — no trailing comma (unlike a tuple).
pub fn pylist(items: &[String]) -> String {
    format!("[{}]", items.join(", "))
}

pub fn pybool(b: bool) -> &'static str {
    if b {
        "True"
    } else {
        "False"
    }
}

/// `str([s1, s2])` for a Python list of *strings* — repr adds single quotes.
pub fn pylist_quoted(items: &[String]) -> String {
    let q: Vec<String> = items.iter().map(|s| format!("'{s}'")).collect();
    pylist(&q)
}

pub fn pyopt_bool(b: Option<bool>) -> String {
    match b {
        None => "None".to_string(),
        Some(x) => pybool(x).to_string(),
    }
}

/// `sorted(names)` as a Python list literal: `['a', 'b']`.
pub fn pylist_sorted_names(syms: impl IntoIterator<Item = Sym>) -> String {
    let mut ns: Vec<String> = syms.into_iter().map(|s| name(s).to_string()).collect();
    ns.sort();
    let q: Vec<String> = ns.iter().map(|s| format!("'{s}'")).collect();
    pylist(&q)
}

/// `sorted(constraints)` as `[('a', 'b'), ('b', 'c')]` — sorted by the two name
/// strings lexicographically.
pub fn pylist_sorted_constraints(cs: impl IntoIterator<Item = (Sym, Sym)>) -> String {
    let mut v: Vec<(String, String)> = cs
        .into_iter()
        .map(|(s, l)| (name(s).to_string(), name(l).to_string()))
        .collect();
    v.sort();
    let q: Vec<String> = v.iter().map(|(s, l)| format!("('{s}', '{l}')")).collect();
    pylist(&q)
}

/// `LftCtx.__repr__`: `Γ(live=[...], frozen=[...], C=[...])`.
pub fn lftctx_repr(g: &LftCtx) -> String {
    format!(
        "Γ(live={}, frozen={}, C={})",
        pylist_sorted_names(g.live().iter().copied()),
        pylist_sorted_names(g.frozen().iter().copied()),
        pylist_sorted_constraints(g.cons().iter().copied())
    )
}

/// `ce5_random.decl_str` — the human declaration printer used by `ce5_random`,
/// `ce5_two_decls`, `ce5_forgetattack`.
pub fn decl_str(td: &TypeDecl, t: &str) -> String {
    let ls: Vec<String> = td
        .lifetimes
        .iter()
        .map(|(n, v)| format!("{}{}", v.glyph(), name(*n)))
        .collect();
    let ts: Vec<String> = td
        .type_vars
        .iter()
        .map(|(n, v)| format!("{}{}", v.glyph(), name(*n)))
        .collect();
    let cs: Vec<String> = td
        .constructors
        .iter()
        .enumerate()
        .map(|(i, c)| {
            let fs: Vec<String> = c.iter().map(pp).collect();
            format!("C{}({})", i, fs.join(", "))
        })
        .collect();
    let mut extra: Vec<String> = Vec::new();
    if let Some(m) = &td.mov {
        let items: Vec<String> = m.iter().map(|b| pybool(*b).to_string()).collect();
        extra.push(format!("move{}", pylist(&items)));
    }
    if let Some((ins, cvars)) = &td.forget {
        let items: Vec<String> = cvars.iter().map(|b| pyopt_bool(*b)).collect();
        extra.push(format!("forget(inside={}, {})", pybool(*ins), pylist(&items)));
    }
    let ends: Vec<String> = td.end.iter().map(|b| pybool(*b).to_string()).collect();
    extra.push(format!("end{}", pylist(&ends)));
    if !td.lifetime_constraints.is_empty() {
        extra.push(format!(
            "where {}",
            pylist_sorted_constraints(td.lifetime_constraints.iter().copied())
        ));
    }
    format!(
        "struct {}⟨{} ; {}⟩ = {}   [{}]",
        t,
        ls.join(", "),
        ts.join(", "),
        cs.join(" | "),
        extra.join(", ")
    )
}
