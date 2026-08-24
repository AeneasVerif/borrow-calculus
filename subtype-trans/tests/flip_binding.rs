//! **The citation binding: does the model honour the Lean function it names?**
//!
//! Every one of the four recorded front/end-family divergences, and the fifth
//! (`Gen.handOut?`, §32.5), has the same shape: *a model function claims in its
//! own docstring to mirror a specific Lean definition, and reads the chain — or
//! the `Gen.flip` wrapper — differently from it.*
//!
//! ⚠⚠ The existing generated table `GEN_FLIP_CLAUSES` records what **Lean**
//! does.  It cannot catch that class on its own, for three reasons, all of which
//! this file measures:
//!
//! 1. **The census is hand-curated and open.**  `flipFns` in
//!    `lean/BorrowCheck/RustGen/ToRust.lean` is a `List Name` written by hand.
//!    A Lean definition that is not on it is not absent from the table — it is
//!    *invisible*, and no test can mention it.  `Gen.handOut?` was invisible,
//!    and so was its confusable twin `Gen.pushFlip?`.
//! 2. **Some functions have no equation lemmas.**  `flipClauseOf` classifies
//!    from `f.eq_1, f.eq_2, …`; `Gen.handOut?` has none at all
//!    (`Step/Normalise.lean:284` — "its `subst` branches match on the declared
//!    type, and the equation generator cannot discharge the overlap
//!    assumptions").  Adding it to `flipFns` would still yield nothing.
//! 3. **Nothing binds a Lean row to a model site.**  The table says
//!    `Gen.nodes` is `Transparent`; it does not say that the sixteen places in
//!    `src/` which measure nodes must therefore `unflip`.
//!
//! The binding this file adds costs nothing to maintain, because the model
//! **already** carries it: 37 functions name a Lean `Gen.*`/`GenChain.*` in
//! their docstring.  Those are 51 distinct claims that nobody has ever checked.
//! Turning a comment into an assertion is the cheapest honest check available.
//!
//! ⚠ This file is deliberately a *source-text* lint.  It is coarse on purpose:
//! it asks only whether a function that claims to mirror a flip-transparent Lean
//! definition *mentions the wrapper at all*.  That is exactly the question every
//! instance of this defect class has answered "no" to.

use std::collections::{BTreeMap, BTreeSet};

use subtype_trans::lean_facts::{CHAIN_VIEW_READS, GEN_CTORS, GEN_FLIP_CLAUSES};

/// One model function and the Lean names its docstring cites.
struct Cite {
    file: String,
    func: String,
    /// `Gen.*` names cited in the doc comment.
    gen: BTreeSet<String>,
    /// `GenChain.*` names cited in the doc comment.
    chain: BTreeSet<String>,
    /// The function body with **comments stripped**.
    ///
    /// ⚠ Citations are read from the prose; compliance is judged on the code.
    /// Reading both from the same text would make the check vacuous — a
    /// function whose comment says "…so we must `unflip`" would pass without
    /// unflipping anything.
    code: String,
}

/// Drop `//`-comments, keeping the code.
fn strip_comments(s: &str) -> String {
    s.lines()
        .map(|l| match l.find("//") {
            Some(i) => &l[..i],
            None => l,
        })
        .collect::<Vec<_>>()
        .join("\n")
}

fn is_doc(l: &str) -> bool {
    let t = l.trim_start();
    t.starts_with("///") || t.starts_with("//!") || t.starts_with("//")
}

/// `fn NAME` at the start of a line, modulo visibility. Returns (indent, name).
fn fn_header(l: &str) -> Option<(usize, String)> {
    let indent = l.len() - l.trim_start().len();
    let mut t = l.trim_start();
    for p in ["pub(crate) ", "pub(super) ", "pub ", "async ", "const ", "unsafe "] {
        if let Some(r) = t.strip_prefix(p) {
            t = r.trim_start();
        }
    }
    let r = t.strip_prefix("fn ")?;
    let name: String = r
        .chars()
        .take_while(|c| c.is_alphanumeric() || *c == '_')
        .collect();
    if name.is_empty() {
        None
    } else {
        Some((indent, name))
    }
}

/// Backticked `Gen.foo` / `GenChain.foo` tokens.
fn cited(doc: &str) -> (BTreeSet<String>, BTreeSet<String>) {
    let (mut g, mut c) = (BTreeSet::new(), BTreeSet::new());
    let bytes: Vec<char> = doc.chars().collect();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == '`' {
            let mut j = i + 1;
            let mut tok = String::new();
            while j < bytes.len()
                && (bytes[j].is_alphanumeric()
                    || bytes[j] == '.'
                    || bytes[j] == '_'
                    || bytes[j] == '?')
            {
                tok.push(bytes[j]);
                j += 1;
            }
            if let Some(r) = tok.strip_prefix("GenChain.") {
                if !r.is_empty() {
                    c.insert(tok.clone());
                }
            } else if let Some(r) = tok.strip_prefix("Gen.") {
                if !r.is_empty() {
                    g.insert(tok.clone());
                }
            } else if !tok.is_empty() && !tok.contains('.') {
                // ⚠ **Unqualified citations count too.**  The eight
                // flip-transparency notes in `measure.rs` write "Lean:
                // `nodes | .flip g => g.nodes`" and then list "`npromo`,
                // `npromoAt`, `realSize`, …" — bare.  Requiring the `Gen.`
                // prefix left every one of the measures unbound, i.e. left the
                // binding blind to M1, the divergence that started this class.
                // Resolved against the census, so only names Lean actually has
                // are picked up.
                let q = format!("Gen.{tok}");
                if GEN_FLIP_CLAUSES.iter().any(|(n, _)| *n == q.as_str()) {
                    g.insert(q);
                }
            }
            i = j;
        } else {
            i += 1;
        }
    }
    (g, c)
}

fn scan() -> Vec<Cite> {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut files: Vec<_> = std::fs::read_dir(&dir)
        .expect("src/ must be readable")
        .filter_map(|e| e.ok())
        .map(|e| e.path())
        .filter(|p| p.extension().map(|x| x == "rs").unwrap_or(false))
        .collect();
    files.sort();
    let mut out = Vec::new();
    for p in files {
        let name = p.file_name().unwrap().to_string_lossy().to_string();
        // `lean_facts.rs` is generated; it cites Lean names as *data*.
        if name == "lean_facts.rs" {
            continue;
        }
        let text = std::fs::read_to_string(&p).unwrap();
        let lines: Vec<&str> = text.lines().collect();
        let mut doc: Vec<&str> = Vec::new();
        for (i, l) in lines.iter().enumerate() {
            if is_doc(l) {
                doc.push(l);
                continue;
            }
            if let Some((indent, func)) = fn_header(l) {
                // body: to the first line that closes at the fn's indent
                let close = format!("{}}}", " ".repeat(indent));
                let mut body = String::new();
                for l2 in lines.iter().skip(i + 1) {
                    body.push_str(l2);
                    body.push('\n');
                    if *l2 == close || *l2 == "}" {
                        break;
                    }
                }
                // ⚠ Cite from the doc comment **and** the body's own comments:
                // the model's flip-transparency notes live inside the bodies
                // (all eight of `measure.rs`'s "⚠⚠ `Gen.flip` is transparent"
                // blocks are body comments), and restricting to doc comments
                // covered only 37 of 379 functions instead of 63.
                let (mut gen, mut chain) = cited(&doc.join("\n"));
                let (g2, c2) = cited(&body);
                gen.extend(g2);
                chain.extend(c2);
                if !gen.is_empty() || !chain.is_empty() {
                    out.push(Cite {
                        file: name.clone(),
                        func,
                        gen,
                        chain,
                        code: strip_comments(&body),
                    });
                }
            }
            doc.clear();
        }
    }
    out
}

/// The names in `GEN_FLIP_CLAUSES`, i.e. the Lean functions the generator
/// actually classified.
fn census() -> BTreeMap<&'static str, &'static str> {
    GEN_FLIP_CLAUSES.iter().copied().collect()
}

/// `Gen.base` / `Gen.subst` / … are *constructors*, not functions; they have no
/// clause table and never will.  Derived from the generated `GEN_CTORS` rather
/// than listed, so a constructor rename cannot make this drift.
fn is_ctor(n: &str) -> bool {
    GEN_CTORS
        .iter()
        .any(|(c, _)| n == format!("Gen.{c}").as_str())
}

/// **The Lean `Gen.*` functions the model claims to mirror but the generator
/// has never classified.**
///
/// ⚠⚠ This list is a *worklist*, not a permission.  It may **shrink to empty**
/// once `RustGen/` emits a closed census; it may **never grow**.  Each entry is
/// a model function asserting a correspondence that no test can currently
/// check — which is precisely the state `Gen.handOut?` was in when the §32.5
/// coverage target sat unreachable for as long as it did.
const UNCLASSIFIED_GEN_CITATIONS: &[&str] = &[
    // no equation lemmas — `Step/Normalise.lean:284`; needs the matcher-based
    // derivation, not `eqnNames`
    "Gen.handOut?",
    // its confusable twin: recurses under a flip only for a *specific* inner
    // constructor (`| .flip (.base h)`), declines otherwise
    "Gen.pushFlip?",
    // `SubtypeTGen.lean:375` — recurses through `flip` *and* `both`
    "Gen.Uses",
    // `| .base h => h.fam? | _ => none` — a `Leaf`, and the citation that
    // documents why eleven of the fourteen views are constructor-matching
    "Gen.fam?",
    // block-birth helpers, cited by `shapes.rs` / `step.rs`
    "Gen.botTrivial",
    "Gen.litRefl",
    // ⚠ Arrived with the coverage agent's M4/M5 `lean_arm` work (the `Row3`
    // analysis).  All three are cited as the justification for which end
    // `composeMutLoanRight`/`…Contra` gate at, and none is in `flipFns` — so
    // the claim that the model mirrors them is, today, unchecked.  Worklist.
    "Gen.asMutLoanRightFirst?",
    "Gen.asMutLoanRightLast?",
    // ⛔ Arrived with lanerust3's **D6** fix.  `Gen.mutLoanRightFirstShift?`
    // (`MutLoanRight.lean:679`) is what makes
    // `GenChain.asMutLoanRightFirstScan?`'s deep arm succeed — it is `some`
    // unconditionally at `contravariant` and `none` at the other two — and it is
    // the reason `composeMutLoanRightContra` claims a chain whose gate is NOT at
    // the head.  Not in `flipFns`, so the correspondence is unchecked.
    // ⇒ `RustGen/ToRust.lean` (`flipFns`) needs it; that file is not lanerust3's.
    "Gen.mutLoanRightFirstShift?",
    // ⛔ Arrived with lanerust3's **D7** fix (R1).  `Gen.asMutLoanBlk?`
    // (`Step/Loans.lean:610`) is the WIDE mutable-loan element view — it has a
    // genuine `| subst … | mutLoan α₀ σ₀ => some …` arm — and it is the second
    // premise of `GenChain.endReadArm?`, i.e. what makes R1's fold fire on
    // `[introduction, trailing mutable-loan block]`.
    //
    // ⭐ RESOLVED-AS-UNRESOLVABLE by `lanerustfix`, who owns
    // `RustGen/ToRust.lean`.  Adding either of these to `flipFns` makes the
    // generator **throw**: `RustGen: … has no 'flip' clause`.  Both are
    // tactic-mode (`by cases g with …`) so `eqnNames` yields no per-constructor
    // equation for `classifyEqn` to read a `flip` clause off, and `#forceEqns`
    // does not change that (tried, still throws).  So the exemption is real,
    // not a deferral to another owner — the `flip` census structurally cannot
    // classify a tactic-mode `cases`.
    "Gen.asMutLoanBlk?",
    // ⭐ The shared mirror, cited by `shapes.rs::as_shr_loan_blk_elem` —
    // the second premise of `GenChain.shrEndReadArm?`.  Same reason.
    "Gen.asShrLoanBlk?",
    // ⭐ Arrived with `src/markers.rs` (§21 step 1, `lanerustfix`).
    // `Gen.IsInvGated` (`Scratch/GlobalCoverage.lean`) is a **`Prop`**, not an
    // `Option`-returning view: it is `∃ hp : p = .invariant, …` over
    // `InvSplit.Gen.halvesS`, and it does not pattern-match on `Gen` at all.
    // `flipClauseOf` classifies a per-constructor `flip` clause; there is none
    // to classify, so `flipFns` would throw. ⛔ It is also a `Scratch/`
    // definition, not a shipped one — the model mirrors it in order to evaluate
    // a containment against it, and that is stated in `markers.rs`'s docstring
    // rather than implied.
    "Gen.IsInvGated",
    "Gen.mutLoanRightShift?",
    "Gen.fieldBlock",
    "Gen.fieldBlock_nodes",
    // ⚠ Arrived with the M9 / defect-7 work.  Each is cited for a reason the
    // `flip` census structurally cannot state, and each is stated here instead:
    //
    // * `Gen.asBoxB?` and `Gen.asMutBorrow?` have **no `flip` clause to
    //   classify**.  `asBoxB?` matches only `.both` and then falls to a
    //   catch-all `| g, hnr => g.asBoxF? hnr`; `asMutBorrow?` is a single
    //   tactic block, so it has no per-constructor equations at all.  What the
    //   model actually depends on — that `asBoxB?` routes through a
    //   flip-transparent `…F?` and `asMutBorrowB?` does not — IS generated, as
    //   `GEN_B_DELEGATES`, and is asserted by
    //   `exactly_mutborrow_lacks_a_flip_transparent_step`.
    // * `Gen.pairStep?` takes **two** `Gen`s, so "its `flip` clause" is not
    //   well defined; `classifyEqn` reads one scrutinee.
    // * `Gen.HasElemView`, `Gen.IsIntro`, `Gen.IsElim`, `Gen.IsGated` and
    //   `Gen.PairMoves` are not `BC` functions at all — they are `Prop`s in
    //   `Scratch/GlobalCoverage.lean`, outside the shipped closure the
    //   generator scans.
    // ⚠ The wide `…B?` views match only `.both` and then fall through a
    // catch-all `| g, hnr => g.asXF? hnr`, so they have **no `flip` clause to
    // classify**. What the model actually relies on — which view each routes
    // to — IS generated, as `GEN_B_DELEGATES`, and is asserted by
    // `the_dispatch_reaches_a_flip_transparent_step_for_all_but_mutborrow`.
    // ✅ `Gen.asMutBorrowF?` has LANDED in shipped `Step/Loans.lean` (step 1).
    // It is cited by `lean_arm`'s `mb_ok` and by `gc_has_elem_view`. Still
    // unclassified only because it is not in `flipFns`.
    "Gen.asMutBorrowF?",
    // ⛔⛔ **Cited BECAUSE IT DOES NOT EXIST.** `asMutLoanBlk?`,
    // `asShrLoanBlk?` and `asShrBorrowBlk?` all exist; there is no
    // mutable-borrow one. That absence is why step 1's widening claims **zero**
    // — `asMutBorrowF?` reads through the flip and lands on `asMutBorrow?`,
    // which has no block arm, so a `flip(subst at mutBorrow)` is still unread.
    // ⚠ Listing it here makes the ABSENCE tracked: if anyone creates it, this
    // test flips to "now classified" and the model must be re-derived.
    "Gen.asMutBorrowBlk?",
    "Gen.asBoxB?",
    "Gen.asMutBorrow?",
    // ⚠ The pair views all take **two** `Gen`s, so "its `flip` clause" is not
    // well defined and `classifyEqn` reads one scrutinee. They arrived with the
    // `Step/BlockCancel.lean` repoint of `composeLoanCancel` from
    // `GenChain.asLoanCancel?` to `GenChain.asLoanCancelBlk?`.
    "Gen.pairStep?",
    "Gen.pairContract?",
    "Gen.pairContractBlk?",
    "Gen.contractShrBlk?",
    "Gen.HasElemView",
    "Gen.IsIntro",
    "Gen.IsElim",
    "Gen.IsGated",
    "Gen.PairMoves",
];

/// **The `GenChain.*` the model cites that the `Reads` table does NOT cover.**
///
/// ⚠ This list used to hold *every* chain citation, because no table described
/// which end of a chain a view reads.  `CHAIN_VIEW_READS` now does — derived
/// from each view's `cons` **equation body** — so every cited `GenChain.as…?`
/// and `forgetGate{Front,Back}?` has been removed from here and is asserted
/// against that table instead (`cited_chain_views_are_covered_by_the_reads_table`).
///
/// What remains is what the `Reads` axis genuinely does not describe: measures,
/// predicates, the `cons` constructor, the walks, and the normalisation passes.
/// It may shrink; it may not grow silently.
const UNCOVERED_CHAIN_CITATIONS: &[&str] = &[
    "GenChain.Fresh",
    "GenChain.append_fresh_iff",
    "GenChain.comp₁",
    "GenChain.comp₁_lt_of_fresh",
    "GenChain.cons",
    "GenChain.decl",
    // ⚠ The two GlobalCoverage predicates and the newly-cited entry point.
    // `NoStrandedIntro`/`NoStrandedElim` are `Prop`s, not views; the two
    // `…Walk?`/`…BlockOr?` names are `forgetBack` walks, which take a
    // `FrozenGC` and a well-formedness proof and are not `GenChain` views with
    // a `cons` equation over the chain alone.
    "GenChain.NoStrandedIntro",
    "GenChain.NoStrandedElim",
    "GenChain.forgetGateFrontBlockOr?",
    // ⚠⚠ The coverage theorem itself. Its three hypotheses — `AllElemView`,
    // `NoStrandedIntro`, `NoStrandedElim` — are **completeness properties of
    // the dispatch**, and nothing in the tree discharges them. The model's
    // residue is their exact measure, which is why `residue_probe` cites it.
    "GenChain.globalCoverage",
    "GenChain.forgetGateFrontWalk?",
    "GenChain.measure",
    "GenChain.mutLoanRightForget?",
    // ⛔ lanerust3 D6: the forgettability half `composeMutLoanRightContra`
    // actually calls (`SubtypeTCompose.lean:1625, 1666`), in place of the
    // `GenChain.mutLoanRightForgetFrontWalk?` the generated table records.
    // Not a `GenChain.as…?` view, so it has no `Reads` row by construction.
    "GenChain.mutLoanRightForgetFrontScanWalk?",
    // ⛔ lanerust3 D7 / R1: the folded arm `GenChain.asMutLoanSame?`'s `cons`
    // none-branch now calls (`Step/Loans.lean:2322, 2372`).  Not a
    // `GenChain.as…?` view, so it has no `Reads` row by construction.
    "GenChain.endReadArm?",
    // ⭐ The SHARED mirror of the fold (`Step/Loans.lean:2525`), cited by
    // `shapes.rs::shr_end_read_arm`. It landed after the mutable one and its
    // arrival is what moved `CHAIN_VIEW_READS`'s `asShrLoanRight?` row from
    // `TAIL` to `BOTH`. Not a `GenChain.as…?` view, so no `Reads` row.
    "GenChain.shrEndReadArm?",
    // ⭐ The chain-level marker, cited by `src/markers.rs::holds_inv_gated`.
    // A `Prop` defined by recursion on the chain (`| .single g => …
    // | .cons g t => … ∨ …`), not a `GenChain.as…?` view, so it has no `Reads`
    // row by construction. Mirrored so the model can compute the LEFT-hand side
    // of `InvGatedResidual`'s containment, which it previously could not.
    "GenChain.HoldsInvGated",
    "GenChain.normaliseFull",
    "GenChain.pushFlips",
    "GenChain.reverse",
    "GenChain.stamps",
];

/// **Citations that name a Lean definition in order to CONTRAST with it.**
///
/// ⚠ The weakness of a citation-derived binding: a comment can name a Lean
/// function to explain why the model deliberately does something *else*.
/// `ehead` cites `Gen.isRefl?` (which is `Rec1`, i.e. reads through a flip)
/// precisely to record that `ehead` does **not** — "eleven of the fourteen
/// element views match on the constructor, so a `flip` is not a `base` to any
/// of them" (`elem.rs:125`).  Answering `Head::Flip` there is the correct,
/// Lean-grounded behaviour and the views built on it depend on it.
///
/// This list is the escape hatch, and it is deliberately tiny and pinned: an
/// exemption you have to write down is one a reviewer can argue with.
const CONTRAST_CITATIONS: &[(&str, &str, &str)] = &[(
    "elem.rs",
    "ehead",
    "Gen.isRefl?",
)];

/// **Citations that are prose, not claims.**
///
/// ⚠ The cost of resolving *unqualified* backticked names against the census:
/// `mass` and `nodes` are also ordinary words in this codebase's prose.  Both
/// entries below are chain *generators* discussing the chain's mass as a
/// quantity — neither claims to compute `Gen.mass`.  Unlike the contrast list
/// these carry no invariant, so they are pinned only: they cannot grow without
/// someone deciding they should.
const INCIDENTAL_CITATIONS: &[(&str, &str, &str)] = &[
    ("shapes.rs", "place_bsplice", "Gen.mass"),
    ("shapes.rs", "place_bsplice_free", "Gen.mass"),
];

fn is_contrast(file: &str, func: &str, name: &str) -> bool {
    CONTRAST_CITATIONS
        .iter()
        .chain(INCIDENTAL_CITATIONS.iter())
        .any(|(f, fu, n)| *f == file && *fu == func && *n == name)
}

/// The contrast exemptions must still describe the code.  If `ehead` ever
/// starts reading through the flip, the exemption is a lie and must go.
#[test]
fn contrast_citations_are_still_contrasts() {
    for x in scan() {
        for n in &x.gen {
            if CONTRAST_CITATIONS
                .iter()
                .any(|(f, fu, nn)| *f == x.file && *fu == x.func && *nn == n)
            {
                assert!(
                    !flip_aware(&x.code),
                    "{}::{} is exempted from the flip binding as a *contrast* \
                     with {n}, but it now reads through `Gen.flip`.  The \
                     exemption is no longer true: delete it from \
                     `CONTRAST_CITATIONS` and let the binding check it.",
                    x.file,
                    x.func
                );
            }
        }
    }
}

// ---------------------------------------------------------------------------

/// The gap between what the model cites and what the generator classifies is
/// **exactly** the pinned worklist — it may shrink, never grow.
#[test]
fn cited_gen_functions_outside_the_census_are_exactly_the_known_gap() {
    let c = census();
    let mut gap: BTreeSet<String> = BTreeSet::new();
    for x in scan() {
        for n in &x.gen {
            if !is_ctor(n) && !c.contains_key(n.as_str()) {
                gap.insert(n.clone());
            }
        }
    }
    let want: BTreeSet<String> = UNCLASSIFIED_GEN_CITATIONS
        .iter()
        .map(|s| s.to_string())
        .collect();
    let grew: Vec<_> = gap.difference(&want).collect();
    assert!(
        grew.is_empty(),
        "a model function now cites a Lean `Gen.*` the generator has never \
         classified: {grew:?}.  Either add it to `flipFns` in \
         `RustGen/ToRust.lean` and regenerate, or — if it genuinely cannot be \
         classified — add it to `UNCLASSIFIED_GEN_CITATIONS` with the reason."
    );
    let shrank: Vec<_> = want.difference(&gap).collect();
    assert!(
        shrank.is_empty(),
        "these are now classified (or no longer cited): {shrank:?}.  Good — \
         delete them from `UNCLASSIFIED_GEN_CITATIONS` so the list stays a \
         true statement of the remaining gap."
    );
}

/// **Every `GenChain.*` view the model mirrors has a generated `Reads` entry**,
/// and the non-view remainder is exactly the pinned worklist.
#[test]
fn cited_chain_views_are_covered_by_the_reads_table() {
    let mut got: BTreeSet<String> = BTreeSet::new();
    for x in scan() {
        got.extend(x.chain.iter().cloned());
    }
    // ⚠⚠ The `Reads` table has landed, so coverage is asserted against it
    // rather than pinned: every cited chain *view* must have a generated
    // end-reading, and it must not be the `"?"` the generator emits when it
    // cannot find a `cons` equation.
    let covered: BTreeSet<String> = CHAIN_VIEW_READS
        .iter()
        .map(|(n, _)| n.to_string())
        .collect();
    let is_view = |n: &str| {
        n.starts_with("GenChain.as") && n.ends_with('?')
            || n == "GenChain.forgetGateFront?"
            || n == "GenChain.forgetGateBack?"
    };
    // ⛔⛔ **Chain views the GENERATOR does not emit a `Reads` entry for.**
    //
    // ⚠ Same contract as `UNCLASSIFIED_GEN_CITATIONS`: a *worklist*, not a
    // permission.  It may shrink to empty; it may **never grow**.  Each entry
    // is a view the model mirrors whose end-reading no test can currently
    // check — the state M4, M5 and M8 all hid in.
    const UNCOVERED_CHAIN_VIEWS: &[&str] = &[
        // ⛔ lanerust3 D6 / lanematrix3 §6.2.  `composeMutLoanRightContra`
        // (`SubtypeTCompose.lean:1670`) calls `GenChain.asMutLoanRightFirstScan?`
        // (`MutLoanRight.lean:696`), NOT the `GenChain.asMutLoanRightFirst?` the
        // generated `COMPOSE_ARM_POLARITY` still records at `lean_facts.rs:227`.
        // The two are different functions: the recorded one is a non-recursive
        // HEAD read, the real one SCANS.  `chainViews` in `RustGen/ToRust.lean`
        // does not list it, so there is no `Reads` row to check against.
        // ⇒ FIX BELONGS IN `RustGen/ToRust.lean` + `make lean-rust`; that file
        //   is not lanerust3's to edit.  Reported in
        //   `reports/report-lanerust-decline-search.md` §9.
        "GenChain.asMutLoanRightFirstScan?",
    ];
    for n in got.iter().filter(|n| is_view(n)) {
        if UNCOVERED_CHAIN_VIEWS.contains(&n.as_str()) {
            continue;
        }
        assert!(
            covered.contains(n),
            "the model cites `{n}` but the generator emits no `Reads` entry \
             for it.  Add it to `chainViews` in `RustGen/ToRust.lean` and \
             regenerate — an uncovered chain view is exactly how M4, M5 and M8 \
             stayed invisible."
        );
        let tag = CHAIN_VIEW_READS
            .iter()
            .find(|(m, _)| m == n)
            .unwrap()
            .1;
        assert_ne!(
            tag, "?",
            "`{n}` has a `Reads` entry the generator could not compute.  A \
             `\"?\"` row is not coverage."
        );
    }
    let rest: BTreeSet<String> = got.iter().filter(|n| !is_view(n)).cloned().collect();
    let want: BTreeSet<String> = UNCOVERED_CHAIN_CITATIONS
        .iter()
        .map(|s| s.to_string())
        .collect();
    assert_eq!(
        rest, want,
        "the set of non-view Lean chain definitions the model claims to mirror \
         has changed.  Update `UNCOVERED_CHAIN_CITATIONS`."
    );
}

/// Does the function actually **read** what a `Gen.flip` wraps — by stripping
/// it (`unflip`) or by binding the inner element in a match arm?
///
/// ⚠⚠ `Elem::F(_) => {}` does **not** count, and that exclusion is the whole
/// point.  M1 — the recorded flip-opacity divergence — was not a *missing* arm
/// but a *present and empty* one: the measures matched `Elem::F(_)` and dropped
/// the element, so the promise half of every spliced chain contributed no
/// nodes.  A rule that accepts any `Elem::F(` arm calls that compliant.  I
/// checked: with the lenient rule, re-injecting M1 into `measure_union` left
/// this test green.
fn flip_aware(code: &str) -> bool {
    if code.contains("unflip(") {
        return true;
    }
    // an `Elem::F(` arm binding a *named* inner element
    let mut rest = code;
    while let Some(i) = rest.find("Elem::F(") {
        rest = &rest[i + "Elem::F(".len()..];
        match rest.chars().next() {
            Some(c) if c.is_alphabetic() => return true,
            _ => {}
        }
    }
    false
}

/// Does the function discriminate `Elem` constructors at all?  A function that
/// never looks at an element cannot mis-read the wrapper.
fn touches_elem(code: &str) -> bool {
    ["Elem::B(", "Elem::S(", "Elem::D(", "Elem::F(", "Elem::O("]
        .iter()
        .any(|p| code.contains(p))
}

/// **The binding, asserted.**  A model function whose docstring names a Lean
/// definition that reads *through* `Gen.flip` (`Transparent`, or `Rec1` =
/// recurse-and-re-wrap) must itself acknowledge the wrapper.
///
/// ⚠ This is what `hand_out` failed: it cited `Gen.handOut?`, which is `Rec1`
/// under a flip, and matched the raw element.  It is also what caught
/// `bdecl_of_base` (cites `Gen.declSize`, `Transparent`, matched raw) — a sixth
/// instance of the class, found by this test rather than by reading.
#[test]
fn flip_transparent_citations_are_honoured() {
    let c = census();
    let mut bad = Vec::new();
    let mut checked = 0usize;
    for x in scan() {
        if !touches_elem(&x.code) {
            continue;
        }
        for n in &x.gen {
            let Some(shape) = c.get(n.as_str()) else {
                continue;
            };
            if *shape != "Transparent" && *shape != "Rec1" {
                continue;
            }
            if is_contrast(&x.file, &x.func, n) {
                continue;
            }
            checked += 1;
            if !flip_aware(&x.code) {
                bad.push(format!("{}::{} cites {n} ({shape})", x.file, x.func));
            }
        }
    }
    assert!(
        bad.is_empty(),
        "these model functions name a flip-transparent Lean definition but \
         never mention `Gen.flip` — they will silently drop every flipped \
         element: {bad:#?}"
    );
    // ⚠ Guard against the check going vacuous: it must actually bind something.
    // 79 pairs today, across 63 of the crate's 379 functions.  Resolving
    // *unqualified* backticked names against the census took this from 17 to
    // 79 and is what makes M1 (the measures' empty `Elem::F` arms) visible:
    // `measure.rs` writes "`npromo`, `npromoAt`, `realSize`", never "`Gen.npromo`". (37 doc citations + 26 body citations across 63 of the
    // crate's 379 functions).  Pinned as a floor, not an equality, so that
    // adding a citation is never blocked — but silently losing the binding is.
    assert!(
        checked >= 79,
        "the flip binding checked only {checked} (model fn, Lean name) pairs — \
         it has gone (nearly) vacuous, most likely because a docstring \
         citation was reworded or a `GEN_FLIP_CLAUSES` row disappeared"
    );
}
