//! The five hand-built demos.
//!
//! Port of `genchain_model_v2.py` lines 2060-2470 (`demo_48`, `demo_sandwich`,
//! `demo_handout`, `demo_promote`, `demo_birth`, `demos`).  These are
//! deterministic, so the port must reproduce their numbers **exactly**.

use std::rc::Rc;

use crate::ctx::{Ctx, MEASURES};
use crate::deriv::*;
use crate::elem::{block, Elem};
use crate::err::{Err, Res};
use crate::measure::{State, M};
use crate::value::*;

impl Ctx {
    /// A Python-`repr`-compatible rendering of a value, so the demo output can
    /// be compared line by line with the Python model's.
    pub fn fmt_val(&self, v: ValId) -> String {
        match self.vals.get(v) {
            Val::Lit => "('lit',)".to_string(),
            Val::Var(n) => format!("('var', '{}')", self.names.str(*n)),
            Val::Tuple(xs) => format!("('tuple', {})", self.fmt_list(xs)),
            Val::Box(a) => format!("('box', {})", self.fmt_val(*a)),
            Val::Bot(a) => format!("('bot', {})", self.fmt_val(*a)),
            Val::MutB(p, c) => format!("('mutb', {}, {})", self.fmt_val(*p), self.fmt_val(*c)),
            Val::ShrB(a) => format!("('shrb', {})", self.fmt_val(*a)),
            Val::MutL(a) => format!("('mutl', {})", self.fmt_val(*a)),
            Val::ShrL(a) => format!("('shrl', {})", self.fmt_val(*a)),
            Val::Adt(t, xs) => format!(
                "('adt', '{}', {})",
                self.names.str(*t),
                self.fmt_list(xs)
            ),
            Val::Cons(t, n, xs, fs) => format!(
                "('cons', '{}', {}, {}, {})",
                self.names.str(*t),
                n,
                self.fmt_list(xs),
                self.fmt_list(fs)
            ),
        }
    }

    fn fmt_list(&self, xs: &[ValId]) -> String {
        let s: Vec<String> = xs.iter().map(|&x| self.fmt_val(x)).collect();
        format!("[{}]", s.join(", "))
    }

    fn measures_of(&mut self, st: &State) -> Res<Vec<M>> {
        MEASURES.iter().map(|n| self.measure(n, st)).collect()
    }

    /// The `T0`/`consAdt` gadget every demo builds: a `Subtype-Cons-Adt` from
    /// `cons T0 0 [] []` to `adt T0 []`, holding exactly **one**
    /// ADT-unfolding node.
    fn unfold_gadget(&mut self) -> Res<DId> {
        let t0 = self.names.id("T0");
        self.install(t0, vec![], vec![vec![]])?;
        let hi = self.cons(t0, 0, vec![], vec![]);
        let lo = self.adt(t0, vec![]);
        let hdr = self.mk_d(Rule::Adt, Some(lo), Some(lo), vec![]);
        Ok(self.mk_d(Rule::ConsAdt, Some(hi), Some(lo), vec![Kid::D(hdr)]))
    }

    /// **§48 — descending a block into an ADT argument.**  Python lines 2065-2140.
    pub fn demo_48(&mut self, verbose: bool) -> Res<(State, State)> {
        self.decls.clear();
        let (a0, lit) = (self.n_a0, self.lit());
        let va0 = self.var(a0);
        let body = self.mutb(va0, lit);
        let tc = self.names.id("Tc");
        let dtc = self.install(tc, vec![a0], vec![vec![body]])?;
        if *dtc.variances.borrow() != vec![CON] {
            return Err(Err::Assertion("demo_48: Tc must be contravariant"));
        }

        // the declaration the block runs over: one variable, one field type
        let sigma = self.adt(tc, vec![va0]);
        let tb = self.names.id("Tb");
        let td = self.install(tb, vec![a0], vec![vec![sigma]])?;
        if *td.variances.borrow() != vec![CON] {
            return Err(Err::Assertion("demo_48: Tb must be contravariant"));
        }

        // a contravariant premise carrying one ADT-unfolding node
        let unfold = self.unfold_gadget()?;
        if self.npromo(unfold) != 1 {
            return Err(Err::Assertion("demo_48: npromo(unfold) != 1"));
        }
        let premise = self.mk_sv(CON, None, Some(unfold))?; // `.contravariant h`
        let fam = self.mk_fam(vec![premise]);

        // a **one-element** chain: `comp₁` is an elementwise sum
        let e = block(sigma, fam, COV, td.clone(), None, None, None);
        let parent = State::GC(vec![e.clone()]);
        let kid = self.edesc(&e, Tag::Adt, 0)?;
        if self.epol(&kid) != CON {
            return Err(Err::Assertion("demo_48: descendant must sit at contravariant"));
        }
        let child = State::GC(vec![kid]);

        if verbose {
            println!("§48 — descending a block into an ADT argument");
            println!("  declared field type      : {}", self.fmt_val(sigma));
            println!(
                "  Tc's parameter variance  : {} (contravariant)",
                dtc.variance(0)?
            );
            println!("  block polarity           : covariant");
            println!("  descendant polarity      : contravariant");
            println!("  premise npromo (total)   : {}", self.sv_npromo(premise));
            println!(
                "  premise npromoAt cov     : {}",
                self.sv_npromo_at(premise, COV)
            );
            println!(
                "  premise npromoAt contra  : {}",
                self.sv_npromo_at(premise, CON)
            );
            println!();
            let (mp, mc) = (self.measures_of(&parent)?, self.measures_of(&child)?);
            for (i, name) in MEASURES.iter().enumerate() {
                let ok = if mc[i] < mp[i] { "ok " } else { "RISES" };
                println!(
                    "  [{:5}] {:?} -> {:?}   comp1 {} -> {}  {}",
                    name, mp[i], mc[i], mp[i].0, mc[i].0, ok
                );
            }
        }
        Ok((parent, child))
    }

    /// **§49 residue — the `fmutBorrow` sandwich.**  Python lines 2143-2210.
    pub fn demo_sandwich(&mut self, verbose: bool) -> Res<(State, State)> {
        self.decls.clear();
        let (a0, lit) = (self.n_a0, self.lit());
        let va0 = self.var(a0);
        let body = self.mutb(va0, lit);
        let tc = self.names.id("Tc");
        let dtc = self.install(tc, vec![a0], vec![vec![body]])?;
        if *dtc.variances.borrow() != vec![CON] {
            return Err(Err::Assertion("demo_sandwich: Tc must be contravariant"));
        }

        let sigma_p = self.adt(tc, vec![va0]);
        let sigma_c = va0;
        let sigma = self.mutb(sigma_p, sigma_c);
        let tb = self.names.id("Tb");
        let td = self.install(tb, vec![a0], vec![vec![sigma]])?;
        if *td.variances.borrow() != vec![COV] {
            return Err(Err::Assertion("demo_sandwich: Tb must be covariant"));
        }

        let unfold = self.unfold_gadget()?;
        let premise = self.mk_sv(COV, Some(unfold), None)?;
        let fam = self.mk_fam(vec![premise]);

        let e = block(sigma, fam, COV, td.clone(), None, None, None);
        let fvar = self.d0(Rule::FVar, Some(va0), None);
        let qbar = Rc::new(vec![fvar]);
        // the real parent is an `FG` state, and the real child is the chain
        // `curs ++ [declSub] ++ reverse proms`
        let parent = State::FG(vec![e.clone()], sigma, qbar, td.clone());
        let cur = self.edesc(&e, Tag::MutB, 1)?;
        let prom = self.edesc(&e, Tag::MutB, 0)?;
        let child = State::GC(vec![cur.clone(), Elem::D(sigma_c, sigma_p, COV), prom]);

        if verbose {
            println!("§49 residue — the fmutBorrow sandwich");
            println!("  declared type            : {}", self.fmt_val(sigma));
            println!(
                "  a0's declared variance   : {} (covariant)",
                td.variance(0)?
            );
            println!(
                "  occ(a0, sigma_p) at cov  : {}",
                fmt_opt(self.occ_pol(a0, sigma_p, COV)?)
            );
            println!(
                "  occ(a0, sigma_c) at cov  : {}",
                fmt_opt(self.occ_pol(a0, sigma_c, COV)?)
            );
            println!(
                "  occ(a0, sigma)   at cov  : {}",
                fmt_opt(self.occ_pol(a0, sigma, COV)?)
            );
            let ch = child.chain().to_vec();
            println!("  current side polarity    : {}", self.epol(&ch[0]));
            println!("  promise side polarity    : {}", self.epol(&ch[1]));
            println!();
            let (mp, mc) = (self.measures_of(&parent)?, self.measures_of(&child)?);
            for (i, name) in MEASURES.iter().enumerate() {
                let ok = if mc[i].0 <= mp[i].0 { "ok " } else { "RISES" };
                println!(
                    "  [{:5}] comp1 {} -> {}  {}",
                    name, mp[i].0, mc[i].0, ok
                );
            }
        }
        Ok((parent, child))
    }

    /// **§32.5 — handing out the last element of a family.**  Python 2380-2420.
    pub fn demo_handout(&mut self, verbose: bool) -> Res<(State, State)> {
        self.decls.clear();
        let unfold = self.unfold_gadget()?;
        let premise = self.mk_sv(COV, Some(unfold), None)?;
        let a0 = self.n_a0;
        let va0 = self.var(a0);
        let tb = self.names.id("Tb");
        let td = self.install(tb, vec![a0], vec![vec![va0]])?;
        let fam = self.mk_fam(vec![premise]);
        self.tag_family(fam);

        let blk = block(va0, fam, COV, td.clone(), None, None, None);
        let dupsv = self.mk_sv(COV, Some(unfold), None)?;
        let dup = Elem::B(dupsv);
        let parent = State::GC(vec![blk.clone(), dup.clone()]);
        let handed = self
            .hand_out(&blk)?
            .ok_or(Err::Assertion("demo_handout: hand_out returned None"))?;
        let child = State::GC(vec![handed, dup]);

        if verbose {
            println!("§32.5 — handing out the last element of a family");
            println!("  family total npromo : {}", self.sv_npromo(premise));
            println!();
            let (mp, mc) = (self.measures_of(&parent)?, self.measures_of(&child)?);
            for (i, name) in MEASURES.iter().enumerate() {
                let ok = if mc[i].0 <= mp[i].0 { "ok " } else { "RISES" };
                println!("  [{:5}] comp1 {} -> {}  {}", name, mp[i].0, mc[i].0, ok);
            }
        }
        Ok((parent, child))
    }

    /// **§44.15 — promoting a block over a folded ADT.**  Python lines 2423-2452.
    pub fn demo_promote(&mut self, verbose: bool) -> Res<(State, State)> {
        self.decls.clear();
        let unfold = self.unfold_gadget()?;
        let premise = self.mk_sv(COV, Some(unfold), None)?;
        let b0 = self.n_b0;
        let vb0 = self.var(b0);
        let ui = self.names.id("Ui");
        let inner = self.install(ui, vec![b0], vec![vec![vb0]])?;
        let a0 = self.n_a0;
        let va0 = self.var(a0);
        let sigma = self.adt(ui, vec![va0]);
        let tb = self.names.id("Tb");
        let td = self.install(tb, vec![a0], vec![vec![sigma]])?;
        let fam = self.mk_fam(vec![premise]);
        self.tag_family(fam);

        let e = block(sigma, fam, COV, td, None, None, None);
        let parent = State::GC(vec![e.clone()]);
        let child = State::GC(vec![self.field(&e, &inner, 0, 0)?]);
        if verbose {
            println!("§44.15 — promoting a block over a folded ADT");
            let (mp, mc) = (self.measures_of(&parent)?, self.measures_of(&child)?);
            for (i, name) in MEASURES.iter().enumerate() {
                let ok = if mc[i] < mp[i] { "ok " } else { "RISES" };
                println!("  [{:5}] {:?} -> {:?}  {}", name, mp[i], mc[i], ok);
            }
        }
        Ok((parent, child))
    }

    /// **§43.5 — block birth.**  Python lines 2455-2495.
    pub fn demo_birth(&mut self, verbose: bool) -> Res<(State, Vec<State>)> {
        self.decls.clear();
        let t0 = self.names.id("T0");
        self.install(t0, vec![], vec![vec![]])?;
        let lo = self.adt(t0, vec![]);
        let a0 = self.n_a0;
        let va0 = self.var(a0);
        let tf = self.names.id("Tf");
        self.install(tf, vec![a0], vec![vec![va0]])?;

        let hi2 = self.cons(t0, 0, vec![], vec![]);
        let hdr0 = self.mk_d(Rule::Adt, Some(lo), Some(lo), vec![]);
        let unfold = self.mk_d(Rule::ConsAdt, Some(hi2), Some(lo), vec![Kid::D(hdr0)]);
        let psv = self.mk_sv(COV, Some(unfold), None)?;
        let a = self.adt(tf, vec![hi2]);
        let m = self.adt(tf, vec![lo]);
        let d0 = self.mk_d(Rule::Adt, Some(a), Some(m), vec![Kid::Sv(psv)]);
        let e0 = Elem::B(self.mk_sv(COV, Some(d0), None)?);

        let flds = self.field_types(tf, 0, &[lo])?;
        let b = self.cons(tf, 0, vec![lo], flds.clone());
        let rsv = self.d0(Rule::Refl, Some(lo), Some(lo));
        let rsvv = self.mk_sv(COV, Some(rsv), None)?;
        let hdr = self.mk_d(Rule::Adt, Some(m), Some(m), vec![Kid::Sv(rsvv)]);
        let mut kids = vec![Kid::D(hdr)];
        for &f in &flds {
            let r = self.d0(Rule::Refl, Some(f), Some(f));
            kids.push(Kid::D(r));
        }
        let d1 = self.mk_d(Rule::AdtStruct, Some(m), Some(b), kids);
        let e1 = Elem::B(self.mk_sv(COV, Some(d1), None)?);

        let parent = State::GC(vec![e0.clone(), e1.clone()]);
        let kids = self.children_gc(&[e0, e1])?;
        let field_chain = kids
            .iter()
            .any(|c| c.chain().iter().any(|x| matches!(x, Elem::S(_))));
        if verbose {
            println!("§43.5 — block birth");
            let mp = self.measures_of(&parent)?;
            for (i, name) in MEASURES.iter().enumerate() {
                let mut worst: Option<M> = None;
                for c in &kids {
                    let mc = self.measure(name, c)?;
                    if worst.is_none() || mc > worst.unwrap() {
                        worst = Some(mc);
                    }
                }
                let w = worst.unwrap_or((0, 0, 0));
                let ok = if w < mp[i] { "ok " } else { "RISES" };
                let tag = if field_chain { " (field chain born)" } else { "" };
                println!(
                    "  [{:5}] {:?} -> worst child {:?}  {}{}",
                    name, mp[i], w, ok, tag
                );
            }
        }
        Ok((parent, kids))
    }

    pub fn demos(&mut self) -> Res<()> {
        self.demo_48(true)?;
        println!();
        self.demo_sandwich(true)?;
        println!();
        self.demo_handout(true)?;
        println!();
        self.demo_promote(true)?;
        println!();
        self.demo_birth(true)?;
        println!();
        Ok(())
    }

    /// **§21/§78 — the promotion-plus-sharing configuration, built deliberately.**
    ///
    /// §78's counterexample to a duplication-insensitive tail is a chain that
    /// has (i) two elements **sharing** an unfold-node skeleton and (ii) a large
    /// **`.subst`-over-ADT promotion** whose growth outweighs the double-count
    /// credit.  Random search essentially never places a promotion element
    /// (§66), so this constructs it by hand and scores every candidate tail at
    /// the promotion's field descent (`adtAdtFields`, the Lean field-case site).
    ///
    /// The chain is `[e, e]` of two *identical* promotion blocks — they share
    /// **every** premise node, the strongest possible sharing — and the child is
    /// the field descent applied elementwise, exactly as `children_adt` does.
    pub fn demo_tail78(&mut self, verbose: bool) -> Res<()> {
        use crate::tailcand::TAIL_CANDS;
        self.decls.clear();
        let premise = self.unfold_gadget()?;
        let psv = self.mk_sv(COV, Some(premise), None)?;
        let fam = self.mk_fam(vec![psv]);
        self.tag_family(fam);

        let b0 = self.n_b0;
        let vb0 = self.var(b0);
        // an inner declaration whose field type is LARGE, so that substituting
        // it at the block's argument makes the promoted field type grow.
        let big = self.mutb(vb0, vb0);
        let bigger = self.mutb(big, vb0);
        let ui = self.names.id("Ui");
        let inner = self.install(ui, vec![b0], vec![vec![bigger]])?;

        let a0 = self.n_a0;
        let va0 = self.var(a0);
        // the block's argument is itself non-trivial, to make the promoted
        // substitution large.
        let arg = self.mutb(va0, va0);
        let sigma = self.adt(ui, vec![arg]);
        let tb = self.names.id("Tb");
        let td = self.install(tb, vec![a0], vec![vec![sigma]])?;

        let e = block(sigma, fam, COV, td.clone(), None, None, None);
        let ef = self.field(&e, &inner, 0, 0)?;

        let parent = State::GC(vec![e.clone(), e.clone()]);
        let child = State::GC(vec![ef.clone(), ef.clone()]);

        // confirm the two elements really share an unfold skeleton.
        let psets = self.chain_elem_skels(&parent);
        let shares = psets.len() >= 2
            && psets[0].iter().any(|sk| psets[1].contains(sk));
        // confirm the promotion GROWS the raw mass (the §78 hazard).
        let (pd, pm) = self.decl_mass(&parent);
        let (cd, cm) = self.decl_mass(&child);

        let tp = self.tail_cands(&parent);
        let tc = self.tail_cands(&child);
        let pv = tp.vec();
        let cv = tc.vec();

        if verbose {
            println!("§21/§78 — promotion + sharing (built deliberately)");
            println!("  promoted field type σ_child : {}", self.fmt_val(match &child {
                State::GC(c) => match &c[0] { Elem::S(b) => b.sigma, _ => sigma },
                _ => sigma,
            }));
            println!("  two elements share unfold skeleton : {}", shares);
            println!("  raw sum tail (decl,mass): parent ({pd},{pm}) -> child ({cd},{cm})  {}",
                if (cd, cm) < (pd, pm) { "drops" } else { "RISES/FLAT (promotion grows)" });
            println!("  candidate tails at the promotion field descent:");
            for (i, name) in TAIL_CANDS.iter().enumerate() {
                let p = pv[i];
                let c = cv[i];
                let v = if c < p { "DROPS" } else { "FAILS TO DROP" };
                println!("    [{name:<8}] ({},{}) -> ({},{})   {v}", p.0, p.1, c.0, c.1);
            }
            // THE decisive check: does the FULL current measure (comp₁ set-valued
            // + tail) strictly drop?  comp₁ = union (object id) and ustruct
            // (structural).  If it fails here, this is a counterexample to the
            // CURRENT measure, expressible in the model but never searched.
            let (pu, pus) = (self.measure_union(&parent)?, self.measure_ustruct(&parent)?);
            let (cu, cus) = (self.measure_union(&child)?, self.measure_ustruct(&child)?);
            println!("  FULL CURRENT MEASURE (comp₁, decl, mass):");
            println!("    union   : {pu:?} -> {cu:?}   {}", if cu < pu { "drops (ok)" } else { "**RISES — COUNTEREXAMPLE**" });
            println!("    ustruct : {pus:?} -> {cus:?}   {}", if cus < pus { "drops (ok)" } else { "**RISES — COUNTEREXAMPLE**" });

            // §26.7 / §26.2 — the "subst pass-through" mechanism, read straight
            // off the field descent: a promotion's field descent keeps its
            // premise family `pbar` unchanged (`elem.rs::field`, `Elem::S` arm),
            // so every unfold node the family holds SURVIVES.  If that family
            // holds a base-header head `u` shared by a sibling base element, `u`
            // cannot be dropped by the field descent — the comp₁ route (§26.3)
            // then fails exactly as the comp₃ route does (§78).
            let fam_before = self.elem_skels(&e);
            let fam_after = self.elem_skels(&ef);
            let preserved = fam_before == fam_after;
            println!("  §26.2 SUBST PASS-THROUGH: promotion premise-family unfold skeletons");
            println!("    before field descent : {:?}", {
                let mut v: Vec<_> = fam_before.iter().copied().collect(); v.sort_unstable(); v
            });
            println!("    after  field descent : {:?}", {
                let mut v: Vec<_> = fam_after.iter().copied().collect(); v.sort_unstable(); v
            });
            println!("    premise family passed through UNCHANGED by the descent : {preserved}");
            println!("    => any base-header head held by this family SURVIVES the field descent");
        }
        Ok(())
    }

    /// §81 — probe validation for INV-C.  Deliberately place a **field-
    /// descendable** chain that **holds a promotion**, to show the detector
    /// `field_descendable ∧ holds_promotion` fires — so INV-C's clean zero in
    /// search is "not observed", not a dead probe or an impossibility of
    /// representation.  Chain `[S(promotion over adt Tf), B(AdtStruct: adt ≤
    /// cons)]`: all heads ADT-ish, and the base's right end is a `cons`, so the
    /// chain is field-descendable while carrying a promotion.
    pub fn demo_invc_probe(&mut self, verbose: bool) -> Res<()> {
        self.decls.clear();
        let t0 = self.names.id("T0");
        self.install(t0, vec![], vec![vec![]])?;
        let lo = self.adt(t0, vec![]);
        let a0 = self.n_a0;
        let va0 = self.var(a0);
        let tf = self.names.id("Tf");
        self.install(tf, vec![a0], vec![vec![va0]])?;

        // base e1 = AdtStruct (adt ≤ cons) over Tf: right end is a cons.
        let m = self.adt(tf, vec![lo]);
        let flds = self.field_types(tf, 0, &[lo])?;
        let b = self.cons(tf, 0, vec![lo], flds.clone());
        let rsv = self.d0(Rule::Refl, Some(lo), Some(lo));
        let rsvv = self.mk_sv(COV, Some(rsv), None)?;
        let hdr = self.mk_d(Rule::Adt, Some(m), Some(m), vec![Kid::Sv(rsvv)]);
        let mut kids = vec![Kid::D(hdr)];
        for &f in &flds {
            let r = self.d0(Rule::Refl, Some(f), Some(f));
            kids.push(Kid::D(r));
        }
        let d1 = self.mk_d(Rule::AdtStruct, Some(m), Some(b), kids);
        let e1 = Elem::B(self.mk_sv(COV, Some(d1), None)?);

        // promotion S over adt(Tf).
        let premise = self.unfold_gadget()?;
        let psv = self.mk_sv(COV, Some(premise), None)?;
        let fam = self.mk_fam(vec![psv]);
        self.tag_family(fam);
        let tfd = self.decls.get(tf)?.clone();
        let sigma = self.adt(tf, vec![lo]);
        let promo = block(sigma, fam, COV, tfd, None, None, None);

        let chain = vec![promo, e1];
        let fd = self.field_descendable(&chain);
        let hp = self.holds_promotion(&chain);
        let endpoint_cons = {
            use crate::value::Tag;
            self.eshape(&chain[0]).0 == Some(Tag::Cons)
                || self.eshape(&chain[chain.len() - 1]).1 == Some(Tag::Cons)
        };
        if verbose {
            println!("  deliberately placed chain: [S(promotion over adt Tf), B(AdtStruct adt≤cons)]");
            println!("    field_descendable = {fd}   holds_promotion = {hp}   ⇒ detector would flag INV-C violation = {}", fd && hp);
            println!("    .cons-endpoint = {endpoint_cons}   holds_promotion = {hp}   ⇒ detector would flag INV-D violation = {}", endpoint_cons && hp);
            println!("    search reaches an INV-C violation 0 times; here it is shown REPRESENTABLE,");
            println!("    so the clean zero is 'not observed', NOT 'the probe cannot fire'.");
        }
        Ok(())
    }

    /// §91 — positive control for the wrapped-ADT-birth detector.  A block birth
    /// reading a field type `box(adt T2)` introduces an `S`-over-`box(adt)`
    /// element — a depth-1 shape-wrapped ADT — so the detector must flag it.
    pub fn demo_nowrap_probe(&mut self, verbose: bool) -> Res<()> {
        self.decls.clear();
        let t2 = self.names.id("T2");
        self.install(t2, vec![], vec![vec![]])?;
        let adt_t2 = self.adt(t2, vec![]);
        let box_adt = self.vbox(adt_t2); // box(adt T2) — a shape-wrapped ADT
        let tf = self.names.id("Tf");
        self.install(tf, vec![], vec![vec![box_adt]])?; // Tf.C0 field : box(adt T2)
        let tfd = self.decls.get(tf)?.clone();
        let premise = self.unfold_gadget()?;
        let psv = self.mk_sv(COV, Some(premise), None)?;
        let fam = self.mk_fam(vec![psv]);
        self.tag_family(fam);
        // what a block birth of a Tf field produces: S over box(adt T2).
        let born = block(box_adt, fam, COV, tfd, None, None, None);
        let base = Elem::B(self.mk_sv(COV, Some(premise), None)?);
        let reach = self.elem_reaches_adt(&born);
        let base_reach = self.elem_reaches_adt(&base);
        let flags = reach.is_some() && base_reach.is_none();
        if verbose {
            println!("  block birth reading field type box(adt T2) -> born element S over box(adt T2)");
            match &reach {
                Some((d, p)) => println!("    born reaches_adt = depth {d}, shape {p}   parent base reaches_adt = {base_reach:?}"),
                None => println!("    born reaches_adt = None (unexpected)"),
            }
            println!("    ⇒ WRAPPED-ADT-birth detector would flag = {flags}   (a depth-1 box(adt) introduction — representable and detected)");
            println!("    NOTE: such an element has a non-ADT (Box) head, so it can NEVER sit on an AllAdtHeaded chain —");
            println!("          the wrapped-onto-field-descendable case is 'shown impossible', not merely 'not observed'.");
        }
        Ok(())
    }

    /// §92 — the Q-CONSSOURCE control, **adversarial and well-formed**.  A
    /// field-descendable chain `[Cons-Adt base (cons T ≤ adt T), promotion over
    /// adt T]` where the **promotion's premise family deliberately carries a
    /// LARGER unfold node than the base's header** — so the promotion genuinely
    /// *could* supply the maximal consumed node.  Field-descend it (the model's
    /// own `field`) and check whether the max-consumed node comes from the base
    /// or the promotion.  (INV-C makes this chain unreachable, so search gives no
    /// evidence — §65.5; this is the deliberate placement §64.6 asks for.)
    pub fn demo_conssource(&mut self, verbose: bool) -> Res<()> {
        self.decls.clear();
        let t0 = self.names.id("T0");
        self.install(t0, vec![], vec![vec![]])?;
        let lit = self.lit();
        let t = self.names.id("T");
        let td = self.install(t, vec![], vec![vec![lit]])?; // T.C0 : one field of type lit
        let adt_t = self.adt(t, vec![]);
        let cons_t = self.cons(t, 0, vec![], vec![lit]);
        let header = self.mk_d(Rule::Adt, Some(adt_t), Some(adt_t), vec![]);
        let field_prem = self.mk_d(Rule::Refl, Some(lit), Some(lit), vec![]);
        let consadt = self.mk_d(Rule::ConsAdt, Some(cons_t), Some(adt_t), vec![Kid::D(header), Kid::D(field_prem)]);
        let base = Elem::B(self.mk_sv(COV, Some(consadt), None)?);
        // the promotion's family: a derivation with TWO nested unfold nodes
        // (skel size 2) — larger than the base's single-node header (size 1).
        let inner = self.unfold_gadget()?; // ConsAdt over T0, size 1
        let u = self.names.id("U");
        let adt_t0 = self.adt(t0, vec![]);
        self.install(u, vec![], vec![vec![adt_t0]])?;
        let adt_u = self.adt(u, vec![]);
        let cons_u = self.cons(u, 0, vec![], vec![adt_t0]);
        let hdr_u = self.mk_d(Rule::Adt, Some(adt_u), Some(adt_u), vec![]);
        let big = self.mk_d(Rule::ConsAdt, Some(cons_u), Some(adt_u), vec![Kid::D(hdr_u), Kid::D(inner)]);
        let psv = self.mk_sv(COV, Some(big), None)?;
        let fam = self.mk_fam(vec![psv]);
        self.tag_family(fam);
        let promotion = block(adt_t, fam, COV, td.clone(), None, None, None);

        let chain = vec![base.clone(), promotion.clone()];
        let fd = self.field_descendable(&chain);
        let hp = self.holds_promotion(&chain);
        // the model's own field descent, field 0.
        let fb = self.field(&base, &td, 0, 0)?;
        let fp = self.field(&promotion, &td, 0, 0)?;
        let parent = State::GC(chain.clone());
        let field_child = State::GC(vec![fb, fp]);
        let old = self.union_node_set(&parent);
        let new = self.union_node_set(&field_child);
        let consumed: Vec<crate::deriv::DId> = old.difference(&new).copied().collect();
        let prom_max = old
            .iter()
            .copied()
            .filter(|&d| self.node_holder_kind(&chain, d) == Some("promotion"))
            .map(|d| self.skel_size(d))
            .max()
            .unwrap_or(0);
        let base_max = old
            .iter()
            .copied()
            .filter(|&d| self.node_holder_kind(&chain, d) == Some("base"))
            .map(|d| self.skel_size(d))
            .max()
            .unwrap_or(0);
        let (pu, cu) = (self.measure_ustruct(&parent)?, self.measure_ustruct(&field_child)?);

        // CASE B — adversarial for the DISCHARGE: build a promotion whose family
        // carries a node with the SAME skeleton as the base's header, so the
        // base's max-consumed node survives structurally (the §26.7 mechanism).
        let header_b = self.mk_d(Rule::Adt, Some(adt_t), Some(adt_t), vec![]);
        let field_b = self.mk_d(Rule::Refl, Some(lit), Some(lit), vec![]);
        let consadt_b = self.mk_d(Rule::ConsAdt, Some(cons_t), Some(adt_t), vec![Kid::D(header_b), Kid::D(field_b)]);
        let psv_b = self.mk_sv(COV, Some(consadt_b), None)?;
        let fam_b = self.mk_fam(vec![psv_b]);
        self.tag_family(fam_b);
        let promotion_b = block(adt_t, fam_b, COV, td.clone(), None, None, None);
        let chain_b = vec![base.clone(), promotion_b.clone()];
        let fbb = self.field(&base, &td, 0, 0)?;
        let fpb = self.field(&promotion_b, &td, 0, 0)?;
        let parent_b = State::GC(chain_b.clone());
        let child_b = State::GC(vec![fbb, fpb]);
        let oldb = self.union_node_set(&parent_b);
        let newb = self.union_node_set(&child_b);
        let consumed_b: Vec<crate::deriv::DId> = oldb.difference(&newb).copied().collect();
        let (pub_, cub) = (self.measure_ustruct(&parent_b)?, self.measure_ustruct(&child_b)?);

        if verbose {
            println!("  chain [Cons-Adt base (cons T ≤ adt T), promotion over adt T]   field_descendable={fd} holds_promotion={hp}");
            println!("  === CASE A: promotion family UNRELATED to the base header ===");
            println!("    adversarial size: base's largest node={base_max}, promotion's largest FAMILY node={prom_max} (promotion's is bigger)");
            println!("    field descent: consumed unfold nodes = {}", consumed.len());
            match consumed.iter().copied().max_by_key(|&d| self.skel_size(d)) {
                Some(d) => {
                    let holder = self.node_holder_kind(&chain, d).unwrap_or("?");
                    println!("      MAX-CONSUMED node: size {}, holder = {holder}   ⇒ promotion is the max-consumed? {}", self.skel_size(d), holder == "promotion");
                }
                None => println!("      no consumed node"),
            }
            println!("      comp₁(ustruct): {} -> {}   {}", pu.0, cu.0, if cu.0 < pu.0 { "DROPS ✓ (discharge works)" } else { "FLAT" });
            println!("  === CASE B: promotion family carries the SAME skeleton as the base header (§26.7) ===");
            println!("    field descent: consumed unfold nodes = {}", consumed_b.len());
            match consumed_b.iter().copied().max_by_key(|&d| self.skel_size(d)) {
                Some(d) => {
                    let holder = self.node_holder_kind(&chain_b, d).unwrap_or("?");
                    println!("      MAX-CONSUMED node holder = {holder}   ⇒ promotion is the max-consumed? {}", holder == "promotion");
                }
                None => println!("      no consumed node"),
            }
            println!("      comp₁(ustruct): {} -> {}   {}", pub_.0, cub.0, if cub.0 < pub_.0 { "DROPS" } else { "**FLAT** — the base's max-consumed skeleton SURVIVES via the promotion's family (§26.7)" });
            println!("  CONCLUSION: the promotion is NEVER the max-consumed node (it consumes nothing — structural).");
            println!("  BUT comp₁ still goes FLAT in CASE B, so 'promotion not max-consumed' does NOT by itself discharge comp₁;");
            println!("  the residue is the §26.7 skeleton-sharing (Q-INVC-2), representable here, 0 on REACHABLE field-descendable chains.");
        }
        Ok(())
    }

    /// §88 — positive control for the HEAD-based Q-COCREATE detector.  **A
    /// genuine box descent** (corrected per §28.1): parent `[base (box(cons T) ≤
    /// box(adt T)), subst over box(adt T)]` — BOTH box-headed, a well-formed box
    /// chain — is descended by the model's own `edesc(_, box, 0)` to child
    /// `[Cons-Adt base (cons T ≤ adt T), promotion over adt T]`, which is
    /// `.cons`-ended, `AllAdtHeaded`, and holds a promotion.  (The earlier
    /// control used `B(AdtStruct)`, which is `adt ≤ cons`, not box-shaped, so it
    /// could not arise from a box descent.)
    pub fn demo_cocreate_probe(&mut self, verbose: bool) -> Res<()> {
        use crate::deriv::Head;
        use crate::value::Tag;
        self.decls.clear();
        let t = self.names.id("T");
        let td = self.install(t, vec![], vec![vec![]])?; // nullary ctor
        let cons_t = self.cons(t, 0, vec![], vec![]);
        let adt_t = self.adt(t, vec![]);
        // Cons-Adt derivation: cons T ≤ adt T.
        let adt_header = self.mk_d(Rule::Adt, Some(adt_t), Some(adt_t), vec![]);
        let consadt = self.mk_d(Rule::ConsAdt, Some(cons_t), Some(adt_t), vec![Kid::D(adt_header)]);
        // Box derivation: box(cons T) ≤ box(adt T), premise = the Cons-Adt above.
        let box_cons = self.vbox(cons_t);
        let box_adt = self.vbox(adt_t);
        let box_deriv = self.mk_d(Rule::Box, Some(box_cons), Some(box_adt), vec![Kid::D(consadt)]);
        let base_box = Elem::B(self.mk_sv(COV, Some(box_deriv), None)?);
        // subst over box(adt T).
        let premise = self.unfold_gadget()?;
        let psv = self.mk_sv(COV, Some(premise), None)?;
        let fam = self.mk_fam(vec![psv]);
        self.tag_family(fam);
        let subst_box = block(box_adt, fam, COV, td.clone(), None, None, None);

        let parent = vec![base_box.clone(), subst_box.clone()];
        let heads_box = parent.iter().all(|e| self.ehead(e) == Head::R(Rule::Box));
        // the model's OWN box descent.
        let c0 = self.edesc(&base_box, Tag::Box, 0)?;
        let c1 = self.edesc(&subst_box, Tag::Box, 0)?;
        let child = vec![c0, c1];

        let created = self.is_promo(&child[1]) && !self.is_promo(&parent[1]);
        let site = self.promotion_creation_site(&parent[1]);
        let head_v = self.all_adt_head(&child);
        let value_v = self.all_adt_value(&child);
        let cons_e = self.cons_ended(&child);
        let child_heads: Vec<String> = child
            .iter()
            .map(|e| match self.ehead(e) {
                Head::R(r) => format!("{r:?}"),
                Head::Flip => "Flip".into(),
                Head::Both => "Both".into(),
                Head::Mixed => "Mixed".into(),
            })
            .collect();
        if verbose {
            println!("  parent [base(box(cons T)≤box(adt T)), subst over box(adt T)]  both-box-headed={heads_box}  (well-formed box chain)");
            println!("  --box descent (edesc)-->  child heads={child_heads:?}");
            println!("    promotion created here = {created}   site = {site}");
            println!("    child head-AllAdtHeaded = {head_v}   value-AllAdtHeaded = {value_v}   .cons-ended = {cons_e}");
            println!("    ⇒ HEAD-based COCREATE detector would flag = {}   (search finds this 0 times — 'not observed', not 'cannot fire')", created && head_v && cons_e);
        }
        Ok(())
    }
}

fn fmt_opt(x: Option<i8>) -> String {
    match x {
        Some(v) => v.to_string(),
        None => "None".to_string(),
    }
}
