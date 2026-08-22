//! The three hand-built probes.
//!
//! Ports of `reports/ce_declsub_probe.py` (§21.3 / §59, a `declSub` laundering
//! foldedness), `reports/ce_declderiv_probe.py` (§21.4(1) / §23, a fourth
//! measure component) and `reports/ce_declsub_bothfolded.py` (§25.5 / §61, a
//! `declSub` whose declared types are both folded ADTs).
//!
//! §64.6 of `report-main-subtype-trans-height-bound.md`: "A hand-built probe
//! settled each in one run; the drivers never did."

use std::rc::Rc;

use crate::ctx::{Ctx, MEASURES};
use crate::deriv::*;
use crate::elem::{block, Elem};
use crate::err::Res;
use crate::measure::State;
use crate::value::*;

impl Ctx {
    /// `U<+X>` with one constructor whose single field duplicates `X`.
    /// `(X, X)` is what makes `comp₂` rise: substitution duplicates the
    /// argument.  Shared by all three probes.
    fn probe_decl_u(&mut self) -> Res<Rc<Decl>> {
        self.decls.clear();
        let x = self.n_x;
        let vx = self.var(x);
        let field = self.tuple(vec![vx, vx]);
        let u = self.names.id("U");
        self.install(u, vec![x], vec![vec![field]])
    }

    /// `ce_declsub_probe.py` — §21.3: does a `declSub` laundering foldedness
    /// give a field descent with **no decreasing component**?
    pub fn probe_declsub(&mut self) -> Res<bool> {
        let u = self.probe_decl_u()?;
        let uname = u.name;
        let lit = self.lit();
        let tf = self.field_types(uname, 0, &[lit])?;
        let sc = self.cons(uname, 0, vec![lit], tf.clone());
        let sp = self.adt(uname, vec![lit]);

        // T_d, whose declared type mentions U both folded and as a constructor
        let mb = self.mutb(sp, sc);
        let tdn = self.names.id("T_d");
        let a0 = self.n_a0;
        self.install(tdn, vec![a0], vec![vec![mb]])?;

        // g₁ : the declSub, laundering foldedness
        let g1 = Elem::D(sc, sp, COV);
        // g₂ : a block over a FOLDED adt — this is what promotes
        let r = self.d0(Rule::Refl, Some(lit), Some(lit));
        let prem = self.mk_sv(COV, Some(r), None)?;
        let fam = self.mk_fam(vec![prem]);
        self.tag_family(fam);
        let g2 = block(
            sp,
            fam,
            COV,
            u.clone(),
            Some(Rc::new(vec![lit])),
            Some(Rc::new(vec![lit])),
            None,
        );

        let chain = vec![g1, g2];
        let parent = State::GC(chain.clone());
        println!("§21.3 — declSub laundering foldedness, then a field descent");
        println!("  sigma_c (left, constructor) : {}", self.fmt_val(sc));
        println!("  sigma_p (right, folded)     : {}", self.fmt_val(sp));
        println!("  U's field type              : {}", self.fmt_val(u.ctors[0][0]));
        println!("  U's declared variance       : {:?}", u.variances.borrow());
        let heads: Vec<&str> = chain.iter().map(|e| self.ehead(e).py()).collect();
        println!("  chain heads                 : {heads:?}");
        let le = self.left_end(&chain[0]).map(|v| self.fmt_val(v));
        let re = self.right_end(&chain[1]).map(|v| self.fmt_val(v));
        println!(
            "  chain endpoints             : {} .. {}",
            le.unwrap_or_else(|| "None".into()),
            re.unwrap_or_else(|| "None".into())
        );
        println!();

        // the field descent at constructor 0, field 0 — what `children_adt` does
        let mut kid = Vec::new();
        for e in &chain {
            kid.push(self.field(e, &u, 0, 0)?);
        }
        let child = State::GC(kid.clone());
        let kheads: Vec<&str> = kid.iter().map(|e| self.ehead(e).py()).collect();
        println!("  field-descent child heads   : {kheads:?}");
        println!();
        let mut worst = false;
        for name in MEASURES {
            let mp = self.measure(name, &parent)?;
            let mc = self.measure(name, &child)?;
            let ok = mc < mp;
            worst = worst || !ok;
            println!(
                "  [{:8}] {:?} -> {:?}   {}",
                name,
                mp,
                mc,
                if ok { "ok" } else { "VIOLATION" }
            );
        }
        println!();
        println!(
            "VERDICT: {}",
            if worst {
                "reproduces — no component decreases"
            } else {
                "does not reproduce"
            }
        );
        Ok(worst)
    }

    /// `ce_declderiv_probe.py` case (a): the field descent of a laundering
    /// `declSub`.  `comp₄` must DROP.
    pub fn probe_declderiv_a(&mut self) -> Res<bool> {
        let u = self.probe_decl_u()?;
        let uname = u.name;
        let lit = self.lit();
        let args = vec![lit];
        let tf = self.field_types(uname, 0, &args)?;
        let sc = self.cons(uname, 0, args.clone(), tf.clone());
        let sp = self.adt(uname, args.clone());

        // the declaration-level derivation `hsub : σ_c ≤ σ_p`.  The only rule
        // relating a `cons` to its folded `adt` is `Subtype-Cons-Adt`.
        let hdr_a = self.adt(uname, args.clone());
        let r = self.d0(Rule::Refl, None, None);
        let rsv = self.mk_sv(COV, Some(r), None)?;
        let hdr = self.mk_d(Rule::Adt, Some(hdr_a), Some(sp), vec![Kid::Sv(rsv)]);
        let Val::Cons(_, _, _, scf) = self.vals.get(sc).clone() else {
            unreachable!()
        };
        let mut kids = vec![Kid::D(hdr)];
        for k in 0..tf.len() {
            let d = self.d0(Rule::Refl, Some(scf[k]), Some(tf[k]));
            kids.push(Kid::D(d));
        }
        let hsub = self.mk_d(Rule::ConsAdt, Some(sc), Some(sp), kids);

        println!("(a) field descent of a laundering declSub");
        println!(
            "    sigma_c = {} …   sigma_p = {} …",
            self.vals.tag(sc).py(),
            self.vals.tag(sp).py()
        );
        let before = self.vals.size_of(sc) + self.vals.size_of(sp);
        println!("    comp2 before = {before}");
        let (kfc, kfp) = (scf[0], tf[0]);
        let after = self.vals.size_of(kfc) + self.vals.size_of(kfp);
        println!(
            "    comp2 after  = {after}   ({})",
            if after >= before { "RISES" } else { "drops" }
        );
        let Kid::D(hsub_k) = self.d(hsub).kids[1] else {
            unreachable!()
        };
        println!("    comp4 before = {}", self.dsize(hsub));
        println!(
            "    comp4 after  = {}   ({})",
            self.dsize(hsub_k),
            if self.dsize(hsub_k) < self.dsize(hsub) {
                "DROPS"
            } else {
                "RISES"
            }
        );
        println!(
            "    is a sub-derivation of hsub: {}",
            self.d(hsub).kids.contains(&Kid::D(hsub_k))
        );
        Ok(self.dsize(hsub_k) < self.dsize(hsub))
    }

    /// `ce_declderiv_probe.py` case (b): birth of a `declSub` in `forgetBack`'s
    /// `fmutBorrow`.
    pub fn probe_declderiv_b(&mut self) -> Res<bool> {
        self.probe_decl_u()?;
        let x = self.n_x;
        let vx = self.var(x);
        let sigma = self.mutb(vx, vx);
        // `Forgettable-MutableBorrow`'s premises are `σ_c ≤ σ_p` and
        // `Forgettable σ_c`.
        let hsub = self.d0(Rule::Refl, Some(vx), Some(vx));
        let fv = self.d0(Rule::FVar, Some(vx), None);
        let hf = self.mk_d(
            Rule::FMutBorrow,
            Some(sigma),
            None,
            vec![Kid::D(hsub), Kid::D(fv)],
        );
        println!();
        println!("(b) birth of a declSub, in forgetBack's fmutBorrow");
        println!(
            "    declaration forgettability derivation hf : size {}",
            self.dsize(hf)
        );
        println!(
            "    the declSub's hsub = hf.kids[0]        : size {}",
            self.dsize(hsub)
        );
        println!(
            "    hsub is a sub-derivation of hf         : {}",
            self.d(hf).kids.contains(&Kid::D(hsub))
        );
        println!();
        println!("    comp4 counting ONLY Gen.declSub:");
        println!(
            "      before = 0            after = {}   -> RISES",
            self.dsize(hsub)
        );
        println!("    comp4 counting Gen.declSub AND FGen.subst:");
        println!(
            "      before = {}            after = {}   -> {}",
            self.dsize(hf),
            self.dsize(hsub),
            if self.dsize(hsub) < self.dsize(hf) {
                "DROPS"
            } else {
                "RISES"
            }
        );
        Ok(self.dsize(hsub) < self.dsize(hf))
    }

    /// `ce_declderiv_probe.py` case (c): the *other* birth — where an
    /// `FGen.subst` is created, in `children_F`'s `fadt` case.
    ///
    /// **This function is dead code in the Python** (the file ends with
    /// `if __name__ != "__main__": pass` and `case_c` is never called from
    /// either branch).  It is ported because it is a real probe.
    pub fn probe_declderiv_c(&mut self) -> Res<Vec<State>> {
        let u = self.probe_decl_u()?;
        let uname = u.name;
        let lit = self.lit();
        let args = vec![lit];
        let tf = self.field_types(uname, 0, &args)?;
        let consv = self.cons(uname, 0, args.clone(), tf.clone());
        let adtv = self.adt(uname, args.clone());

        let r = self.d0(Rule::Refl, None, None);
        let rsv = self.mk_sv(COV, Some(r), None)?;
        let hdr = self.mk_d(Rule::Adt, Some(adtv), Some(adtv), vec![Kid::Sv(rsv)]);
        let mut kids = vec![Kid::D(hdr)];
        for &f in &tf {
            let d = self.d0(Rule::Refl, Some(f), Some(f));
            kids.push(Kid::D(d));
        }
        let ca = self.mk_d(Rule::ConsAdt, Some(consv), Some(adtv), kids);
        let e = Elem::B(self.mk_sv(COV, Some(ca), None)?);
        let fv = self.d0(Rule::FVar, Some(lit), None);
        let hb = self.mk_d(Rule::FAdt, Some(adtv), None, vec![Kid::D(fv)]);
        let parent = State::F(vec![e.clone()], hb);
        let kids = self.children_f(std::slice::from_ref(&e), hb)?;

        println!();
        println!("(c) birth of an FGen.subst, in children_F's fadt case");
        println!(
            "    parent  : F, chain head {:?}, target {}",
            self.eshape(&e).0.map(|t| t.py()),
            self.d(hb).rule.py()
        );
        let ks: Vec<&str> = kids.iter().map(|k| k.kind()).collect();
        println!("    children: {ks:?}");
        for name in ["union", "pol"] {
            let mp = self.measure(name, &parent)?;
            for k in &kids {
                let mc = self.measure(name, k)?;
                let drop1 = mc.0 < mp.0;
                println!(
                    "    [{:5}] {:?} -> {} {:?}   comp1 {}",
                    name,
                    mp,
                    k.kind(),
                    mc,
                    if drop1 { "DROPS" } else { "ties/rises" }
                );
            }
        }
        Ok(kids)
    }

    pub fn probe_declderiv(&mut self) -> Res<()> {
        let a = self.probe_declderiv_a()?;
        let b = self.probe_declderiv_b()?;
        println!();
        println!("VERDICT");
        println!("  (a) field descent drops comp4 : {a}");
        println!("  (b) birth drops comp4, if comp4 covers FGen.subst too : {b}");
        println!();
        println!("  => the fourth component works IFF it counts the declaration-level");
        println!("     derivations of BOTH Gen.declSub and FGen.subst.");
        self.probe_declderiv_c()?;
        Ok(())
    }

    /// `box^n lit`, to make the argument premise big.
    fn nest(&mut self, n: usize) -> ValId {
        let mut v = self.lit();
        for _ in 0..n {
            v = self.vbox(v);
        }
        v
    }

    /// A structural derivation `box^n lit ≤ box^n lit`, of size `n+1`.
    fn struct_deriv(&mut self, n: usize) -> DId {
        let lit = self.lit();
        let mut d = self.d0(Rule::Refl, Some(lit), Some(lit));
        let mut v = lit;
        for _ in 0..n {
            let v2 = self.vbox(v);
            d = self.mk_d(Rule::Box, Some(v2), Some(v2), vec![Kid::D(d)]);
            v = v2;
        }
        d
    }

    /// `ce_declsub_bothfolded.py` — §25.5: a `declSub` whose declared types are
    /// **both folded ADTs**, so the declaration-level justification is a
    /// *reconstruction*.
    pub fn probe_bothfolded_run(&mut self, depth: usize) -> Res<i64> {
        let u = self.probe_decl_u()?;
        let uname = u.name;
        let a = self.nest(depth);
        let b = self.nest(depth);
        let sc = self.adt(uname, vec![a]);
        let sp = self.adt(uname, vec![b]);
        let arg = self.struct_deriv(depth);
        let argsv = self.mk_sv(COV, Some(arg), None)?;
        let hsub = self.mk_d(Rule::Adt, Some(sc), Some(sp), vec![Kid::Sv(argsv)]);

        let ft = u.ctors[0][0];
        let fc = self.subst_decl(&u, &[a], ft);
        let fp = self.subst_decl(&u, &[b], ft);
        let nocc = 2; // X occurs twice in `(X, X)`
        let mut kids = Vec::with_capacity(nocc);
        for _ in 0..nocc {
            let d = self.struct_deriv(depth);
            kids.push(Kid::D(d));
        }
        let rebuilt = self.mk_d(Rule::Tuple, Some(fc), Some(fp), kids);

        let s = self.dsize(arg);
        println!("  depth {depth}:  argument premise size s = {s}");
        println!(
            "    comp4 before (hsub = Subtype-Adt)      = {}",
            self.dsize(hsub)
        );
        println!(
            "    comp4 after  (reconstructed, {nocc} occs) = {}   {}",
            self.dsize(rebuilt),
            if self.dsize(rebuilt) >= self.dsize(hsub) {
                "RISES"
            } else {
                "drops"
            }
        );
        let before = self.vals.size_of(sc) + self.vals.size_of(sp);
        let after = self.vals.size_of(fc) + self.vals.size_of(fp);
        println!(
            "    comp2 before = {before}   after = {after}   {}",
            if after >= before { "RISES" } else { "drops" }
        );
        println!("    comp1 = 0 both sides (a declSub holds no roots); comp3 = 0");
        Ok(self.dsize(rebuilt) as i64 - self.dsize(hsub) as i64)
    }

    pub fn probe_bothfolded(&mut self) -> Res<Vec<i64>> {
        println!("§25.5 — declSub with BOTH declared types folded (Subtype-Adt)");
        println!("        the declaration-level justification is a RECONSTRUCTION");
        println!();
        let mut deltas = Vec::new();
        for d in [1usize, 2, 4, 8] {
            deltas.push(self.probe_bothfolded_run(d)?);
        }
        println!();
        println!("  comp4 delta by depth: {deltas:?}");
        println!();
        if deltas.iter().all(|&d| d > 0) && deltas[deltas.len() - 1] > deltas[0] {
            println!("  VERDICT: comp4 RISES, and the rise GROWS without bound in s.");
            println!("           comp1 and comp3 are flat, comp2 rises: nothing pays.");
        } else {
            println!("  VERDICT: does not reproduce");
        }
        Ok(deltas)
    }
}
