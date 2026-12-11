module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassDrJN604
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassJAbove596

/-!
# DR-RUN-J at `Z = M` through the ARL of the ARL-none clause (round m604A)

`reports/bc3-wA-m604.md`, item (2); attacker m601C's general argument (`reports/bc3-wC-m601.md`
cp. 4): at the ARL-none clause of the judged-above-`V` leftover (a GOOD container judges a node `N`
above an activated reserved loan `V = ARL(α, τp, τc, none, τf, v)` whose BC view is forgettable at
the descended judged index but which is not LLBCα-forgettable at its own index — crate GAP), the
forgettability of `V`'s view REACHES the subject `M`'s image in the future `τf`, a mutable-borrow
type, whose forgettability is index-free. Then DR-RUN-J with ONE activated level `V` and `Z = M`:

* the future re-chosen `τf ↦ τ' = τf[P₀ ↦ ⊥ u_M]` (`u_M` = `M`'s image at `P₀`) — a supertype at
  every index (`Value.compRaise_m595A` with the node step `u_M ≤ ⊥ u_M`, Subtype-Bot at every index);
* the `⊥`-wrap of `M` in `V`'s content, re-checked by `mut_loan ∅ τ'` (the content typing's
  congruent decomposition down to `M`, rebuilt with the leaf `⊥ M ≤ ⊥ u_M`:
  `Value.SLPathRX_m585.recheckBot_m595A`), `M` LLBCα-forgettable at its own index (its view below
  `u_M`, `Forgettable.subtype`, index-free, `Forgettable.of_toBC`);
* the container's re-check of `V'`: the judged node `N` with `V` replaced by `V'` is `N` with the
  node `u_M` replaced by `⊥ u_M` along a SAFE path (`BC.Ty.ReplXS_m604A`: no mutable-borrow /
  reserved current crossed), so it stays forgettable at the judged index
  (`BC.Forgettable.replXS_m604A`) and is accepted by the judgement (`M596B.forgJ`).

BC layer: `BC.Ty.AtX_m571A.forgettable_m604A` (forgettability descends along an extended path),
`BC.Ty.ReplXS_m604A` (safe replacement paths) and `BC.Forgettable.replXS_m604A`. The data at both
containers: `Env.arlNoneDJA_m604A` / `Env.arlNoneDJF_m604A`.

Proof-only; no rule, invariant or top-level statement changed.
-/

@[expose] public section

namespace BorrowCheck.BC

/-! ### Forgettability along an extended path -/

/-- **Forgettability descends along an extended path** (`Ty.LoanAtFP.forgettable_m362B` with the
    reserved steps: a reserved borrow's current, a reserved loan's future and current), for some
    index and some `inside` flag. -/
theorem Ty.AtX_m571A.forgettable_m604A {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    ∀ {u P m}, Ty.AtX_m571A u P m → ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool},
      u.WellFormed D Δ → Forgettable D Δ Γ Α inside u →
      ∃ (Α' : LftSet) (inside' : Bool), Forgettable D Δ Γ Α' inside' m := by
  intro u P m h
  induction h with
  | nil => exact fun _ hf => ⟨_, _, hf⟩
  | box _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Ty.WellFormed.box_iff.mp hw) hh
  | tuple hget _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      have hmem := List.mem_of_getElem? hget
      exact ih (Ty.WellFormed.tuple_iff.mp hw _ hmem) (hh _ hmem)
  | cons hget _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      have hmem := List.mem_of_getElem? hget
      exact ih ((Ty.WellFormed.cons_iff.mp hw).2.2 _ hmem) (hh _ hmem)
  | mutBorrow _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1 hh.2
  | mutLoan _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Ty.WellFormed.mutLoan_iff.mp hw).1 hh.2.1
  | shrLoan _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Ty.WellFormed.shrLoan_iff.mp hw).1 hh.2.1
  | ite0 _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Ty.WellFormed.ifThenElse_iff.mp hw).2.1 hh.1
  | ite1 _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Ty.WellFormed.ifThenElse_iff.mp hw).2.2 hh.2
  | resCur _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Ty.WellFormed.resBorrow_iff.mp hw).2.1 hh.2
  | resFut _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Ty.WellFormed.resLoan_iff.mp hw).2.2.2.2.1 hh.2.2.1
  | resCurL _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Ty.WellFormed.resLoan_iff.mp hw).2.2.2.1 hh.1.2
  | variants hl hk _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      have hkl := List.getElem?_eq_some_iff.mp hk
      have hwk := (Ty.WellFormed.variants_inv hw).2 _ _ hl _ hkl.1
      rw [hkl.2] at hwk
      exact ih hwk (hh _ (Variants.lookup_mem hl) _ (List.mem_of_getElem? hk))

/-! ### Safe replacement paths -/

/-- Proof-only (round m604A): **a one-node replacement along a SAFE extended path** — through boxes,
    tuples, constructors, loans, conditional branches and reserved-loan FUTURES, but no mutable
    borrow's current and no reserved current (whose forgettability reads a subtyping of the current
    against the promise, which a replacement inside the current need not keep). -/
inductive Ty.ReplXS_m604A : Ty → PathElems → Ty → Ty → Ty → Prop
  | nil {σ w : Ty} : Ty.ReplXS_m604A σ [] σ w w
  | box {τ τ' u w : Ty} {P : PathElems} :
      Ty.ReplXS_m604A τ P u w τ' → Ty.ReplXS_m604A (.box τ) (.deref :: P) u w (.box τ')
  | tuple {τs : List Ty} {i : Nat} {τ τ' u w : Ty} {P : PathElems} :
      τs[i]? = some τ → Ty.ReplXS_m604A τ P u w τ' →
      Ty.ReplXS_m604A (.tuple τs) (.field i :: P) u w (.tuple (τs.set i τ'))
  | cons {T : String} {n : Nat} {τs υs : List Ty} {k : Nat} {υ υ' u w : Ty} {P : PathElems} :
      υs[k]? = some υ → Ty.ReplXS_m604A υ P u w υ' →
      Ty.ReplXS_m604A (.cons T n τs υs) (.field k :: P) u w (.cons T n τs (υs.set k υ'))
  | mutLoan {α : Option LftVar} {τ τ' u w : Ty} {P : PathElems} :
      Ty.ReplXS_m604A τ P u w τ' → Ty.ReplXS_m604A (.mutLoan α τ) (.loan :: P) u w (.mutLoan α τ')
  | shrLoan {α : Option LftVar} {τ τ' u w : Ty} {P : PathElems} :
      Ty.ReplXS_m604A τ P u w τ' → Ty.ReplXS_m604A (.shrLoan α τ) (.loan :: P) u w (.shrLoan α τ')
  | ite0 {s : SymbolicId} {τ₀ τ₀' τ₁ u w : Ty} {P : PathElems} :
      Ty.ReplXS_m604A τ₀ P u w τ₀' →
      Ty.ReplXS_m604A (.ifThenElse s τ₀ τ₁) (.field 0 :: P) u w (.ifThenElse s τ₀' τ₁)
  | ite1 {s : SymbolicId} {τ₀ τ₁ τ₁' u w : Ty} {P : PathElems} :
      Ty.ReplXS_m604A τ₁ P u w τ₁' →
      Ty.ReplXS_m604A (.ifThenElse s τ₀ τ₁) (.field 1 :: P) u w (.ifThenElse s τ₀ τ₁')
  | resFut {α β : Option LftVar} {τ_p τ_c τ_f τ'_f u w : Ty} {P : PathElems} :
      Ty.ReplXS_m604A τ_f P u w τ'_f →
      Ty.ReplXS_m604A (.resLoan α τ_p τ_c β τ_f) (.loan :: P) u w (.resLoan α τ_p τ_c β τ'_f)
  /-- Merge m639: the field `k` of the variant `n` of a set of variants
      (`Ty.LoanReplaceFP.variants`). -/
  | variants {T : String} {τs : List Ty} {V : List (Option (List Ty))} {n : Nat}
      {υs : List Ty} {k : Nat} {υ υ' u w : Ty} {P : PathElems} :
      Variants.lookup V n = some υs → υs[k]? = some υ → Ty.ReplXS_m604A υ P u w υ' →
      Ty.ReplXS_m604A (.variants T τs V) (.field n :: .field k :: P) u w
        (.variants T τs (V.set n (some (υs.set k υ'))))

namespace Ty.ReplXS_m604A

/-- A safe replacement is an extended one. -/
theorem toX {σ u w σ' : Ty} {P : PathElems} (h : Ty.ReplXS_m604A σ P u w σ') :
    Ty.ReplX_m571A σ P u w σ' := by
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | tuple hget _ ih => exact .tuple hget ih
  | cons hget _ ih => exact .cons hget ih
  | mutLoan _ ih => exact .mutLoan ih
  | shrLoan _ ih => exact .shrLoan ih
  | ite0 _ ih => exact .ite0 ih
  | ite1 _ ih => exact .ite1 ih
  | resFut _ ih => exact .resFut ih
  | variants hl hk _ ih => exact .variants hl hk ih

/-- A safe replacement inside the node replaced along a `deref`-free loan path. -/
theorem ofFPND {σ n n' u w σ' : Ty} {P Q : PathElems} (h : Ty.LoanReplaceFP σ P n n' σ')
    (hnd : PathElem.deref ∉ P) (h' : Ty.ReplXS_m604A n Q u w n') :
    Ty.ReplXS_m604A σ (P ++ Q) u w σ' := by
  induction h with
  | nil => exact h'
  | box _ _ =>
      exact absurd (List.mem_cons_self ..) hnd
  | tuple hget _ ih => exact .tuple hget (ih (fun hm => hnd (List.mem_cons_of_mem _ hm)) h')
  | cons hget _ ih => exact .cons hget (ih (fun hm => hnd (List.mem_cons_of_mem _ hm)) h')
  | mutBorrow _ _ =>
      exact absurd (List.mem_cons_self ..) hnd
  | mutLoan _ ih => exact .mutLoan (ih (fun hm => hnd (List.mem_cons_of_mem _ hm)) h')
  | shrLoan _ ih => exact .shrLoan (ih (fun hm => hnd (List.mem_cons_of_mem _ hm)) h')
  | ite0 _ ih => exact .ite0 (ih (fun hm => hnd (List.mem_cons_of_mem _ hm)) h')
  | ite1 _ ih => exact .ite1 (ih (fun hm => hnd (List.mem_cons_of_mem _ hm)) h')
  | variants hl hk _ ih =>
      exact .variants hl hk (ih (fun hm => hnd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
        h')

end Ty.ReplXS_m604A

/-- **Replacing a node along a safe path by an always-forgettable type keeps forgettability**
    (`Forgettable.replace_m361I` along `BC.Ty.ReplXS_m604A`, with the reserved-loan future). -/
theorem Forgettable.replXS_m604A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (hD : D.WellFormed)
    {w : Ty} (hw : ∀ (Α : LftSet) (ins : Bool), Forgettable D Δ Γ Α ins w) :
    ∀ {σ u σ' : Ty} {R : PathElems}, Ty.ReplXS_m604A σ R u w σ' → σ.WellFormed D Δ →
      ∀ {Α : LftSet} {ins : Bool}, Forgettable D Δ Γ Α ins σ → Forgettable D Δ Γ Α ins σ' := by
  intro σ u σ' R hr
  induction hr with
  | nil => intro _ Α ins _; exact hw Α ins
  | box _ ih =>
      intro hwf Α ins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      exact .box rfl (ih hw (Ty.WellFormed.box_iff.mp hwf) hh)
  | @tuple τs i τ τ' u w P hget _ ih =>
      intro hwf Α ins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      refine .tuple rfl fun j hj => ?_
      have hj' : j < τs.length := by simpa using hj
      by_cases hji : j = i
      · subst hji
        simp only [List.getElem_set_self]
        have hmem : τ ∈ τs := List.mem_of_getElem? hget
        exact ih hw (Ty.WellFormed.tuple_iff.mp hwf _ hmem) (hh _ hmem)
      · simp only [List.getElem_set_ne (Ne.symm hji)]
        exact hh _ (List.getElem_mem hj')
  | @cons T n τs υs k υ υ' u w P hget _ ih =>
      intro hwf Α ins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      obtain ⟨-, ⟨T_d, hT, hlenτ, hn, hlenυ, -⟩, hυwf⟩ := Ty.WellFormed.cons_iff.mp hwf
      refine .cons rfl hT hlenτ hn (by simpa [TypeDecl.length_fieldTypes] using hlenυ.symm)
        fun j hj => ?_
      have hj' : j < υs.length := by simpa using hj
      by_cases hjk : j = k
      · subst hjk
        simp only [List.getElem_set_self]
        have hmem : υ ∈ υs := List.mem_of_getElem? hget
        exact ih hw (hυwf _ hmem) (hh _ hmem)
      · simp only [List.getElem_set_ne (Ne.symm hjk)]
        exact hh _ (List.getElem_mem hj')
  | @mutLoan α τ τ' u w P _ ih =>
      intro hwf Α ins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      have hc := Ty.WellFormed.mutLoan_iff.mp hwf
      exact .mutLoan (β := LftVar.toFree? α)
        (by simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_toFree?_of_closed hc.2])
        (ih hw hc.1 hh.2.1) hh.1
  | @shrLoan α τ τ' u w P _ ih =>
      intro hwf Α ins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      have hc := Ty.WellFormed.shrLoan_iff.mp hwf
      exact .shrLoan (β := LftVar.toFree? α)
        (by simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_toFree?_of_closed hc.2])
        (ih hw hc.1 (by
            have e : Α ∪ {LftVar.toFree? α} = insert (LftVar.toFree? α) Α := by
              ext x; simp [or_comm]
            rw [e]; exact hh.2.1)) hh.1
  | ite0 _ ih =>
      intro hwf Α ins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      exact .ifThenElse rfl (ih hw (Ty.WellFormed.ifThenElse_iff.mp hwf).2.1 hh.1) hh.2
  | ite1 _ ih =>
      intro hwf Α ins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      exact .ifThenElse rfl hh.1 (ih hw (Ty.WellFormed.ifThenElse_iff.mp hwf).2.2 hh.2)
  | @resFut α β τ_p τ_c τ_f τ'_f u w P _ ih =>
      intro hwf Α ins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      obtain ⟨⟨hsub, hfc⟩, hside, hff, -⟩ := hh
      obtain ⟨-, -, -, -, hfwf, hcα, hcβ⟩ := Ty.WellFormed.resLoan_iff.mp hwf
      refine .resLoan (α := LftVar.toFree? α) (β := LftVar.toFree? β) (τ_p := τ_p) (τ_c := τ_c)
        (τ_f := τ'_f) (by simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_toFree?_of_closed hcα,
          LftVar.ofOpt_toFree?_of_closed hcβ]) ?_ ?_
      · exact .mutBorrow rfl hsub hfc
      · exact .mutLoan rfl (ih hw hfwf hff) hside
  | @variants T τs V n υs k υ υ' u w P hl hk _ ih =>
      intro hwf Α ins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      have hkl := List.getElem?_eq_some_iff.mp hk
      have hwk := (Ty.WellFormed.variants_inv hwf).2 _ _ hl _ hkl.1
      rw [hkl.2] at hwk
      exact Forgettable.variants_setField_m639 hD hwf hl hF
        (ih hw hwk (hh _ (Variants.lookup_mem hl) _ (List.mem_of_getElem? hk)))

/-- **The image of the subject inside a forgettable ARL's future is forgettable at every index when
    it is a mutable-borrow type** (round m604A; m601C cp. 4: the forgettability of the judged ARL's
    view reaches `M`'s image, and a mutable borrow's forgettability is index-free): the view
    `resLoan … τ_f` forgettable at some index gives `τ_f` forgettable (`ForgetHead`), which descends
    along the image's path (`BC.Ty.AtX_m571A.forgettable_m604A`). -/
theorem Forgettable.arlImageMB_m604A {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    (hD : D.WellFormed) {α β : Option Lifetime} {τp τc τf : BC.Ty}
    (hwV : (BC.Ty.resLoan α τp τc β τf).WellFormed D Δ) {Α'' : BC.LftSet} {ins : Bool}
    (hfV : BC.Forgettable D Δ Γ Α'' ins (.resLoan α τp τc β τf)) {P₀ : BC.PathElems}
    {r : Option Lifetime} {PM CM : BC.Ty}
    (hat : BC.Ty.AtX_m571A τf P₀ (.mutBorrow (BC.LftVar.ofOpt r) PM CM)) :
    ∀ Α, BC.Forgettable D Δ Γ Α false (.mutBorrow (BC.LftVar.ofOpt r) PM CM) := by
  have hh := hfV.forgetHead hD hwV
  simp only [BC.ForgetHead] at hh
  have hfwf := (BC.Ty.WellFormed.resLoan_iff.mp hwV).2.2.2.2.1
  obtain ⟨Α₁, ins₁, hfu⟩ := hat.forgettable_m604A hD hfwf hh.2.2.1
  have huwf := hat.wellFormed hfwf
  rw [← BC.LftVar.monadLift_eq_ofOpt] at hfu huwf ⊢
  exact fun Α => BC.Forgettable.mutBorrow_anyIndex_m361I hD huwf hfu Α false

end BorrowCheck.BC

namespace BorrowCheck.LLBCA
open BorrowCheck

/-! ### The one-level DR-RUN-J chain with `Z = M` -/

/-- **One activated level `X` re-chosen at `M`'s image, then the `⊥`-wrap of `M`** (round m604A;
    state-free): `M` at an `SLPathRX` path of `X`'s content, `X`'s stored typing decomposed
    congruently down to `M` with image `u_M` behind `compStep` (`hcp`), `u_M` forgettable at every
    index, the component re-chosen to `τ' = comp[P₀ ↦ ⊥ u_M]`, `M` LLBCα-forgettable at its own
    index: a DR-RUN-J chain (`actLeaf`, `Z = M`). -/
theorem Env.arlLeafChainJ_m604A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    (hD : D.WellFormed) {Ι : BC.LftSet} {ad : Bool} {X cX Mv : Value} {σX : BC.Ty}
    (hsX : X.actStored = some σX) (hcX : X.childAt .loan = some cX)
    (hwfX : X.WellFormed D Δ Γh Ι ad) (hvX : X.comp_m571A.ValidLifetimes Γh)
    {PX : PathElems} {PX' P₀ : BC.PathElems} {u_M : BC.Ty} {Β : BC.LftSet}
    (hRX : cX.SLPathRX_m585 PX PX') (hrM : Read cX PX Mv)
    (hcp : BC.CongrP_m595A D Δ.toBC Γh Ι cX.toBC σX PX' (X.compStep_m571A :: P₀) Mv.toBC u_M Β)
    (hfu : ∀ Α, BC.Forgettable D Δ.toBC Γh Α false u_M)
    {τ' : BC.Ty} (hrep : BC.Ty.ReplX_m571A X.comp_m571A P₀ u_M (.bot u_M) τ')
    (hforg : Forgettable D Δ Γh (Value.alphaAt Γh Ι cX PX) false Mv) :
    Env.DrChainJ_m593B D Δ Γh Ι X (X.setComp_m571A τ') (.loan :: PX) := by
  obtain ⟨hcompwf, -, hσwf, -⟩ := Value.comp_facts_m571A hsX hcX hwfX
  have hwfc := Value.actStored_wellFormed hsX hcX hwfX
  have hcwf : cX.toBC.WellFormed D Δ.toBC := (hwfc.weak hD).toBCWF
  have hMwf : Mv.toBC.WellFormed D Δ.toBC := hcp.readS.wellFormed hcwf
  have huwf : u_M.WellFormed D Δ.toBC := hcp.readT.wellFormed hσwf
  have hbuwf : (BC.Ty.bot u_M).WellFormed D Δ.toBC := BC.Ty.WellFormed.bot_iff.mpr huwf
  have hbMwf : (BC.Ty.bot Mv.toBC).WellFormed D Δ.toBC := BC.Ty.WellFormed.bot_iff.mpr hMwf
  have hcub : BC.Compat D u_M (.bot u_M) := .symm (.bot rfl .refl)
  have hu : ∀ Α, BC.SubtypeTF D Δ.toBC Γh Α u_M (.bot u_M) :=
    fun Α => .bot rfl rfl (hfu Α) .refl huwf
  have huv : u_M.ValidLifetimes Γh := (hrep.read).allValid hvX
  obtain ⟨hsub, hτ'wf, hcc, hτ'v⟩ := Value.compRaise_m595A (hs := []) (.x hrep) hcompwf hvX
    (fun h hh => absurd hh (List.not_mem_nil)) hbuwf (by simp) hcub hu
  obtain ⟨σ', hs', hrepσ⟩ := Value.replLs_stored_m595A hsX (.x hrep)
  have hcMu : BC.Compat D Mv.toBC u_M := BC.SubtypeM.toCompat hD hcp.leaf.toSubtype hMwf
  have hwB : BC.SubtypeTF D Δ.toBC Γh Β (.bot Mv.toBC) (.bot u_M) :=
    .bot rfl rfl (.bot rfl) (.symm (.bot rfl hcMu)) huwf
  have hre := hRX.recheckBot_m595A hrM (.x hcp) hrepσ hbMwf hbuwf (.symm (.bot rfl .refl)) hcub
    hwB
  have hcompT : CompatType D Mv Mv.toBC := by
    unfold CompatType
    exact .refl
  have h := Env.DrChainJ_m593B.actLeaf (R := []) hsX hcX hsub hτ'wf hcc hτ'v hs' hRX.loanSpine hrM
    hforg hcompT hMwf (fun c' hw => (hre c' hw).toSubtype)
  rw [List.append_nil] at h
  exact h

/-! ### The subject's LLBCα forgettability, the MB image's index-freeness -/

/-- **The subject is LLBCα-forgettable at any index where it is well formed once its view is
    BC-forgettable at some index** (a mutable borrow's forgettability is index-free,
    `BC.Forgettable.mutBorrow_anyIndex_m361I`; `Forgettable.of_toBC` with the read's validity, hidden
    liveness and dead anchors — as in `fold_pass_drAfterG2_m597A`). -/
theorem Env.mbForgLL_m604A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) {i : Nat} {x : String} {root : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hrAll : Read root P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hbot : PathElem.bot ∉ P)
    {Ι : BC.LftSet} {ad : Bool}
    (hnwf : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).WellFormed D Δ (Env.hctx Γ₀ Ω) Ι ad)
    {Α₁ : BC.LftSet} {ins : Bool}
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ₀ Ω) Α₁ ins
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC) :
    Forgettable D Δ (Env.hctx Γ₀ Ω) Ι false (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwfL : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwfL.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Mv : Value := .mutBorrow ℓ α₀ α τ_p_0 τ_p w with hMv
  have hEN : EnvRead Ω ⟨i, P⟩ Mv := .base hl hrAll
  have halN : Mv.AllValidLifetimes (Env.hctx Γ₀ Ω) :=
    (hwfL.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : Mv.HiddenLive (Env.hctx Γ₀ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hancN : Mv.AnchorsDead (Env.hctx Γ₀ Ω) := Read.anchorsDead_of_binding hhw hmem hrAll hbot
  have hMwf : Mv.toBC.WellFormed D Δ.toBC := (hnwf.weak hD).toBCWF
  have hto : Mv.toBC = BC.Ty.mutBorrow α τ_p w.toBC := by
    simp only [hMv, Value.toBC]
  have hfC : BC.Forgettable D Δ.toBC (Env.hctx Γ₀ Ω) Ι false Mv.toBC := by
    have hMwf₁ := hMwf
    rw [hto] at hMwf₁ hf ⊢
    exact BC.Forgettable.mutBorrow_anyIndex_m361I hD hMwf₁ hf _ _
  exact Forgettable.of_toBC hD hnwf halN rfl hfC hHLN hancN

/-! ### The DR-RUN-J datum at the ARL-none clause, both containers -/

/-- **The ARL-none clause with `M` in the ARL's content, activated container** (round m604A; m601C's
    step at crate GAP): the judged node `N` (prefix `R₁` of the container's content, `V` at the
    box-free `SLPathFP` path `R₂` of `N`), `V = ARL(α, τp, τc, none, τf, v)`, the subject at an
    `SLPathRX` path `PX` of `v`, `v`'s typing against `mut_loan ∅ τf` decomposed congruently down to
    the subject with image `u_M` (forgettable at every index) at a SAFE path `P₀` of `τf`: the
    DR-RUN-J datum `Env.DrRunDJA_m593B` (one level `V`, future re-chosen to `τf[P₀ ↦ ⊥ u_M]`, the
    `⊥`-wrap of `M`; the container's re-check by the judgement of `N` with the forgettable node
    replaced). -/
theorem Env.arlNoneDJA_m604A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) {π_b : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {αv : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ αv τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    {Q S PV : PathElems} {u c V : Value} {τ_s : BC.Ty}
    (hπ : π_b.projs = Q ++ .loan :: (S ++ PV)) (hrK : Read root Q u)
    (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c)
    (hS : c.LoanSpineAlong false S) (hrV : Read c S V)
    {R₁ R₂ : PathElems} {N : Value} {P₂ : BC.PathElems} {t : BC.Ty} {Α' : BC.LftSet}
    (hSR : S = R₁ ++ R₂) (hls₁ : c.LoanSpineAlong false R₁) (hrN : Read c R₁ N)
    (hsm : N.SLPathFP R₂ P₂) (hnd : BC.PathElem.deref ∉ P₂)
    (hj : BC.SubtypeTF.ArlPreJ D Δ.toBC (Env.hctx Γ₀ Ω) Α' N.toBC t)
    (hsh : (∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p)
    (hreb : ∀ N'' c'', Write c R₁ N'' c'' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) Α' N''.toBC t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q) c''.toBC τ_s)
    {α : Option Lifetime} {τp τc τf : BC.Ty} {v : Value}
    (hV : V = .activatedResLoan α τp τc none τf v)
    {PX : PathElems} {PX' P₀ : BC.PathElems} {u_M σV : BC.Ty} {Β : BC.LftSet}
    (hPV : PV = .loan :: PX) (hRX : v.SLPathRX_m585 PX PX') (hsV : V.actStored = some σV)
    (hcp : BC.CongrP_m595A D Δ.toBC (Env.hctx Γ₀ Ω)
      (Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q) c S) v.toBC σV PX'
      (.loan :: P₀) (Value.mutBorrow ℓ α₀ αv τ_p_0 τ_p w).toBC u_M Β)
    (hfu : ∀ Α, BC.Forgettable D Δ.toBC (Env.hctx Γ₀ Ω) Α false u_M)
    {τ' : BC.Ty} (hsafe : BC.Ty.ReplXS_m604A τf P₀ u_M (.bot u_M) τ') :
    Env.DrRunDJA_m593B D Δ Γ₀ Ω root Q c τ_s S V PV := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwfL : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ₀ Ω with hΓh
  have hpQ : root.PinAlong Q := Value.PinAlong.prefix (B := .loan :: (S ++ PV)) (hπ ▸ hpa)
  have hwfu := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ hmem)
    (Value.PinAlong.foldedSpine Q hpQ)
  have hwfc := Value.actStored_wellFormed hs hc hwfu
  have hwfV := Value.WellFormed.read_at_spine hrV hwfc (Value.LoanSpineAlong.foldedSpine S hS)
  subst hV hPV
  have hcV : (Value.activatedResLoan α τp τc none τf v).childAt .loan = some v := rfl
  have hrAllV : Read root (Q ++ .loan :: S) (.activatedResLoan α τp τc none τf v) :=
    hrK.append (Read.cons_iff.mpr ⟨c, hc, hrV⟩)
  have halV : (Value.activatedResLoan α τp τc none τf v).AllValidLifetimes Γh :=
    (hwfL.allLive_read_hctx (EnvRead.base (π := ⟨π_b.pos, []⟩) hl (.base rfl rfl))).read hrAllV
  have hvX := Value.comp_valid_m571A hsV halV
  have hrM : Read v PX (.mutBorrow ℓ α₀ αv τ_p_0 τ_p w) := by
    have hr := hrr
    have he : Q ++ .loan :: (S ++ .loan :: PX) = (Q ++ .loan :: S) ++ .loan :: PX := by simp
    rw [hπ, he] at hr
    obtain ⟨y, hy, hyr⟩ := hr.split
    cases Read.det hy hrAllV
    obtain ⟨c₁, hc₁, hcr⟩ := Read.cons_iff.mp hyr
    cases hc₁
    exact hcr
  have hwfv := Value.actStored_wellFormed hsV hcV hwfV
  have hnwf := Value.WellFormed.read_at_spine hrM hwfv
    (Value.LoanSpineAlong.foldedSpine _ hRX.loanSpine)
  have hMwf : (Value.mutBorrow ℓ α₀ αv τ_p_0 τ_p w).toBC.WellFormed D Δ.toBC := (hnwf.weak hD).toBCWF
  have hfM : BC.Forgettable D Δ.toBC Γh Β false (Value.mutBorrow ℓ α₀ αv τ_p_0 τ_p w).toBC :=
    .subtype hcp.leaf.toSubtype (hfu Β)
  have hforg := Env.mbForgLL_m604A hinv hget hrr hpa.bot_not_mem hnwf hfM
  have hch := Env.arlLeafChainJ_m604A hD hsV hcV hwfV hvX hRX hrM hcp hfu hsafe.toX hforg
  refine ⟨_, hch, fun c' hw => ?_⟩
  rw [hSR] at hw
  obtain ⟨m, m', hm, hwm, hw₀⟩ := Write.split hw
  cases Read.det hm hrN
  have hrVN : Read N R₂ (.activatedResLoan α τp τc none τf v) := by
    have hr := hrV
    rw [hSR] at hr
    obtain ⟨y, hy, hyr⟩ := hr.split
    cases Read.det hy hrN
    exact hyr
  have hrN' := hsm.write_toBC hrVN hwm
  have hV' : BC.Ty.ReplXS_m604A (Value.activatedResLoan α τp τc none τf v).toBC (.loan :: P₀) u_M
      (.bot u_M) ((Value.activatedResLoan α τp τc none τf v).setComp_m571A τ').toBC := by
    simp only [Value.setComp_m571A, Value.toBC]
    exact .resFut hsafe
  have hall := BC.Ty.ReplXS_m604A.ofFPND hrN' hnd hV'
  have hnwfN := Value.WellFormed.read_at_spine hrN hwfc (Value.LoanSpineAlong.foldedSpine R₁ hls₁)
  have hwN : N.toBC.WellFormed D Δ.toBC := (hnwfN.weak hD).toBCWF
  have huwf : u_M.WellFormed D Δ.toBC :=
    hcp.readT.wellFormed (Value.actStored_tyWf_m473A hsV hwfV)
  obtain ⟨hfN, hJ⟩ := M596B.forgJ hD hwN hj hsh
  have hfN' := BC.Forgettable.replXS_m604A hD (fun _ _ => .bot rfl) hall hwN hfN
  obtain ⟨hwN', hcN'⟩ := hall.toX.wf hwN (BC.Ty.WellFormed.bot_iff.mpr huwf) (.symm (.bot rfl .refl))
  exact (hreb m' c' hw₀ (hJ _ hwN' hfN' hcN')).toSubtype

/-- **The ARL-none clause with `M` in the ARL's content, fold-field container** (round m604A; the
    twin of `Env.arlNoneDJA_m604A`: the container is the field `k` of the unanchored fold read at
    `Q₀`, its re-check by the field type of the fold's declaration). -/
theorem Env.arlNoneDJF_m604A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) {π_b : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {αv : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ αv τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    {Q₀ S PV : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat} {f V : Value}
    (hπ : π_b.projs = Q₀ ++ .field k :: (S ++ PV))
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ)) τs vs ηs none φ)) (hf : vs[k]? = some f)
    (hS : f.LoanSpineAlong false S) (hrV : Read f S V)
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    {R₁ R₂ : PathElems} {N : Value} {P₂ : BC.PathElems} {t : BC.Ty} {Α' : BC.LftSet}
    (hSR : S = R₁ ++ R₂) (hls₁ : f.LoanSpineAlong false R₁) (hrN : Read f R₁ N)
    (hsm : N.SLPathFP R₂ P₂) (hnd : BC.PathElem.deref ∉ P₂)
    (hj : BC.SubtypeTF.ArlPreJ D Δ.toBC (Env.hctx Γ₀ Ω) Α' N.toBC t)
    (hsh : (∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p)
    (hreb : ∀ N'' f'', Write f R₁ N'' f'' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) Α' N''.toBC t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) f''.toBC
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    {α : Option Lifetime} {τp τc τf : BC.Ty} {v : Value}
    (hV : V = .activatedResLoan α τp τc none τf v)
    {PX : PathElems} {PX' P₀ : BC.PathElems} {u_M σV : BC.Ty} {Β : BC.LftSet}
    (hPV : PV = .loan :: PX) (hRX : v.SLPathRX_m585 PX PX') (hsV : V.actStored = some σV)
    (hcp : BC.CongrP_m595A D Δ.toBC (Env.hctx Γ₀ Ω)
      (Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) f S) v.toBC σV PX'
      (.loan :: P₀) (Value.mutBorrow ℓ α₀ αv τ_p_0 τ_p w).toBC u_M Β)
    (hfu : ∀ Α, BC.Forgettable D Δ.toBC (Env.hctx Γ₀ Ω) Α false u_M)
    {τ' : BC.Ty} (hsafe : BC.Ty.ReplXS_m604A τf P₀ u_M (.bot u_M) τ') :
    Env.DrRunDJF_m593B D Δ Γ₀ Ω root Q₀ T n αs τs ηs k f S V PV := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwfL : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ₀ Ω with hΓh
  have hpQ : root.PinAlong Q₀ := Value.PinAlong.prefix (B := .field k :: (S ++ PV)) (hπ ▸ hpa)
  have hwfK := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ hmem)
    (Value.PinAlong.foldedSpine Q₀ hpQ)
  obtain ⟨hkv, hfk⟩ := List.getElem?_eq_some_iff.mp hf
  obtain ⟨hwff, -⟩ := hwfK.foldedField hkv
  rw [hfk] at hwff
  have hwfV := Value.WellFormed.read_at_spine hrV hwff (Value.LoanSpineAlong.foldedSpine S hS)
  subst hV hPV
  have hcV : (Value.activatedResLoan α τp τc none τf v).childAt .loan = some v := rfl
  have hrAllV : Read root (Q₀ ++ .field k :: S) (.activatedResLoan α τp τc none τf v) :=
    hrK.append (.fieldAdt rfl hf rfl hrV)
  have halV : (Value.activatedResLoan α τp τc none τf v).AllValidLifetimes Γh :=
    (hwfL.allLive_read_hctx (EnvRead.base (π := ⟨π_b.pos, []⟩) hl (.base rfl rfl))).read hrAllV
  have hvX := Value.comp_valid_m571A hsV halV
  have hrM : Read v PX (.mutBorrow ℓ α₀ αv τ_p_0 τ_p w) := by
    have hr := hrr
    have he : Q₀ ++ .field k :: (S ++ .loan :: PX) = (Q₀ ++ .field k :: S) ++ .loan :: PX := by
      simp
    rw [hπ, he] at hr
    obtain ⟨y, hy, hyr⟩ := hr.split
    cases Read.det hy hrAllV
    obtain ⟨c₁, hc₁, hcr⟩ := Read.cons_iff.mp hyr
    cases hc₁
    exact hcr
  have hwfv := Value.actStored_wellFormed hsV hcV hwfV
  have hnwf := Value.WellFormed.read_at_spine hrM hwfv
    (Value.LoanSpineAlong.foldedSpine _ hRX.loanSpine)
  have hfM : BC.Forgettable D Δ.toBC Γh Β false (Value.mutBorrow ℓ α₀ αv τ_p_0 τ_p w).toBC :=
    .subtype hcp.leaf.toSubtype (hfu Β)
  have hforg := Env.mbForgLL_m604A hinv hget hrr hpa.bot_not_mem hnwf hfM
  have hch := Env.arlLeafChainJ_m604A hD hsV hcV hwfV hvX hRX hrM hcp hfu hsafe.toX hforg
  refine ⟨_, hch, fun f' hw T_d' hT' hk'' => ?_⟩
  obtain rfl := hT.unique hT'
  rw [hSR] at hw
  obtain ⟨m, m', hm, hwm, hw₀⟩ := Write.split hw
  cases Read.det hm hrN
  have hrVN : Read N R₂ (.activatedResLoan α τp τc none τf v) := by
    have hr := hrV
    rw [hSR] at hr
    obtain ⟨y, hy, hyr⟩ := hr.split
    cases Read.det hy hrN
    exact hyr
  have hrN' := hsm.write_toBC hrVN hwm
  have hV' : BC.Ty.ReplXS_m604A (Value.activatedResLoan α τp τc none τf v).toBC (.loan :: P₀) u_M
      (.bot u_M) ((Value.activatedResLoan α τp τc none τf v).setComp_m571A τ').toBC := by
    simp only [Value.setComp_m571A, Value.toBC]
    exact .resFut hsafe
  have hall := BC.Ty.ReplXS_m604A.ofFPND hrN' hnd hV'
  have hnwfN := Value.WellFormed.read_at_spine hrN hwff (Value.LoanSpineAlong.foldedSpine R₁ hls₁)
  have hwN : N.toBC.WellFormed D Δ.toBC := (hnwfN.weak hD).toBCWF
  have huwf : u_M.WellFormed D Δ.toBC :=
    hcp.readT.wellFormed (Value.actStored_tyWf_m473A hsV hwfV)
  obtain ⟨hfN, hJ⟩ := M596B.forgJ hD hwN hj hsh
  have hfN' := BC.Forgettable.replXS_m604A hD (fun _ _ => .bot rfl) hall hwN hfN
  obtain ⟨hwN', hcN'⟩ := hall.toX.wf hwN (BC.Ty.WellFormed.bot_iff.mpr huwf) (.symm (.bot rfl .refl))
  exact (hreb m' f' hw₀ (hJ _ hwN' hfN' hcN')).toSubtype

end BorrowCheck.LLBCA

end
