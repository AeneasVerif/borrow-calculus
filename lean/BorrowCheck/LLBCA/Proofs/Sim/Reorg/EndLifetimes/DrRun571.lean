module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.X12DR565
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.WrapViaMB362
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ReachedNorm410
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.AncDead556

/-!
# DR-RUN-X: the BC core of the Dead-Right re-choice of a nested activated node (round m571A)

`reports/bc3-wA-m571.md`; design DR-RUN of `reports/bc3-wI-m567.md` (investigator m567I, DR-NEST
kernel-checked in `w4/.../Tests/M567IDRNestScratch.lean`).

The class C6 of `Env.ActOtherOpen.rest` (the activated chain walk's (L3) reach sub-disjunct): the tracked
descent of a GOOD activated node's stored typing reaches a nested STALE activated node `X` above the
violator `M`. DR-NEST re-chooses `X`'s stored type ONLY at `M`'s image `u_M`, replacing it by the
container's image `t_M` there, a mutable-borrow type with a DEAD region; the replacement is a supertype
at every index (Dead-Right, `u_M` forgettable — index-free for a mutable-borrow type), the container
re-checks by the container's own rebuild fed `t_M` and Refl, and `M`'s (R) ⊥-wrap then re-checks `X`'s
content against the re-chosen stored type by a TWO-SIDED congruence rebuild.

This file holds the low part (the step / chain proofs are in `ExitLive.lean`, block "Round m571A"):
* BC: `BC.SubtypeTF.mbTgt_le_m571A` (the region of a mutable-borrow target) and `LftVar.ofOpt`-form wrappers
  (`BC.Forgettable.mbAny_m571A`, `BC.SubtypeTF.drStep_m571A`, `.mbCur_m571A`, `.rbCur_m571A`,
  `.mlFut_m571A`, `.rlFut_m571A`);
* BC, paths THROUGH RESERVED HEADERS (a nested activated node's view is its header; `M`'s image in the
  stored type above lies in the image of that header's current / future): `BC.Ty.AtX_m571A`,
  `BC.Ty.ReplX_m571A`, `BC.CongrX_m571A` with `replace_exists`, `wellFormed`, `allValid`,
  `lifetimes_subset`, `wf`, **`subAny`**, **`replace2`**, `CongrX_m571A.refl`;
* LLBCα: the re-chosen component of an activated node (`Value.comp_m571A`, `Value.setComp_m571A`,
  `Value.compStep_m571A`: an ARB's current, an ARL's future) and its facts;
* **`Env.DrChain_m571A`** (a DR-RUN chain of nested activated nodes down to `M`), **`Env.DrRunD_m571A`**
  (the DR-RUN datum at the walk's reach point) and the leftover **`Env.DrRunLeft_m571A`**.

Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- **The region of a mutable-borrow target below a mutable-borrow source** (any source region;
    `BC.SubtypeTF.mbTarget_le_m413B` without its `some` source): below the source's region by Refl or
    the congruence, or dead (Dead-Right). -/
theorem SubtypeTF.mbTgt_le_m571A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {α β : Option Lifetime} {τ_p τ_c P C : Ty}
    (h : SubtypeTF D Δ Γ Α (.mutBorrow (LftVar.ofOpt α) τ_p τ_c)
      (.mutBorrow (LftVar.ofOpt β) P C)) :
    LftLe Γ β α ∨ LftDead Γ β := by
  cases h with
  | refl he =>
      simp only [Ty.mutBorrow.injEq, LftVar.ofOpt_inj] at he
      rw [he.1]
      exact .inl .refl
  | mutBorrow h0 h1 hge =>
      simp only [Ty.mutBorrow.injEq, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at h0 h1
      obtain ⟨rfl, -, -⟩ := h0
      obtain ⟨rfl, -, -⟩ := h1
      exact .inl hge
  | mutBorrowDeadRight h1 hd =>
      simp only [Ty.mutBorrow.injEq, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at h1
      obtain ⟨rfl, -, -⟩ := h1
      exact .inr hd
  | _ => simp_all

/-- `Forgettable.mutBorrow_anyIndex_m361I` with the region written by `LftVar.ofOpt`. -/
theorem Forgettable.mbAny_m571A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (hD : D.WellFormed)
    {β : Option Lifetime} {p c : Ty} (hw : (Ty.mutBorrow (LftVar.ofOpt β) p c).WellFormed D Δ)
    {Α : LftSet} {ins : Bool} (h : Forgettable D Δ Γ Α ins (.mutBorrow (LftVar.ofOpt β) p c))
    (Α' : LftSet) (ins' : Bool) : Forgettable D Δ Γ Α' ins' (.mutBorrow (LftVar.ofOpt β) p c) := by
  have h' := Forgettable.mutBorrow_anyIndex_m361I (β := β) (p := p) (c := c) hD
    (by simpa only [LftVar.monadLift_eq_ofOpt] using hw)
    (by simpa only [LftVar.monadLift_eq_ofOpt] using h) Α' ins'
  simpa only [LftVar.monadLift_eq_ofOpt] using h'

/-- Subtype-MutableBorrow-Dead-Right with the region written by `LftVar.ofOpt`. -/
theorem SubtypeTF.drStep_m571A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {σ P C : Ty} {r : Option Lifetime} (hd : LftDead Γ r) (hf : Forgettable D Δ Γ Α false σ)
    (hpc : Compat D P C) (hc : Compat D σ (.mutBorrow (LftVar.ofOpt r) P C)) :
    SubtypeTF D Δ Γ Α σ (.mutBorrow (LftVar.ofOpt r) P C) :=
  .mutBorrowDeadRight (α := r) (by simp only [LftVar.monadLift_eq_ofOpt]) hd hf hpc
    (by simpa only [LftVar.monadLift_eq_ofOpt] using hc)

/-- Subtype-MutableBorrow on the current only (`LftVar.ofOpt` form). -/
theorem SubtypeTF.mbCur_m571A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {β : Option Lifetime} {τ_f τ τ' : Ty} (hcur : SubtypeTF D Δ Γ (LftSet.filterLe Γ β Α) τ τ')
    (hwf : τ_f.WellFormed D Δ) :
    SubtypeTF D Δ Γ Α (.mutBorrow (LftVar.ofOpt β) τ_f τ) (.mutBorrow (LftVar.ofOpt β) τ_f τ') :=
  .mutBorrow (α := β) (β := β) (by simp only [LftVar.monadLift_eq_ofOpt])
    (by simp only [LftVar.monadLift_eq_ofOpt]) .refl (.refl rfl) hcur hwf

/-- Subtype-ReservedBorrow on the current only (`LftVar.ofOpt` form). -/
theorem SubtypeTF.rbCur_m571A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {a β : Option Lifetime} {τ_f τ τ' : Ty} (hcur : SubtypeTF D Δ Γ (LftSet.filterLe Γ β Α) τ τ')
    (hwf : τ_f.WellFormed D Δ) :
    SubtypeTF D Δ Γ Α (.resBorrow (LftVar.ofOpt a) τ (LftVar.ofOpt β) τ_f)
      (.resBorrow (LftVar.ofOpt a) τ' (LftVar.ofOpt β) τ_f) :=
  .resBorrow (α := a) (α' := a) (β := β) (β' := β) (by simp only [LftVar.monadLift_eq_ofOpt])
    (by simp only [LftVar.monadLift_eq_ofOpt]) .refl .refl hcur (.refl rfl) hwf

/-- Subtype-MutableLoan on the content only (`LftVar.ofOpt` form). -/
theorem SubtypeTF.mlFut_m571A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {β : Option Lifetime} {τ τ' : Ty} (h : SubtypeTF D Δ Γ Α τ τ') :
    SubtypeTF D Δ Γ Α (.mutLoan (LftVar.ofOpt β) τ) (.mutLoan (LftVar.ofOpt β) τ') :=
  .mutLoan (α := β) (β := β) (by simp only [LftVar.monadLift_eq_ofOpt])
    (by simp only [LftVar.monadLift_eq_ofOpt]) .refl h

/-- Subtype-ReservedLoan on the future only (`LftVar.ofOpt` form). -/
theorem SubtypeTF.rlFut_m571A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {a β : Option Lifetime} {τ_p τ_c τ_f τ_f' : Ty} (h : SubtypeTF D Δ Γ Α τ_f τ_f')
    (hwf : τ_p.WellFormed D Δ) :
    SubtypeTF D Δ Γ Α (.resLoan (LftVar.ofOpt a) τ_p τ_c (LftVar.ofOpt β) τ_f)
      (.resLoan (LftVar.ofOpt a) τ_p τ_c (LftVar.ofOpt β) τ_f') :=
  .resLoan (α := a) (α' := a) (β := β) (β' := β) (τ_p := τ_p) (τ'_p := τ_p) (τ_c := τ_c)
    (τ'_c := τ_c) (by simp only [LftVar.monadLift_eq_ofOpt])
    (by simp only [LftVar.monadLift_eq_ofOpt]) .refl .refl (.refl rfl) (.refl rfl) h hwf

/-- Subtype-ReservedLoan on the CURRENT only, at `filterLe α Α` (`LftVar.ofOpt` form; round m587B,
    m585I's `rlCur`). -/
theorem SubtypeTF.rlCur_m587B {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {a β : Option Lifetime} {τ_p τ_c τ_c' τ_f : Ty}
    (h : SubtypeTF D Δ Γ (LftSet.filterLe Γ a Α) τ_c τ_c') (hwf : τ_p.WellFormed D Δ) :
    SubtypeTF D Δ Γ Α (.resLoan (LftVar.ofOpt a) τ_p τ_c (LftVar.ofOpt β) τ_f)
      (.resLoan (LftVar.ofOpt a) τ_p τ_c' (LftVar.ofOpt β) τ_f) :=
  .resLoan (α := a) (α' := a) (β := β) (β' := β) (τ_p := τ_p) (τ'_p := τ_p) (τ_c := τ_c)
    (τ'_c := τ_c') (τ_f := τ_f) (τ'_f := τ_f) (by simp only [LftVar.monadLift_eq_ofOpt])
    (by simp only [LftVar.monadLift_eq_ofOpt]) .refl .refl (.refl rfl) h (.refl rfl) hwf

/-- Proof-only (merge m639): **Subtype-Variants between two copies of a well-formed set of variants
    whose present variant `n` is replaced on each side** by field-wise related lists of fields (the
    declaration facts come from the well-formedness of the original set). -/
theorem SubtypeTF.variants_setBoth_m571V {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {T : String} {τs : List Ty} {V : List (Option (List Ty))} {n : Nat} {υs μs μs' : List Ty}
    (hwf : (Ty.variants T τs V).WellFormed D Δ) (hl : Variants.lookup V n = some υs)
    (hlen : μs.length = μs'.length)
    (hμ : ∀ j (hj : j < μs.length) (hj' : j < μs'.length), SubtypeTF D Δ Γ Α μs[j] μs'[j]) :
    SubtypeTF D Δ Γ Α (.variants T τs (V.set n (some μs)))
      (.variants T τs (V.set n (some μs'))) := by
  have hnV : n < V.length := Variants.lt_length_of_lookup hl
  obtain ⟨-, ⟨T_d, hd, hτlen, hVlen, -, -⟩, -⟩ := Ty.WellFormedL.variants_iff.mp hwf.toL
  have hnone : ∀ m, Variants.lookup (V.set n (some μs)) m ≠ none →
      Variants.lookup (V.set n (some μs')) m ≠ none := by
    intro m hm
    by_cases hmn : m = n
    · subst hmn
      rw [Variants.lookup_set_self hnV]
      exact Option.some_ne_none _
    · rw [Variants.lookup_set_ne hmn] at hm ⊢
      exact hm
  have hlen' : ∀ m ws ws', Variants.lookup (V.set n (some μs)) m = some ws ∧
      Variants.lookup (V.set n (some μs')) m = some ws' → ws.length = ws'.length := by
    rintro m ws ws' ⟨h1, h2⟩
    by_cases hmn : m = n
    · subst hmn
      rw [Variants.lookup_set_self hnV, Option.some.injEq] at h1 h2
      subst h1 h2
      exact hlen
    · rw [Variants.lookup_set_ne hmn] at h1 h2
      rw [h1, Option.some.injEq] at h2
      subst h2
      rfl
  have hall : ∀ m ws ws', Variants.lookup (V.set n (some μs)) m = some ws ∧
      Variants.lookup (V.set n (some μs')) m = some ws' →
        ∀ j (hj : j < ws.length) (hj' : j < ws'.length), SubtypeTF D Δ Γ Α ws[j] ws'[j] := by
    rintro m ws ws' ⟨h1, h2⟩ j hj hj'
    by_cases hmn : m = n
    · subst hmn
      rw [Variants.lookup_set_self hnV, Option.some.injEq] at h1 h2
      subst h1 h2
      exact hμ j hj hj'
    · rw [Variants.lookup_set_ne hmn] at h1 h2
      rw [h1, Option.some.injEq] at h2
      subst h2
      exact .refl rfl
  have hvac : ∀ m ws', ¬ (Variants.lookup (V.set n (some μs)) m = none ∧
      Variants.lookup (V.set n (some μs')) m = some ws') := by
    rintro m ws' ⟨h1, h2⟩
    by_cases hmn : m = n
    · subst hmn
      rw [Variants.lookup_set_self hnV] at h1
      exact Option.some_ne_none _ h1
    · rw [Variants.lookup_set_ne hmn] at h1 h2
      rw [h1] at h2
      cases h2
  exact .variants rfl rfl (.variants rfl rfl hd rfl hτlen.symm (fun _ _ => .refl) (by simp)
    (by rw [List.length_set]; exact hVlen.symm) hnone hlen'
    (fun m ws ws' hm j hj hj' => (hall m ws ws' hm j hj hj').toSubtype) rfl
    (fun m ws' hm => absurd hm (hvac m ws')) (fun m ws' hm => absurd hm (hvac m ws')))
    hnone hlen' hall

/-- Proof-only (merge m639): **a well-formed set of variants is below itself with a field of a
    present variant replaced by a supertype** (`SubtypeTF.variants_setBoth_m571V` with the source
    unchanged). -/
theorem SubtypeTF.variants_setTgt_m571V {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {T : String} {τs : List Ty} {V : List (Option (List Ty))} {n k : Nat} {υs : List Ty}
    {υ' : Ty} (hwf : (Ty.variants T τs V).WellFormed D Δ) (hl : Variants.lookup V n = some υs)
    (hk : k < υs.length) (h : SubtypeTF D Δ Γ Α υs[k] υ') :
    SubtypeTF D Δ Γ Α (.variants T τs V) (.variants T τs (V.set n (some (υs.set k υ')))) := by
  have hV : V.set n (some υs) = V := by
    have hnV : n < V.length := Variants.lt_length_of_lookup hl
    have hVn : V[n] = some υs := by
      unfold Variants.lookup at hl
      rw [List.getElem?_eq_getElem hnV] at hl
      cases hv : V[n] with
      | none => rw [hv] at hl; cases hl
      | some ws => rw [hv] at hl; cases hl; rfl
    rw [← hVn]
    exact List.set_getElem_self hnV
  have h' := SubtypeTF.variants_setBoth_m571V (Γ := Γ) (Α := Α) (μs := υs) (μs' := υs.set k υ')
    hwf hl (by simp) (fun j hj hj' => by
      by_cases hjk : j = k
      · subst hjk
        simp only [List.getElem_set_self]
        exact h
      · simp only [List.getElem_set_ne (Ne.symm hjk)]
        exact .refl rfl)
  rw [hV] at h'
  exact h'

/-! ### Paths through reserved headers (round m571A, DR-RUN at depth ≥ 2)

A nested activated node's BC view is its HEADER (`&a res τ_p β τ_f` / `&a res (τ_p|τ_c) β τ_f`); the
stored type of the node above it names the image of that header, and `M`'s image inside it lies in
the image of the header's current (resp. future). `Ty.AtX_m571A`, `Ty.ReplX_m571A`, `CongrX_m571A`
are `Ty.LoanAtFP`, `Ty.LoanReplaceFP`, `LoanCongrFP` with two more steps, both written `.loan`:
into a reserved borrow's current and into a reserved loan's future. -/

/-- `Ty.LoanAtFP` through reserved-borrow currents and reserved-loan futures. -/
inductive Ty.AtX_m571A : Ty → PathElems → Ty → Prop
  | nil {τ : Ty} : Ty.AtX_m571A τ [] τ
  | box {τ u : Ty} {P : PathElems} : Ty.AtX_m571A τ P u → Ty.AtX_m571A (.box τ) (.deref :: P) u
  | tuple {τs : List Ty} {i : Nat} {τ u : Ty} {P : PathElems} :
      τs[i]? = some τ → Ty.AtX_m571A τ P u → Ty.AtX_m571A (.tuple τs) (.field i :: P) u
  | cons {T : String} {n : Nat} {τs υs : List Ty} {k : Nat} {υ u : Ty} {P : PathElems} :
      υs[k]? = some υ → Ty.AtX_m571A υ P u → Ty.AtX_m571A (.cons T n τs υs) (.field k :: P) u
  | mutBorrow {α : Option LftVar} {τ_p τ_c u : Ty} {P : PathElems} :
      Ty.AtX_m571A τ_c P u → Ty.AtX_m571A (.mutBorrow α τ_p τ_c) (.deref :: P) u
  | mutLoan {α : Option LftVar} {τ u : Ty} {P : PathElems} :
      Ty.AtX_m571A τ P u → Ty.AtX_m571A (.mutLoan α τ) (.loan :: P) u
  | shrLoan {α : Option LftVar} {τ u : Ty} {P : PathElems} :
      Ty.AtX_m571A τ P u → Ty.AtX_m571A (.shrLoan α τ) (.loan :: P) u
  | ite0 {s : SymbolicId} {τ₀ τ₁ u : Ty} {P : PathElems} :
      Ty.AtX_m571A τ₀ P u → Ty.AtX_m571A (.ifThenElse s τ₀ τ₁) (.field 0 :: P) u
  | ite1 {s : SymbolicId} {τ₀ τ₁ u : Ty} {P : PathElems} :
      Ty.AtX_m571A τ₁ P u → Ty.AtX_m571A (.ifThenElse s τ₀ τ₁) (.field 1 :: P) u
  | resCur {α β : Option LftVar} {τ_p τ_f u : Ty} {P : PathElems} :
      Ty.AtX_m571A τ_p P u → Ty.AtX_m571A (.resBorrow α τ_p β τ_f) (.loan :: P) u
  | resFut {α β : Option LftVar} {τ_p τ_c τ_f u : Ty} {P : PathElems} :
      Ty.AtX_m571A τ_f P u → Ty.AtX_m571A (.resLoan α τ_p τ_c β τ_f) (.loan :: P) u
  /-- Round m587B (design m585I, RESERVATION level): into a reserved loan's CURRENT, written `.deref`
      (deterministic against `resFut`'s `.loan`). -/
  | resCurL {α β : Option LftVar} {τ_p τ_c τ_f u : Ty} {P : PathElems} :
      Ty.AtX_m571A τ_c P u → Ty.AtX_m571A (.resLoan α τ_p τ_c β τ_f) (.deref :: P) u
  /-- Merge m639: the field `k` of the variant `n` of a set of variants, encoded as the fields `n`
      then `k` (`Ty.LoanAtFP.variants`). -/
  | variants {T : String} {τs : List Ty} {V : List (Option (List Ty))} {n : Nat}
      {υs : List Ty} {k : Nat} {υ u : Ty} {P : PathElems} :
      Variants.lookup V n = some υs → υs[k]? = some υ → Ty.AtX_m571A υ P u →
      Ty.AtX_m571A (.variants T τs V) (.field n :: .field k :: P) u

/-- `Ty.LoanReplaceFP` through reserved-borrow currents and reserved-loan futures. -/
inductive Ty.ReplX_m571A : Ty → PathElems → Ty → Ty → Ty → Prop
  | nil {σ w : Ty} : Ty.ReplX_m571A σ [] σ w w
  | box {τ τ' u w : Ty} {P : PathElems} :
      Ty.ReplX_m571A τ P u w τ' → Ty.ReplX_m571A (.box τ) (.deref :: P) u w (.box τ')
  | tuple {τs : List Ty} {i : Nat} {τ τ' u w : Ty} {P : PathElems} :
      τs[i]? = some τ → Ty.ReplX_m571A τ P u w τ' →
      Ty.ReplX_m571A (.tuple τs) (.field i :: P) u w (.tuple (τs.set i τ'))
  | cons {T : String} {n : Nat} {τs υs : List Ty} {k : Nat} {υ υ' u w : Ty} {P : PathElems} :
      υs[k]? = some υ → Ty.ReplX_m571A υ P u w υ' →
      Ty.ReplX_m571A (.cons T n τs υs) (.field k :: P) u w (.cons T n τs (υs.set k υ'))
  | mutBorrow {α : Option LftVar} {τ_p τ_c τ'_c u w : Ty} {P : PathElems} :
      Ty.ReplX_m571A τ_c P u w τ'_c →
      Ty.ReplX_m571A (.mutBorrow α τ_p τ_c) (.deref :: P) u w (.mutBorrow α τ_p τ'_c)
  | mutLoan {α : Option LftVar} {τ τ' u w : Ty} {P : PathElems} :
      Ty.ReplX_m571A τ P u w τ' → Ty.ReplX_m571A (.mutLoan α τ) (.loan :: P) u w (.mutLoan α τ')
  | shrLoan {α : Option LftVar} {τ τ' u w : Ty} {P : PathElems} :
      Ty.ReplX_m571A τ P u w τ' → Ty.ReplX_m571A (.shrLoan α τ) (.loan :: P) u w (.shrLoan α τ')
  | ite0 {s : SymbolicId} {τ₀ τ₀' τ₁ u w : Ty} {P : PathElems} :
      Ty.ReplX_m571A τ₀ P u w τ₀' →
      Ty.ReplX_m571A (.ifThenElse s τ₀ τ₁) (.field 0 :: P) u w (.ifThenElse s τ₀' τ₁)
  | ite1 {s : SymbolicId} {τ₀ τ₁ τ₁' u w : Ty} {P : PathElems} :
      Ty.ReplX_m571A τ₁ P u w τ₁' →
      Ty.ReplX_m571A (.ifThenElse s τ₀ τ₁) (.field 1 :: P) u w (.ifThenElse s τ₀ τ₁')
  | resCur {α β : Option LftVar} {τ_p τ'_p τ_f u w : Ty} {P : PathElems} :
      Ty.ReplX_m571A τ_p P u w τ'_p →
      Ty.ReplX_m571A (.resBorrow α τ_p β τ_f) (.loan :: P) u w (.resBorrow α τ'_p β τ_f)
  | resFut {α β : Option LftVar} {τ_p τ_c τ_f τ'_f u w : Ty} {P : PathElems} :
      Ty.ReplX_m571A τ_f P u w τ'_f →
      Ty.ReplX_m571A (.resLoan α τ_p τ_c β τ_f) (.loan :: P) u w (.resLoan α τ_p τ_c β τ'_f)
  /-- Round m587B: into a reserved loan's CURRENT (`.deref`). -/
  | resCurL {α β : Option LftVar} {τ_p τ_c τ'_c τ_f u w : Ty} {P : PathElems} :
      Ty.ReplX_m571A τ_c P u w τ'_c →
      Ty.ReplX_m571A (.resLoan α τ_p τ_c β τ_f) (.deref :: P) u w (.resLoan α τ_p τ'_c β τ_f)
  /-- Merge m639: the field `k` of the variant `n` of a set of variants
      (`Ty.LoanReplaceFP.variants`). -/
  | variants {T : String} {τs : List Ty} {V : List (Option (List Ty))} {n : Nat}
      {υs : List Ty} {k : Nat} {υ υ' u w : Ty} {P : PathElems} :
      Variants.lookup V n = some υs → υs[k]? = some υ → Ty.ReplX_m571A υ P u w υ' →
      Ty.ReplX_m571A (.variants T τs V) (.field n :: .field k :: P) u w
        (.variants T τs (V.set n (some (υs.set k υ'))))

/-- `LoanCongrFP` through the reserved-borrow and reserved-loan congruences (Subtype-ReservedBorrow:
    the current at the filtered index; Subtype-ReservedLoan: the future at the index). -/
inductive CongrX_m571A (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    LftSet → Ty → Ty → PathElems → Ty → Ty → LftSet → Prop
  | nil {Α : LftSet} {σ τ : Ty} : SubtypeTF D Δ Γ Α σ τ → CongrX_m571A D Δ Γ Α σ τ [] σ τ Α
  | box {Α Α' : LftSet} {σ τ u t : Ty} {P : PathElems} :
      CongrX_m571A D Δ Γ Α σ τ P u t Α' →
      CongrX_m571A D Δ Γ Α (.box σ) (.box τ) (.deref :: P) u t Α'
  | mutBorrow {Α Α' : LftSet} {α β : Option Lifetime} {τ_p τ'_p σ τ u t : Ty} {P : PathElems} :
      LftGe Γ α β → SubtypeTF D Δ Γ ∅ τ'_p τ_p → Ty.WellFormed D Δ τ'_p →
      CongrX_m571A D Δ Γ (LftSet.filterLe Γ α Α) σ τ P u t Α' →
      CongrX_m571A D Δ Γ Α (.mutBorrow (LftVar.ofOpt α) τ_p σ) (.mutBorrow (LftVar.ofOpt β) τ'_p τ)
        (.deref :: P) u t Α'
  | tuple {Α Α' : LftSet} {τs τs' : List Ty} {i : Nat} {σ τ u t : Ty} {P : PathElems} :
      τs[i]? = some σ → τs'[i]? = some τ → (hlen : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), SubtypeTF D Δ Γ Α τs[j] τs'[j]) →
      CongrX_m571A D Δ Γ Α σ τ P u t Α' →
      CongrX_m571A D Δ Γ Α (.tuple τs) (.tuple τs') (.field i :: P) u t Α'
  | cons {Α Α' : LftSet} {T : String} {n : Nat} {τs τs' υs υs' : List Ty} {k : Nat}
      {σ τ u t : Ty} {P : PathElems} :
      υs[k]? = some σ → υs'[k]? = some τ → (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlen : υs.length = υs'.length) →
      (∀ j (hj : j < υs.length), SubtypeTF D Δ Γ Α υs[j] υs'[j]) →
      (∀ j (hj : j < τs'.length), Ty.WellFormed D Δ τs'[j]) →
      CongrX_m571A D Δ Γ Α σ τ P u t Α' →
      CongrX_m571A D Δ Γ Α (.cons T n τs υs) (.cons T n τs' υs') (.field k :: P) u t Α'
  | mutLoan {Α Α' : LftSet} {α β : Option Lifetime} {σ τ u t : Ty} {P : PathElems} :
      LftLe Γ α β → CongrX_m571A D Δ Γ Α σ τ P u t Α' →
      CongrX_m571A D Δ Γ Α (.mutLoan (LftVar.ofOpt α) σ) (.mutLoan (LftVar.ofOpt β) τ) (.loan :: P)
        u t Α'
  | shrLoan {Α Α' : LftSet} {α β : Option Lifetime} {σ τ u t : Ty} {P : PathElems} :
      LftLe Γ α β → CongrX_m571A D Δ Γ (insert β Α) σ τ P u t Α' →
      CongrX_m571A D Δ Γ Α (.shrLoan (LftVar.ofOpt α) σ) (.shrLoan (LftVar.ofOpt β) τ) (.loan :: P)
        u t Α'
  | ite0 {Α Α' : LftSet} {s : SymbolicId} {σ₀ σ₁ τ₀ τ₁ u t : Ty} {P : PathElems} :
      SubtypeTF D Δ Γ Α σ₁ τ₁ → CongrX_m571A D Δ Γ Α σ₀ τ₀ P u t Α' →
      CongrX_m571A D Δ Γ Α (.ifThenElse s σ₀ σ₁) (.ifThenElse s τ₀ τ₁) (.field 0 :: P) u t Α'
  | ite1 {Α Α' : LftSet} {s : SymbolicId} {σ₀ σ₁ τ₀ τ₁ u t : Ty} {P : PathElems} :
      SubtypeTF D Δ Γ Α σ₀ τ₀ → CongrX_m571A D Δ Γ Α σ₁ τ₁ P u t Α' →
      CongrX_m571A D Δ Γ Α (.ifThenElse s σ₀ σ₁) (.ifThenElse s τ₀ τ₁) (.field 1 :: P) u t Α'
  | resCur {Α Α' : LftSet} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f u t : Ty}
      {P : PathElems} :
      LftLe Γ α α' → LftGe Γ β β' → SubtypeTF D Δ Γ ∅ τ'_f τ_f → Ty.WellFormed D Δ τ'_f →
      CongrX_m571A D Δ Γ (LftSet.filterLe Γ β Α) τ_p τ'_p P u t Α' →
      CongrX_m571A D Δ Γ Α (.resBorrow (LftVar.ofOpt α) τ_p (LftVar.ofOpt β) τ_f)
        (.resBorrow (LftVar.ofOpt α') τ'_p (LftVar.ofOpt β') τ'_f) (.loan :: P) u t Α'
  | resFut {Α Α' : LftSet} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f u t : Ty}
      {P : PathElems} :
      LftGe Γ α α' → LftLe Γ β β' → SubtypeTF D Δ Γ ∅ τ'_p τ_p →
      SubtypeTF D Δ Γ (LftSet.filterLe Γ α Α) τ_c τ'_c → Ty.WellFormed D Δ τ'_p →
      CongrX_m571A D Δ Γ Α τ_f τ'_f P u t Α' →
      CongrX_m571A D Δ Γ Α (.resLoan (LftVar.ofOpt α) τ_p τ_c (LftVar.ofOpt β) τ_f)
        (.resLoan (LftVar.ofOpt α') τ'_p τ'_c (LftVar.ofOpt β') τ'_f) (.loan :: P) u t Α'
  /-- Round m587B (design m585I, RESERVATION level): Subtype-ReservedLoan decomposed in the CURRENT
      (at `filterLe α Α`), the promise / future as siblings. -/
  | resCurL {Α Α' : LftSet} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f u t : Ty}
      {P : PathElems} :
      LftGe Γ α α' → LftLe Γ β β' → SubtypeTF D Δ Γ ∅ τ'_p τ_p →
      SubtypeTF D Δ Γ Α τ_f τ'_f → Ty.WellFormed D Δ τ'_p →
      CongrX_m571A D Δ Γ (LftSet.filterLe Γ α Α) τ_c τ'_c P u t Α' →
      CongrX_m571A D Δ Γ Α (.resLoan (LftVar.ofOpt α) τ_p τ_c (LftVar.ofOpt β) τ_f)
        (.resLoan (LftVar.ofOpt α') τ'_p τ'_c (LftVar.ofOpt β') τ'_f) (.deref :: P) u t Α'
  /-- Merge m639: Subtype-Variants at a field of a present variant (`LoanCongrFP.variants`); the
      rebuild of the two sets of variants from any two related fields replacing the reached ones
      (TWO-SIDED, for `replace2`) is recorded. -/
  | variants {Α Α' : LftSet} {T : String} {τs τs' : List Ty} {V V' : List (Option (List Ty))}
      {n : Nat} {υs υs' : List Ty} {k : Nat} {σ τ u t : Ty} {P : PathElems} :
      (Ty.variants T τs V).WellFormed D Δ →
      SubtypeTF D Δ Γ Α (.variants T τs V) (.variants T τs' V') →
      Variants.lookup V n = some υs → Variants.lookup V' n = some υs' →
      υs[k]? = some σ → υs'[k]? = some τ →
      (∀ σ' τ', SubtypeTF D Δ Γ Α σ' τ' →
        SubtypeTF D Δ Γ Α (.variants T τs (V.set n (some (υs.set k σ'))))
          (.variants T τs' (V'.set n (some (υs'.set k τ'))))) →
      CongrX_m571A D Δ Γ Α σ τ P u t Α' →
      CongrX_m571A D Δ Γ Α (.variants T τs V) (.variants T τs' V') (.field n :: .field k :: P) u t
        Α'

namespace Ty.AtX_m571A

/-- Every node read along an extended path can be replaced. -/
theorem replace_exists {σ u : Ty} {P : PathElems} (h : Ty.AtX_m571A σ P u) (w : Ty) :
    ∃ σ', Ty.ReplX_m571A σ P u w σ' := by
  induction h with
  | nil => exact ⟨w, .nil⟩
  | box _ ih => obtain ⟨σ', h'⟩ := ih; exact ⟨_, .box h'⟩
  | tuple hget _ ih => obtain ⟨σ', h'⟩ := ih; exact ⟨_, .tuple hget h'⟩
  | cons hget _ ih => obtain ⟨σ', h'⟩ := ih; exact ⟨_, .cons hget h'⟩
  | mutBorrow _ ih => obtain ⟨σ', h'⟩ := ih; exact ⟨_, .mutBorrow h'⟩
  | mutLoan _ ih => obtain ⟨σ', h'⟩ := ih; exact ⟨_, .mutLoan h'⟩
  | shrLoan _ ih => obtain ⟨σ', h'⟩ := ih; exact ⟨_, .shrLoan h'⟩
  | ite0 _ ih => obtain ⟨σ', h'⟩ := ih; exact ⟨_, .ite0 h'⟩
  | ite1 _ ih => obtain ⟨σ', h'⟩ := ih; exact ⟨_, .ite1 h'⟩
  | resCur _ ih => obtain ⟨σ', h'⟩ := ih; exact ⟨_, .resCur h'⟩
  | resFut _ ih => obtain ⟨σ', h'⟩ := ih; exact ⟨_, .resFut h'⟩
  | resCurL _ ih => obtain ⟨σ', h'⟩ := ih; exact ⟨_, .resCurL h'⟩
  | variants hl hget _ ih => obtain ⟨σ', h'⟩ := ih; exact ⟨_, .variants hl hget h'⟩

/-- A path through loans is an extended path. -/
theorem ofFP {σ u : Ty} {P : PathElems} (h : Ty.LoanAtFP σ P u) : Ty.AtX_m571A σ P u := by
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | tuple hget _ ih => exact .tuple hget ih
  | cons hget _ ih => exact .cons hget ih
  | mutBorrow _ ih => exact .mutBorrow ih
  | mutLoan _ ih => exact .mutLoan ih
  | shrLoan _ ih => exact .shrLoan ih
  | ite0 _ ih => exact .ite0 ih
  | ite1 _ ih => exact .ite1 ih
  | variants hl hget _ ih => exact .variants hl hget ih

/-- Extended paths compose. -/
theorem append {σ n u : Ty} {P Q : PathElems} (h : Ty.AtX_m571A σ P n)
    (h' : Ty.AtX_m571A n Q u) : Ty.AtX_m571A σ (P ++ Q) u := by
  induction h with
  | nil => exact h'
  | box _ ih => exact .box (ih h')
  | tuple hget _ ih => exact .tuple hget (ih h')
  | cons hget _ ih => exact .cons hget (ih h')
  | mutBorrow _ ih => exact .mutBorrow (ih h')
  | mutLoan _ ih => exact .mutLoan (ih h')
  | shrLoan _ ih => exact .shrLoan (ih h')
  | ite0 _ ih => exact .ite0 (ih h')
  | ite1 _ ih => exact .ite1 (ih h')
  | resCur _ ih => exact .resCur (ih h')
  | resFut _ ih => exact .resFut (ih h')
  | resCurL _ ih => exact .resCurL (ih h')
  | variants hl hget _ ih => exact .variants hl hget (ih h')

/-- Well-formedness descends along an extended path. -/
theorem wellFormed {D : DeclCtx} {Δ : TyVarCtx} {σ u : Ty} {P : PathElems}
    (h : Ty.AtX_m571A σ P u) (hw : σ.WellFormed D Δ) : u.WellFormed D Δ := by
  induction h with
  | nil => exact hw
  | box _ ih => exact ih (Ty.WellFormed.box_iff.mp hw)
  | tuple hget _ ih => exact ih (Ty.WellFormed.tuple_iff.mp hw _ (List.mem_of_getElem? hget))
  | cons hget _ ih =>
      exact ih ((Ty.WellFormed.cons_iff.mp hw).2.2 _ (List.mem_of_getElem? hget))
  | mutBorrow _ ih => exact ih (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1
  | mutLoan _ ih => exact ih (Ty.WellFormed.mutLoan_iff.mp hw).1
  | shrLoan _ ih => exact ih (Ty.WellFormed.shrLoan_iff.mp hw).1
  | ite0 _ ih => exact ih (Ty.WellFormed.ifThenElse_iff.mp hw).2.1
  | ite1 _ ih => exact ih (Ty.WellFormed.ifThenElse_iff.mp hw).2.2
  | resCur _ ih => exact ih (Ty.WellFormed.resBorrow_iff.mp hw).2.1
  | resFut _ ih => exact ih (Ty.WellFormed.resLoan_iff.mp hw).2.2.2.2.1
  | resCurL _ ih => exact ih (Ty.WellFormed.resLoan_iff.mp hw).2.2.2.1
  | variants hl hget _ ih =>
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      exact ih ((Ty.WellFormed.variants_inv hw).2 _ _ hl _ hk)

/-- A node read along an extended path names only lifetimes of the type. -/
theorem lifetimes_subset {σ u : Ty} {P : PathElems} (h : Ty.AtX_m571A σ P u) :
    u.lifetimes ⊆ σ.lifetimes := by
  induction h with
  | nil => exact Finset.Subset.refl _
  | box _ ih => simpa only [Ty.lifetimes] using ih
  | @tuple τs i τ u P hget _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Ty.lifetimes]
      exact (mem_foldl_union _ _ _ _).mpr (.inr ⟨τ, List.mem_of_getElem? hget, hx⟩)
  | @cons T n τs υs k υ u P hget _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Ty.lifetimes]
      exact (mem_foldl_union _ _ _ _).mpr (.inr ⟨υ, List.mem_of_getElem? hget, hx⟩)
  | mutBorrow _ ih | mutLoan _ ih | shrLoan _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Ty.lifetimes, Finset.mem_union]
      exact .inr hx
  | ite0 _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Ty.lifetimes, Finset.mem_union]
      exact .inl hx
  | ite1 _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Ty.lifetimes, Finset.mem_union]
      exact .inr hx
  | resCur _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Ty.lifetimes, Finset.mem_union]
      exact .inl (.inl (.inr hx))
  | resFut _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Ty.lifetimes, Finset.mem_union]
      exact .inr hx
  | resCurL _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Ty.lifetimes, Finset.mem_union]
      exact .inl (.inl (.inr hx))
  | variants hl hget _ ih =>
      exact ih.trans fun x hx => Ty.mem_lifetimes_variants.mpr
        ⟨_, Variants.lookup_mem hl, _, List.mem_of_getElem? hget, hx⟩

/-- A node read along an extended path of a valid type is valid. -/
theorem allValid {Γ : LftCtx} {σ u : Ty} {P : PathElems} (h : Ty.AtX_m571A σ P u)
    (hv : σ.ValidLifetimes Γ) : u.ValidLifetimes Γ := by
  induction h with
  | nil => exact hv
  | box _ ih => exact ih (Ty.ValidLifetimes_box.mp hv)
  | tuple hget _ ih => exact ih (Ty.ValidLifetimes_tuple.mp hv _ (List.mem_of_getElem? hget))
  | cons hget _ ih => exact ih (Ty.ValidLifetimes_cons.mp hv _ (List.mem_of_getElem? hget))
  | mutBorrow _ ih => exact ih (Ty.ValidLifetimes_mutBorrow.mp hv).2.2
  | mutLoan _ ih => exact ih (Ty.ValidLifetimes_mutLoan.mp hv).2
  | shrLoan _ ih => exact ih (Ty.ValidLifetimes_shrLoan.mp hv).2
  | ite0 _ ih => exact ih (Ty.ValidLifetimes_ifThenElse.mp hv).1
  | ite1 _ ih => exact ih (Ty.ValidLifetimes_ifThenElse.mp hv).2
  | resCur _ ih => exact ih (Ty.ValidLifetimes_resBorrow.mp hv).2.2.1
  | resFut _ ih => exact ih (Ty.ValidLifetimes_resLoan.mp hv).2.2.2.2
  | resCurL _ ih => exact ih (Ty.ValidLifetimes_resLoan.mp hv).2.2.2.1
  | variants hl hget _ ih =>
      exact ih (Ty.ValidLifetimes_variants.mp hv _ (Variants.lookup_mem hl) _
        (List.mem_of_getElem? hget))

end Ty.AtX_m571A

namespace Ty.ReplX_m571A

/-- A replacement reads the replaced node. -/
theorem read {σ u w σ' : Ty} {P : PathElems} (h : Ty.ReplX_m571A σ P u w σ') :
    Ty.AtX_m571A σ P u := by
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | tuple hget _ ih => exact .tuple hget ih
  | cons hget _ ih => exact .cons hget ih
  | mutBorrow _ ih => exact .mutBorrow ih
  | mutLoan _ ih => exact .mutLoan ih
  | shrLoan _ ih => exact .shrLoan ih
  | ite0 _ ih => exact .ite0 ih
  | ite1 _ ih => exact .ite1 ih
  | resCur _ ih => exact .resCur ih
  | resFut _ ih => exact .resFut ih
  | resCurL _ ih => exact .resCurL ih
  | variants hl hget _ ih => exact .variants hl hget ih

/-- A replacement along a path through loans is an extended one. -/
theorem ofFP {σ u w σ' : Ty} {P : PathElems} (h : Ty.LoanReplaceFP σ P u w σ') :
    Ty.ReplX_m571A σ P u w σ' := by
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | tuple hget _ ih => exact .tuple hget ih
  | cons hget _ ih => exact .cons hget ih
  | mutBorrow _ ih => exact .mutBorrow ih
  | mutLoan _ ih => exact .mutLoan ih
  | shrLoan _ ih => exact .shrLoan ih
  | ite0 _ ih => exact .ite0 ih
  | ite1 _ ih => exact .ite1 ih
  | variants hl hget _ ih => exact .variants hl hget ih

/-- A replacement inside the node replaced along a path through loans. -/
theorem appendFP {σ n n' u w σ' : Ty} {P Q : PathElems} (h : Ty.LoanReplaceFP σ P n n' σ')
    (h' : Ty.ReplX_m571A n Q u w n') : Ty.ReplX_m571A σ (P ++ Q) u w σ' := by
  induction h with
  | nil => exact h'
  | box _ ih => exact .box (ih h')
  | tuple hget _ ih => exact .tuple hget (ih h')
  | cons hget _ ih => exact .cons hget (ih h')
  | mutBorrow _ ih => exact .mutBorrow (ih h')
  | mutLoan _ ih => exact .mutLoan (ih h')
  | shrLoan _ ih => exact .shrLoan (ih h')
  | ite0 _ ih => exact .ite0 (ih h')
  | ite1 _ ih => exact .ite1 (ih h')
  | variants hl hget _ ih => exact .variants hl hget (ih h')

/-- The lifetimes of a replacement are the source's and the new node's. -/
theorem lifetimes_subset {σ u w σ' : Ty} {P : PathElems} (h : Ty.ReplX_m571A σ P u w σ') :
    σ'.lifetimes ⊆ σ.lifetimes ∪ w.lifetimes := by
  induction h with
  | nil => exact Finset.subset_union_right
  | box _ ih => simpa only [Ty.lifetimes] using ih
  | @tuple τs i τ τ' u w P hget _ ih =>
      intro x hx
      simp only [Ty.lifetimes] at hx
      rcases (mem_foldl_union _ _ _ _).mp hx with hx₀ | ⟨ρ, hρ, hx₁⟩
      · exact absurd hx₀ (Finset.notMem_empty _)
      · rcases List.mem_or_eq_of_mem_set hρ with hρ | rfl
        · exact Finset.mem_union_left _ (by
            simp only [Ty.lifetimes]
            exact (mem_foldl_union _ _ _ _).mpr (.inr ⟨ρ, hρ, hx₁⟩))
        · rcases Finset.mem_union.mp (ih hx₁) with hx | hx
          · exact Finset.mem_union_left _ (by
              simp only [Ty.lifetimes]
              exact (mem_foldl_union _ _ _ _).mpr (.inr ⟨τ, List.mem_of_getElem? hget, hx⟩))
          · exact Finset.mem_union_right _ hx
  | @cons T n τs υs k υ υ' u w P hget _ ih =>
      intro x hx
      simp only [Ty.lifetimes] at hx
      rcases (mem_foldl_union _ _ _ _).mp hx with hx₀ | ⟨ρ, hρ, hx₁⟩
      · exact absurd hx₀ (Finset.notMem_empty _)
      · rcases List.mem_or_eq_of_mem_set hρ with hρ | rfl
        · exact Finset.mem_union_left _ (by
            simp only [Ty.lifetimes]
            exact (mem_foldl_union _ _ _ _).mpr (.inr ⟨ρ, hρ, hx₁⟩))
        · rcases Finset.mem_union.mp (ih hx₁) with hx | hx
          · exact Finset.mem_union_left _ (by
              simp only [Ty.lifetimes]
              exact (mem_foldl_union _ _ _ _).mpr (.inr ⟨υ, List.mem_of_getElem? hget, hx⟩))
          · exact Finset.mem_union_right _ hx
  | mutBorrow _ ih | mutLoan _ ih | shrLoan _ ih | resFut _ ih =>
      intro x hx
      simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact .inl (.inl hx)
      · rcases Finset.mem_union.mp (ih hx) with hx | hx
        · exact .inl (.inr hx)
        · exact .inr hx
  | resCur _ ih =>
      intro x hx
      simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with ((hx | hx) | hx) | hx
      · exact .inl (.inl (.inl (.inl hx)))
      · rcases Finset.mem_union.mp (ih hx) with hx | hx
        · exact .inl (.inl (.inl (.inr hx)))
        · exact .inr hx
      · exact .inl (.inl (.inr hx))
      · exact .inl (.inr hx)
  | resCurL _ ih =>
      intro x hx
      simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · exact .inl (.inl (.inl (.inl (.inl hx))))
      · exact .inl (.inl (.inl (.inl (.inr hx))))
      · rcases Finset.mem_union.mp (ih hx) with hx | hx
        · exact .inl (.inl (.inl (.inr hx)))
        · exact .inr hx
      · exact .inl (.inl (.inr hx))
      · exact .inl (.inr hx)
  | ite0 _ ih =>
      intro x hx
      simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · rcases Finset.mem_union.mp (ih hx) with hx | hx
        · exact .inl (.inl hx)
        · exact .inr hx
      · exact .inl (.inr hx)
  | ite1 _ ih =>
      intro x hx
      simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact .inl (.inl hx)
      · rcases Finset.mem_union.mp (ih hx) with hx | hx
        · exact .inl (.inr hx)
        · exact .inr hx
  | @variants T τs V n υs k υ υ' u w P hl hget _ ih =>
      intro x hx
      obtain ⟨μs, hμs, ρ, hρ, hx₁⟩ := Ty.mem_lifetimes_variants.mp hx
      rcases Variants.mem_of_mem_set hμs with hμs | hμs
      · exact Finset.mem_union_left _ (Ty.mem_lifetimes_variants.mpr ⟨μs, hμs, ρ, hρ, hx₁⟩)
      · rw [Option.some.injEq] at hμs
        subst hμs
        rcases List.mem_or_eq_of_mem_set hρ with hρ | rfl
        · exact Finset.mem_union_left _
            (Ty.mem_lifetimes_variants.mpr ⟨υs, Variants.lookup_mem hl, ρ, hρ, hx₁⟩)
        · rcases Finset.mem_union.mp (ih hx₁) with hx | hx
          · exact Finset.mem_union_left _ (Ty.mem_lifetimes_variants.mpr
              ⟨υs, Variants.lookup_mem hl, υ, List.mem_of_getElem? hget, hx⟩)
          · exact Finset.mem_union_right _ hx

/-- A replacement by a valid node of a valid type is valid. -/
theorem validLifetimes {Γ : LftCtx} {σ u w σ' : Ty} {P : PathElems}
    (h : Ty.ReplX_m571A σ P u w σ') (hσ : σ.ValidLifetimes Γ) (hw : w.ValidLifetimes Γ) :
    σ'.ValidLifetimes Γ := by
  induction h with
  | nil => exact hw
  | box _ ih => exact Ty.ValidLifetimes_box.mpr (ih (Ty.ValidLifetimes_box.mp hσ) hw)
  | @tuple τs i τ τ' u w P hget _ ih =>
      have hall := Ty.ValidLifetimes_tuple.mp hσ
      refine Ty.ValidLifetimes_tuple.mpr fun x hx => ?_
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact hall x hx
      · exact ih (hall _ (List.mem_of_getElem? hget)) hw
  | @cons T n τs υs k υ υ' u w P hget _ ih =>
      have hall := Ty.ValidLifetimes_cons.mp hσ
      refine Ty.ValidLifetimes_cons.mpr fun x hx => ?_
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact hall x hx
      · exact ih (hall _ (List.mem_of_getElem? hget)) hw
  | mutBorrow _ ih =>
      obtain ⟨h1, h2, h3⟩ := Ty.ValidLifetimes_mutBorrow.mp hσ
      exact Ty.ValidLifetimes_mutBorrow.mpr ⟨h1, h2, ih h3 hw⟩
  | mutLoan _ ih =>
      obtain ⟨h1, h2⟩ := Ty.ValidLifetimes_mutLoan.mp hσ
      exact Ty.ValidLifetimes_mutLoan.mpr ⟨h1, ih h2 hw⟩
  | shrLoan _ ih =>
      obtain ⟨h1, h2⟩ := Ty.ValidLifetimes_shrLoan.mp hσ
      exact Ty.ValidLifetimes_shrLoan.mpr ⟨h1, ih h2 hw⟩
  | ite0 _ ih =>
      obtain ⟨h1, h2⟩ := Ty.ValidLifetimes_ifThenElse.mp hσ
      exact Ty.ValidLifetimes_ifThenElse.mpr ⟨ih h1 hw, h2⟩
  | ite1 _ ih =>
      obtain ⟨h1, h2⟩ := Ty.ValidLifetimes_ifThenElse.mp hσ
      exact Ty.ValidLifetimes_ifThenElse.mpr ⟨h1, ih h2 hw⟩
  | resCur _ ih =>
      obtain ⟨h1, h2, h3, h4⟩ := Ty.ValidLifetimes_resBorrow.mp hσ
      exact Ty.ValidLifetimes_resBorrow.mpr ⟨h1, h2, ih h3 hw, h4⟩
  | resFut _ ih =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := Ty.ValidLifetimes_resLoan.mp hσ
      exact Ty.ValidLifetimes_resLoan.mpr ⟨h1, h2, h3, h4, ih h5 hw⟩
  | resCurL _ ih =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := Ty.ValidLifetimes_resLoan.mp hσ
      exact Ty.ValidLifetimes_resLoan.mpr ⟨h1, h2, h3, ih h4 hw, h5⟩
  | @variants T τs V n υs k υ υ' u w P hl hget _ ih =>
      have hall := Ty.ValidLifetimes_variants.mp hσ
      refine Ty.ValidLifetimes_variants.mpr fun μs hμs ρ hρ => ?_
      rcases Variants.mem_of_mem_set hμs with hμs | hμs
      · exact hall μs hμs ρ hρ
      · rw [Option.some.injEq] at hμs
        subst hμs
        rcases List.mem_or_eq_of_mem_set hρ with hρ | rfl
        · exact hall υs (Variants.lookup_mem hl) ρ hρ
        · exact ih (hall υs (Variants.lookup_mem hl) υ (List.mem_of_getElem? hget)) hw

/-- A replacement by a compatible well-formed node of a well-formed type is well formed and
    compatible (`BC.Ty.LoanReplaceFP.wf_m348A` with the reserved headers). -/
theorem wf {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {σ : Ty} {P : PathElems} {u w σ' : Ty}, Ty.ReplX_m571A σ P u w σ' →
      σ.WellFormed D Δ → w.WellFormed D Δ → Compat D u w →
      σ'.WellFormed D Δ ∧ Compat D σ σ' := by
  intro σ P u w σ' h
  induction h with
  | nil => exact fun _ hw hc => ⟨hw, hc⟩
  | box _ ih =>
      intro hσ hw hc
      obtain ⟨h1, h2⟩ := ih (Ty.WellFormed.box_iff.mp hσ) hw hc
      exact ⟨Ty.WellFormed.box_iff.mpr h1, .box rfl rfl h2⟩
  | @tuple τs i τ τ' u w P hg _ ih =>
      intro hσ hw hc
      have hall := Ty.WellFormed.tuple_iff.mp hσ
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hg
      obtain ⟨h1, h2⟩ := ih (hall _ (List.getElem_mem hi)) hw hc
      refine ⟨Ty.WellFormed.tuple_iff.mpr fun x hx => ?_,
        .tuple rfl rfl (by simp) fun j hj => ?_⟩
      · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
        · exact hall x hx
        · exact h1
      · by_cases hji : i = j
        · subst hji
          simpa using h2
        · rw [List.getElem_set_ne hji]
          exact .refl
  | @cons T n τs υs k υ υ' u w P hg _ ih =>
      intro hσ hw hc
      obtain ⟨hτs, ⟨T_d, hT, harity, hn, hlenf, hlayout⟩, hυs⟩ := Ty.WellFormed.cons_iff.mp hσ
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hg
      obtain ⟨h1, h2⟩ := ih (hυs _ (List.getElem_mem hk)) hw hc
      have hlen' : (υs.set k υ').length = υs.length := List.length_set ..
      have hlay' : ∀ j (hj : j < (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs).length)
          (hj' : j < (υs.set k υ').length),
          Compat D (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs)[j]
            (υs.set k υ')[j] := by
        intro j hj hj'
        by_cases hkj : k = j
        · subst hkj
          simpa using (hlayout k hj hk).trans h2
        · rw [List.getElem_set_ne hkj]
          exact hlayout j hj (by simpa using hj')
      refine ⟨Ty.WellFormed.cons_iff.mpr ⟨hτs, ⟨T_d, hT, harity, hn, by rw [hlen']; exact hlenf,
        hlay'⟩, fun x hx => ?_⟩, ?_⟩
      · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
        · exact hυs x hx
        · exact h1
      · apply Compat.trans (τ'' := .adt T
          ((List.replicate T_d.lifetimes.length (none : Option Lifetime)).map LftVar.ofOpt) τs)
        · exact .consAdtOld rfl rfl hT (by simp) rfl (fun _ _ => .refl) hn rfl hlenf.symm
            (fun j hj => (hlayout j (by omega) hj).symm) harity.symm
        · apply Compat.symm
          exact .consAdtOld rfl rfl hT (by simp) rfl (fun _ _ => .refl) hn rfl
            (by rw [hlen']; exact hlenf.symm)
            (fun j hj => (hlay' j (by rw [hlen'] at hj; omega) hj).symm) harity.symm
  | mutBorrow _ ih =>
      intro hσ hw hc
      obtain ⟨hpc, hp, hcw, hcl⟩ := Ty.WellFormed.mutBorrow_iff.mp hσ
      obtain ⟨h1, h2⟩ := ih hcw hw hc
      exact ⟨Ty.WellFormed.mutBorrow_iff.mpr ⟨hpc.trans h2, hp, h1, hcl⟩,
        Compat.mutBorrowV_m348A hcl hcl .refl h2⟩
  | mutLoan _ ih =>
      intro hσ hw hc
      obtain ⟨hτ, hcl⟩ := Ty.WellFormed.mutLoan_iff.mp hσ
      obtain ⟨h1, h2⟩ := ih hτ hw hc
      exact ⟨Ty.WellFormed.mutLoan_iff.mpr ⟨h1, hcl⟩, Compat.mutLoanV_m348A hcl h2⟩
  | shrLoan _ ih =>
      intro hσ hw hc
      obtain ⟨hτ, hcl⟩ := Ty.WellFormed.shrLoan_iff.mp hσ
      obtain ⟨h1, h2⟩ := ih hτ hw hc
      exact ⟨Ty.WellFormed.shrLoan_iff.mpr ⟨h1, hcl⟩, Compat.shrLoanV_m348A hcl h2⟩
  | @ite0 s τ₀ τ₀' τ₁ _ _ _ _ ih =>
      intro hσ hw hc
      obtain ⟨h01, h0, hw1⟩ := Ty.WellFormed.ifThenElse_iff.mp hσ
      obtain ⟨h1, h2⟩ := ih h0 hw hc
      have hX : Compat D (.ifThenElse s τ₀' τ₁) τ₀ := .ifThenElse rfl h2.symm h01.symm
      exact ⟨Ty.WellFormed.ifThenElse_iff.mpr ⟨h2.symm.trans h01, h1, hw1⟩,
        .ifThenElse rfl hX.symm (h01.symm.trans hX.symm)⟩
  | @ite1 s τ₀ τ₁ τ₁' _ _ _ _ ih =>
      intro hσ hw hc
      obtain ⟨h01, hw0, h0⟩ := Ty.WellFormed.ifThenElse_iff.mp hσ
      obtain ⟨h1, h2⟩ := ih h0 hw hc
      have hX : Compat D (.ifThenElse s τ₀ τ₁') τ₁ := .ifThenElse rfl h01 h2.symm
      exact ⟨Ty.WellFormed.ifThenElse_iff.mpr ⟨h01.trans h2, hw0, h1⟩,
        .ifThenElse rfl (h01.trans hX.symm) hX.symm⟩
  | @resCur α β τ_p τ'_p τ_f _ _ _ _ ih =>
      intro hσ hw hc
      obtain ⟨hpf, hp, hf, hcl₁, hcl₂⟩ := Ty.WellFormed.resBorrow_iff.mp hσ
      obtain ⟨h1, h2⟩ := ih hp hw hc
      refine ⟨Ty.WellFormed.resBorrow_iff.mpr ⟨h2.symm.trans hpf, h1, hf, hcl₁, hcl₂⟩, ?_⟩
      rw [LftVar.eq_ofOpt_m256A hcl₁, LftVar.eq_ofOpt_m256A hcl₂]
      have hcl₂' := LftVar.LC_ofOpt [] (LftVar.toFree? β)
      refine .resBorrow (α := LftVar.toFree? α) (β := LftVar.toFree? β) (τ_p := τ_p) (τ_f := τ_f)
        (by simp only [LftVar.monadLift_eq_ofOpt]) (Compat.symm ?_)
      exact .resBorrow (α := LftVar.toFree? α) (β := LftVar.toFree? β) (τ_p := τ'_p) (τ_f := τ_f)
        (by simp only [LftVar.monadLift_eq_ofOpt])
        (by simpa only [LftVar.monadLift_eq_ofOpt] using
          Compat.mutBorrowV_m348A hcl₂' hcl₂' (.refl (τ := τ_f)) h2.symm)
  | @resFut α β τ_p τ_c τ_f τ'_f _ _ _ _ ih =>
      intro hσ hw hc
      obtain ⟨hpc, hpf, hp, hcw, hf, hcl₁, hcl₂⟩ := Ty.WellFormed.resLoan_iff.mp hσ
      obtain ⟨h1, h2⟩ := ih hf hw hc
      refine ⟨Ty.WellFormed.resLoan_iff.mpr ⟨hpc, hpf.trans h2, hp, hcw, h1, hcl₁, hcl₂⟩, ?_⟩
      rw [LftVar.eq_ofOpt_m256A hcl₁, LftVar.eq_ofOpt_m256A hcl₂]
      refine .resLoan (α := LftVar.toFree? α) (β := LftVar.toFree? β) (τ_p := τ_p) (τ_c := τ_c)
        (τ_f := τ_f) (by simp only [LftVar.monadLift_eq_ofOpt]) hpc (hpc.symm.trans hpf) (Compat.symm ?_)
      exact .resLoan (α := LftVar.toFree? α) (β := LftVar.toFree? β) (τ_p := τ_p) (τ_c := τ_c)
        (τ_f := τ'_f) (by simp only [LftVar.monadLift_eq_ofOpt]) hpc (hpc.symm.trans (hpf.trans h2)) .refl
  | @resCurL α β τ_p τ_c τ'_c τ_f _ _ _ _ ih =>
      intro hσ hw hc
      obtain ⟨hpc, hpf, hp, hcw, hf, hcl₁, hcl₂⟩ := Ty.WellFormed.resLoan_iff.mp hσ
      obtain ⟨h1, h2⟩ := ih hcw hw hc
      refine ⟨Ty.WellFormed.resLoan_iff.mpr ⟨hpc.trans h2, hpf, hp, h1, hf, hcl₁, hcl₂⟩, ?_⟩
      rw [LftVar.eq_ofOpt_m256A hcl₁, LftVar.eq_ofOpt_m256A hcl₂]
      refine .resLoan (α := LftVar.toFree? α) (β := LftVar.toFree? β) (τ_p := τ_p) (τ_c := τ_c)
        (τ_f := τ_f) (by simp only [LftVar.monadLift_eq_ofOpt]) hpc (hpc.symm.trans hpf)
        (Compat.symm ?_)
      exact .resLoan (α := LftVar.toFree? α) (β := LftVar.toFree? β) (τ_p := τ_p) (τ_c := τ'_c)
        (τ_f := τ_f) (by simp only [LftVar.monadLift_eq_ofOpt]) (hpc.trans h2)
        ((hpc.trans h2).symm.trans hpf) h2.symm
  | variants hl hget _ ih =>
      intro hσ hw hc
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      obtain ⟨h1, h2⟩ := ih ((Ty.WellFormed.variants_inv hσ).2 _ _ hl _ hk) hw hc
      exact Ty.LoanReplaceFP.wf_m348A (.variants hl hget .nil) hσ h1 h2

/-- **A one-node replacement whose node step holds at every index is a supertype at every index**
    (m567I's `drCtx_sub` over the positions of `Ty.ReplX_m571A`: Subtype-ReservedBorrow on the
    current, Subtype-ReservedLoan on the future). -/
theorem subAny {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ {σ : Ty} {P : PathElems} {u w σ' : Ty}, Ty.ReplX_m571A σ P u w σ' →
      σ.WellFormed D Δ → (∀ Α, SubtypeTF D Δ Γ Α u w) → ∀ Α, SubtypeTF D Δ Γ Α σ σ' := by
  intro σ P u w σ' h
  induction h with
  | nil => exact fun _ hu => hu
  | box _ ih =>
      intro hσ hu Α
      exact .box rfl rfl (ih (Ty.WellFormed.box_iff.mp hσ) hu Α)
  | @tuple τs i τ τ' u w P hget _ ih =>
      intro hσ hu Α
      have hall := Ty.WellFormed.tuple_iff.mp hσ
      obtain ⟨hi, hτ⟩ := List.getElem?_eq_some_iff.mp hget
      refine .tuple rfl rfl (by simp) fun j hj => ?_
      by_cases hij : i = j
      · subst hij
        simp only [List.getElem_set_self]
        rw [hτ]
        exact ih (hall _ (List.mem_of_getElem? hget)) hu Α
      · rw [List.getElem_set_ne hij]
        exact .refl rfl
  | @cons T n τs υs k υ υ' u w P hget _ ih =>
      intro hσ hu Α
      obtain ⟨hτs, -, hυs⟩ := Ty.WellFormed.cons_iff.mp hσ
      obtain ⟨hk, hυ⟩ := List.getElem?_eq_some_iff.mp hget
      refine .cons rfl rfl rfl (fun _ _ => .refl) (by simp) (fun j hj => ?_)
        (fun j hj => hτs _ (List.getElem_mem hj))
      by_cases hkj : k = j
      · subst hkj
        simp only [List.getElem_set_self]
        rw [hυ]
        exact ih (hυs _ (List.mem_of_getElem? hget)) hu Α
      · rw [List.getElem_set_ne hkj]
        exact .refl rfl
  | @mutBorrow α τ_p τ_c τ'_c u w P _ ih =>
      intro hσ hu Α
      obtain ⟨-, hp, hc, hcl⟩ := Ty.WellFormed.mutBorrow_iff.mp hσ
      obtain ⟨α', rfl⟩ := LftVar.LC_nil_exists hcl
      exact SubtypeTF.mbCur_m571A (ih hc hu _) hp
  | @mutLoan α τ τ' u w P _ ih =>
      intro hσ hu Α
      obtain ⟨hτ, hcl⟩ := Ty.WellFormed.mutLoan_iff.mp hσ
      obtain ⟨α', rfl⟩ := LftVar.LC_nil_exists hcl
      exact SubtypeTF.mlFut_m571A (ih hτ hu Α)
  | @shrLoan α τ τ' u w P _ ih =>
      intro hσ hu Α
      obtain ⟨hτ, hcl⟩ := Ty.WellFormed.shrLoan_iff.mp hσ
      obtain ⟨α', rfl⟩ := LftVar.LC_nil_exists hcl
      exact .shrLoan (α := α') (β := α') (τ := τ) (τ' := τ') (by simp only [LftVar.monadLift_eq_ofOpt])
        (by simp only [LftVar.monadLift_eq_ofOpt]) .refl (by
          simpa only [LftVar.monadLift_eq_ofOpt] using ih hτ hu (insert α' Α))
  | ite0 _ ih =>
      intro hσ hu Α
      obtain ⟨-, h0, -⟩ := Ty.WellFormed.ifThenElse_iff.mp hσ
      exact .ifThenElse rfl rfl (ih h0 hu Α) (.refl rfl)
  | ite1 _ ih =>
      intro hσ hu Α
      obtain ⟨-, -, h1⟩ := Ty.WellFormed.ifThenElse_iff.mp hσ
      exact .ifThenElse rfl rfl (.refl rfl) (ih h1 hu Α)
  | @resCur α β τ_p τ'_p τ_f u w P _ ih =>
      intro hσ hu Α
      obtain ⟨-, hp, hf, hcl₁, hcl₂⟩ := Ty.WellFormed.resBorrow_iff.mp hσ
      obtain ⟨a', rfl⟩ := LftVar.LC_nil_exists hcl₁
      obtain ⟨b', rfl⟩ := LftVar.LC_nil_exists hcl₂
      exact SubtypeTF.rbCur_m571A (ih hp hu _) hf
  | @resFut α β τ_p τ_c τ_f τ'_f u w P _ ih =>
      intro hσ hu Α
      obtain ⟨-, -, hp, -, hf, hcl₁, hcl₂⟩ := Ty.WellFormed.resLoan_iff.mp hσ
      obtain ⟨a', rfl⟩ := LftVar.LC_nil_exists hcl₁
      obtain ⟨b', rfl⟩ := LftVar.LC_nil_exists hcl₂
      exact SubtypeTF.rlFut_m571A (ih hf hu Α) hp
  | @resCurL α β τ_p τ_c τ'_c τ_f u w P _ ih =>
      intro hσ hu Α
      obtain ⟨-, -, hp, hc, -, hcl₁, hcl₂⟩ := Ty.WellFormed.resLoan_iff.mp hσ
      obtain ⟨a', rfl⟩ := LftVar.LC_nil_exists hcl₁
      obtain ⟨b', rfl⟩ := LftVar.LC_nil_exists hcl₂
      exact SubtypeTF.rlCur_m587B (ih hc hu _) hp
  | variants hl hget _ ih =>
      intro hσ hu Α
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      exact SubtypeTF.variants_setTgt_m571V hσ hl hk
        (ih ((Ty.WellFormed.variants_inv hσ).2 _ _ hl _ hk) hu Α)

end Ty.ReplX_m571A

namespace CongrX_m571A

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- The leaf of an extended congruent decomposition. -/
theorem leaf {Α Α' : LftSet} {σ τ u t : Ty} {P : PathElems}
    (h : CongrX_m571A D Δ Γ Α σ τ P u t Α') : SubtypeTF D Δ Γ Α' u t := by
  induction h with
  | nil h => exact h
  | box _ ih | mutBorrow _ _ _ _ ih | tuple _ _ _ _ _ ih | cons _ _ _ _ _ _ _ _ ih
  | mutLoan _ _ ih | shrLoan _ _ ih | ite0 _ _ ih | ite1 _ _ ih | resCur _ _ _ _ _ ih
  | resFut _ _ _ _ _ _ ih | resCurL _ _ _ _ _ _ ih | variants _ _ _ _ _ _ _ _ ih => exact ih

/-- **The two-sided rebuild of an extended congruent decomposition** (replacing the
    source's leaf `u` by `w` and the target's leaf `t` by `w'`, `w ≤ w'` at the reached index; the siblings
    and the side premises of each congruence are unchanged). -/
theorem replace2 {Α Α' : LftSet} {σ τ u t : Ty} {P : PathElems}
    (h : CongrX_m571A D Δ Γ Α σ τ P u t Α') :
    ∀ {w' τ'}, Ty.ReplX_m571A τ P t w' τ' → ∀ {w σ'}, Ty.ReplX_m571A σ P u w σ' →
      SubtypeTF D Δ Γ Α' w w' → SubtypeTF D Δ Γ Α σ' τ' := by
  induction h with
  | nil _ =>
      intro w' τ' ht w σ' hr hw
      cases ht
      cases hr
      exact hw
  | box _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | box ht' =>
          cases hr with
          | box hr' => exact .box rfl rfl (ih ht' hr' hw)
  | @mutBorrow Α Α' α β τ_p τ'_p σ₀ τ₀ u t P hge hp hwf _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | mutBorrow ht' =>
          cases hr with
          | mutBorrow hr' =>
              exact .mutBorrow (α := α) (β := β) (by simp only [LftVar.monadLift_eq_ofOpt])
                (by simp only [LftVar.monadLift_eq_ofOpt]) hge hp (ih ht' hr' hw) hwf
  | @tuple Α Α' τs τs' i σ₀ τ₀ u t P hget hget' hlen hall _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | @tuple _ _ τ₁ τ₁' _ _ _ hg' ht' =>
          rw [hget'] at hg'
          cases hg'
          cases hr with
          | @tuple _ _ σ₁ σ₁' _ _ _ hg hr' =>
              rw [hget] at hg
              cases hg
              refine .tuple rfl rfl (by simpa using hlen) fun j hj => ?_
              have hj' : j < τs.length := by simpa using hj
              by_cases hji : j = i
              · subst hji
                simp only [List.getElem_set_self]
                exact ih ht' hr' hw
              · simp only [List.getElem_set_ne (Ne.symm hji)]
                exact hall j hj'
  | @cons Α Α' T n τs τs' υs υs' k σ₀ τ₀ u t P hget hget' hlenτ hcomp hlen hall hwf _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | @cons _ _ _ _ _ τ₁ τ₁' _ _ _ hg' ht' =>
          rw [hget'] at hg'
          cases hg'
          cases hr with
          | @cons _ _ _ _ _ σ₁ σ₁' _ _ _ hg hr' =>
              rw [hget] at hg
              cases hg
              refine .cons rfl rfl hlenτ hcomp (by simpa using hlen) (fun j hj => ?_) hwf
              have hj' : j < υs.length := by simpa using hj
              by_cases hjk : j = k
              · subst hjk
                simp only [List.getElem_set_self]
                exact ih ht' hr' hw
              · simp only [List.getElem_set_ne (Ne.symm hjk)]
                exact hall j hj'
  | @mutLoan Α Α' α β σ₀ τ₀ u t P hle _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | mutLoan ht' =>
          cases hr with
          | mutLoan hr' =>
              exact .mutLoan (α := α) (β := β) (by simp only [LftVar.monadLift_eq_ofOpt])
                (by simp only [LftVar.monadLift_eq_ofOpt]) hle (ih ht' hr' hw)
  | @shrLoan Α Α' α β σ₀ τ₀ u t P hle _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | @shrLoan _ _ τ₁' _ _ _ ht' =>
          cases hr with
          | @shrLoan _ _ σ₁' _ _ _ hr' =>
              exact .shrLoan (α := α) (β := β) (τ := σ₁') (τ' := τ₁')
                (by simp only [LftVar.monadLift_eq_ofOpt])
                (by simp only [LftVar.monadLift_eq_ofOpt]) hle (by
                  simpa only [LftVar.monadLift_eq_ofOpt] using ih ht' hr' hw)
  | ite0 h₁ _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | ite0 ht' =>
          cases hr with
          | ite0 hr' => exact .ifThenElse rfl rfl (ih ht' hr' hw) h₁
  | ite1 h₀ _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | ite1 ht' =>
          cases hr with
          | ite1 hr' => exact .ifThenElse rfl rfl h₀ (ih ht' hr' hw)
  | @resCur Α Α' α α' β β' τ_p τ'_p τ_f τ'_f u t P hle hge hf hwf _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | resCur ht' =>
          cases hr with
          | resCur hr' =>
              exact .resBorrow (α := α) (α' := α') (β := β) (β' := β')
                (by simp only [LftVar.monadLift_eq_ofOpt]) (by simp only [LftVar.monadLift_eq_ofOpt])
                hle hge (ih ht' hr' hw) hf hwf
  | @resFut Α Α' α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f u t P hge hle hp hc hwf _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | resFut ht' =>
          cases hr with
          | resFut hr' =>
              exact .resLoan (α := α) (α' := α') (β := β) (β' := β')
                (by simp only [LftVar.monadLift_eq_ofOpt]) (by simp only [LftVar.monadLift_eq_ofOpt])
                hge hle hp hc (ih ht' hr' hw) hwf
  | @resCurL Α Α' α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f u t P hge hle hp hf hwf _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | resCurL ht' =>
          cases hr with
          | resCurL hr' =>
              exact .resLoan (α := α) (α' := α') (β := β) (β' := β')
                (by simp only [LftVar.monadLift_eq_ofOpt]) (by simp only [LftVar.monadLift_eq_ofOpt])
                hge hle hp (ih ht' hr' hw) hf hwf
  | variants _ _ hl hl' hk hk' hreb _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | variants hg' hgk' ht' =>
          rw [hl'] at hg'
          cases hg'
          rw [hk'] at hgk'
          cases hgk'
          cases hr with
          | variants hg hgk hr' =>
              rw [hl] at hg
              cases hg
              rw [hk] at hgk
              cases hgk
              exact hreb _ _ (ih ht' hr' hw)

end CongrX_m571A

/-- **The congruent decomposition of Refl** along any extended path of a well-formed type
    (`LoanCongrFP.refl_fwv` with the reserved headers). -/
theorem CongrX_m571A.refl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ {σ P u}, Ty.AtX_m571A σ P u → σ.WellFormed D Δ → ∀ {Α : LftSet},
      ∃ Α', CongrX_m571A D Δ Γ Α σ σ P u u Α' := by
  intro σ P u h
  induction h with
  | nil => exact fun _ {Α} => ⟨Α, .nil (.refl rfl)⟩
  | box _ ih =>
      intro hw Α
      obtain ⟨Α', h'⟩ := ih (Ty.WellFormed.box_iff.mp hw) (Α := Α)
      exact ⟨Α', .box h'⟩
  | @tuple τs i τ u P hget _ ih =>
      intro hw Α
      obtain ⟨Α', h'⟩ := ih (Ty.WellFormed.tuple_iff.mp hw _ (List.mem_of_getElem? hget)) (Α := Α)
      exact ⟨Α', .tuple hget hget rfl (fun _ _ => .refl rfl) h'⟩
  | @cons T n τs υs k υ u P hget _ ih =>
      intro hw Α
      obtain ⟨hτs, -, hυs⟩ := Ty.WellFormed.cons_iff.mp hw
      obtain ⟨Α', h'⟩ := ih (hυs _ (List.mem_of_getElem? hget)) (Α := Α)
      exact ⟨Α', .cons hget hget rfl (fun _ _ => .refl) rfl (fun _ _ => .refl rfl)
        (fun j hj => hτs _ (List.getElem_mem hj)) h'⟩
  | @mutBorrow α τ_p τ_c u P _ ih =>
      intro hw Α
      obtain ⟨-, hp, hc, hcl⟩ := Ty.WellFormed.mutBorrow_iff.mp hw
      obtain ⟨α', rfl⟩ := LftVar.LC_nil_exists hcl
      obtain ⟨Α', h'⟩ := ih hc (Α := LftSet.filterLe Γ α' Α)
      exact ⟨Α', .mutBorrow .refl (.refl rfl) hp h'⟩
  | @mutLoan α τ u P _ ih =>
      intro hw Α
      obtain ⟨hτ, hcl⟩ := Ty.WellFormed.mutLoan_iff.mp hw
      obtain ⟨α', rfl⟩ := LftVar.LC_nil_exists hcl
      obtain ⟨Α', h'⟩ := ih hτ (Α := Α)
      exact ⟨Α', .mutLoan .refl h'⟩
  | @shrLoan α τ u P _ ih =>
      intro hw Α
      obtain ⟨hτ, hcl⟩ := Ty.WellFormed.shrLoan_iff.mp hw
      obtain ⟨α', rfl⟩ := LftVar.LC_nil_exists hcl
      obtain ⟨Α', h'⟩ := ih hτ (Α := insert α' Α)
      exact ⟨Α', .shrLoan .refl h'⟩
  | ite0 _ ih =>
      intro hw Α
      obtain ⟨-, h0, -⟩ := Ty.WellFormed.ifThenElse_iff.mp hw
      obtain ⟨Α', h'⟩ := ih h0 (Α := Α)
      exact ⟨Α', .ite0 (.refl rfl) h'⟩
  | ite1 _ ih =>
      intro hw Α
      obtain ⟨-, -, h1⟩ := Ty.WellFormed.ifThenElse_iff.mp hw
      obtain ⟨Α', h'⟩ := ih h1 (Α := Α)
      exact ⟨Α', .ite1 (.refl rfl) h'⟩
  | @resCur α β τ_p τ_f u P _ ih =>
      intro hw Α
      obtain ⟨-, hp, hf, hcl₁, hcl₂⟩ := Ty.WellFormed.resBorrow_iff.mp hw
      obtain ⟨a', rfl⟩ := LftVar.LC_nil_exists hcl₁
      obtain ⟨b', rfl⟩ := LftVar.LC_nil_exists hcl₂
      obtain ⟨Α', h'⟩ := ih hp (Α := LftSet.filterLe Γ b' Α)
      exact ⟨Α', .resCur .refl .refl (.refl rfl) hf h'⟩
  | @resFut α β τ_p τ_c τ_f u P _ ih =>
      intro hw Α
      obtain ⟨-, -, hp, -, hf, hcl₁, hcl₂⟩ := Ty.WellFormed.resLoan_iff.mp hw
      obtain ⟨a', rfl⟩ := LftVar.LC_nil_exists hcl₁
      obtain ⟨b', rfl⟩ := LftVar.LC_nil_exists hcl₂
      obtain ⟨Α', h'⟩ := ih hf (Α := Α)
      exact ⟨Α', .resFut .refl .refl (.refl rfl) (.refl rfl) hp h'⟩
  | @resCurL α β τ_p τ_c τ_f u P _ ih =>
      intro hw Α
      obtain ⟨-, -, hp, hc, -, hcl₁, hcl₂⟩ := Ty.WellFormed.resLoan_iff.mp hw
      obtain ⟨a', rfl⟩ := LftVar.LC_nil_exists hcl₁
      obtain ⟨b', rfl⟩ := LftVar.LC_nil_exists hcl₂
      obtain ⟨Α', h'⟩ := ih hc (Α := LftSet.filterLe Γ a' Α)
      exact ⟨Α', .resCurL .refl .refl (.refl rfl) (.refl rfl) hp h'⟩
  | @variants T τs V n υs k υ u P hl hget _ ih =>
      intro hw Α
      obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
      obtain ⟨Α', h'⟩ := ih (by rw [← e₀]; exact (Ty.WellFormed.variants_inv hw).2 _ _ hl _ hk)
        (Α := Α)
      exact ⟨Α', .variants hw (.refl rfl) hl hl hget hget (fun _ _ hσ' =>
        SubtypeTF.variants_setBoth_m571V hw hl (by simp) fun j _ _ => by
          by_cases hjk : j = k
          · subst hjk
            simp only [List.getElem_set_self]
            exact hσ'
          · simp only [List.getElem_set_ne (Ne.symm hjk)]
            exact .refl rfl) h'⟩

end BorrowCheck.BC

namespace BorrowCheck.LLBCA
open BorrowCheck

/-! ### Activated nodes: the re-chosen component (round m571A) -/

/-- The component of an activated node that DR-NEST re-chooses: an activated reserved borrow's
    stored CURRENT, an activated reserved loan's stored FUTURE. -/
def Value.comp_m571A : Value → BC.Ty
  | .activatedResBorrow _ τ_p _ _ _ => τ_p
  | .activatedResLoan _ _ _ _ τ_f _ => τ_f
  | _ => .tuple []

/-- The activated node with its re-chosen component (`Value.comp_m571A`) set to `τ`. -/
def Value.setComp_m571A : Value → BC.Ty → Value
  | .activatedResBorrow a _ β τ_f c, τ => .activatedResBorrow a τ β τ_f c
  | .activatedResLoan a τ_p τ_c β _ c, τ => .activatedResLoan a τ_p τ_c β τ c
  | v, _ => v

/-- The step of the stored type into the component: an activated reserved borrow's stored type
    `&β mut (τ_f | τ_p)` enters its current by `deref`, an activated reserved loan's `mut_loan β τ_f` its
    future by `loan`. -/
def Value.compStep_m571A : Value → BC.PathElem
  | .activatedResBorrow .. => .deref
  | _ => .loan

/-- The stored type reads the component at `compStep`. -/
theorem Value.atX_stored_m571A {X : Value} {σ u : BC.Ty} {P : BC.PathElems}
    (hs : X.actStored = some σ) (h : BC.Ty.AtX_m571A X.comp_m571A P u) :
    BC.Ty.AtX_m571A σ (X.compStep_m571A :: P) u := by
  cases X with
  | activatedResBorrow =>
      simp only [Value.actStored, Option.some.injEq] at hs
      subst hs
      exact .mutBorrow h
  | activatedResLoan =>
      simp only [Value.actStored, Option.some.injEq] at hs
      subst hs
      exact .mutLoan h
  | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | tuple | variants | box | adt | bot | fnPtr
    | ifThenElse => simp [Value.actStored] at hs

/-- The stored type of the re-chosen node is the replacement of the old one at `compStep`. -/
theorem Value.replX_stored_m571A {X : Value} {σ u w τ' : BC.Ty} {P : BC.PathElems}
    (hs : X.actStored = some σ) (h : BC.Ty.ReplX_m571A X.comp_m571A P u w τ') :
    ∃ σ', (X.setComp_m571A τ').actStored = some σ' ∧
      BC.Ty.ReplX_m571A σ (X.compStep_m571A :: P) u w σ' := by
  cases X with
  | activatedResBorrow =>
      simp only [Value.actStored, Option.some.injEq] at hs
      subst hs
      exact ⟨_, rfl, .mutBorrow h⟩
  | activatedResLoan =>
      simp only [Value.actStored, Option.some.injEq] at hs
      subst hs
      exact ⟨_, rfl, .mutLoan h⟩
  | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | tuple | variants | box | adt | bot | fnPtr
    | ifThenElse => simp [Value.actStored] at hs

/-- The BC view (the header) of the re-chosen node is the replacement of the old one inside the
    header's current / future (`loan`). -/
theorem Value.replX_toBC_m571A {X : Value} {σ u w τ' : BC.Ty} {P : BC.PathElems}
    (hs : X.actStored = some σ) (h : BC.Ty.ReplX_m571A X.comp_m571A P u w τ') :
    BC.Ty.ReplX_m571A X.toBC (.loan :: P) u w (X.setComp_m571A τ').toBC := by
  cases X with
  | activatedResBorrow =>
      simp only [Value.comp_m571A] at h
      simp only [Value.setComp_m571A, Value.toBC]
      exact .resCur h
  | activatedResLoan =>
      simp only [Value.comp_m571A] at h
      simp only [Value.setComp_m571A, Value.toBC]
      exact .resFut h
  | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | tuple | variants | box | adt | bot | fnPtr
    | ifThenElse => simp [Value.actStored] at hs

/-- The re-chosen node is still activated, with the same content. -/
theorem Value.setComp_facts_m571A {X c : Value} {σ τ' : BC.Ty} (hs : X.actStored = some σ)
    (hc : X.childAt .loan = some c) :
    (X.setComp_m571A τ').IsActivatedReserved ∧ (X.setComp_m571A τ').childAt .loan = some c ∧
      (∀ e, (X.setComp_m571A τ').childAt e = X.childAt e) ∧
      (∀ e, (X.setComp_m571A τ').visibleChildAt e = X.visibleChildAt e) ∧
      (∀ e, (X.setComp_m571A τ').pinChildAt e = X.pinChildAt e) := by
  cases X with
  | activatedResBorrow =>
      refine ⟨trivial, hc, fun e => ?_, fun e => ?_, fun e => ?_⟩
      · cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl
      · cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl
      · cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  | activatedResLoan =>
      refine ⟨trivial, hc, fun e => ?_, fun e => ?_, fun e => ?_⟩
      · cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl
      · cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl
      · cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | tuple | variants | box | adt | bot | fnPtr
    | ifThenElse => simp [Value.actStored] at hs

/-- The component of a well-formed activated node is well formed, the stored typing is its content's
    typing, and its header reads the component by `loan`. -/
theorem Value.comp_facts_m571A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {ad : Bool} {X c : Value} {σ : BC.Ty} (hs : X.actStored = some σ) (hc : X.childAt .loan = some c)
    (hwf : X.WellFormed D Δ Γ Α ad) :
    X.comp_m571A.WellFormed D Δ.toBC ∧ X.toBC.WellFormed D Δ.toBC ∧ σ.WellFormed D Δ.toBC ∧
      HasType D Δ Γ Α c σ := by
  cases X with
  | activatedResBorrow =>
      simp only [Value.actStored, Value.childAt, Option.some.injEq] at hs hc
      subst hs hc
      obtain ⟨hh, hwc, hty⟩ := hwf
      exact ⟨(BC.Ty.WellFormed.resBorrow_iff.mp hh).2.1, by simpa [Value.toBC] using hh,
        Value.actStored_tyWf_m473A (u := .activatedResBorrow _ _ _ _ _) rfl ⟨hh, hwc, hty⟩, hty⟩
  | activatedResLoan =>
      simp only [Value.actStored, Value.childAt, Option.some.injEq] at hs hc
      subst hs hc
      obtain ⟨hd, hh, hwc, hty⟩ := hwf
      exact ⟨(BC.Ty.WellFormed.resLoan_iff.mp hh).2.2.2.2.1, by simpa [Value.toBC] using hh,
        Value.actStored_tyWf_m473A (u := .activatedResLoan _ _ _ _ _ _) rfl ⟨hd, hh, hwc, hty⟩,
        hty⟩
  | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | tuple | variants | box | adt | bot | fnPtr
    | ifThenElse => simp [Value.actStored] at hs

/-! ### The DR-RUN chain (round m571A, DR-RUN of `reports/bc3-wI-m567.md` at any depth) -/

/-- Proof-only (round m571A): **a DR-RUN chain below an activated node `X`** (state-free: indices are
    given), the violator's value `Mv` at the path `PX` of `X`'s content, `M`'s stale image
    `u_M = &rX mut (τmp | τmc)` at the path `P₀` of `X`'s re-chosen component (`Value.comp_m571A`):
    * `leaf`: `M` at an `SLPathFP` path of `X`'s content (BC image `compStep :: P₀`), `X`'s stored typing
      (at `X`'s index `Ι`) decomposed by congruences (`BC.CongrX_m571A`) down to `M`;
    * `node`: the next activated node `Y` at an `SLPathFP` path `SY` of `X`'s content, `M` below it,
      `X`'s stored typing decomposed by congruences THROUGH `Y`'s header (`BC.CongrX_m571A`: into its
      current / future by `loan`) down to `Y`'s own stale image `uMY` of `M` (path `P₀Y` of `Y`'s
      component), and the chain below `Y` (at `Y`'s index);
    at every level NF-IMG: `M`'s image is forgettable (at some index). -/
inductive Env.DrChain_m571A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (Mv : Value) :
    BC.LftSet → Value → PathElems → BC.PathElems → BC.Ty → Prop
  | leaf {Ι Β Α₁ : BC.LftSet} {X cX : Value} {σX : BC.Ty} {PX : PathElems} {P₀ : BC.PathElems}
      {rX : Option Lifetime} {τmp τmc : BC.Ty} :
      X.actStored = some σX → X.childAt .loan = some cX →
      cX.SLPathFP PX (X.compStep_m571A :: P₀) →
      BC.Ty.AtX_m571A X.comp_m571A P₀ (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc) →
      BC.CongrX_m571A D Δ.toBC Γh Ι cX.toBC σX (X.compStep_m571A :: P₀) Mv.toBC
        (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc) Β →
      BC.Forgettable D Δ.toBC Γh Α₁ false (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc) →
      Env.DrChain_m571A D Δ Γh Mv Ι X PX P₀ (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc)
  | node {Ι Β Α₁ : BC.LftSet} {X cX Y : Value} {σX : BC.Ty} {SY PY : PathElems}
      {SY' P₀ P₀Y : BC.PathElems} {rX : Option Lifetime} {τmp τmc uMY : BC.Ty} :
      X.actStored = some σX → X.childAt .loan = some cX →
      cX.SLPathFP SY SY' → Read cX SY Y → Y.IsActivatedReserved →
      X.compStep_m571A :: P₀ = SY' ++ .loan :: P₀Y →
      BC.Ty.AtX_m571A X.comp_m571A P₀ (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc) →
      BC.CongrX_m571A D Δ.toBC Γh Ι cX.toBC σX (X.compStep_m571A :: P₀) uMY
        (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc) Β →
      BC.Forgettable D Δ.toBC Γh Α₁ false (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc) →
      Env.DrChain_m571A D Δ Γh Mv (Value.alphaAt Γh Ι cX SY) Y PY P₀Y uMY →
      Env.DrChain_m571A D Δ Γh Mv Ι X (SY ++ .loan :: PY) P₀ (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc)

/-- Proof-only (round m571A): **the DR-RUN datum at the activated chain walk's reach point** — the
    reached node `X` (at the `SLPathFP` path `S` of the GOOD activated node's content `c`, the node read
    at `Q`) heads a DR-RUN chain down to `M` (`Env.DrChain_m571A`, `M` at `X`'s content path `PX`), and
    the container accepts a mutable-borrow image `t_M = &r mut (PM | CM)` of `M`'s stale image `u_M` in
    `X` (`u_M ≤ t_M` at some index; `t_M` well formed, valid, naming lifetimes of `X`'s image `t`):
    `X` with its component `u_M ↦ t_M` is still below `t` at the descent index `Α'`. -/
def Env.DrRunD_m571A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (root : Value)
    (Q : PathElems) (c : Value) (S : PathElems) (X : Value) (PX : PathElems) (Mv : Value)
    (t : BC.Ty) (Α' : BC.LftSet) : Prop :=
  ∃ (P₀ : BC.PathElems) (uM : BC.Ty) (Α'' : BC.LftSet) (r : Option Lifetime) (PM CM : BC.Ty),
    Env.DrChain_m571A D Δ (Env.hctx Γ Ω) Mv
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c S) X PX P₀ uM ∧
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'' uM (.mutBorrow (BC.LftVar.ofOpt r) PM CM) ∧
    (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).WellFormed D Δ.toBC ∧
    (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).ValidLifetimes (Env.hctx Γ Ω) ∧
    (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).lifetimes ⊆ t.lifetimes ∧
    ∀ τ', BC.Ty.ReplX_m571A X.comp_m571A P₀ uM (.mutBorrow (BC.LftVar.ofOpt r) PM CM) τ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' (X.setComp_m571A τ').toBC t

/-! ### The leftover of the activated chain walk's reach point -/

/-- Proof-only (round m571A, DR-RUN-X of `reports/bc3-wI-m567.md`): **what DR-RUN leaves at the
    activated chain walk's reach point** (class C6 of `Env.ActOtherOpen.rest`): the chain ends at the
    node `X` (path `S` of the content `c` of the GOOD activated node read at `Q`) above `M` (the rest
    `T`), reached by the tracked descent with image `t` at `Α'`, and
    * `X` is an activated reserved node with `M` in its content (`T = loan :: PX`) and NO DR-RUN datum
      `Env.DrRunD_m571A` at the violator's view — no chain of activated reserved nodes from `X` down to
      `M` (each at an `SLPathFP` path of the content above; the last one holding `M` at an `SLPathFP`
      path) whose stored typings decompose by congruences — through the next node's header — down to
      `M`'s stale images, each a FORGETTABLE mutable-borrow type (NF-IMG), with a mutable-borrow image
      `t_M` of the top one accepted by the container. So: a fold, a live reservation or `M` itself
      between two levels (the fold levels of the design: NUNFOLD / DR-NRAISE, with their invariant
      parameters, are not chained), a one-sided / peeled / non-congruent stored typing on the way
      (e.g. a level's image of the next header in ACTIVATED form, or a judgement), NF-IMG failing, or
      a container image at `M`'s place that is no mutable-borrow image of `u_M`; or
    * `X` is no activated reserved node (the chain stopped at a structural node, a fold or a
      reservation — not C6). -/
def Env.DrRunLeft_m571A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (root : Value)
    (π : Path) (Q : PathElems) (c : Value) (S : PathElems) (X : Value) (T : PathElems) (ℓ : LoanId)
    (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (t : BC.Ty) (Α' : BC.LftSet) : Prop :=
  (X.IsActivatedReserved ∧ ∃ (PX : PathElems) (a : Lifetime), T = .loan :: PX ∧
    Read root π.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧
    ¬ Env.DrRunD_m571A D Δ Γ Ω root Q c S X PX (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) t Α') ∨
  ¬ X.IsActivatedReserved

end BorrowCheck.LLBCA
