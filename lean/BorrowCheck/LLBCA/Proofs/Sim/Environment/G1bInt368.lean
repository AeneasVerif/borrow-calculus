module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.WrapViaMB362
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesIdx111At

@[expose] public section

/-! # V1-R4 (start): G1b-INT — the intermediate header retarget of an activated reserved loan
(round m375B)

Proof-only. Port of the kernel-checked core of `Tests/M368IG1bScratch.lean` (investigator m368I,
`reports/bc3-wI-m368.md` cp. 1–2; it closes attacker m365C's open G1b case (ii) with no change to
the key and no MATERIALIZE). V1's G1b: a fold `K` whose field reaches a hidden subject through an
activated reserved loan `ARL(α, τ_p, τ_c, β, τ_f, c)` whose header still sees it. G1b-INT retargets
the header future to an INTERMEDIATE `τ''_f = τ_f[P ↦ w]`, local at the hiding node of the future
descent, so that each obligation stays at its own index: the LLBCα header step `τ_f ≤ τ''_f` holds
at every index (the replaced node is index-free), hence the content re-check
`c.toBC ≤ mut_loan β τ''_f` follows from the stored one at the ARL's own index `ΑN`; the BC side
`τ''_f ≤ τ'_f` is the field descent's own rebuild at the descent's index. No index is transported.

* `BC.Ty.LoanReplaceFP.subtype_tgt_m368I`, `.loanAt_src_m368I`: target replacement along a loan
  path; `BC.Forgettable.box_anyIndex_m368I`, `BC.Subtype.bot_anyIndex_m368I`: index-free nodes;
* `BC.g1bInt_forget_m368I` (+ `hJ_bot_m368I`, `hJ_deadMut_m368I`, `hJ_deadShr_m368I`): the
  forgettability-ended outcomes (Subtype-Bot, -MutableBorrow-Dead-Right, -SharedBorrow-Dead-Right);
  `BC.g1bInt_rf_m368I`: the RightForget outcome; `BC.g1bInt_tgt_m368I`
  (+ `BC.resLoanActivate_anyIndex_m368I`): an index-free end judgement;
  `BC.g1bInt_fieldNode_m368I`: the field side at the ARL node;
* `Subtype.g1bInt_leaf_m368I`: the LLBCα leaf of the retarget step (S1), at the node's own index.

Ported unchanged except that `by cases β <;> rfl` (tactic broadcasting) became
`by rw [LftVar.monadLift_eq_ofOpt]`. The header neutrality of S1 on the 7-key is
`Value.sig7_hdr_m368I` (`HidingShapesOrderA375.lean`). -/

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx}

/-! ## 1. Target-side replacement along a loan path (refl congruence) -/

/-- **Target replacement**: replacing a node `u` of a well-formed `σ` (at a `Ty.LoanAtFP` path) by
    a `w` above `u` at every index gives a supertype of `σ`, at every index. -/
theorem Ty.LoanReplaceFP.subtype_tgt_m368I {Γ : LftCtx} :
    ∀ {σ : Ty} {P : PathElems} {u w σ' : Ty}, Ty.LoanReplaceFP σ P u w σ' →
      σ.WellFormed D Δ → (∀ Α, Subtype D Δ Γ Α u w) → ∀ Α, Subtype D Δ Γ Α σ σ' := by
  intro σ P u w σ' h
  induction h with
  | nil => exact fun _ hw => hw
  | box _ ih =>
      intro hσ hw Α
      exact .box rfl rfl (ih (Ty.WellFormed.box_iff.mp hσ) hw Α)
  | @tuple τs i τ τ' u w P hg _ ih =>
      intro hσ hw Α
      have hall := Ty.WellFormed.tuple_iff.mp hσ
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hg
      have h1 := ih (hall _ (List.getElem_mem hi)) hw Α
      refine .tuple rfl rfl (by simp) (fun j hj => ?_)
      by_cases hij : i = j
      · subst hij
        simpa using h1
      · rw [List.getElem_set_ne hij]
        exact .refl
  | @cons T n τs υs k υ υ' u w P hg _ ih =>
      intro hσ hw Α
      obtain ⟨-, -, hυs⟩ := Ty.WellFormed.cons_iff.mp hσ
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hg
      have h1 := ih (hυs _ (List.getElem_mem hk)) hw Α
      refine .cons rfl rfl rfl (fun _ _ => .refl) (by simp) (fun j hj => ?_)
      by_cases hkj : k = j
      · subst hkj
        simpa using h1
      · rw [List.getElem_set_ne hkj]
        exact .refl
  | @mutBorrow a τ_p τ_c τ'_c u w P _ ih =>
      intro hσ hw Α
      obtain ⟨-, -, hcw, hcl⟩ := Ty.WellFormed.mutBorrow_iff.mp hσ
      rw [LftVar.eq_ofOpt_m256A hcl]
      exact SubtypeM.mutBorrow (α := LftVar.toFree? a) (β := LftVar.toFree? a)
        (by rw [LftVar.monadLift_eq_ofOpt]) (by rw [LftVar.monadLift_eq_ofOpt]) LftLe.refl .refl
        (ih hcw hw _)
  | @mutLoan a τ τ' u w P _ ih =>
      intro hσ hw Α
      obtain ⟨hτ, hcl⟩ := Ty.WellFormed.mutLoan_iff.mp hσ
      rw [LftVar.eq_ofOpt_m256A hcl]
      exact SubtypeM.mutLoan (α := LftVar.toFree? a) (β := LftVar.toFree? a)
        (by rw [LftVar.monadLift_eq_ofOpt]) (by rw [LftVar.monadLift_eq_ofOpt]) LftLe.refl
        (ih hτ hw Α)
  | @shrLoan a τ τ' u w P _ ih =>
      intro hσ hw Α
      obtain ⟨hτ, hcl⟩ := Ty.WellFormed.shrLoan_iff.mp hσ
      rw [LftVar.eq_ofOpt_m256A hcl]
      exact SubtypeM.shrLoan (α := LftVar.toFree? a) (β := LftVar.toFree? a)
        (by rw [LftVar.monadLift_eq_ofOpt]) (by rw [LftVar.monadLift_eq_ofOpt]) LftLe.refl
        (ih hτ hw _)
  | ite0 _ ih =>
      intro hσ hw Α
      obtain ⟨-, h0, -⟩ := Ty.WellFormed.ifThenElse_iff.mp hσ
      exact .ifThenElse rfl rfl (ih h0 hw Α) .refl
  | ite1 _ ih =>
      intro hσ hw Α
      obtain ⟨-, -, h1⟩ := Ty.WellFormed.ifThenElse_iff.mp hσ
      exact .ifThenElse rfl rfl .refl (ih h1 hw Α)
  | @variants T τs V n υs k υ υ' u w P hl hg _ ih =>
      intro hσ hw Α
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hg
      have hwk := (Ty.WellFormed.variants_inv hσ).2 _ _ hl k hk
      have h1 := ih hwk hw Α
      have hV : V.set n (some υs) = V := by
        have h' : V[n]? = some (some υs) := by
          simp only [Variants.lookup, Option.join_eq_some_iff] at hl
          exact hl
        obtain ⟨hn, e⟩ := List.getElem?_eq_some_iff.mp h'
        rw [← e, List.set_getElem_self hn]
      have h2 := SubtypeM.variants_set_fields (Γ := Γ) (Α := Α) (n := n) (υs := υs)
        (υs' := υs.set k υ') hσ (by simp) (fun j hj _ => by
          by_cases hkj : k = j
          · subst hkj
            simpa using h1
          · rw [List.getElem_set_ne hkj]
            exact .refl)
      rw [hV] at h2
      exact h2

/-- The replaced node is read at the path in the source. -/
theorem Ty.LoanReplaceFP.loanAt_src_m368I : ∀ {σ : Ty} {P : PathElems} {u w σ' : Ty},
    Ty.LoanReplaceFP σ P u w σ' → Ty.LoanAtFP σ P u := by
  intro σ P u w σ' h
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | tuple hg _ ih => exact .tuple hg ih
  | cons hg _ ih => exact .cons hg ih
  | mutBorrow _ ih => exact .mutBorrow ih
  | mutLoan _ ih => exact .mutLoan ih
  | shrLoan _ ih => exact .shrLoan ih
  | ite0 _ ih => exact .ite0 ih
  | ite1 _ ih => exact .ite1 ih
  | variants hl hg _ ih => exact .variants hl hg ih

/-! ## 2. Index-free nodes -/

/-- A box type forgettable at one index is forgettable at every index (its content is checked
    inside an indirection, where the index is inert). -/
theorem Forgettable.box_anyIndex_m368I {Γ : LftCtx} {τ : Ty} {Α : LftSet} {ins : Bool}
    (hD : D.WellFormed) (hw : (Ty.box τ).WellFormed D Δ)
    (h : Forgettable D Δ Γ Α ins (.box τ)) (Α' : LftSet) (ins' : Bool) :
    Forgettable D Δ Γ Α' ins' (.box τ) := by
  have hh := h.forgetHead hD hw
  simp only [ForgetHead] at hh
  exact .box rfl hh.change_alpha_inside

/-- An index-free node is below its own bottom at every index. -/
theorem Subtype.bot_anyIndex_m368I {Γ : LftCtx} {C : Ty}
    (hC : ∀ Α, Forgettable D Δ Γ Α false C) (Α : LftSet) :
    Subtype D Δ Γ Α C (.bot C) :=
  SubtypeM.bot rfl (hC Α) .refl (fun h => by cases h)

/-! ## 3. G1b-INT for the forgettability-ended shapes (Subtype-Bot, -MutableBorrow-Dead-Right,
-SharedBorrow-Dead-Right) -/

/-- **G1b-INT (forgettability-ended descent outcome)**. Data:
    * `hcont`: the ARL's stored content check at its OWN (LLBCα) index `ΑN`;
    * the field descent of `τ_f ≤ τ'_f` at BC's index `Αd` ended at the prefix `P₁` at the node
      `u₁` by a judgement `u₁ ≤ t` at the descent's index `Α'` that holds for EVERY forgettable
      replacement compatible with `u₁` (`hJ`: true of Subtype-Bot, -MutableBorrow-Dead-Right,
      -SharedBorrow-Dead-Right — the three `ArlPreJ` outcomes with a forgettability premise),
      `u₁` forgettable at `Α'`, with the descent's rebuild `hreb` at `P₁`;
    * a segment `P₂` from `u₁` to a node `C` crossing no mutable borrow, `C` forgettable at EVERY
      index (a box, a mutable borrow — `box_anyIndex_m368I`, `mutBorrow_anyIndex_m361I` —, or a
      dead loan).
    Then `τ''_f := τ_f[P₁ ++ P₂ ↦ ⊥ C]` satisfies (a) `τ_f ≤ τ''_f` at `ΑN` (the LLBCα header
    step), (b) `τ''_f ≤ τ'_f` at `Αd` (the field re-check at the ARL node, trans-free), (c) the
    content re-check `σc ≤ mut_loan β τ''_f` at `ΑN`. No relation between `Αd`, `Α'` and `ΑN`. -/
theorem g1bInt_forget_m368I (hD : D.WellFormed) {Γ : LftCtx} {ΑN Αd Α' : LftSet}
    {β : Option Lifetime} {σc τf τf' u₁ t C σ'' : Ty} {P₁ P₂ : PathElems}
    (hcont : Subtype D Δ Γ ΑN σc (.mutLoan (LftVar.ofOpt β) τf))
    (hτf : τf.WellFormed D Δ)
    (hat : Ty.LoanAtFP τf P₁ u₁)
    (hreb : ∀ w σ', Ty.LoanReplaceFP τf P₁ u₁ w σ' → SubtypeTF D Δ Γ Α' w t →
      SubtypeTF D Δ Γ Αd σ' τf')
    (hJ : ∀ w, w.WellFormed D Δ → Forgettable D Δ Γ Α' false w → Compat D u₁ w →
      SubtypeTF D Δ Γ Α' w t)
    (hfu : Forgettable D Δ Γ Α' false u₁)
    (hrep : Ty.LoanReplaceFP τf (P₁ ++ P₂) C (.bot C) σ'')
    (hnmb : ∀ (R₁ R₂ : PathElems) (a : Option LftVar) (p c : Ty), P₂ = R₁ ++ .deref :: R₂ →
      ¬ Ty.LoanAtFP u₁ R₁ (.mutBorrow a p c))
    (hC : ∀ Α, Forgettable D Δ Γ Α false C) :
    Subtype D Δ Γ ΑN τf σ'' ∧ SubtypeTF D Δ Γ Αd σ'' τf' ∧
      Subtype D Δ Γ ΑN σc (.mutLoan (LftVar.ofOpt β) σ'') := by
  -- (a): index-free, by target replacement with an index-free leaf
  have ha : ∀ Α, Subtype D Δ Γ Α τf σ'' :=
    hrep.subtype_tgt_m368I hτf (Subtype.bot_anyIndex_m368I hC)
  -- (b): the descent's rebuild at `P₁`, fed `u₁[P₂ ↦ ⊥ C]`
  obtain ⟨w, hr₂, hr₁⟩ := Ty.LoanReplaceFP.split_m362B hat hrep
  have hu₁ : u₁.WellFormed D Δ := hat.wellFormed hτf
  have hCw : C.WellFormed D Δ := hr₂.loanAt_src_m368I.wellFormed hu₁
  have hcCb : Compat D C (.bot C) := (Compat.bot rfl .refl).symm
  obtain ⟨hww, hcuw⟩ := hr₂.wf_m348A hu₁ (Ty.WellFormed.bot_iff.mpr hCw) hcCb
  have hfw : Forgettable D Δ Γ Α' false w :=
    Forgettable.replace_m361I hD (fun _ _ => .bot rfl) hr₂ hu₁ hnmb hfu
  have hb : SubtypeTF D Δ Γ Αd σ'' τf' := hreb w σ'' hr₁ (hJ w hww hfw hcuw)
  -- (c): transitivity at the ARL's own index
  have hml : Subtype D Δ Γ ΑN (.mutLoan (LftVar.ofOpt β) τf) (.mutLoan (LftVar.ofOpt β) σ'') :=
    SubtypeM.mutLoan (α := β) (β := β) (by rw [LftVar.monadLift_eq_ofOpt]) (by rw [LftVar.monadLift_eq_ofOpt]) LftLe.refl (ha ΑN)
  exact ⟨ha ΑN, hb, SubtypeM.trans hcont hml⟩

/-- `hJ` for the Subtype-Bot outcome. -/
theorem hJ_bot_m368I (hD : D.WellFormed) {Γ : LftCtx} {Α' : LftSet} {u₁ A : Ty}
    (hcA : Compat D A u₁) :
    ∀ w, w.WellFormed D Δ → Forgettable D Δ Γ Α' false w → Compat D u₁ w →
      SubtypeTF D Δ Γ Α' w (.bot A) :=
  fun _ hww hfw hcuw =>
    Subtype.toTransFree hD hww (SubtypeM.bot rfl hfw (hcA.trans hcuw) (fun h => by cases h))

/-- `hJ` for the Subtype-MutableBorrow-Dead-Right outcome. -/
theorem hJ_deadMut_m368I (hD : D.WellFormed) {Γ : LftCtx} {Α' : LftSet} {u₁ τp τc : Ty}
    {α : Option Lifetime} (hd : LftDead Γ α) (hpc : Compat D τp τc)
    (hcut : Compat D u₁ (.mutBorrow α τp τc)) :
    ∀ w, w.WellFormed D Δ → Forgettable D Δ Γ Α' false w → Compat D u₁ w →
      SubtypeTF D Δ Γ Α' w (.mutBorrow α τp τc) :=
  fun _ hww hfw hcuw =>
    Subtype.toTransFree hD hww
      (SubtypeM.mutBorrowDeadRight rfl (by decide) hd hfw hpc (hcuw.symm.trans hcut))

/-- `hJ` for the Subtype-SharedBorrow-Dead-Right outcome. -/
theorem hJ_deadShr_m368I (hD : D.WellFormed) {Γ : LftCtx} {Α' : LftSet} {u₁ τ : Ty}
    {α : Option Lifetime} (hd : LftDead Γ α) (hcut : Compat D u₁ (.shrBorrow α τ)) :
    ∀ w, w.WellFormed D Δ → Forgettable D Δ Γ Α' false w → Compat D u₁ w →
      SubtypeTF D Δ Γ Α' w (.shrBorrow α τ) :=
  fun _ hww hfw hcuw =>
    Subtype.toTransFree hD hww
      (SubtypeM.shrBorrowDeadRight rfl (by decide) hd hfw (hcuw.symm.trans hcut))

/-! ## 4. G1b-INT for the RightForget outcome (the WRAP-V shape) -/

/-- **G1b-INT (Subtype-MutableLoan-RightForget outcome at `P₁`)**: the descent judged
    `u₁ ≤ mut_loan ρ Y` (`u₁ ≤ Y` in `kill ρ` at `Α'`, `u₁` forgettable inside). Then
    `τ''_f := τ_f[P₁ ↦ mut_loan ρ u₁]` (the header's own node under a VML-shaped loan layer) satisfies
    (a) at `ΑN` — in fact at every index: Subtype-MutableLoan-RightForget at `refl`, the inside
    forgettability being index-free —, (b) at `Αd` through the rebuild fed
    `mut_loan ρ u₁ ≤ mut_loan ρ Y` (RightForget over MutableLoan-Dead-Left in `kill ρ`), and (c). -/
theorem g1bInt_rf_m368I (hD : D.WellFormed) {Γ : LftCtx} {ΑN Αd Α' : LftSet}
    {β ρ : Option Lifetime} {σc τf τf' u₁ Y σ'' : Ty} {P₁ : PathElems}
    (hcont : Subtype D Δ Γ ΑN σc (.mutLoan (LftVar.ofOpt β) τf))
    (hτf : τf.WellFormed D Δ)
    (hat : Ty.LoanAtFP τf P₁ u₁)
    (hreb : ∀ w σ', Ty.LoanReplaceFP τf P₁ u₁ w σ' →
      SubtypeTF D Δ Γ Α' w (.mutLoan (LftVar.ofOpt ρ) Y) → SubtypeTF D Δ Γ Αd σ' τf')
    (hrf : SubtypeTF D Δ (Γ.killOpt ρ) Α' u₁ Y) (hfi : Forgettable D Δ Γ Α' true u₁)
    (hrep : Ty.LoanReplaceFP τf P₁ u₁ (.mutLoan (LftVar.ofOpt ρ) u₁) σ'') :
    Subtype D Δ Γ ΑN τf σ'' ∧ SubtypeTF D Δ Γ Αd σ'' τf' ∧
      Subtype D Δ Γ ΑN σc (.mutLoan (LftVar.ofOpt β) σ'') := by
  have hu₁ : u₁.WellFormed D Δ := hat.wellFormed hτf
  have hleaf : ∀ Α, Subtype D Δ Γ Α u₁ (.mutLoan (LftVar.ofOpt ρ) u₁) := fun Α =>
    SubtypeM.mutLoanRightForget (α := ρ) (by rw [LftVar.monadLift_eq_ofOpt]) (by decide) .refl
      hfi.change_alpha_inside
  have ha : ∀ Α, Subtype D Δ Γ Α τf σ'' := hrep.subtype_tgt_m368I hτf hleaf
  have hwml : (Ty.mutLoan (LftVar.ofOpt ρ) u₁).WellFormed D Δ :=
    Ty.WellFormed.mutLoan (α := ρ) (by rw [LftVar.monadLift_eq_ofOpt]) hu₁
  have hJ : Subtype D Δ Γ Α' (.mutLoan (LftVar.ofOpt ρ) u₁) (.mutLoan (LftVar.ofOpt ρ) Y) :=
    SubtypeM.mutLoanRightForget (α := ρ) (by rw [LftVar.monadLift_eq_ofOpt]) (by decide)
      (SubtypeM.mutLoanDeadLeft (α := ρ) (by rw [LftVar.monadLift_eq_ofOpt]) (by decide) (LftDead.killed Γ ρ)
        hrf.toSubtype)
      (Forgettable.mutLoan (β := ρ) (by rw [LftVar.monadLift_eq_ofOpt]) hfi (.inl rfl))
  have hb : SubtypeTF D Δ Γ Αd σ'' τf' := hreb _ σ'' hrep (Subtype.toTransFree hD hwml hJ)
  have hml : Subtype D Δ Γ ΑN (.mutLoan (LftVar.ofOpt β) τf) (.mutLoan (LftVar.ofOpt β) σ'') :=
    SubtypeM.mutLoan (α := β) (β := β) (by rw [LftVar.monadLift_eq_ofOpt]) (by rw [LftVar.monadLift_eq_ofOpt]) LftLe.refl (ha ΑN)
  exact ⟨ha ΑN, hb, SubtypeM.trans hcont hml⟩

end BorrowCheck.BC

/-! ## 4b. G1b-INT for an index-free end judgement (X' := the target node) -/

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- **G1b-INT, index-free end rule**: if the descent's end judgement `u₁ ≤ t` holds at EVERY index
    (Subtype-ReservedLoan-Activate, -ReservedLoan-Dead-Right, -ReservedBorrow-Activate / -Right:
    their premises are index-free), `τ''_f := τ_f[P₁ ↦ t]` satisfies (a), (b), (c). -/
theorem g1bInt_tgt_m368I (hD : D.WellFormed) {Γ : LftCtx} {ΑN Αd Α' : LftSet}
    {β : Option Lifetime} {σc τf τf' u₁ t σ'' : Ty} {P₁ : PathElems}
    (hcont : Subtype D Δ Γ ΑN σc (.mutLoan (LftVar.ofOpt β) τf))
    (hτf : τf.WellFormed D Δ)
    (hreb : ∀ w σ', Ty.LoanReplaceFP τf P₁ u₁ w σ' → SubtypeTF D Δ Γ Α' w t →
      SubtypeTF D Δ Γ Αd σ' τf')
    (hif : ∀ Α, Subtype D Δ Γ Α u₁ t) (htw : t.WellFormed D Δ)
    (hrep : Ty.LoanReplaceFP τf P₁ u₁ t σ'') :
    Subtype D Δ Γ ΑN τf σ'' ∧ SubtypeTF D Δ Γ Αd σ'' τf' ∧
      Subtype D Δ Γ ΑN σc (.mutLoan (LftVar.ofOpt β) σ'') := by
  have ha : ∀ Α, Subtype D Δ Γ Α τf σ'' := hrep.subtype_tgt_m368I hτf hif
  have hb : SubtypeTF D Δ Γ Αd σ'' τf' :=
    hreb t σ'' hrep (Subtype.toTransFree hD htw (.refl))
  have hml : Subtype D Δ Γ ΑN (.mutLoan (LftVar.ofOpt β) τf) (.mutLoan (LftVar.ofOpt β) σ'') :=
    SubtypeM.mutLoan (α := β) (β := β) (by rw [LftVar.monadLift_eq_ofOpt]) (by rw [LftVar.monadLift_eq_ofOpt]) LftLe.refl (ha ΑN)
  exact ⟨ha ΑN, hb, SubtypeM.trans hcont hml⟩

/-- The Subtype-ReservedLoan-Activate end judgement is index-free. -/
theorem resLoanActivate_anyIndex_m368I {Γ : LftCtx} {α β : Option Lifetime} {τp τc τf : Ty}
    (hd : LftDead Γ α) (hc : Compat D τc τf)
    (hF : Forgettable D Δ Γ ∅ false (.mutBorrow (LftVar.ofOpt α) τp τc)) (Α : LftSet) :
    Subtype D Δ Γ Α (.resLoan (LftVar.ofOpt α) τp τc (LftVar.ofOpt β) τf)
      (.mutLoan (LftVar.ofOpt β) τf) :=
  SubtypeM.resLoanActivate (α := α) (β := β) (τ_p := τp) (τ_c := τc) (τ_f := τf) (by simp only [LftVar.monadLift_eq_ofOpt])
    (by simp only [LftVar.monadLift_eq_ofOpt]) (by decide) hd hc
    (by simpa only [LftVar.monadLift_eq_ofOpt] using hF)

end BorrowCheck.BC

/-! ## 5. Lifted to the ARL node -/

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- The FIELD side at the ARL node: the descent's ReservedLoan congruence premises with the
    future replaced by G1b-INT's (`(b)` at the congruence's own index `Α'`). -/
theorem g1bInt_fieldNode_m368I {Γ : LftCtx} {Α' : LftSet} {α α' β β' : Option Lifetime}
    {τp τ'p τc τ'c τf'' τf' : Ty} (hα : LftGe Γ α α') (hβ : LftLe Γ β β')
    (hp : Subtype D Δ Γ ∅ τ'p τp) (hc : Subtype D Δ Γ (LftSet.filterLe Γ α Α') τc τ'c)
    (hb : Subtype D Δ Γ Α' τf'' τf') :
    Subtype D Δ Γ Α' (.resLoan (LftVar.ofOpt α) τp τc (LftVar.ofOpt β) τf'')
      (.resLoan (LftVar.ofOpt α') τ'p τ'c (LftVar.ofOpt β') τf') :=
  SubtypeM.resLoan (α := α) (α' := α') (β := β) (β' := β')
    (by simp only [LftVar.monadLift_eq_ofOpt]) (by simp only [LftVar.monadLift_eq_ofOpt])
    hα hβ hp hc hb

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- **The LLBCα leaf of G1b-INT's `rewriteAt` step** (`Env.FoldFieldRewriteAt_m109C`'s
    `Subtype … (alphaAt …) Ω.loanSet N u`): `ARL(…, τ_f, c) ≤ ARL(…, τ''_f, c)` at the node's own
    index `ΑN`, by `Subtype.activatedResLoan` — header step from `(a)`, content `refl`, re-check from
    `(c)`. Only `ΑN` occurs. -/
theorem Subtype.g1bInt_leaf_m368I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {ΑN : BC.LftSet} {Λ : Finset LoanId} {α β : Option Lifetime} {τp τc τf τf'' : BC.Ty}
    {c : Value} (hd : BC.LftDead Γ α)
    (ha : BC.Subtype D Δ.toBC Γ ΑN τf τf'')
    (hcc : BC.Subtype D Δ.toBC Γ ΑN c.toBC (.mutLoan (BC.LftVar.ofOpt β) τf'')) :
    Subtype D Δ Γ ΑN Λ (.activatedResLoan α τp τc β τf c)
      (.activatedResLoan α τp τc β τf'' c) := by
  refine .activatedResLoan rfl rfl ?_ hd (.refl rfl) ?_
  · exact BC.SubtypeM.resLoan rfl rfl BC.LftLe.refl BC.LftLe.refl .refl .refl ha
  · simpa only [BC.LftVar.monadLift_eq_ofOpt] using hcc

end BorrowCheck.LLBCA

end
