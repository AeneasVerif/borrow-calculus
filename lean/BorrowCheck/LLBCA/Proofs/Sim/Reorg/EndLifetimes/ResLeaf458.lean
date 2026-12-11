module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.WrapViaMB362

/-!
# The reservation leaves of AWc at the BC level: DEMOTE and WRAP-V-RES premises (round m458B)

Design `reports/bc3-wI-m452.md` cp. 3–5 and `reports/bc3-wC-m455.md` cp. 2–3. A live reservation
`RL(true, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs)` has the BC view
`resLoan α τ_p τ_c β τ_f*` (`τ_c = v_c.toBC`, `τ_f*` the latest future). The two leaves that
replace it have the view `mutLoan β τ_f*` (DEMOTE: `RL(false, …, vis := true)`; WRAP-V-RES:
`VML(b, b, u, τ_f*, [])` with `β = some b`). This file proves their BC premises:

* (D2), DEMOTE's premise `τ_c ≤ τ_p` and `τ_c` forgettable inside, at the empty index: from the
  focused activation at a filtered index whose members are dead (`BC.x2_demote_m458B`, m452I's
  `x2_demote_m452I` for an EMPTY filtered index), or from ANY forgettability of the view when `α`
  is dead (`BC.Forgettable.resDemote_m458B`: the activated half's kill-step, `kill α = Γ`);
* the WRAP-V-RES self-typing `resLoan α τ_p τ_c β τ_f ≤ τ_f` in `kill β` at `∅`, from the
  activated half of ANY forgettability of the view (`BC.Subtype.resSelf_m458B`,
  `BC.Forgettable.resSelf_m458B`); at a focused activation the view is forgettable inside when its
  future is (`BC.Forgettable.resX2_m458B`);
* the leaves' view is forgettable wherever the reservation's is (the loan half,
  `BC.Forgettable.resLoanHalf_m458B`), is compatible with it (`BC.Compat.resLoan_mutLoan_m458B`),
  and replacing the reservation's view by it inside a type keeps that type's forgettability along a
  path crossing no mutable borrow (`BC.Forgettable.replaceG_m458B`, m361I's `replace_m361I` with
  the replacement forgettable wherever the replaced node is).

Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- **(D2) from the focused activation at a dead filtered index** (m452I's `x2_demote_m452I`,
    kernel-checked there for an EMPTY filtered index, ported; generalized to a filtered index whose
    members are dead — every one when the reservation's activation lifetime `a` is dead): the core
    premise `τ_c ≤ e` at `filterLe a Α'` and the activation guard
    `Forgettable ∅ false (&∅ mut (τ_p | e))` give `τ_c ≤ τ_p` at `∅` and `τ_c` forgettable inside;
    `e` is not assumed well formed. -/
theorem x2_demote_m458B (hD : D.WellFormed) {Γ : LftCtx} {a : Option Lifetime} {Α' : LftSet}
    {τ_p τ_c e : Ty}
    (hΑ : ∀ b ∈ LftSet.filterLe Γ a Α', LftDead Γ b)
    (hs : Subtype D Δ Γ (LftSet.filterLe Γ a Α') τ_c e)
    (hg : Forgettable D Δ Γ ∅ false (.mutBorrow none τ_p e))
    (hw : (Ty.mutBorrow none τ_p τ_c).WellFormed D Δ) :
    Subtype D Δ Γ ∅ τ_c τ_p ∧ Forgettable D Δ Γ ∅ true τ_c := by
  have hs₀ : Subtype D Δ Γ ∅ τ_c e := hs.change_alpha fun b hb => .inr (hΑ b hb)
  have hle : Subtype D Δ Γ ∅ (.mutBorrow none τ_p τ_c) (.mutBorrow none τ_p e) :=
    .mutBorrow (α := none) (β := none) rfl rfl .refl .refl (by
      have h0 : LftSet.filterLe Γ none ∅ = ∅ := rfl
      rw [h0]; exact hs₀)
  have hf : Forgettable D Δ Γ ∅ false (.mutBorrow none τ_p τ_c) := .subtype hle hg
  exact Forgettable.mutBorrow_inv (β := none) hD hw hf

/-- **The forgettability of a reservation view, inverted** (`ForgetHead` of
    Forgettable-ReservedLoan): the activated half's kill-step and the current forgettable inside,
    the loan half's flag condition and the future's forgettability. -/
theorem Forgettable.resLoan_inv_m458B (hD : D.WellFormed) {Γ : LftCtx} {Α : LftSet}
    {inside : Bool} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty}
    (hw : (Ty.resLoan α τ_p τ_c β τ_f).WellFormed D Δ)
    (h : Forgettable D Δ Γ Α inside (.resLoan α τ_p τ_c β τ_f)) :
    (Subtype D Δ (Γ.killOpt α) ∅ τ_c τ_p ∧ Forgettable D Δ Γ ∅ true τ_c) ∧
      (inside = true ∨ LftDead Γ β) ∧ Forgettable D Δ Γ Α inside τ_f := by
  have hh := h.forgetHead hD hw
  simp only [ForgetHead, LftVar.toFree?_bind_free] at hh
  exact ⟨⟨hh.1.1, hh.1.2.change_alpha_inside⟩, hh.2.1, hh.2.2.1⟩

/-- **The leaves' view is forgettable wherever the reservation's is** (the loan half of
    Forgettable-ReservedLoan). -/
theorem Forgettable.resLoanHalf_m458B (hD : D.WellFormed) {Γ : LftCtx} {Α : LftSet}
    {inside : Bool} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty}
    (hw : (Ty.resLoan α τ_p τ_c β τ_f).WellFormed D Δ)
    (h : Forgettable D Δ Γ Α inside (.resLoan α τ_p τ_c β τ_f)) :
    Forgettable D Δ Γ Α inside (.mutLoan β τ_f) := by
  obtain ⟨-, hside, hf⟩ := h.resLoan_inv_m458B hD hw
  exact Forgettable.mutLoan (β := β) rfl hf hside

/-- **(D2) from any forgettability of the view, `α` dead**: the activated half's kill-step is in
    `kill α = Γ`. -/
theorem Forgettable.resDemote_m458B (hD : D.WellFormed) {Γ : LftCtx} {Α : LftSet}
    {inside : Bool} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty}
    (hw : (Ty.resLoan α τ_p τ_c β τ_f).WellFormed D Δ)
    (h : Forgettable D Δ Γ Α inside (.resLoan α τ_p τ_c β τ_f)) (hd : LftDead Γ α) :
    Subtype D Δ Γ ∅ τ_c τ_p ∧ Forgettable D Δ Γ ∅ true τ_c := by
  obtain ⟨⟨hks, hfc⟩, -, -⟩ := h.resLoan_inv_m458B hD hw
  rw [LftCtx.kill_eq_of_dead hd] at hks
  exact ⟨hks, hfc⟩

/-- **The WRAP-V-RES self-typing from the activated half** (m445C's (K3) shape, with the
    activated half's kill-step as the activation guard): in `kill β`, with `α ≤ β`, the
    reservation is below its future at the empty index (Subtype-ReservedLoan-Activate, then
    MutableLoan-Dead-Left). -/
theorem Subtype.resSelf_m458B {Γ : LftCtx} {α β : Option Lifetime}
    {τ_p τ_c τ_f : Ty} (hks : Subtype D Δ (Γ.killOpt α) ∅ τ_c τ_p)
    (hfc : Forgettable D Δ Γ ∅ true τ_c) (hcf : Compat D τ_c τ_f) (hab : LftLe Γ α β) :
    Subtype D Δ (Γ.killOpt β) ∅ (.resLoan α τ_p τ_c β τ_f) τ_f := by
  have hda : LftDead (Γ.killOpt β) α := LftDead.of_le_kill (hab.kill_mono β)
  have hdb : LftDead (Γ.killOpt β) β :=
    LftDead.of_le_kill ((LftLe.refl : LftLe Γ β β).kill_mono β)
  have hks' : Subtype D Δ ((Γ.killOpt β).killOpt α) ∅ τ_c τ_p := by
    rw [LftCtx.kill_eq_of_dead hda]
    exact hks.mono (Ctx.Le.kill_le hab)
  have hfc' : Forgettable D Δ (Γ.killOpt β) (LftSet.filterLe (Γ.killOpt β) α ∅) true τ_c :=
    (hfc.mono (Ctx.Le.kill_self Γ β)).change_alpha_inside
  have hfg : Forgettable D Δ (Γ.killOpt β) ∅ false (.mutBorrow α τ_p τ_c) :=
    Forgettable.mutBorrow (β := α) rfl hks' hfc'
  exact .trans (SubtypeM.resLoanActivate (α := α) (β := β) rfl rfl (by decide) hda hcf hfg)
    (SubtypeM.mutLoanDeadLeft (α := β) rfl (by decide) hdb .refl)

/-- **The WRAP-V-RES self-typing from any forgettability of the view** (`α ≤ β`). -/
theorem Forgettable.resSelf_m458B (hD : D.WellFormed) {Γ : LftCtx} {Α : LftSet}
    {inside : Bool} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty}
    (hw : (Ty.resLoan α τ_p τ_c β τ_f).WellFormed D Δ)
    (h : Forgettable D Δ Γ Α inside (.resLoan α τ_p τ_c β τ_f))
    (hab : LftLe Γ α β) :
    Subtype D Δ (Γ.killOpt β) ∅ (.resLoan α τ_p τ_c β τ_f) τ_f := by
  obtain ⟨⟨hks, hfc⟩, -, -⟩ := h.resLoan_inv_m458B hD hw
  obtain ⟨hpc, hpf, -⟩ := Ty.WellFormed.resLoan_iff.mp hw
  exact Subtype.resSelf_m458B hks hfc (.trans (.symm hpc) hpf) hab

/-- **The view is forgettable inside from the focused activation** (m445C's (K4)+(K5),
    `BC.SubtypeTF.ResLeftAt_m449B.forgettable` with the raw premises): the activated half from the
    guard and the core premise, the loan half from the future's forgettability inside. -/
theorem Forgettable.resX2_m458B {Γ : LftCtx} {Α Α' : LftSet} {α β : Option Lifetime}
    {τ_p τ_c τ_f e : Ty}
    (hsub : Subtype D Δ Γ (LftSet.filterLe Γ α Α) τ_c e)
    (hg : Forgettable D Δ Γ ∅ false (.mutBorrow none τ_p e))
    (hf : Forgettable D Δ Γ Α' true τ_f) :
    Forgettable D Δ Γ Α' true (.resLoan α τ_p τ_c β τ_f) := by
  have hact : Forgettable D Δ Γ Α true (.mutBorrow α τ_p τ_c) :=
    .subtype (.mutBorrow rfl rfl (LftLe.deadLe (.emptyDead rfl)) .refl hsub)
      (hg.inside_true.mono_alpha (Finset.empty_subset _))
  have hres : Forgettable D Δ Γ Α true (.resLoan α τ_p τ_c β τ_f) :=
    Forgettable.resLoan (α := α) (β := β) rfl hact
      (Forgettable.mutLoan (β := β) rfl (hf.change_alpha_inside) (.inl rfl))
  exact hres.change_alpha_inside

/-- The reservation view is compatible with the leaves' view. -/
theorem Compat.resLoan_mutLoan_m458B {α β : Option Lifetime} {τ_p τ_c τ_f : Ty}
    (hpc : Compat D τ_p τ_c) (hcf : Compat D τ_c τ_f) :
    Compat D (.resLoan α τ_p τ_c β τ_f) (.mutLoan β τ_f) :=
  .resLoan rfl hpc hcf (.symm (.mutLoan rfl (.symm hcf)))

/-- A path below a head that is no mutable borrow crosses one only below the head (m362B's
    private `noMbCons_m362B`, public copy). -/
theorem noMbCons_m458B {σ' σ : Ty} {e : PathElem} {Pm : PathElems}
    (hhead : ∀ (a : Option LftVar) (p c : Ty), σ' ≠ .mutBorrow a p c)
    (hstep : ∀ {Q : PathElems} {x : Ty}, Ty.LoanAtFP σ' (e :: Q) x → Ty.LoanAtFP σ Q x)
    (h : ∀ (R₁' R₂' : PathElems) (a : Option LftVar) (p c : Ty),
      Pm = R₁' ++ .deref :: R₂' → ¬ Ty.LoanAtFP σ R₁' (.mutBorrow a p c)) :
    ∀ (R₁' R₂' : PathElems) (a : Option LftVar) (p c : Ty),
      e :: Pm = R₁' ++ .deref :: R₂' → ¬ Ty.LoanAtFP σ' R₁' (.mutBorrow a p c) := by
  intro R₁' R₂' a p c hP hl
  cases R₁' with
  | nil => exact hhead a p c hl.nil_inv.symm
  | cons e' R₁'' =>
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      exact h R₁'' R₂' a p c hP (hstep hl)

/-- Proof-only (merge m638): the declaration facts of a well-formed set of variants. -/
theorem Ty.WellFormed.variants_decl_m638 {T : String} {τs : List Ty} {V : List (Option (List Ty))}
    (h : (Ty.variants T τs V).WellFormed D Δ) :
    ∃ T_d, D.HasTypeDecl T T_d ∧ T_d.typeVars.length = τs.length ∧
      T_d.constructors.length = V.length ∧
      ∀ n υs, Variants.lookup V n = some υs → (T_d.ctor n).fields.length = υs.length := by
  cases h with
  | variants hv _ hT hlenτ hlenV _ hlenυ _ _ =>
      injection hv with hT' hτ' hV'
      subst hT' hτ' hV'
      exact ⟨_, hT, hlenτ, hlenV, hlenυ⟩
  | lit hv => cases hv
  | var hv => cases hv
  | tuple hv => cases hv
  | adt hv => cases hv
  | cons hv => cases hv
  | box hv => cases hv
  | mutBorrow hv => cases hv
  | shrBorrow hv => cases hv
  | resBorrow hv => cases hv
  | mutLoan hv => cases hv
  | shrLoan hv => cases hv
  | resLoan hv => cases hv
  | bot hv => cases hv
  | symbolic hv => cases hv
  | ifThenElse hv => cases hv
  | fnPtr hv => cases hv

/-- **Replacing a node off any mutable borrow keeps forgettability when the replacement is
    forgettable wherever the replaced node is** (m361I's `BC.Forgettable.replace_m361I`, whose
    replacement is forgettable everywhere, generalized). -/
theorem Forgettable.replaceG_m458B (hD : D.WellFormed) {Γ : LftCtx} {u w : Ty}
    (hw : ∀ (Α : LftSet) (ins : Bool), Forgettable D Δ Γ Α ins u → Forgettable D Δ Γ Α ins w) :
    ∀ {σ σ' : Ty} {R : PathElems}, Ty.LoanReplaceFP σ R u w σ' → σ.WellFormed D Δ →
      (∀ (R₁ R₂ : PathElems) (a : Option LftVar) (p c : Ty), R = R₁ ++ .deref :: R₂ →
        ¬ Ty.LoanAtFP σ R₁ (.mutBorrow a p c)) →
      ∀ {Α : LftSet} {ins : Bool}, Forgettable D Δ Γ Α ins σ → Forgettable D Δ Γ Α ins σ' := by
  intro σ σ' R hr
  induction hr with
  | nil => intro _ _ Α ins hF; exact hw Α ins hF
  | box _ ih =>
      intro hwf hnm Α ins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      exact .box rfl (ih hw (Ty.WellFormed.box_iff.mp hwf) (fun R₁ R₂ a p c hR h =>
        hnm (.deref :: R₁) R₂ a p c (by simp [hR]) (.box h)) hh)
  | @tuple τs i τ τ' u w P hget _ ih =>
      intro hwf hnm Α ins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      refine .tuple rfl fun j hj => ?_
      have hj' : j < τs.length := by simpa using hj
      by_cases hji : j = i
      · subst hji
        simp only [List.getElem_set_self]
        have hmem : τ ∈ τs := List.mem_of_getElem? hget
        exact ih hw (Ty.WellFormed.tuple_iff.mp hwf _ hmem) (fun R₁ R₂ a p c hR h =>
          hnm (.field j :: R₁) R₂ a p c (by simp [hR]) (.tuple hget h)) (hh _ hmem)
      · simp only [List.getElem_set_ne (Ne.symm hji)]
        exact hh _ (List.getElem_mem hj')
  | @cons T n τs υs k υ υ' u w P hget _ ih =>
      intro hwf hnm Α ins hF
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
        exact ih hw (hυwf _ hmem) (fun R₁ R₂ a p c hR h =>
          hnm (.field j :: R₁) R₂ a p c (by simp [hR]) (.cons hget h)) (hh _ hmem)
      · simp only [List.getElem_set_ne (Ne.symm hjk)]
        exact hh _ (List.getElem_mem hj')
  | @variants T τs V n υs k υ υ' u w P hl hget _ ih =>
      intro hwf hnm Α ins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      have hυwf := (Ty.WellFormed.variants_inv hwf).2
      have hnV : n < V.length := Variants.lt_length_of_lookup hl
      obtain ⟨hkυ, hυeq⟩ := List.getElem?_eq_some_iff.mp hget
      have hυ : Forgettable D Δ Γ Α ins υ' :=
        ih hw (hυeq ▸ hυwf n υs hl k hkυ) (fun R₁ R₂ a p c hR h =>
          hnm (.field n :: .field k :: R₁) R₂ a p c (by simp [hR]) (.variants hl hget h))
          (hh υs (Variants.lookup_mem hl) υ (List.mem_of_getElem? hget))
      obtain ⟨T_d, hT, hlenτ, hlenV, hlenυ⟩ := Ty.WellFormed.variants_decl_m638 hwf
      refine .variants rfl hT hlenτ (by rw [List.length_set]; exact hlenV.symm)
        (fun m ws hm => ?_) (fun m ws hm j hj => ?_)
      · by_cases hmn : m = n
        · subst hmn
          rw [Variants.lookup_set_self hnV, Option.some.injEq] at hm
          subst hm
          rw [List.length_set]
          exact (hlenυ m υs hl).symm
        · rw [Variants.lookup_set_ne hmn] at hm
          exact (hlenυ m ws hm).symm
      · by_cases hmn : m = n
        · subst hmn
          rw [Variants.lookup_set_self hnV, Option.some.injEq] at hm
          subst hm
          have hj' : j < υs.length := by simpa using hj
          by_cases hjk : j = k
          · subst hjk
            simp only [List.getElem_set_self]
            exact hυ
          · simp only [List.getElem_set_ne (Ne.symm hjk)]
            exact hh υs (Variants.lookup_mem hl) _ (List.getElem_mem hj')
        · rw [Variants.lookup_set_ne hmn] at hm
          exact hh ws (Variants.lookup_mem hm) _ (List.getElem_mem hj)
  | mutBorrow _ _ =>
      intro _ hnm
      exact absurd .nil (hnm [] _ _ _ _ rfl)
  | @mutLoan α τ τ' u w P _ ih =>
      intro hwf hnm Α ins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      have hc := Ty.WellFormed.mutLoan_iff.mp hwf
      exact .mutLoan (β := LftVar.toFree? α)
        (by simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_toFree?_of_closed hc.2])
        (ih hw hc.1 (fun R₁ R₂ a p c hR h => hnm (.loan :: R₁) R₂ a p c (by simp [hR])
          (.mutLoan h)) hh.2.1) hh.1
  | @shrLoan α τ τ' u w P _ ih =>
      intro hwf hnm Α ins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      have hc := Ty.WellFormed.shrLoan_iff.mp hwf
      exact .shrLoan (β := LftVar.toFree? α)
        (by simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_toFree?_of_closed hc.2])
        (ih hw hc.1 (fun R₁ R₂ a p c hR h => hnm (.loan :: R₁) R₂ a p c (by simp [hR])
          (.shrLoan h)) (by
            have e : Α ∪ {LftVar.toFree? α} = insert (LftVar.toFree? α) Α := by
              ext x; simp [or_comm]
            rw [e]; exact hh.2.1)) hh.1
  | ite0 _ ih =>
      intro hwf hnm Α ins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      exact .ifThenElse rfl (ih hw (Ty.WellFormed.ifThenElse_iff.mp hwf).2.1
        (fun R₁ R₂ a p c hR h => hnm (.field 0 :: R₁) R₂ a p c (by simp [hR]) (.ite0 h)) hh.1) hh.2
  | ite1 _ ih =>
      intro hwf hnm Α ins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      exact .ifThenElse rfl hh.1 (ih hw (Ty.WellFormed.ifThenElse_iff.mp hwf).2.2
        (fun R₁ R₂ a p c hR h => hnm (.field 1 :: R₁) R₂ a p c (by simp [hR]) (.ite1 h)) hh.2)

end BorrowCheck.BC

end
