/-
  BorrowCheck.LLBCA.Proofs.ExtSubtyping.Erase — extended subtyping without hide nor reveal
  is plain subtyping.

  In an extended lifetime context `⟨Γ₀, ∅, ∅, Y⟩`, no rule can fold or unfold a
  constructor with existential lifetimes (ExtSubtype-Cons-Adt, ExtSubtype-Adt-Struct and
  ExtForgettable-Cons-Exists bind lifetimes of `Γ.hide` / `Γ.reveal`), every split
  and every derived context (`seal`, `kill`, `extend`, `freshBelow`) keeps
  `hide = reveal = ∅`, and the remaining extended rules are the plain rules of
  `doc/BC/06-subtyping.typ` with extra `no_forbidden` premises. Erasing these premises
  gives a plain derivation in `Γ₀` (`LLBCA.ExtSubtype.erase`, `LLBCA.ExtForgettable.erase`).

  The premises of ExtSubtype-Trans and ExtSubtype-FnPtr are in sealed contexts, which
  is why their cases need no hypothesis on the enclosing context. Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.Mode
public import BorrowCheck.BC.Proofs.Equivariance

@[expose] public section

namespace BorrowCheck.BC

variable {μ : LLBCA.ExtMode}

/-! ### Splits of a context without hide nor reveal -/

theorem ExtLftCtx.Split.ctx_eq {Γ : ExtLftCtx} {Γs : List ExtLftCtx} (h : Γ.Split Γs)
    (i : Nat) (hi : i < Γs.length) : Γs[i].ctx = Γ.ctx :=
  h.1 ⟨i, hi⟩

theorem ExtLftCtx.Split.hide_eq_empty {Γ : ExtLftCtx} {Γs : List ExtLftCtx} (h : Γ.Split Γs)
    (hH : Γ.hide = ∅) (i : Nat) (hi : i < Γs.length) : Γs[i].hide = ∅ := by
  have hsub := h.2.1
  rw [hH] at hsub
  exact Finset.subset_empty.mp (fun x hx => hsub (Finset.mem_biUnion.mpr
    ⟨⟨i, hi⟩, Finset.mem_univ _, hx⟩))

theorem ExtLftCtx.Split.reveal_eq_empty {Γ : ExtLftCtx} {Γs : List ExtLftCtx}
    (h : Γ.Split Γs) (hR : Γ.reveal = ∅) (i : Nat) (hi : i < Γs.length) :
    Γs[i].reveal = ∅ := by
  have hsub := h.2.2.1
  rw [hR] at hsub
  exact Finset.subset_empty.mp (fun x hx => hsub (Finset.mem_biUnion.mpr
    ⟨⟨i, hi⟩, Finset.mem_univ _, hx⟩))

private theorem LftCtx.extend_nil_nil' (Γ : LftCtx) : Γ.extend [] [] = Γ := by
  cases Γ
  simp [LftCtx.extend, LftCtx.killSet]

private theorem fieldTypes_length (T_d : TypeDecl) (n : Nat) (αs : List (Option Lifetime))
    (τs : List Value) (γs : List (Option Lifetime)) :
    (T_d.fieldTypes n αs τs γs).length = (T_d.ctor n).fields.length := by
  simp [TypeDecl.fieldTypes, Constructor.types]

theorem List.eq_nil_of_toFinset_subset_empty {l : List Lifetime}
    (h : l.toFinset ⊆ ∅) : l = [] :=
  by simpa using Finset.subset_empty.mp h

/-! ### Erasure -/

mutual

/-- **Erasure.** Extended subtyping in a context with `hide = reveal = ∅` is plain
    subtyping in its lifetime context. -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtype.erase
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : SubtypeMode} {τ τ' : Value} (h : LLBCA.ExtSubtype μ D Δ Γ Α m τ τ')
    (hH : Γ.hide = ∅) (hR : Γ.reveal = ∅) : SubtypeM D Δ Γ.ctx Α m τ τ' := by
  match h with
  | .refl h₀ h₁ _ => exact .refl (h₀.trans h₁.symm)
  | .literalValue h₀ h₁ => exact .literalValue h₀ h₁
  | .transRule h₀ h₁ => exact .transRule (h₀.erase rfl rfl) (h₁.erase rfl rfl)
  | .mutBorrow h₀ h₁ hle _ hp hc =>
      have hc' := hc.erase (LLBCA.ExtMode.sealIfDead_hide hH) (LLBCA.ExtMode.sealIfDead_reveal hR)
      rw [LLBCA.ExtMode.sealIfDead_ctx] at hc'
      exact .mutBorrow h₀ h₁ hle (hp.erase rfl rfl) hc'
  | .shrBorrow h₀ h₁ hle _ hs => exact .shrBorrow h₀ h₁ hle (hs.erase rfl rfl)
  | .mutLoan h₀ h₁ hle _ hs => exact .mutLoan h₀ h₁ hle (hs.erase rfl rfl)
  | .resBorrow h₀ h₁ ha hb _ hp hf =>
      exact .resBorrow h₀ h₁ ha hb (hp.erase rfl rfl) (hf.erase rfl rfl)
  | .resBorrowActivate h₀ h₁ hm hd _ => exact .resBorrowActivate h₀ h₁ hm hd
  | .resBorrowRight h₀ h₁ _ => exact .resBorrowRight h₀ h₁
  | .resLoan h₀ h₁ ha hb _ hp hc hf =>
      have hc' := hc.erase (LLBCA.ExtMode.sealIfDead_hide hH) (LLBCA.ExtMode.sealIfDead_reveal hR)
      rw [LLBCA.ExtMode.sealIfDead_ctx] at hc'
      exact .resLoan h₀ h₁ ha hb (hp.erase rfl rfl) hc' (hf.erase rfl rfl)
  | .resLoanActivate h₀ h₁ hm hd hle _ hcf hfg hf =>
      exact .transRule (.resLoanActivate h₀ rfl hm hd hcf (hfg.erase hH hR))
        (.mutLoan rfl h₁ hle (hf.erase rfl rfl))
  | .resLoanDeadRight h₀ h₁ hm hd _ _ _ hpc hcf => exact .resLoanDeadRight h₀ h₁ hm hd hpc hcf
  | .shrLoan h₀ h₁ hle _ hs => exact .shrLoan h₀ h₁ hle (hs.erase rfl rfl)
  | .shrLoanSubsumed h₀ h₁ hm hβ hle _ hs =>
      exact .shrLoanSubsumed h₀ h₁ hm hβ hle (hs.erase rfl rfl)
  | .box h₀ h₁ hs => exact .box h₀ h₁ (hs.erase hH hR)
  | .bot h₀ h₁ hf hc hm => exact .bot h₀ h₁ (hf.erase hH hR) hc hm
  | .mutLoanDeadLeft h₀ h₁ hm hd hs => exact .mutLoanDeadLeft h₀ h₁ hm hd (hs.erase hH hR)
  | .shrLoanDeadLeft h₀ h₁ hm hd hs => exact .shrLoanDeadLeft h₀ h₁ hm hd (hs.erase rfl rfl)
  | .mutLoanRight h₀ h₁ hm _ hs hf =>
      exact .mutLoanRight h₀ h₁ hm (hs.erase (by simp [ExtLftCtx.kill, ExtLftCtx.seal])
        (by simp [ExtLftCtx.kill, ExtLftCtx.seal])) (hf.erase hH hR)
  | .mutLoanSame h₀ h₁ _ hs => exact .mutLoanSame h₀ h₁ (hs.erase rfl rfl)
  | .shrLoanRight h₀ h₁ _ hs => exact .shrLoanRight h₀ h₁ (hs.erase rfl rfl)
  | .tuple h₀ h₁ hlen hsplit hlenΓ hall =>
      refine .tuple h₀ h₁ hlen fun i hi => ?_
      have hiΓ : i < _ := hlenΓ ▸ hi
      rw [← hsplit.ctx_eq i hiΓ]
      exact (hall i hi).erase (hsplit.hide_eq_empty hH i hiΓ) (hsplit.reveal_eq_empty hR i hiΓ)
  | .adt h₀ h₁ hd hlenα hlenτ hα _ _ hτ =>
      exact .adt h₀ h₁ hd hlenα hα hlenτ fun j hj => (hτ j hj).erase rfl rfl
  | .cons h₀ h₁ hlenτ hc hlenυ hsplit hlenΓ hall =>
      refine .cons h₀ h₁ hlenτ hc hlenυ fun k hk => ?_
      have hkΓ : k < _ := hlenΓ ▸ hk
      rw [← hsplit.ctx_eq k hkΓ]
      exact (hall k hk).erase (hsplit.hide_eq_empty hH k hkΓ) (hsplit.reveal_eq_empty hR k hkΓ)
  | .consAdt h₀ h₁ hd hlenα hlenτ hc hn hlenγ hγ _ _ _ hτf hlenυ hsplit hlenΓ hall =>
      have hnil := List.eq_nil_of_toFinset_subset_empty (hH ▸ hγ)
      have hlenγ' := hlenγ
      rw [hnil] at hlenγ'
      have hex := List.eq_nil_of_length_eq_zero hlenγ'.symm
      have hτf' := hτf
      rw [hnil] at hτf'
      have hlenf := hτf ▸ fieldTypes_length _ _ _ _ _
      refine .consAdt h₀ h₁ hd hlenα hlenτ hc hn hex hτf' (by omega) fun k hk => ?_
      have hkΓ : k < _ := hlenΓ ▸ hk
      have hc' : _ = Γ.ctx := hsplit.ctx_eq k hkΓ
      rw [← hc']
      exact (hall k hk (by omega)).erase
        (hsplit.hide_eq_empty (by simp [ExtLftCtx.withHide, hH]) k hkΓ)
        (hsplit.reveal_eq_empty hR k hkΓ)
  | .adtStruct h₀ h₁ hd hlenα hone hlenτ hc hlenγ hγ _ _ _ hτf hlenυ hsplit hlenΓ hall =>
      have hnil := List.eq_nil_of_toFinset_subset_empty (hR ▸ hγ)
      have hlenγ' := hlenγ
      rw [hnil] at hlenγ'
      have hex := List.eq_nil_of_length_eq_zero hlenγ'.symm
      have hτf' := hτf
      rw [hnil] at hτf'
      have hlenf := hτf ▸ fieldTypes_length _ 0 _ _ _
      refine .adtStruct h₀ h₁ hd hlenα hone hex hlenτ hc hτf' (by omega) fun k hk => ?_
      have hc' : _ = Γ.ctx := hsplit.ctx_eq k (by omega)
      rw [← hc']
      exact (hall k (by omega) hk).erase (hsplit.hide_eq_empty hH k (by omega))
        (hsplit.reveal_eq_empty (by simp [ExtLftCtx.withReveal, hR]) k (by omega))
  | .fnPtr _ _ hγ hΓ₁ hv₀ hv₁ hlen hfr hC' hΓ₂ hδ hΓ₃ hιlen hιlive hC hsat hargs hret =>
      have hsub : ∀ (Θ : ExtLftCtx) (X : Finset Lifetime), Θ.ctx.lifetimes ∪ X ⊆ Θ.lifetimes ∪ X :=
        fun Θ X => Finset.union_subset_union_left Finset.subset_union_left
      have hsub' : ∀ (Θ : ExtLftCtx) (X Y : Finset Lifetime),
          Θ.ctx.lifetimes ∪ X ∪ Y ⊆ Θ.lifetimes ∪ X ∪ Y :=
        fun Θ X Y => Finset.union_subset_union_left (hsub Θ X)
      have hH₃ : _ := hΓ₃ ▸ hΓ₂ ▸ hΓ₁ ▸
        (show ((((Γ.seal.freshBelow _).extend _ _).freshBelow _).hide = ∅) by
          simp [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal])
      have hR₃ : _ := hΓ₃ ▸ hΓ₂ ▸ hΓ₁ ▸
        (show ((((Γ.seal.freshBelow _).extend _ _).freshBelow _).reveal = ∅) by
          simp [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal])
      exact .fnPtr (fun hm => hγ (hsub' Γ _ _ hm)) (by rw [hΓ₁]; rfl) hv₀ hv₁ hlen
        (hfr.mono (hsub' _ _ _)) hC' (by rw [hΓ₂]; rfl) (fun hm => hδ (hsub' _ _ _ hm))
        (by rw [hΓ₃]; rfl) hιlen hιlive hC hsat
        (fun k hk => (hargs k hk).erase hH₃ hR₃) (hret.erase hH₃ hR₃)
  | .symbolicElim h₀ h₁ hm => exact .symbolicElim h₀ h₁ hm
  | .symbolicSubtype h₀ h₁ hm hs => exact .symbolicSubtype h₀ h₁ hm (hs.erase hH hR)
  | .ifThenElse h₀ h₁ hs₀ hs₁ => exact .ifThenElse h₀ h₁ (hs₀.erase hH hR) (hs₁.erase hH hR)
  | .sharedShrLoanLeft hm h₀ h₁ hs => exact .sharedShrLoanLeft hm h₀ h₁ (hs.erase rfl rfl)
  | .sharedBot hm h₀ h₁ hc => exact .sharedBot hm h₀ h₁ hc
  | .sharedMutLoanRight hm h₀ h₁ _ hs =>
      exact .sharedMutLoanRight hm h₀ h₁ (hs.erase (by simp [ExtLftCtx.kill, ExtLftCtx.seal])
        (by simp [ExtLftCtx.kill, ExtLftCtx.seal]))
  | .sharedResLoan hm h₀ h₁ ha hb _ hpc hc hf =>
      have hc' := hc.erase (LLBCA.ExtMode.sealIfDead_hide hH) (LLBCA.ExtMode.sealIfDead_reveal hR)
      rw [LLBCA.ExtMode.sealIfDead_ctx] at hc'
      exact .sharedResLoan hm h₀ h₁ ha hb hpc hc' (hf.erase rfl rfl)
  | .sharedResLoanActivate hm h₀ h₁ hd _ hpc hcf =>
      exact .sharedResLoanActivate hm h₀ h₁ hd hpc hcf

/-- Erasure of the variance-indexed judgement. -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtypeV.erase
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {m : SubtypeMode}
    {p : Variance} {τ τ' : Value} (h : LLBCA.ExtSubtypeV μ D Δ Γ m p τ τ')
    (hH : Γ.hide = ∅) (hR : Γ.reveal = ∅) : SubtypeMV D Δ Γ.ctx m p τ τ' := by
  match h with
  | .covariant hs => exact .covariant (hs.erase hH hR)
  | .contravariant hs => exact .contravariant (hs.erase hH hR)
  | .invariant hs hs' => exact .invariant (hs.erase hH hR) (hs'.erase hH hR)

/-- **Erasure** of extended forgettability. -/
theorem _root_.BorrowCheck.LLBCA.ExtForgettable.erase {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {α : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
    (h : LLBCA.ExtForgettable μ D Δ Γ α Α inside τ)
    (hH : Γ.hide = ∅) (hR : Γ.reveal = ∅) : Forgettable D Δ Γ.ctx Α inside τ := by
  match h with
  | .subtype hsplit hs hf =>
      have h₁ := hsplit.ctx_eq 0 (by simp)
      have h₂ := hsplit.ctx_eq 1 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h₁ h₂
      refine .subtype (h₁ ▸ hs.erase (hsplit.hide_eq_empty hH 0 (by simp))
        (hsplit.reveal_eq_empty hR 0 (by simp))) ?_
      exact h₂ ▸ hf.erase (hsplit.hide_eq_empty hH 1 (by simp))
        (hsplit.reveal_eq_empty hR 1 (by simp))
  | .var hv ht => exact .var hv ht
  | .box hv hf => exact .box hv (hf.erase hH hR)
  | .lit hv => exact .lit hv
  | .shrBorrow hv _ => exact .shrBorrow hv
  | .bot hv => exact .bot hv
  | .fnPtr hv _ => exact .fnPtr hv
  | .tuple hv hsplit hlenΓ hall =>
      refine .tuple hv fun i hi => ?_
      have hiΓ : i < _ := hlenΓ ▸ hi
      rw [← hsplit.ctx_eq i hiΓ]
      exact (hall i hi).erase (hsplit.hide_eq_empty hH i hiΓ) (hsplit.reveal_eq_empty hR i hiΓ)
  | .mutLoan hv _ hf hside => exact .mutLoan hv (hf.erase rfl rfl) hside
  | .shrLoan hv _ hf hside =>
      refine .shrLoan hv (hf.erase rfl rfl) ?_
      rcases hside with hin | hd | ⟨γ, hγ, _, hle⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl hd)
      · exact Or.inr (Or.inr ⟨γ, hγ, hle⟩)
  | .mutBorrow hv _ _ hs hf =>
      have hs' := hs.erase (LLBCA.ExtMode.sealIfDead_hide (by simp [ExtLftCtx.kill, hH]))
        (LLBCA.ExtMode.sealIfDead_reveal rfl)
      rw [LLBCA.ExtMode.sealIfDead_ctx] at hs'
      have hf' := hf.erase (LLBCA.ExtMode.sealIfDead_hide hH) (LLBCA.ExtMode.sealIfDead_reveal hR)
      rw [LLBCA.ExtMode.sealIfDead_ctx] at hf'
      exact .mutBorrow hv hs' hf'
  | .resBorrow hv hf => exact .resBorrow hv (hf.erase hH hR)
  | .resLoan hv hb hl => exact .resLoan hv (hb.erase hH hR) (hl.erase hH hR)
  | .adt hv hd hlenα hlenτ _ _ hlft hsel =>
      exact .adt hv hd hlenα hlenτ hlft fun j hj hfj => (hsel j hj hfj).erase rfl rfl
  | .cons hv hd hlenτ hn hlenυ hsplit hlenΓ hall =>
      refine .cons hv hd hlenτ hn hlenυ fun k hk => ?_
      have hkΓ : k < _ := hlenΓ ▸ hk
      rw [← hsplit.ctx_eq k hkΓ]
      exact (hall k hk).erase (hsplit.hide_eq_empty hH k hkΓ) (hsplit.reveal_eq_empty hR k hkΓ)
  | .consExists hv hd hlenτ hn hlenυ hlenγ hγ _ hΓ' hsplit hlenΓ hall =>
      have hnil := List.eq_nil_of_toFinset_subset_empty (hH ▸ hγ)
      subst hnil hΓ'
      have hctx : ((Γ.withHide (Γ.hide \ ([] : List Lifetime).toFinset)).extendC
          (LftOptConstraint.leEach α [])).ctx = Γ.ctx :=
        LftCtx.extend_nil_nil' Γ.ctx
      have hH' : ((Γ.withHide (Γ.hide \ ([] : List Lifetime).toFinset)).extendC
          (LftOptConstraint.leEach α [])).hide = ∅ := by
        simp [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.withHide, hH]
      have hR' : ((Γ.withHide (Γ.hide \ ([] : List Lifetime).toFinset)).extendC
          (LftOptConstraint.leEach α [])).reveal = ∅ := by
        simp [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.withHide, hR]
      refine .cons hv hd hlenτ hn hlenυ fun k hk => ?_
      have hkΓ : k < _ := hlenΓ ▸ hk
      rw [← hctx, ← hsplit.ctx_eq k hkΓ]
      exact (hall k hk).erase (hsplit.hide_eq_empty hH' k hkΓ) (hsplit.reveal_eq_empty hR' k hkΓ)
  | .struct hv hd hlenα hlenτ hone hex _ _ hτf hsplit hlenΓ hall =>
      have hlenf := congrArg List.length hτf
      rw [fieldTypes_length] at hlenf
      refine .struct hv hd hlenα hlenτ hone hex hτf fun k hk => ?_
      have hc' : _ = Γ.ctx := hsplit.ctx_eq k (by omega)
      rw [← hc']
      exact (hall k (by omega) hk).erase (hsplit.hide_eq_empty hH k (by omega))
        (hsplit.reveal_eq_empty hR k (by omega))
  | .symbolic hv => exact .symbolic hv
  | .ifThenElse hv h₀ h₁ => exact .ifThenElse hv (h₀.erase hH hR) (h₁.erase hH hR)

end

/-- **Erasure of extended environment subtyping.** In a context without hide nor reveal,
    extended environment subtyping is environment subtyping in its lifetime context. -/
theorem ExtEnvSubtype.erase {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {Γ : ExtLftCtx} {Ω Ω' : Env}, ExtEnvSubtype D Δ Γ Ω Ω' → Γ.hide = ∅ →
      Γ.reveal = ∅ → EnvSubtype D Δ Γ.ctx Ω Ω'
  | _, ⟨[]⟩, ⟨[]⟩, _, _, _ => List.Forall₂.nil
  | _, ⟨[]⟩, ⟨_ :: _⟩, h, _, _ => by simp [ExtEnvSubtype] at h
  | _, ⟨_ :: _⟩, ⟨[]⟩, h, _, _ => by simp [ExtEnvSubtype] at h
  | Γ, ⟨(_, _) :: Ω⟩, ⟨(_, _) :: Ω'⟩, h, hH, hR => by
      simp only [ExtEnvSubtype] at h
      obtain ⟨hx, Γ₁, Γ₂, hsplit, hτ, hrest⟩ := h
      have h₁ : Γ₁.ctx = Γ.ctx := hsplit.ctx_eq 0 (by simp)
      have h₂ : Γ₂.ctx = Γ.ctx := hsplit.ctx_eq 1 (by simp)
      have hτ' := hτ.toStrict.erase (hsplit.hide_eq_empty hH 0 (by simp))
        (hsplit.reveal_eq_empty hR 0 (by simp))
      have hrest' := ExtEnvSubtype.erase (Ω := ⟨Ω⟩) (Ω' := ⟨Ω'⟩) hrest
        (hsplit.hide_eq_empty hH 1 (by simp)) (hsplit.reveal_eq_empty hR 1 (by simp))
      rw [h₁] at hτ'
      rw [h₂] at hrest'
      exact List.Forall₂.cons ⟨hx, hτ'⟩ hrest'


/-! ### Embedding: plain subtyping is extended subtyping without hide, reveal nor
consumed lifetimes -/

namespace ExtLftCtx

theorem ext_seal (Γ : LftCtx) : (ext Γ).seal = ext Γ := by
  simp [ExtLftCtx.seal, ext, forbidden, ExtLftCtx.exists]

theorem ext_kill (Γ : LftCtx) (α : Option Lifetime) : (ext Γ).kill α = ext (Γ.kill α) := by
  simp [kill, ext]

theorem ext_sealIfDead (μ : LLBCA.ExtMode) (Γ : LftCtx) (α β : Option Lifetime) :
    μ.sealIfDead (ext Γ) α β = ext Γ := by
  rcases μ.sealIfDead_eq_or (ext Γ) α β with h | h
  · exact h
  · rw [h, ext_seal]

theorem ext_extend (Γ : LftCtx) (βs : List Lifetime) (C : List LftOptConstraint) :
    (ext Γ).extend βs C = ext (Γ.extend βs C) := by
  simp [ExtLftCtx.extend, ext]

theorem ext_lifetimes (Γ : LftCtx) : (ext Γ).lifetimes = Γ.lifetimes := by
  simp [ExtLftCtx.lifetimes, ext]

theorem ext_noForbidden (Γ : LftCtx) (τ : Value) : (ext Γ).NoForbidden τ := by
  simp [NoForbidden, forbidden, ExtLftCtx.exists, ext]

theorem ext_notForbidden (Γ : LftCtx) (α : Option Lifetime) : (ext Γ).NotForbidden α := by
  intro a _
  simp [forbidden, ExtLftCtx.exists, ext]

theorem ext_forgetKill (Γ : LftCtx) (β : Option Lifetime) :
    (⟨((ext Γ).kill β).ctx, ((ext Γ).kill β).hide, ∅, (ext Γ).consumed ∪ (ext Γ).reveal⟩ :
      ExtLftCtx) = ext (Γ.kill β) := by
  simp [kill, ext]

/-- A context without hide, reveal nor consumed lifetimes splits into copies of
    itself. -/
theorem split_replicate_ext (Θ : ExtLftCtx) (hH : Θ.hide = ∅) (hR : Θ.reveal = ∅)
    (hY : Θ.consumed = ∅) (n : Nat) : Θ.Split (List.replicate n (ext Θ.ctx)) := by
  have hrep : ∀ k : Fin (List.replicate n (ext Θ.ctx)).length,
      (List.replicate n (ext Θ.ctx))[k] = ext Θ.ctx :=
    fun k => List.eq_of_mem_replicate (List.getElem_mem k.isLt)
  refine ⟨fun k => by rw [hrep]; rfl, fun x hx => ?_, fun x hx => ?_, fun k j _ => by
      rw [hrep, hrep]; simp [ext, ExtLftCtx.exists],
    fun k => by rw [hrep]; simp [ext, ExtLftCtx.exists, hH, hR, hY]⟩
  · simp [ext] at hx
  · simp [ext] at hx

end ExtLftCtx

open ExtLftCtx in
mutual

/-- **Embedding.** Plain subtyping in `Γ` is extended subtyping in `ext(Γ)`. -/
theorem SubtypeM.toExt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {m : SubtypeMode} {τ τ' : Value} (h : SubtypeM D Δ Γ Α m τ τ') :
    LLBCA.ExtSubtype μ D Δ (ext Γ) Α m τ τ' := by
  match h with
  | .refl h₀ => exact .refl h₀ rfl (ext_noForbidden _ _)
  | .transRule h₀ h₁ =>
      have h₀' := h₀.toExt
      have h₁' := h₁.toExt
      rw [← ext_seal] at h₀' h₁'
      exact .transRule h₀' h₁'
  | .literalValue h₀ h₁ => exact .literalValue h₀ h₁
  | .mutBorrow h₀ h₁ hle hp hc =>
      refine .mutBorrow h₀ h₁ hle ⟨ext_notForbidden _ _, ext_notForbidden _ _⟩ ?_ ?_
      · rw [ext_seal]; exact hp.toExt
      · rw [ext_sealIfDead]; exact hc.toExt
  | .shrBorrow h₀ h₁ hle hs =>
      refine .shrBorrow h₀ h₁ hle ⟨ext_notForbidden _ _, ext_notForbidden _ _⟩ ?_
      rw [ext_seal]; exact hs.toExt
  | .mutLoan h₀ h₁ hle hs =>
      refine .mutLoan h₀ h₁ hle ⟨ext_notForbidden _ _, ext_notForbidden _ _⟩ ?_
      rw [ext_seal]; exact hs.toExt
  | .shrLoan h₀ h₁ hle hs =>
      refine .shrLoan h₀ h₁ hle ⟨ext_notForbidden _ _, ext_notForbidden _ _⟩ ?_
      rw [ext_seal]; exact hs.toExt
  | .resBorrow h₀ h₁ ha hb hp hf =>
      refine .resBorrow h₀ h₁ ha hb ⟨ext_notForbidden _ _, ext_notForbidden _ _,
        ext_notForbidden _ _, ext_notForbidden _ _⟩ ?_ ?_
      · rw [ext_seal]; exact hp.toExt
      · rw [ext_seal]; exact hf.toExt
  | .resBorrowActivate h₀ h₁ hm hd =>
      exact .resBorrowActivate h₀ h₁ hm hd (ext_notForbidden _ _)
  | .resBorrowRight h₀ h₁ =>
      exact .resBorrowRight h₀ h₁ ⟨ext_notForbidden _ _, ext_notForbidden _ _⟩
  | .resLoan h₀ h₁ ha hb hp hc hf =>
      refine .resLoan h₀ h₁ ha hb ⟨ext_notForbidden _ _, ext_notForbidden _ _,
        ext_notForbidden _ _, ext_notForbidden _ _⟩ ?_ ?_ ?_
      · rw [ext_seal]; exact hp.toExt
      · rw [ext_sealIfDead]; exact hc.toExt
      · rw [ext_seal]; exact hf.toExt
  | .resLoanActivate h₀ h₁ hm hd hcf hfg =>
      refine .resLoanActivate h₀ h₁ hm hd (.refl rfl)
        ⟨ext_notForbidden _ _, ext_notForbidden _ _⟩ hcf (hfg.toExt none) ?_
      rw [ext_seal]; exact .refl rfl rfl (ext_noForbidden _ _)
  | .resLoanDeadRight h₀ h₁ hm hd hpc hcf =>
      exact .resLoanDeadRight h₀ h₁ hm hd (ext_notForbidden _ _) (ext_noForbidden _ _)
        (ext_noForbidden _ _) hpc hcf
  | .shrLoanSubsumed h₀ h₁ hm hβ hle hs =>
      refine .shrLoanSubsumed h₀ h₁ hm hβ hle ⟨ext_notForbidden _ _, ext_notForbidden _ _⟩ ?_
      rw [ext_seal]; exact hs.toExt
  | .box h₀ h₁ hs => exact .box h₀ h₁ hs.toExt
  | .tuple h₀ h₁ hlen hall =>
      refine .tuple h₀ h₁ hlen (split_replicate_ext (ext Γ) rfl rfl rfl _)
        (List.length_replicate ..) fun i hi => ?_
      rw [List.getElem_replicate]
      exact (hall i hi).toExt
  | .bot h₀ h₁ hf hc hm => exact .bot h₀ h₁ (hf.toExt none) hc hm
  | .mutLoanDeadLeft h₀ h₁ hm hd hs => exact .mutLoanDeadLeft h₀ h₁ hm hd hs.toExt
  | .shrLoanDeadLeft h₀ h₁ hm hd hs =>
      refine .shrLoanDeadLeft h₀ h₁ hm hd ?_
      rw [ext_seal]; exact hs.toExt
  | .mutLoanRight h₀ h₁ hm hs hf =>
      refine .mutLoanRight h₀ h₁ hm (ext_notForbidden _ _) ?_ (hf.toExt none)
      rw [ext_seal, ext_kill]; exact hs.toExt
  | .mutLoanSame h₀ h₁ hs =>
      refine .mutLoanSame h₀ h₁ (ext_notForbidden _ _) ?_
      rw [ext_seal]; exact hs.toExt
  | .shrLoanRight h₀ h₁ hs =>
      refine .shrLoanRight h₀ h₁ (ext_notForbidden _ _) ?_
      rw [ext_seal]; exact hs.toExt
  | .adt h₀ h₁ hd hlenα hα hlenτ hτ =>
      refine .adt h₀ h₁ hd hlenα hlenτ hα
        (fun _ _ => ⟨ext_notForbidden _ _, ext_notForbidden _ _⟩)
        (fun _ _ => ⟨ext_noForbidden _ _, ext_noForbidden _ _⟩) fun j hj => ?_
      rw [ext_seal]; exact (hτ j hj).toExt
  | .cons h₀ h₁ hlenτ hc hlenυ hall =>
      refine .cons h₀ h₁ hlenτ hc hlenυ (split_replicate_ext (ext Γ) rfl rfl rfl _)
        (List.length_replicate ..) fun k hk => ?_
      rw [List.getElem_replicate]
      exact (hall k hk).toExt
  | .consAdt h₀ h₁ hd hlenα hlenτ hc hn hex hτf hlenυ hall =>
      have hlenf := congrArg List.length hτf
      rw [fieldTypes_length] at hlenf
      refine .consAdt (γs := []) h₀ h₁ hd hlenα hlenτ hc hn (by simp [hex]) (by simp)
        List.nodup_nil (fun _ _ => ext_notForbidden _ _) (fun _ _ => ext_noForbidden _ _) hτf
        (by omega)
        (split_replicate_ext ((ext Γ).withHide ((ext Γ).hide \ ([] : List Lifetime).toFinset))
          (by simp [withHide, ext]) rfl rfl _)
        (List.length_replicate ..) fun k hk _ => ?_
      rw [List.getElem_replicate]
      exact (hall k hk).toExt
  | .adtStruct h₀ h₁ hd hlenα hone hex hlenτ hc hτf hlenυ hall =>
      have hlenf := congrArg List.length hτf
      rw [fieldTypes_length] at hlenf
      refine .adtStruct (γs := []) h₀ h₁ hd hlenα hone hlenτ hc (by simp [hex]) (by simp)
        List.nodup_nil (fun _ _ => ext_notForbidden _ _) (fun _ _ => ext_noForbidden _ _) hτf
        (by omega)
        (split_replicate_ext ((ext Γ).withReveal ((ext Γ).reveal \ ([] : List Lifetime).toFinset))
          rfl (by simp [withReveal, ext]) rfl _)
        (List.length_replicate ..) fun k _ hk => ?_
      rw [List.getElem_replicate]
      exact (hall k hk).toExt
  | .fnPtr (Γ' := Γ₁) (Γ'' := Γ₂) (Γ''' := Γ₃) hγ hΓ₁ hv₀ hv₁ hlen hfr hC' hΓ₂ hδ hΓ₃ hιlen
      hιlive hC hsat hargs hret =>
      refine .fnPtr (Γ' := ext Γ₁) (Γ'' := ext Γ₂) (Γ''' := ext Γ₃) (ext_noForbidden _ _) (ext_noForbidden _ _) (by rw [ext_lifetimes]; exact hγ)
        (by rw [hΓ₁, ext_seal]; rfl) hv₀ hv₁ hlen (by rw [ext_lifetimes]; exact hfr) hC'
        (by rw [hΓ₂, ext_extend]) (by rw [ext_lifetimes]; exact hδ) (by rw [hΓ₃]; rfl) hιlen
        hιlive hC hsat (fun k hk => (hargs k hk).toExt) hret.toExt
  | .symbolicElim h₀ h₁ hm => exact .symbolicElim h₀ h₁ hm
  | .symbolicSubtype h₀ h₁ hm hs => exact .symbolicSubtype h₀ h₁ hm hs.toExt
  | .ifThenElse h₀ h₁ hs₀ hs₁ => exact .ifThenElse h₀ h₁ hs₀.toExt hs₁.toExt
  | .sharedShrLoanLeft hm h₀ h₁ hs =>
      refine .sharedShrLoanLeft hm h₀ h₁ ?_
      rw [ext_seal]; exact hs.toExt
  | .sharedBot hm h₀ h₁ hc => exact .sharedBot hm h₀ h₁ hc
  | .sharedMutLoanRight hm h₀ h₁ hs =>
      refine .sharedMutLoanRight hm h₀ h₁ (ext_notForbidden _ _) ?_
      rw [ext_seal, ext_kill]; exact hs.toExt
  | .sharedResLoan hm h₀ h₁ ha hb hpc hc hf =>
      refine .sharedResLoan hm h₀ h₁ ha hb ⟨ext_notForbidden _ _, ext_notForbidden _ _,
        ext_notForbidden _ _, ext_notForbidden _ _⟩ hpc ?_ ?_
      · rw [ext_sealIfDead]; exact hc.toExt
      · rw [ext_seal]; exact hf.toExt
  | .sharedResLoanActivate hm h₀ h₁ hd hpc hcf =>
      exact .sharedResLoanActivate hm h₀ h₁ hd (ext_notForbidden _ _) hpc hcf

/-- Embedding of the variance-indexed judgement. -/
theorem SubtypeMV.toExt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : SubtypeMode}
    {p : Variance} {τ τ' : Value} (h : SubtypeMV D Δ Γ m p τ τ') :
    LLBCA.ExtSubtypeV μ D Δ (ext Γ) m p τ τ' := by
  match h with
  | .covariant hs => exact .covariant hs.toExt
  | .contravariant hs => exact .contravariant hs.toExt
  | .invariant hs hs' => exact .invariant hs.toExt hs'.toExt

/-- **Embedding** of forgettability, at any innermost borrow lifetime `α^?`. -/
theorem Forgettable.toExt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {inside : Bool} {τ : Value} (h : Forgettable D Δ Γ Α inside τ) (α : Option Lifetime) :
    LLBCA.ExtForgettable μ D Δ (ext Γ) α Α inside τ := by
  match h with
  | .subtype hs hf =>
      exact .subtype (split_replicate_ext (ext Γ) rfl rfl rfl 2) hs.toExt (hf.toExt α)
  | .var hv ht => exact .var hv ht
  | .box hv hf => exact .box hv (hf.toExt α)
  | .tuple hv hall =>
      refine .tuple hv (split_replicate_ext (ext Γ) rfl rfl rfl _) (List.length_replicate ..)
        fun i hi => ?_
      rw [List.getElem_replicate]
      exact (hall i hi).toExt α
  | .lit hv => exact .lit hv
  | .mutBorrow (β := β) hv hs hf =>
      refine .mutBorrow hv (ext_notForbidden _ _) (ext_noForbidden _ _) ?_ ?_
      · rw [ext_forgetKill, ext_sealIfDead]; exact hs.toExt
      · rw [ext_sealIfDead]; exact hf.toExt β
  | .shrBorrow hv => exact .shrBorrow hv (ext_noForbidden _ _)
  | .mutLoan hv hf hside =>
      refine .mutLoan hv (ext_notForbidden _ _) ?_ hside
      rw [ext_seal]; exact hf.toExt α
  | .shrLoan hv hf hside =>
      refine .shrLoan hv (ext_notForbidden _ _) ?_ ?_
      · rw [ext_seal]; exact hf.toExt α
      · rcases hside with hin | hd | ⟨γ, hγ, hle⟩
        · exact Or.inl hin
        · exact Or.inr (Or.inl hd)
        · exact Or.inr (Or.inr ⟨γ, hγ, ext_notForbidden _ _, hle⟩)
  | .resBorrow hv hf => exact .resBorrow hv (hf.toExt α)
  | .resLoan hv hb hl => exact .resLoan hv (hb.toExt α) (hl.toExt α)
  | .adt hv hd hlenα hlenτ hlft hsel =>
      refine .adt hv hd hlenα hlenτ (fun _ _ => ext_notForbidden _ _)
        (fun _ _ => ext_noForbidden _ _) hlft fun j hj hfj => ?_
      rw [ext_seal]; exact (hsel j hj hfj).toExt none
  | .cons hv hd hlenτ hn hlenυ hall =>
      refine .cons hv hd hlenτ hn hlenυ (split_replicate_ext (ext Γ) rfl rfl rfl _)
        (List.length_replicate ..) fun k hk => ?_
      rw [List.getElem_replicate]
      exact (hall k hk).toExt α
  | .struct hv hd hlenα hlenτ hone hex hτf hall =>
      refine .struct hv hd hlenα hlenτ hone hex (fun _ _ => ext_notForbidden _ _)
        (fun _ _ => ext_noForbidden _ _) hτf (split_replicate_ext (ext Γ) rfl rfl rfl _)
        (List.length_replicate ..) fun k _ hk => ?_
      rw [List.getElem_replicate]
      exact (hall k hk).toExt α
  | .bot hv => exact .bot hv
  | .fnPtr hv => exact .fnPtr hv (ext_noForbidden _ _)
  | .symbolic hv => exact .symbolic hv
  | .ifThenElse hv h₀ h₁ => exact .ifThenElse hv (h₀.toExt α) (h₁.toExt α)

end

end BorrowCheck.BC

end
