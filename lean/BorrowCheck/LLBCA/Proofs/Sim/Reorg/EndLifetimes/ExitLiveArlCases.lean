module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActWrapOpen
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndPins
public import BorrowCheck.BC.Proofs.LoanSnapshot
public import BorrowCheck.BC.Proofs.EndableFolded
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.LowerExposed
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitWrapStep

/-!
# The region cases of the exit walk below a visible activated reserved loan

`reports/bc3-w3-r2.md` Checkpoint 1. Walk branch (b) of `Env.exitLiveWalkNorm`: the violator
`M = MB(ℓ, α₀, some α, τ_p_0, τ_p, w)` (`α` hidden and unprotected) sits at a structural path `R`
of the given-back value `v` of an activated reserved loan
`u = ARL(a, τ_p₁, τ_c₁, β, τ_f, FML(γ, v))` read at a visible path of a named binding (any frame).
`Env.arlImage_cases` classifies `M`'s image in `u`'s future type `τ_f`: a `⊥` or a non-structural
node of `τ_f` at a prefix of `R` (the WRAP / non-structural shapes), or a mutable-borrow region `b`
dead in the re-check context (`Γ^Ω`, or `kill(Γ^Ω, β)` through Subtype-MutableLoan-RightForget).
A region live there is impossible: it is not hidden (`Env.activated_region_visible`), hence
`Γ`-live, and `&α mut ≤ &b mut` would protect `α` (`Env.prot_of_liveLe`).

Proof-only. No rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- **Structural descent of a trans-free subtyping, with escape**: along a structural path of the
    source, the target either has the same structural path, at a node above the source's node, or
    has a node without a structural head at some prefix (a `⊥`, a loan, a reserved node, …). -/
theorem SubtypeTF.structAt_descend_arlCases {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ {σ P s}, Ty.StructAt σ P s → ∀ {Α : LftSet} {τ : Ty},
      SubtypeTF D Δ Γ Α σ τ →
      (∃ t Α', Ty.StructAt τ P t ∧ SubtypeTF D Δ Γ Α' s t ∧
        ∀ γ ∈ Α', ∃ δ ∈ Α, LftLe Γ γ δ) ∨
      (∃ P₁ P₂ τ₁, P = P₁ ++ P₂ ∧ P₂ ≠ [] ∧ Ty.StructAt τ P₁ τ₁ ∧ ¬ τ₁.StructHead) ∨
      (∃ (P₁ P₂ : PathElems) (β : Option Lifetime) (τ'_p τ'_c : Ty), P = P₁ ++ .deref :: P₂ ∧
        Ty.StructAt τ P₁ (.mutBorrow β τ'_p τ'_c) ∧ LftDead Γ β) := by
  intro σ P s hσ
  induction hσ with
  | nil =>
      intro Α τ h
      exact .inl ⟨τ, Α, .nil, h, fun γ hγ => ⟨γ, hγ, .reflOld rfl⟩⟩
  | @box σ₀ s P _ ih =>
      intro Α τ h
      by_cases hτ : τ.StructHead
      · cases h with
        | refl he =>
            subst he
            rcases ih (Α := Α) (.refl rfl) with ⟨t, Α', ht, hst, hΑ⟩ | ⟨P₁, P₂, τ₁, hP, hne, ht, hn⟩ |
              ⟨P₁, P₂, β, τ'_p, τ'_c, hP, ht, hd⟩
            · exact .inl ⟨t, Α', .box ht, hst, hΑ⟩
            · exact .inr (.inl ⟨.deref :: P₁, P₂, τ₁, by rw [hP]; rfl, hne, .box ht, hn⟩)
            · exact .inr (.inr ⟨.deref :: P₁, P₂, β, τ'_p, τ'_c, by rw [hP]; rfl, .box ht, hd⟩)
        | box h0 h1 hc =>
            cases h0
            cases h1
            rcases ih hc with ⟨t, Α', ht, hst, hΑ⟩ | ⟨P₁, P₂, τ₁, hP, hne, ht, hn⟩ |
              ⟨P₁, P₂, β, τ'_p, τ'_c, hP, ht, hd⟩
            · exact .inl ⟨t, Α', .box ht, hst, hΑ⟩
            · exact .inr (.inl ⟨.deref :: P₁, P₂, τ₁, by rw [hP]; rfl, hne, .box ht, hn⟩)
            · exact .inr (.inr ⟨.deref :: P₁, P₂, β, τ'_p, τ'_c, by rw [hP]; rfl, .box ht, hd⟩)
        | mutBorrowDeadRight _ _ _ _ hc => exact absurd hc.toShape (by simp [Ty.shape])
        | literalValue | symbolicElim | symbolicSubtype | ifThenElse | shrBorrow | mutLoan
          | shrLoan | resLoan | resBorrow | resLoanRight | resBorrowRight | bot
          | mutLoanRightForget | mutLoanRight | shrLoanRight | adt | consAdt | adtStructAdt
          | fnPtr | shrBorrowDeadRight =>
            subst_vars
            exact (hτ : False).elim
        | symbolicLeft | mutBorrow | resLoanLeft | resBorrowLeft | shrLoanSubsumed | tuple
          | mutLoanDeadLeft | shrLoanDeadLeft | cons | adtStruct
          | consVariants | variants | variantsAdt | adtVariants | variantsStruct | variantsCons =>
            simp only [reduceCtorEq] at *
      · exact .inr (.inl ⟨[], .deref :: P, τ, rfl, List.cons_ne_nil _ _, .nil, hτ⟩)
  | @tuple σs i σ₀ s P hget _ ih =>
      intro Α τ h
      by_cases hτ : τ.StructHead
      · cases h with
        | refl he =>
            subst he
            rcases ih (Α := Α) (.refl rfl) with ⟨t, Α', ht, hst, hΑ⟩ | ⟨P₁, P₂, τ₁, hP, hne, ht, hn⟩ |
              ⟨P₁, P₂, β, τ'_p, τ'_c, hP, ht, hd⟩
            · exact .inl ⟨t, Α', .tuple hget ht, hst, hΑ⟩
            · exact .inr (.inl ⟨.field i :: P₁, P₂, τ₁, by rw [hP]; rfl, hne, .tuple hget ht, hn⟩)
            · exact .inr (.inr ⟨.field i :: P₁, P₂, β, τ'_p, τ'_c, by rw [hP]; rfl, .tuple hget ht, hd⟩)
        | tuple h0 h1 hlen hall =>
            cases h0
            cases h1
            have hi : i < σs.length := (List.getElem?_eq_some_iff.mp hget).1
            have e₀ : σs[i] = σ₀ := (List.getElem?_eq_some_iff.mp hget).2
            have h₁ := hall i hi
            rw [e₀] at h₁
            have hget' := List.getElem?_eq_getElem (hlen ▸ hi)
            rcases ih h₁ with ⟨t, Α', ht, hst, hΑ⟩ | ⟨P₁, P₂, τ₁, hP, hne, ht, hn⟩ |
              ⟨P₁, P₂, β, τ'_p, τ'_c, hP, ht, hd⟩
            · exact .inl ⟨t, Α', .tuple hget' ht, hst, hΑ⟩
            · exact .inr (.inl ⟨.field i :: P₁, P₂, τ₁, by rw [hP]; rfl, hne, .tuple hget' ht, hn⟩)
            · exact .inr (.inr ⟨.field i :: P₁, P₂, β, τ'_p, τ'_c, by rw [hP]; rfl, .tuple hget' ht, hd⟩)
        | mutBorrowDeadRight _ _ _ _ hc => exact absurd hc.toShape (by simp [Ty.shape])
        | literalValue | symbolicElim | symbolicSubtype | ifThenElse | shrBorrow | mutLoan
          | shrLoan | resLoan | resBorrow | resLoanRight | resBorrowRight | bot
          | mutLoanRightForget | mutLoanRight | shrLoanRight | adt | consAdt | adtStructAdt
          | fnPtr | shrBorrowDeadRight =>
            subst_vars
            exact (hτ : False).elim
        | symbolicLeft | mutBorrow | resLoanLeft | resBorrowLeft | shrLoanSubsumed | box
          | mutLoanDeadLeft | shrLoanDeadLeft | cons | adtStruct
          | consVariants | variants | variantsAdt | adtVariants | variantsStruct | variantsCons =>
            simp only [reduceCtorEq] at *
      · exact .inr (.inl ⟨[], .field i :: P, τ, rfl, List.cons_ne_nil _ _, .nil, hτ⟩)
  | @cons T n τs υs k υ s P hget _ ih =>
      intro Α τ h
      by_cases hτ : τ.StructHead
      · cases h with
        | refl he =>
            subst he
            rcases ih (Α := Α) (.refl rfl) with ⟨t, Α', ht, hst, hΑ⟩ | ⟨P₁, P₂, τ₁, hP, hne, ht, hn⟩ |
              ⟨P₁, P₂, β, τ'_p, τ'_c, hP, ht, hd⟩
            · exact .inl ⟨t, Α', .cons hget ht, hst, hΑ⟩
            · exact .inr (.inl ⟨.field k :: P₁, P₂, τ₁, by rw [hP]; rfl, hne, .cons hget ht, hn⟩)
            · exact .inr (.inr ⟨.field k :: P₁, P₂, β, τ'_p, τ'_c, by rw [hP]; rfl, .cons hget ht, hd⟩)
        | cons h0 h1 _ _ hlen hall _ =>
            cases h0
            cases h1
            have hk : k < υs.length := (List.getElem?_eq_some_iff.mp hget).1
            have e₀ : υs[k] = υ := (List.getElem?_eq_some_iff.mp hget).2
            have h₁ := hall k hk
            rw [e₀] at h₁
            have hget' := List.getElem?_eq_getElem (hlen ▸ hk)
            rcases ih h₁ with ⟨t, Α', ht, hst, hΑ⟩ | ⟨P₁, P₂, τ₁, hP, hne, ht, hn⟩ |
              ⟨P₁, P₂, β, τ'_p, τ'_c, hP, ht, hd⟩
            · exact .inl ⟨t, Α', .cons hget' ht, hst, hΑ⟩
            · exact .inr (.inl ⟨.field k :: P₁, P₂, τ₁, by rw [hP]; rfl, hne, .cons hget' ht, hn⟩)
            · exact .inr (.inr ⟨.field k :: P₁, P₂, β, τ'_p, τ'_c, by rw [hP]; rfl, .cons hget' ht, hd⟩)
        | mutBorrowDeadRight _ _ _ _ hc => exact absurd hc.toShape (by simp [Ty.shape])
        | literalValue | symbolicElim | symbolicSubtype | ifThenElse | shrBorrow | mutLoan
          | shrLoan | resLoan | resBorrow | resLoanRight | resBorrowRight | bot
          | mutLoanRightForget | mutLoanRight | shrLoanRight | adt | consAdt | adtStructAdt
          | fnPtr | shrBorrowDeadRight | consVariants =>
            subst_vars
            exact (hτ : False).elim
        | symbolicLeft | mutBorrow | resLoanLeft | resBorrowLeft | shrLoanSubsumed | box | tuple
          | mutLoanDeadLeft | shrLoanDeadLeft | adtStruct
          | variants | variantsAdt | adtVariants | variantsStruct | variantsCons =>
            simp only [reduceCtorEq] at *
      · exact .inr (.inl ⟨[], .field k :: P, τ, rfl, List.cons_ne_nil _ _, .nil, hτ⟩)
  | @mutBorrow α τ_p τ_c s P _ ih =>
      intro Α τ h
      by_cases hτ : τ.StructHead
      · cases h with
        | refl he =>
            subst he
            rcases ih (Α := Α) (.refl rfl) with ⟨t, Α', ht, hst, hΑ⟩ | ⟨P₁, P₂, τ₁, hP, hne, ht, hn⟩ |
              ⟨P₁, P₂, β, τ'_p, τ'_c, hP, ht, hd⟩
            · exact .inl ⟨t, Α', .mutBorrow ht, hst, hΑ⟩
            · exact .inr (.inl ⟨.deref :: P₁, P₂, τ₁, by rw [hP]; rfl, hne, .mutBorrow ht, hn⟩)
            · exact .inr (.inr ⟨.deref :: P₁, P₂, β, τ'_p, τ'_c, by rw [hP]; rfl, .mutBorrow ht, hd⟩)
        | mutBorrow h0 h1 _ _ hcur _ =>
            simp only [Ty.mutBorrow.injEq] at h0 h1
            obtain ⟨-, rfl, rfl⟩ := h0
            obtain ⟨-, rfl, rfl⟩ := h1
            rcases ih hcur with ⟨t, Α', ht, hst, hΑ⟩ | ⟨P₁, P₂, τ₁, hP, hne, ht, hn⟩ |
              ⟨P₁, P₂, β, τ'_p, τ'_c, hP, ht, hd⟩
            · refine .inl ⟨t, Α', .mutBorrow ht, hst, fun γ hγ => ?_⟩
              obtain ⟨δ', hδ', hγδ'⟩ := hΑ γ hγ
              obtain ⟨-, -, δ, hδ, hδ'δ⟩ := LftSet.mem_filterLe.mp hδ'
              exact ⟨δ, hδ, .trans hγδ' hδ'δ⟩
            · exact .inr (.inl ⟨.deref :: P₁, P₂, τ₁, by rw [hP]; rfl, hne, .mutBorrow ht, hn⟩)
            · exact .inr (.inr ⟨.deref :: P₁, P₂, β, τ'_p, τ'_c, by rw [hP]; rfl, .mutBorrow ht, hd⟩)
        | mutBorrowDeadRight h1 hd _ _ _ =>
            subst h1
            exact .inr (.inr ⟨[], P, _, _, _, rfl, .nil, hd⟩)
        | literalValue | symbolicElim | symbolicSubtype | ifThenElse | shrBorrow | mutLoan
          | shrLoan | resLoan | resBorrow | resLoanRight | resBorrowRight | bot
          | mutLoanRightForget | mutLoanRight | shrLoanRight | adt | consAdt | adtStructAdt
          | fnPtr | shrBorrowDeadRight =>
            subst_vars
            exact (hτ : False).elim
        | symbolicLeft | resLoanLeft | resBorrowLeft | shrLoanSubsumed | box | tuple
          | mutLoanDeadLeft | shrLoanDeadLeft | cons | adtStruct
          | consVariants | variants | variantsAdt | adtVariants | variantsStruct | variantsCons =>
            simp only [reduceCtorEq] at *
      · exact .inr (.inl ⟨[], .deref :: P, τ, rfl, List.cons_ne_nil _ _, .nil, hτ⟩)

/-- A structural head above a mutable borrow type (trans-free) is a mutable borrow type, whose
    region is below the source's. -/
theorem SubtypeTF.mutBorrow_structHead_arlCases {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {α : Option Lifetime} {p c t : Ty}
    (h : SubtypeTF D Δ Γ Α (.mutBorrow (LftVar.ofOpt α) p c) t) (ht : t.StructHead) :
    ∃ (b : Option Lifetime) (p' c' : Ty), t = .mutBorrow (LftVar.ofOpt b) p' c' ∧
      LftLe Γ b α := by
  cases h with
  | refl he => exact ⟨α, p, c, he.symm, .reflOld rfl⟩
  | @mutBorrow _ _ _ _ α' β' _ _ _ _ h0 h1 hge =>
      simp only [Ty.mutBorrow.injEq] at h0
      have e₀ := congrArg LftVar.toFree? h0.1
      simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e₀
      subst e₀
      exact ⟨β', _, _, by simpa only [LftVar.monadLift_eq_ofOpt] using h1, hge⟩
  | mutBorrowDeadRight h1 hd _ _ _ =>
      exact ⟨_, _, _, by simpa only [LftVar.monadLift_eq_ofOpt] using h1, .deadLe hd⟩
  | literalValue | symbolicElim | symbolicSubtype | ifThenElse | shrBorrow | mutLoan | shrLoan
    | resLoan | resBorrow | resLoanRight | resBorrowRight | bot | mutLoanRightForget
    | mutLoanRight | shrLoanRight | adt | consAdt | adtStructAdt | fnPtr | shrBorrowDeadRight =>
      subst_vars
      exact (ht : False).elim
  | symbolicLeft | resLoanLeft | resBorrowLeft | shrLoanSubsumed | box | tuple | mutLoanDeadLeft
    | shrLoanDeadLeft | cons | adtStruct
    | consVariants | variants | variantsAdt | adtVariants | variantsStruct | variantsCons =>
      simp only [reduceCtorEq] at *

open Classical in
/-- In a killed context, a lifetime order from a lifetime left live is the original one
    (`LftLe.of_killSet`, restated here to avoid importing `NormSpine`). -/
theorem LftLe.of_kill_arlCases {Θ : LftCtx} {β x y : Option Lifetime}
    (h : LftLe (Θ.killOpt β) x y) : LftDead (Θ.killOpt β) x ∨ LftLe Θ x y := by
  cases β with
  | none => exact .inr h
  | some β₀ =>
      change LftLe (Θ.kill {β₀}) x y at h
      change LftDead (Θ.kill {β₀}) x ∨ LftLe Θ x y
      induction h with
      | refl he => exact .inr (.reflOld he)
      | assum hc => exact .inr (.assum (Finset.mem_filter.mp hc).1)
      | trans h₁ _ ih₁ ih₂ =>
          rcases ih₁ with hd | h₁'
          · exact .inl hd
          · rcases ih₂ with hd | h₂'
            · exact .inl (hd.leDead h₁)
            · exact .inr (.trans h₁' h₂')
      | deadLe hd => exact .inl hd

/-- The members of the index reached along a structural path are below members of the start
    index. -/
theorem Ty.alphaS_le_arlCases {Γ : LftCtx} (Α : LftSet) (σ : Ty) (Q : PathElems) :
    ∀ γ ∈ Ty.alphaS Γ Α σ Q, ∃ δ ∈ Α, LftLe Γ γ δ := by
  fun_induction Ty.alphaS Γ Α σ Q with
  | case1 Α τ P ih => exact ih
  | case2 Α α τ_p τ_c P ih =>
      intro γ hγ
      obtain ⟨δ', hδ', hγδ'⟩ := ih γ hγ
      obtain ⟨-, -, δ, hδ, hδ'δ⟩ := LftSet.mem_filterLe.mp hδ'
      exact ⟨δ, hδ, .trans hγδ' hδ'δ⟩
  | case3 Α τs i P τ _ ih => exact ih
  | case4 Α τs i P _ => exact fun γ hγ => ⟨γ, hγ, .reflOld rfl⟩
  | case5 Α T n τs υs k P υ _ ih => exact ih
  | case6 Α T n τs υs k P _ => exact fun γ hγ => ⟨γ, hγ, .reflOld rfl⟩
  | case7 => exact fun γ hγ => ⟨γ, hγ, .reflOld rfl⟩

/-- A mutable borrow type below a reserved-borrow type (trans-free): Subtype-ReservedBorrow-Right,
    i.e. below the corresponding mutable borrow type `&β mut (τ_f | τ_p)`. -/
theorem SubtypeTF.resBorrow_img_arlCases {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {α : Option LftVar} {a' b : Option Lifetime} {p c τ_p τ_f : Ty}
    (h : SubtypeTF D Δ Γ Α (.mutBorrow α p c)
      (.resBorrow (LftVar.ofOpt a') τ_p (LftVar.ofOpt b) τ_f)) :
    SubtypeTF D Δ Γ Α (.mutBorrow α p c) (.mutBorrow (LftVar.ofOpt b) τ_f τ_p) := by
  cases h with
  | resBorrowRight h1 hsub _ =>
      simp only [Ty.resBorrow.injEq] at h1
      obtain ⟨-, rfl, e, rfl⟩ := h1
      have e' := congrArg LftVar.toFree? e
      simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e'
      subst e'
      simpa only [LftVar.monadLift_eq_ofOpt] using hsub
  | _ => simp only [reduceCtorEq] at *

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- Proof-only: **a mutable-borrow image** of `M` in `u`'s future type: the mutable borrow type
    `&b mut (τ'_p | τ'_c)` itself, or a reserved-borrow type `res(a', τ'_c, b, τ'_p)` (reached by
    Subtype-ReservedBorrow-Right from that mutable borrow type). -/
def Env.ArlMBImg (img : BC.Ty) (b : Option Lifetime) (τ'_p τ'_c : BC.Ty) : Prop :=
  img = .mutBorrow (BC.LftVar.ofOpt b) τ'_p τ'_c ∨
    ∃ a' : Option Lifetime, img = .resBorrow (BC.LftVar.ofOpt a') τ'_c (BC.LftVar.ofOpt b) τ'_p

/-- The region of a mutable-borrow image occurs in it. -/
theorem Env.ArlMBImg.region_mem {img : BC.Ty} {b : Option Lifetime} {τ'_p τ'_c : BC.Ty}
    (h : Env.ArlMBImg img b τ'_p τ'_c) {b₀ : Lifetime} (hb : b = some b₀) :
    b₀ ∈ img.lifetimes := by
  subst hb
  rcases h with rfl | ⟨a', rfl⟩
  · simp [BC.Ty.lifetimes]
  · simp [BC.Ty.lifetimes]

/-- A mutable-borrow image is well formed only if its content types are: the future type of
    the mutable borrow type (`τ'_p`) in particular. -/
theorem Env.ArlMBImg.wf_p {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {img : BC.Ty}
    {b : Option Lifetime} {τ'_p τ'_c : BC.Ty} (h : Env.ArlMBImg img b τ'_p τ'_c)
    (hw : img.WellFormed D Δ) : τ'_p.WellFormed D Δ := by
  rcases h with rfl | ⟨a', rfl⟩
  · exact (BC.Ty.WellFormed.mutBorrow_iff.mp hw).2.1
  · exact (BC.Ty.WellFormed.resBorrow_iff.mp hw).2.2.1


/-- **The index along a visible path avoids an upward-closed set** (the re-check at a non-empty
    index): if the upper bounds of `H` in `Γ` lie in `H`, the BC view of `v` mentions no member of
    `H`, and neither does the starting index `Α`, then no member of `H` is in the index
    `Value.alphaAt` reaches along a visible path of `v`. A visible shared loan inserts its region,
    which is in the BC view; a filter below an initial lifetime keeps only lifetimes below a
    member of the index. -/
theorem Value.alphaAt_visible_notMem {Γ : BC.LftCtx} {H : Lifetime → Prop}
    (hup : ∀ γ δ, H γ → BC.LftLe Γ (some γ) δ → ∃ z, δ = some z ∧ H z) :
    ∀ (Q : PathElems) (Α : BC.LftSet) (v : Value), v.VisibleAlong Q →
      (∀ a ∈ v.toBC.lifetimes, ¬ H a) → (∀ γ, some γ ∈ Α → ¬ H γ) →
      ∀ γ, some γ ∈ Value.alphaAt Γ Α v Q → ¬ H γ
  | [], Α, _, _, _, hΑ => by
      simpa only [Value.alphaAt] using hΑ
  | e :: Q, Α, v, hv, hlt, hΑ => by
      obtain ⟨c, hc, hvc⟩ := Value.visibleAlong_cons.mp hv
      have hltc : ∀ a ∈ c.toBC.lifetimes, ¬ H a := fun a ha =>
        hlt a (Value.toBC_lifetimes_visibleChildAt hc ha)
      have hfilt : ∀ (α₀ : Lifetime) γ, some γ ∈ BC.LftSet.filterLe Γ (some α₀) Α → ¬ H γ := by
        intro α₀ γ hγ hγH
        obtain ⟨-, -, δ, hδ, hγδ⟩ := BC.LftSet.mem_filterLe.mp hγ
        obtain ⟨z, rfl, hz⟩ := hup γ δ hγH hγδ
        exact hΑ z hδ hz
      have ih := Value.alphaAt_visible_notMem hup Q
      unfold Value.visibleChildAt at hc
      split at hc
      next vs i =>
          simp only [Value.alphaAt, hc]
          exact ih Α c hvc hltc hΑ
      next =>
          cases hc
          simp only [Value.alphaAt]
          exact ih _ _ hvc hltc (hfilt _)
      next =>
          cases hc
          simp only [Value.alphaAt]
          exact ih Α _ hvc hltc hΑ
      next vis _ a _ =>
          cases hc
          simp only [Value.alphaAt]
          refine ih _ _ hvc hltc ?_
          cases vis with
          | false => simpa only [Bool.false_eq_true, ↓reduceIte] using hΑ
          | true =>
              intro γ hγ hγH
              simp only [↓reduceIte, Finset.mem_insert] at hγ
              rcases hγ with hγ | hγ
              · subst hγ
                exact hlt γ (by simp [Value.toBC, BC.Ty.lifetimes]) hγH
              · exact hΑ γ hγ hγH
      next =>
          cases hc
          simp only [Value.alphaAt]
          exact ih _ _ hvc hltc (hfilt _)
      next =>
          cases hc
          simp only [Value.alphaAt]
          exact ih Α _ hvc hltc hΑ
      next vs i =>
          simp only [Value.alphaAt, hc]
          exact ih Α c hvc hltc hΑ
      next n vs V i =>
          split at hc
          · simp only [Value.alphaAt, hc]
            exact ih Α c hvc hltc hΑ
          · cases hc
      next =>
          cases hc
          simp only [Value.alphaAt]
          exact ih Α _ hvc hltc hΑ
      next => cases hc

/-- A lifetime is neither hidden nor above any upward hidden constraint target in `Γ`. -/
def Env.NotHiddenOrUp (Γ : BC.LftCtx) (Ω : Env) (γ : Lifetime) : Prop :=
  γ ∉ Ω.hidden.toFinset ∧ ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe Γ (some c.longer) (some γ)

theorem Env.not_notHiddenOrUp_up {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    (hup : Env.UpWf Γ Ω) {γ : Lifetime} {δ : Option Lifetime}
    (hγ : ¬ Env.NotHiddenOrUp Γ Ω γ) (hle : BC.LftLe (Env.hctx Γ Ω) (some γ) δ) :
    ∃ z, δ = some z ∧ ¬ Env.NotHiddenOrUp Γ Ω z := by
  by_cases hγh : γ ∈ Ω.hidden
  · rcases Env.hctx_lftLe_hidden hhw.not_live hup hle γ rfl hγh with
      ⟨z, hz, hzh⟩ | ⟨c, hcu, z, hz, hcz⟩
    · exact ⟨z, hz, fun h => h.1 (List.mem_toFinset.mpr hzh)⟩
    · exact ⟨z, hz, fun h => h.2 c hcu hcz⟩
  · have hcup : ∃ c ∈ Ω.upConstraints, BC.LftLe Γ (some c.longer) (some γ) := by
      by_contra h
      push Not at h
      exact hγ ⟨fun hm => hγh (List.mem_toFinset.mp hm), h⟩
    obtain ⟨c, hcu, hcγ⟩ := hcup
    have hll : c.longer ∈ Γ.live := (hup.1 c hcu).2
    have hcδ : BC.LftLe (Env.hctx Γ Ω) (some c.longer) δ :=
      (Env.lftLe_hctx_of_live hcγ c.longer rfl hll).trans hle
    rcases Env.hctx_lftLe_reflect hhw.not_live hup hcδ c.longer rfl hll with
      ⟨z, hz, hzh⟩ | hcΓ
    · exact ⟨z, hz, fun h => h.1 (List.mem_toFinset.mpr hzh)⟩
    · obtain ⟨z, hz, -⟩ := hcΓ.live_right c.longer rfl hll
      rw [hz] at hcΓ
      exact ⟨z, hz, fun h => h.2 c hcu hcΓ⟩

/-- **The index at a visible path of a named binding has no hidden or upward-reachable lifetime**
    (`hidden_wf` + `up_wf`: the binding's BC view has none, and the complement of `NotHiddenOrUp`
    is upward-closed in `Γ^Ω`). -/
theorem Env.alphaAt_visible_notHidden {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    (hup : Env.UpWf Γ Ω) {p : Nat} {x : String} {root : Value} {Q : PathElems}
    (hget : Ω.bindings[p]? = some (.named x, root)) (hvis : root.VisibleAlong Q) :
    ∀ γ, some γ ∈ Value.alphaAt (Env.hctx Γ Ω) ∅ root Q → Env.NotHiddenOrUp Γ Ω γ := by
  have h := Value.alphaAt_visible_notMem (H := fun γ => ¬ Env.NotHiddenOrUp Γ Ω γ)
    (fun _ _ hγ hle => Env.not_notHiddenOrUp_up hhw hup hγ hle) Q ∅ root hvis
    (fun a ha => not_not.mpr ⟨fun hah => by
      have h0 := hhw.2.2.1 x root (List.mem_of_getElem? hget)
      have : a ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes := Finset.mem_inter.mpr ⟨hah, ha⟩
      rw [h0] at this
      exact Finset.notMem_empty a this,
      fun c hcu hca => hup.2.1 c hcu a hca x root (List.mem_of_getElem? hget) ha⟩)
    (by simp)
  exact fun γ hγ => not_not.mp (h γ hγ)

/-- **The filter below a hidden, unprotected lifetime of a `NotHiddenOrUp` index is dead**: a live
    member `γ ≤ α` of `Γ` would protect `α` (`Env.prot_of_liveLe`), and a hidden one has only
    `¬ NotHiddenOrUp` upper bounds, none of which is in the index. -/
theorem Env.filterLe_hiddenUnprot_dead {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    (hup : Env.UpWf Γ Ω) {α : Lifetime} (hα : α ∈ Ω.hidden) (hαp : α ∉ Env.prot Γ Ω)
    {Α : BC.LftSet} (hΑ : ∀ γ, some γ ∈ Α → Env.NotHiddenOrUp Γ Ω γ) :
    ∀ γ ∈ BC.LftSet.filterLe (Env.hctx Γ Ω) (some α) Α, BC.LftDead (Env.hctx Γ Ω) γ := by
  intro γ hγ
  exfalso
  obtain ⟨hl, hle, δ, hδ, hγδ⟩ := BC.LftSet.mem_filterLe.mp hγ
  obtain ⟨g, rfl, hg⟩ := BC.LftLiveOpt.iff_exists.mp hl
  rcases (Env.hctx_live_mem_iff Γ Ω g).mp hg with hgl | hgh
  · exact hαp (Env.prot_of_liveLe hhw hgl hα hle)
  · obtain ⟨z, rfl, hz⟩ := Env.not_notHiddenOrUp_up hhw hup
      (fun h => h.1 (List.mem_toFinset.mpr hgh)) hγδ
    exact hz (hΑ z hδ)

/-- **An index below the index of a visible path of a named binding is `NotHiddenOrUp`**
    (`Env.alphaAt_visible_notHidden`; the complement is upward-closed in `Γ^Ω`). -/
theorem Env.hiddenFree_of_le_alphaAt {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    (hup : Env.UpWf Γ Ω) {p : Nat} {x : String} {root : Value} {Q : PathElems}
    (hget : Ω.bindings[p]? = some (.named x, root)) (hvis : root.VisibleAlong Q)
    {A : BC.LftSet}
    (hA : ∀ γ ∈ A, ∃ δ ∈ Value.alphaAt (Env.hctx Γ Ω) ∅ root Q, BC.LftLe (Env.hctx Γ Ω) γ δ) :
    ∀ η, some η ∈ A → Env.NotHiddenOrUp Γ Ω η := by
  intro η hη
  by_contra hηn
  obtain ⟨δ, hδ, hle⟩ := hA _ hη
  obtain ⟨z, hz, hzn⟩ := Env.not_notHiddenOrUp_up hhw hup hηn hle
  subst hz
  exact hzn (Env.alphaAt_visible_notHidden hhw hup hget hvis z hδ)

/-- **A region of a visible activated reserved loan's future type below a hidden unprotected
    lifetime is dead** (R24.3 for loans): it is not hidden (`Env.activated_region_visible`), so a
    live one is `Γ`-live and protects `α` (`Env.prot_of_liveLe`). -/
theorem Env.arlRegion_dead_of_le {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω) {p : Nat}
    {x : String} {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} {R : BC.PathElems} {α : Lifetime}
    {b : Option Lifetime} {τ'_p τ'_c img : BC.Ty}
    (hget : Ω.bindings[p]? = some (.named x, root)) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c))
    (hst : BC.Ty.StructAt τ_f R img) (himg : Env.ArlMBImg img b τ'_p τ'_c)
    (hle : BC.LftLe (Env.hctx Γ Ω) b (some α)) (hα : α ∈ Ω.hidden)
    (hαp : α ∉ Env.prot Γ Ω) : BC.LftDead (Env.hctx Γ Ω) b := by
  cases b with
  | none => exact (.emptyDead rfl)
  | some b₀ =>
      by_cases hb : b₀ ∈ (Env.hctx Γ Ω).live
      swap
      · exact .dead rfl hb
      exfalso
      rcases (Env.hctx_live_mem_iff Γ Ω b₀).mp hb with hg | hh
      · exact hαp (Env.prot_of_liveLe hhw hg hα hle)
      · have hdis := Env.activated_region_visible hhw hget hrK hvis
          (τ := .mutLoan (BC.LftVar.ofOpt β) τ_f) (by simp [Value.actStored])
        have hlt : b₀ ∈ τ_f.lifetimes := hst.lifetimes_subset (himg.region_mem rfl)
        have hm : b₀ ∈ Ω.hidden.toFinset ∩ (BC.Ty.mutLoan (BC.LftVar.ofOpt β) τ_f).lifetimes :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh, by simp [BC.Ty.lifetimes, hlt]⟩
        rw [hdis] at hm
        exact Finset.notMem_empty b₀ hm

/-- P37 along a structural path below a fake mutable loan, to a mutable borrow: no node on the
    way has a hard initial lifetime. -/
theorem Value.fakeMutLoan_struct_hardInit {γ : Option Lifetime} {v : Value} {R : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hR : v.StructAlong R) (hrM : Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ∀ P' S y, PathElem.loan :: R = P' ++ S → Read (.fakeMutLoan γ v) P' y →
      ∀ a ∈ y.hardInitLfts, False := by
  intro P' S y hPS hy a ha
  cases P' with
  | nil =>
      cases Read.det hy (.base rfl rfl)
      simp [Value.hardInitLfts] at ha
  | cons e P'' =>
      simp only [List.cons_append, List.cons.injEq] at hPS
      obtain ⟨rfl, hR'⟩ := hPS
      obtain ⟨c, hc, hcy⟩ := Read.cons_iff.mp hy
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases S with
      | nil =>
          simp only [List.append_nil] at hR'
          subst hR'
          cases Read.det hcy hrM
          simp [Value.hardInitLfts] at ha
      | cons e' S' =>
          rw [hR'] at hR
          rw [Value.StructAlong.hardInit_strict P'' hR (List.cons_ne_nil _ _) hcy] at ha
          exact Finset.notMem_empty a ha


/-- Below a mutable-borrow image, a mutable borrow type is below the image's mutable borrow type. -/
theorem Env.ArlMBImg.inv {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {img : BC.Ty} {b : Option Lifetime} {τ'_p τ'_c : BC.Ty} (himg : Env.ArlMBImg img b τ'_p τ'_c)
    {α : Option BC.LftVar} {p c : BC.Ty} (h : BC.SubtypeTF D Δ Γ Α (.mutBorrow α p c) img) :
    BC.SubtypeTF D Δ Γ Α (.mutBorrow α p c) (.mutBorrow b τ'_p τ'_c) := by
  simp only [BC.LftVar.monadLift_eq_ofOpt]
  rcases himg with rfl | ⟨a', rfl⟩
  · exact h
  · exact BC.SubtypeTF.resBorrow_img_arlCases h

/-- Below the mutable borrow type of a mutable-borrow image is below the image
    (Subtype-ReservedBorrow-Right). -/
theorem Env.ArlMBImg.intro {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {img : BC.Ty} {b : Option Lifetime} {τ'_p τ'_c : BC.Ty} (himg : Env.ArlMBImg img b τ'_p τ'_c)
    (hwf : img.WellFormed D Δ) {x : BC.Ty}
    (h : BC.SubtypeTF D Δ Γ Α x (.mutBorrow b τ'_p τ'_c)) : BC.SubtypeTF D Δ Γ Α x img := by
  have hp := himg.wf_p hwf
  simp only [BC.LftVar.monadLift_eq_ofOpt] at h
  rcases himg with rfl | ⟨a', rfl⟩
  · exact h
  · exact .resBorrowRight (α := a') (β := b) (τ_p := τ'_c)
      (by simp only [BC.LftVar.monadLift_eq_ofOpt])
      (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using h) hp

/-- A mutable loan type below a reserved-borrow type: Subtype-MutableLoan-Dead-Left, or
    Subtype-ReservedBorrow-Right above a mutable-borrow type (then Dead-Left there,
    `BC.SubtypeTF.mutLoan_structHead_inv`); either way `γ` dead and `σ ≤ res(…)`. -/
theorem BC.SubtypeTF.mutLoan_resBorrow_inv_arlCases {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {σ : BC.Ty} {γ : Option Lifetime}
    {a' b : Option BC.LftVar} {p f : BC.Ty} (hD : D.WellFormed)
    (h : BC.SubtypeTF D Δ Γ Α (.mutLoan γ σ) (.resBorrow a' p b f))
    (hwf : (BC.Ty.mutLoan γ σ).WellFormed D Δ) :
    BC.LftDead Γ γ ∧ BC.SubtypeTF D Δ Γ Α σ (.resBorrow a' p b f) := by
  cases h with
  | mutLoanDeadLeft h0 h1 hd hsub =>
      subst h1
      simp only [BC.Ty.mutLoan.injEq] at h0
      obtain ⟨e, rfl⟩ := h0
      have e' := congrArg BC.LftVar.toFree? e
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e'
      subst e'
      exact ⟨hd, hsub⟩
  | resBorrowRight h1 hsub hwτ =>
      simp only [BC.Ty.resBorrow.injEq] at h1
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
      obtain ⟨hd, hs⟩ := BC.SubtypeTF.mutLoan_structHead_inv hD hsub hwf (.inr trivial)
      exact ⟨hd, .resBorrowRight rfl hs hwτ⟩
  | _ => simp_all

/-- The future types `τ_f` for which the re-check of an activated reserved loan inverts like
    at a structural head (`BC.SubtypeTF.mutLoan_botAt_inv_live_arlCases`): a `⊥`, a structural
    head, or (round 12) a reserved-borrow type. -/
def Env.ArlTopOK (τ : BC.Ty) : Prop :=
  (∃ A, τ = .bot A) ∨ τ.StructHead ∨ ∃ a' p b f, τ = .resBorrow a' p b f

/-- `BC.SubtypeTF.mutLoan_botAt_inv_live` for a future type `τ_f` that may also be a
    reserved-borrow type (`Env.ArlTopOK`): there, `mut_loan γ σ ≤ τ_f` is only
    Subtype-MutableLoan-Dead-Left (`BC.SubtypeTF.mutLoan_resBorrow_inv_arlCases`). -/
theorem BC.SubtypeTF.mutLoan_botAt_inv_live_arlCases {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {σ τ_f : BC.Ty} {γ β : Option Lifetime}
    (hD : D.WellFormed) (h : BC.SubtypeTF D Δ Γ Α (.mutLoan γ σ) (.mutLoan β τ_f))
    (hwf : (BC.Ty.mutLoan γ σ).WellFormed D Δ)
    (hσ : σ.StructHead) (hτ : Env.ArlTopOK τ_f) :
    (BC.LftLe Γ γ β ∧ BC.SubtypeTF D Δ Γ Α σ τ_f) ∨
      (BC.LftDead (Γ.killOpt β) γ ∧ BC.SubtypeTF D Δ (Γ.killOpt β) Α σ τ_f ∧
        BC.Forgettable D Δ Γ Α true σ) := by
  rcases hτ with hb | hs | ⟨a', p, b, f, rfl⟩
  · exact BC.SubtypeTF.mutLoan_botAt_inv_live hD h hwf hσ (.inl hb)
  · exact BC.SubtypeTF.mutLoan_botAt_inv_live hD h hwf hσ (.inr hs)
  cases h with
  | refl he =>
      simp only [BC.Ty.mutLoan.injEq] at he
      obtain ⟨-, rfl⟩ := he
      exact hσ.elim
  | mutLoan h0 h1 hle hsub =>
      simp only [BC.Ty.mutLoan.injEq] at h0 h1
      obtain ⟨e0, rfl⟩ := h0
      obtain ⟨e1, rfl⟩ := h1
      have e0' := congrArg BC.LftVar.toFree? e0
      have e1' := congrArg BC.LftVar.toFree? e1
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e0' e1'
      subst e0' e1'
      exact .inl ⟨hle, hsub⟩
  | mutLoanDeadLeft h0 h1 hd hsub =>
      subst h1
      simp only [BC.Ty.mutLoan.injEq] at h0
      obtain ⟨e, rfl⟩ := h0
      have e' := congrArg BC.LftVar.toFree? e
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e'
      subst e'
      rcases BC.SubtypeTF.structHead_mutLoan_inv_wvs hsub hσ with hs | ⟨hs, hf⟩
      · exact .inl ⟨.deadLe hd, hs⟩
      · exact .inr ⟨(BC.Ctx.Le.kill_self Γ β).lftDead hd, hs, hf⟩
  | mutLoanRightForget h0 h1 hsub hf =>
      subst h0
      simp only [BC.Ty.mutLoan.injEq] at h1
      obtain ⟨e, rfl⟩ := h1
      have e' := congrArg BC.LftVar.toFree? e
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e'
      subst e'
      obtain ⟨hd, hs⟩ := BC.SubtypeTF.mutLoan_resBorrow_inv_arlCases hD hsub hwf
      have hh := hf.forgetHead hD hwf
      simp only [BC.ForgetHead] at hh
      exact .inr ⟨hd, hs, hh.2.1⟩
  | mutLoanRight h0 h1 hsub =>
      subst h0
      simp only [BC.Ty.mutLoan.injEq] at h1
      obtain ⟨-, rfl⟩ := h1
      obtain ⟨hd, hs⟩ := BC.SubtypeTF.mutLoan_resBorrow_inv_arlCases hD hsub hwf
      exact .inl ⟨.deadLe hd, hs⟩
  | _ => simp_all

open Classical in
/-- **The region cases below a visible activated reserved loan** (walk branch (b), any frame):
    `M = MB(ℓ, α₀, some α, τ_p_0, τ_p, w)` at a structural path `R` of the given-back value `v` of
    `u = ARL(a, τ_p₁, τ_c₁, β, τ_f, FML(γ, v))`, read at a visible path of a named binding, with
    `α` hidden and unprotected. Either `τ_f` has a node without a structural head (a `⊥`, a loan,
    a reserved node, …) at a prefix of `M`'s image path, or `M`'s image in `τ_f` is a mutable
    borrow type `&b mut (τ'_p | τ'_c)` with `b` dead in the re-check context `kill(Γ^Ω, β)` (the
    context of Subtype-MutableLoan-RightForget; `Γ^Ω` itself through the congruence, a weaker
    context) — or, round 11, a reserved-borrow type reached by Subtype-ReservedBorrow-Right from such
    a mutable borrow type (`Env.ArlMBImg`; `τ_f` has a structural head, or — round 12 — is
    that reserved-borrow type itself, `R = []`: `Env.ArlTopOK`). A region live there is
    excluded: it is not hidden (`Env.activated_region_visible`),
    hence `Γ`-live, and `&α mut ≤ &b mut` gives `b ≤ α`, which protects `α`
    (`Env.prot_of_liveLe`). -/
theorem Env.arlImage_cases {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω)
    {p : Nat} {x : String}
    {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {γ : Option Lifetime} {v : Value} {R : PathElems}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[p]? = some (.named x, root)) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hrM : Read v R (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
    (hα : α ∈ Ω.hidden) (hαp : α ∉ Env.prot Γ Ω) :
    (∃ P₁ P₂ τ₁, PathElems.toBCS R = P₁ ++ P₂ ∧ BC.Ty.StructAt τ_f P₁ τ₁ ∧
      ¬ τ₁.StructHead) ∨
    (∃ (b : Option Lifetime) (τ'_p τ'_c img : BC.Ty) (Γ' : BC.LftCtx) (Α' : BC.LftSet),
      BC.Ty.StructAt τ_f (PathElems.toBCS R) img ∧ Env.ArlMBImg img b τ'_p τ'_c ∧
      Env.ArlTopOK τ_f ∧
      (Γ' = Env.hctx Γ Ω ∨ Γ' = (Env.hctx Γ Ω).killOpt β) ∧
      BC.SubtypeTF D Δ.toBC Γ' Α' (.mutBorrow (some α) τ_p w.toBC) (.mutBorrow b τ'_p τ'_c) ∧
      (Γ' = Env.hctx Γ Ω → ∀ η, some η ∈ Α' → Env.NotHiddenOrUp Γ Ω η) ∧
      BC.LftDead Γ' b ∧
      BC.SubtypeTF D Δ.toBC Γ' (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC τ_f ∧
      ((Γ' = Env.hctx Γ Ω ∧ BC.LftLe (Env.hctx Γ Ω) γ β) ∨
        (Γ' = (Env.hctx Γ Ω).killOpt β ∧ BC.LftDead Γ' γ ∧
          BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) true
            v.toBC))) ∨
    ∃ Γ' : BC.LftCtx, (Γ' = Env.hctx Γ Ω ∨ Γ' = (Env.hctx Γ Ω).killOpt β) ∧
      BC.SubtypeTF.DeadRightAlong D Δ.toBC Γ' (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC τ_f
        (PathElems.toBCS R) ∧
      BC.SubtypeTF D Δ.toBC Γ' (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC τ_f ∧
      ((Γ' = Env.hctx Γ Ω ∧ BC.LftLe (Env.hctx Γ Ω) γ β) ∨
        (Γ' = (Env.hctx Γ Ω).killOpt β ∧ BC.LftDead Γ' γ ∧
          BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) true
            v.toBC)) := by
  have hD : D.WellFormed := hwf.declsWf
  have hQs : root.FoldedSpineAlong Q :=
    Value.PinAlong.foldedSpine Q (Value.PinAlong.of_visibleAlong hvis)
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ (List.mem_of_getElem? hget))
    hQs
  obtain ⟨-, -, hwfc, hty⟩ := hwfK
  have hwfσc : (Value.fakeMutLoan γ v).toBC.WellFormed D Δ.toBC := (hwfc.weak hD).toBCWF
  have htf := BC.Subtype.toTransFree hD hwfσc hty
  simp only [Value.toBC] at htf hwfσc
  have hσR := Read.structAt_toBC hrM hR
  simp only [Value.toBC] at hσR
  have hσ : v.toBC.StructHead := hσR.structHead trivial
  by_cases hτ : Env.ArlTopOK τ_f
  swap
  · refine .inl ⟨[], PathElems.toBCS R, τ_f, rfl, .nil, fun h => hτ (.inr (.inl h))⟩
  -- the re-check context: `Γ^Ω` (congruence) or `kill(Γ^Ω, β)` (RightForget)
  obtain ⟨Γ', hΓ', hsub, hrchk⟩ : ∃ Γ', (Γ' = Env.hctx Γ Ω ∨ Γ' = (Env.hctx Γ Ω).killOpt β) ∧
      BC.SubtypeTF D Δ.toBC Γ' (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC τ_f ∧
      ((Γ' = Env.hctx Γ Ω ∧ BC.LftLe (Env.hctx Γ Ω) γ β) ∨
        (Γ' = (Env.hctx Γ Ω).killOpt β ∧ BC.LftDead Γ' γ ∧
          BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) true
            v.toBC)) := by
    rcases BC.SubtypeTF.mutLoan_botAt_inv_live_arlCases hD htf hwfσc hσ hτ with
      ⟨hle, hs⟩ | ⟨hd, hs, hf⟩
    · exact ⟨_, .inl rfl, hs, .inl ⟨rfl, hle⟩⟩
    · exact ⟨_, .inr rfl, hs, .inr ⟨rfl, hd, hf⟩⟩
  have hwfv : v.toBC.WellFormed D Δ.toBC := (BC.Ty.WellFormed.mutLoan_iff.mp hwfσc).1
  rcases BC.SubtypeTF.structPath_inv hσR hwfv hsub with ⟨t, ht, hst, -⟩ |
      ⟨P₁, e, P₂, τ₁, hP, hτ₁, hn⟩ | hdr
  rotate_left
  · exact .inl ⟨P₁, e :: P₂, τ₁, hP, hτ₁, hn⟩
  · exact .inr (.inr ⟨Γ', hΓ', hdr, hsub, hrchk⟩)
  have hΑ' := BC.Ty.alphaS_le_arlCases (Γ := Γ') (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC
    (PathElems.toBCS R)
  set Α' := BC.Ty.alphaS Γ' (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC (PathElems.toBCS R)
  by_cases hcase : t.StructHead ∨
      ∃ (a' b : Option Lifetime) (p' c' : BC.Ty), t = .resBorrow a' c' b p'
  swap
  · exact .inl ⟨PathElems.toBCS R, [], t, by simp, ht, fun h => hcase (.inl h)⟩
  simp only [BC.LftVar.monadLift_eq_ofOpt] at hst
  obtain ⟨b, τ'_p, τ'_c, himg, hst, hle'⟩ : ∃ (b : Option Lifetime) (τ'_p τ'_c : BC.Ty),
      Env.ArlMBImg t b τ'_p τ'_c ∧
      BC.SubtypeTF D Δ.toBC Γ' Α' (.mutBorrow (BC.LftVar.ofOpt (some α)) τ_p w.toBC)
        (.mutBorrow (BC.LftVar.ofOpt b) τ'_p τ'_c) ∧
      BC.LftLe Γ' b (some α) := by
    rcases hcase with hth | ⟨a', b, τ'_p, τ'_c, rfl⟩
    · obtain ⟨b, τ'_p, τ'_c, rfl, hle'⟩ := BC.SubtypeTF.mutBorrow_structHead_arlCases hst hth
      exact ⟨b, τ'_p, τ'_c, .inl rfl, hst, hle'⟩
    · simp only [BC.LftVar.monadLift_eq_ofOpt] at hst
      have h' := BC.SubtypeTF.resBorrow_img_arlCases hst
      have h'' : BC.SubtypeTF D Δ.toBC Γ' Α' (.mutBorrow (some α) τ_p w.toBC)
          (.mutBorrow b τ'_p τ'_c) := by
        simp only [BC.LftVar.monadLift_eq_ofOpt]
        exact h'
      exact ⟨b, τ'_p, τ'_c, .inr ⟨a', by simp only [BC.LftVar.monadLift_eq_ofOpt]⟩, h',
        BC.SubtypeTF.mutBorrow_lftLe h''⟩
  have hΓl : ∀ z, z ∈ Γ'.live → z ∈ (Env.hctx Γ Ω).live := by
    intro z hz
    rcases hΓ' with rfl | rfl
    · exact hz
    · cases β with
      | none => exact hz
      | some β₀ => exact (Finset.mem_filter.mp hz).1
  have hfree : Γ' = Env.hctx Γ Ω → ∀ η, some η ∈ Α' → Env.NotHiddenOrUp Γ Ω η := by
    rintro rfl η hη
    exact Env.hiddenFree_of_le_alphaAt hhw hup hget hvis hΑ' η hη
  refine .inr (.inl ⟨b, τ'_p, τ'_c, t, Γ', Α', ht, himg, hτ, hΓ',
    by simp only [BC.LftVar.monadLift_eq_ofOpt] at hst ⊢; exact hst, hfree, ?_, hsub, hrchk⟩)
  cases b with
  | none => exact (.emptyDead rfl)
  | some b₀ =>
      by_cases hb : b₀ ∈ Γ'.live
      swap
      · exact .dead rfl hb
      exfalso
      have hbl : b₀ ∈ (Env.hctx Γ Ω).live := hΓl b₀ hb
      have hle : BC.LftLe (Env.hctx Γ Ω) (some b₀) (some α) := by
        rcases hΓ' with rfl | rfl
        · exact hle'
        · rcases BC.LftLe.of_kill_arlCases hle' with hd | h
          · cases hd with
            | emptyDead hα_eq => cases hα_eq
            | dead hα_eq hn => cases hα_eq; exact absurd hb hn
          · exact h
      rcases (Env.hctx_live_mem_iff Γ Ω b₀).mp hbl with hg | hh
      · exact hαp (Env.prot_of_liveLe hhw hg hα hle)
      · have hdis := Env.activated_region_visible hhw hget hrK hvis
          (τ := .mutLoan (BC.LftVar.ofOpt β) τ_f) (by simp [Value.actStored])
        have hlt : b₀ ∈ τ_f.lifetimes := ht.lifetimes_subset (himg.region_mem rfl)
        have hm : b₀ ∈ Ω.hidden.toFinset ∩ (BC.Ty.mutLoan (BC.LftVar.ofOpt β) τ_f).lifetimes :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh, by simp [BC.Ty.lifetimes, hlt]⟩
        rw [hdis] at hm
        exact Finset.notMem_empty b₀ hm

/-- **`M`'s full form at a dead region of `u`'s future type, for an endable root** (the
    `endable` route, `reports/bc3-inv-exitlive-arl.md` §3.2): in the congruence outcome of
    `Env.arlImage_cases` (context `Γ^Ω`, a hidden-free index), with `b` dead in `Γ^Ω`, and the
    root's BC view endable in `Γ`: `Γ^Ω ⊢ toBC w ≤ τ_p`. `endable` reaches `τ_f`
    (`Value.endable_arl_future_root`) and descends to `&b mut (τ'_p | τ'_c)` (`endable_structAt`),
    moves to `Γ^Ω` (hidden-free: `Env.activated_region_visible`), and gives `τ'_c ≤ τ'_p` at the
    dead `b`; `HasType.full_of_endable_deadRegion` chains it with `M`'s typing at its image. Round
    m3: or `M` is related to its image only by Subtype-MutableBorrow-Dead-Right (the WRAP-DR data,
    `HasType.full_of_endable_deadRegion`'s second outcome). -/
theorem Env.arlDeadFull_of_endable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω)
    {p : Nat} {x : String}
    {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} {R : BC.PathElems} {α : Lifetime}
    {τ_p : BC.Ty} {w : Value} {b : Option Lifetime} {τ'_p τ'_c : BC.Ty} {Α' : BC.LftSet}
    (hget : Ω.bindings[p]? = some (.named x, root)) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c))
    (hE : root.toBC.Endable D Δ.toBC Γ)
    (hst : BC.Ty.StructAt τ_f R (.mutBorrow b τ'_p τ'_c))
    (hsub : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' (.mutBorrow (some α) τ_p w.toBC)
      (.mutBorrow b τ'_p τ'_c))
    (hfree : ∀ η, some η ∈ Α' → Env.NotHiddenOrUp Γ Ω η)
    (hα : α ∈ Ω.hidden) (hαp : α ∉ Env.prot Γ Ω) (hb : BC.LftDead (Env.hctx Γ Ω) b) :
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p ∨
      (BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false (.mutBorrow (some α) τ_p w.toBC) ∧
        BC.Compat D (.mutBorrow (some α) τ_p w.toBC) (.mutBorrow b τ'_p τ'_c)) := by
  have hD : D.WellFormed := hwf.declsWf
  have hQs : root.FoldedSpineAlong Q :=
    Value.PinAlong.foldedSpine Q (Value.PinAlong.of_visibleAlong hvis)
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ (List.mem_of_getElem? hget))
    hQs
  obtain ⟨-, hbcwf, -, -⟩ := hwfK
  have hτfwf : τ_f.WellFormed D Δ.toBC := (BC.Ty.WellFormed.resLoan_iff.mp hbcwf).2.2.2.2.1
  have hiwf : (BC.Ty.mutBorrow b τ'_p τ'_c).WellFormed D Δ.toBC := hst.wellFormed hτfwf
  have hτf := Value.endable_arl_future_root hE hvis hrK
  have hi := endable_structAt hst hτf
  have hdis := Env.activated_region_visible hhw hget hrK hvis
    (τ := .mutLoan (BC.LftVar.ofOpt β) τ_f) (by simp [Value.actStored])
  have hX : ∀ z ∈ Ω.hidden, z ∉ (BC.Ty.mutBorrow b τ'_p τ'_c).lifetimes := by
    intro z hz hzl
    have hm : z ∈ Ω.hidden.toFinset ∩ (BC.Ty.mutLoan (BC.LftVar.ofOpt β) τ_f).lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hz,
        by simp [BC.Ty.lifetimes, hst.lifetimes_subset hzl]⟩
    rw [hdis] at hm
    exact Finset.notMem_empty z hm
  have hih := BC.Ty.Endable.hctx_of_not_mem (Ω := Ω) hD hi hX hiwf.toL (hiwf.closed _)
  exact HasType.full_of_endable_deadRegion hsub
    (Env.filterLe_hiddenUnprot_dead hhw hup hα hαp hfree) hih hb

/-- **The dead clause of a mutable-borrow image from `endable`**: at a dead region `b`, BC's
    `endable` of `&b mut (τ'_p | τ'_c)` (its `mutBorrow` clause) or of the reserved-borrow type
    `res(a', τ'_c, b, τ'_p)` above it (its `resBorrow` clause) gives `τ'_c ≤ τ'_p` at `∅`. -/
theorem Env.ArlMBImg.endable_dead {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {img : BC.Ty} {b : Option Lifetime} {τ'_p τ'_c : BC.Ty}
    (himg : Env.ArlMBImg img b τ'_p τ'_c) (h : img.Endable D Δ Γ) (hb : BC.LftDead Γ b) :
    BC.Subtype D Δ Γ ∅ τ'_c τ'_p := by
  rcases himg with rfl | ⟨a', rfl⟩
  · exact endable_mutBorrow_dead (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using h) hb
  · cases h with
    | resBorrow hv _ hd =>
        simp only [BC.Ty.resBorrow.injEq] at hv
        obtain ⟨-, rfl, e, rfl⟩ := hv
        have e' := congrArg BC.LftVar.toFree? e
        simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e'
        subst e'
        exact hd hb
    | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | mutLoan hv | shrLoan hv
    | resLoan hv | box hv | bot hv | fnPtr hv | adtPending hv | adt hv | cons hv | symbolic hv
    | ifThenElse hv | variants hv => simp only [reduceCtorEq] at hv

/-- **`toBC w ≤ τ'_c ≤ τ'_p ≤ τ_p` from a dead clause** (`HasType.full_of_endable_deadRegion`
    with the dead clause `τ'_c ≤ τ'_p` given directly): `M = MB(…, some α, …, τ_p, w)` typed
    against `&b mut (τ'_p | τ'_c)` at an index whose filter below `α` is dead; or (round m4, W-DR;
    the former use of #2 `SubtypeTF.mutBorrow_inv_deadRight`) `M` is related to `&b mut (τ'_p | τ'_c)`
    only by Subtype-MutableBorrow-Dead-Right, and the WRAP-DR data is returned instead (the full
    form is FALSE there in reachable states, CEX-N of `reports/bc3-atk-fnorm.md`). -/
theorem HasType.full_of_deadClause {D : BC.DeclCtx} {Δ : TyVarCtx} {Θ : BC.LftCtx}
    {Α : BC.LftSet} {α : Lifetime} {τ_p : BC.Ty} {w : Value} {b : Option Lifetime}
    {τ'_p τ'_c : BC.Ty}
    (hM : BC.SubtypeTF D Δ.toBC Θ Α (.mutBorrow (some α) τ_p w.toBC)
      (.mutBorrow b τ'_p τ'_c))
    (hfilt : ∀ γ ∈ BC.LftSet.filterLe Θ (some α) Α, BC.LftDead Θ γ)
    (hcp : BC.Subtype D Δ.toBC Θ ∅ τ'_c τ'_p) :
    HasType D Δ Θ ∅ w τ_p ∨
      (BC.Forgettable D Δ.toBC Θ Α false (.mutBorrow (some α) τ_p w.toBC) ∧
        BC.Compat D (.mutBorrow (some α) τ_p w.toBC) (.mutBorrow b τ'_p τ'_c)) := by
  unfold HasType
  cases hM with
  | refl he =>
      simp only [BC.Ty.mutBorrow.injEq] at he
      obtain ⟨-, rfl, rfl⟩ := he
      exact .inl hcp
  | mutBorrow h0 h1 _ hp hc _ =>
      simp only [BC.Ty.mutBorrow.injEq] at h0 h1
      obtain ⟨e0, rfl, rfl⟩ := h0
      obtain ⟨-, rfl, rfl⟩ := h1
      have e0' := congrArg BC.LftVar.toFree? e0
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e0'
      subst e0'
      have hc' := (hc.retarget_alpha (Α' := ∅) fun γ hγ => .inl (hfilt γ hγ)).toSubtype
      exact .inl (BC.Subtype.trans (BC.Subtype.trans hc' hcp) hp.toSubtype)
  | mutBorrowDeadRight h1 _ hf _ hc =>
      exact .inr ⟨hf, by rw [h1]; exact hc⟩
  | _ => simp_all

end BorrowCheck.LLBCA
