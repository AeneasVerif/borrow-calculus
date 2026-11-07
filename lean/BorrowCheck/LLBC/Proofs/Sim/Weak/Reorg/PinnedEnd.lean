module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.CycleCreation
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Relocation
@[expose] public section

/-!
# Weak well-formedness across the pinned-borrow kill rules

`ReorgEnd-PinnedMutableBorrow-Kill` gives the content of a pinned mutable borrow back to its loan,
exactly like `ReorgEnd-MutableBorrow-Kill` (`Env.WeakWellFormed.giveBack_extracted` is generic in
the borrow). `ReorgEnd-PinnedMutableBorrow-Cyclic` is reduced to `ReorgEnd-MutableBorrow-Cyclic`:
the pinned borrow is first unpinned into the mutable borrow with the same content
(`Env.WeakWellFormed.unpin`), the cyclic pair is created
(`Env.WeakWellFormed.create_cyclic_pair`), and the stored current view of the cyclic borrow is
finally replaced by the pinned one.
-/

namespace BorrowCheck.LLBCA

namespace WeakHeads

/-- The borrow heads before and after unpinning the pinned borrow of `ℓ`: equal, or that pinned
    borrow turned into the mutable borrow with the same promise shape. -/
def UnpinRel (ℓ : LoanId) (s : BC.Shape) (b b' : Option (Nat × LoanId × BC.Shape × BC.LftSet)) :
    Prop :=
  b = b' ∨ (b = some (4, ℓ, s, ∅) ∧ b' = some (0, ℓ, s, ∅))

theorem UnpinRel.borrow_map {ℓ : LoanId} {s : BC.Shape}
    {b b' : Option (Nat × LoanId × BC.Shape × BC.LftSet)}
    (h : UnpinRel ℓ s b b') : b.map (fun p => p.2.1) = b'.map (fun p => p.2.1) := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · rfl
  · rfl

theorem UnpinRel.eq_of_left {ℓ : LoanId} {s : BC.Shape}
    {b b' : Option (Nat × LoanId × BC.Shape × BC.LftSet)}
    (hb : b ≠ some (4, ℓ, s, ∅)) (h : UnpinRel ℓ s b b') : b = b' := by
  rcases h with h | ⟨h, -⟩
  · exact h
  · exact (hb h).elim

theorem UnpinRel.eq_of_right {ℓ : LoanId} {s : BC.Shape}
    {b b' : Option (Nat × LoanId × BC.Shape × BC.LftSet)}
    (hb : b' ≠ some (0, ℓ, s, ∅)) (h : UnpinRel ℓ s b b') : b = b' := by
  rcases h with h | ⟨-, h⟩
  · exact h
  · exact (hb h).elim

end WeakHeads

theorem Env.WeakWellFormed.heads_transport_unpin
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {ℓ : LoanId} {s : BC.Shape}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hb : ∀ p ∈ Ω'.bindings, p.2.WeakWellFormed D Δ)
    (hloan : ∃ (π_l : Path) (vis : Bool) (α₀ α : Lifetime) (τ_f : BC.Value)
      (τs : List BC.Value), EnvRead Ω π_l (.mutLoan vis ℓ α₀ α τ_f τs) ∧ τ_f.shape = s)
    (hforward : ∀ {π v}, EnvRead Ω π v → ∃ w, EnvRead Ω' π w ∧
      WeakHeads.loan v = WeakHeads.loan w ∧
      WeakHeads.UnpinRel ℓ s (WeakHeads.borrow v) (WeakHeads.borrow w))
    (hback : ∀ {π w}, EnvRead Ω' π w → ∃ v, EnvRead Ω π v ∧
      WeakHeads.loan v = WeakHeads.loan w ∧
      WeakHeads.UnpinRel ℓ s (WeakHeads.borrow v) (WeakHeads.borrow w)) :
    Ω'.WeakWellFormed D Δ Γ := by
  refine ⟨hs.declsWf, hs.tyVarsWf, hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro π π' k v v' hr hr' hid hid'
    obtain ⟨v₀, h₀, he₀, hb₀⟩ := hback hr
    obtain ⟨v₁, h₁, he₁, hb₁⟩ := hback hr'
    apply hs.loanUnique h₀ h₁
    · simpa only [WeakHeads.loan_id, he₀] using hid
    · simpa only [WeakHeads.loan_id, he₁] using hid'
  · intro π π' k v v' hr hr' hid hid'
    obtain ⟨v₀, h₀, he₀, hb₀⟩ := hback hr
    obtain ⟨v₁, h₁, he₁, hb₁⟩ := hback hr'
    apply hs.borrowUnique h₀ h₁
    · rw [WeakHeads.borrow_id] at hid ⊢; rw [hb₀.borrow_map]; exact hid
    · rw [WeakHeads.borrow_id] at hid' ⊢; rw [hb₁.borrow_map]; exact hid'
  · intro π vis k α₀ α tf ts hr
    obtain ⟨v₀, h₀, he₀, hb₀⟩ := hback hr
    obtain ⟨vis₀, γ₀, γ, tf₀, ts₀, rfl, hf⟩ := WeakHeads.mutLoan he₀
    obtain ⟨π_b, β₀, β, tp₀, tp, vc, hbr, hc⟩ := hs.mlToMb h₀
    rcases hbr with hbr | ⟨τ_c, hbr⟩
    · obtain ⟨v', hbr', hl', hb'⟩ := hforward hbr
      have hb' := hb'.eq_of_left (by simp [WeakHeads.borrow])
      obtain ⟨δ₀, δ, tp₀', tp', vc', rfl, hp⟩ := WeakHeads.mutBorrow hb'.symm
      exact ⟨π_b, δ₀, δ, tp₀', tp', vc', Or.inl hbr',
        BC.Compat.ofShapeRec (hr.weak_value hb).1.toL (hbr'.weak_value hb).2.2.1.toL
          (hr.weak_value hb).1.closed (hbr'.weak_value hb).2.2.1.closed
          (hf.symm.trans (hc.toShape.trans hp.symm))⟩
    · obtain ⟨v', hbr', hl', hb'⟩ := hforward hbr
      rcases hb' with hb' | ⟨hk, hb'⟩
      · obtain ⟨δ₀, δ, tp₀', tp', tc', vc', rfl, hp⟩ := WeakHeads.pinnedBorrow hb'.symm
        exact ⟨π_b, δ₀, δ, tp₀', tp', vc', Or.inr ⟨tc', hbr'⟩,
          BC.Compat.ofShapeRec (hr.weak_value hb).1.toL (hbr'.weak_value hb).2.2.2.1.toL
            (hr.weak_value hb).1.closed (hbr'.weak_value hb).2.2.2.1.closed
            (hf.symm.trans (hc.toShape.trans hp.symm))⟩
      · simp only [WeakHeads.borrow, Option.some.injEq, Prod.mk.injEq] at hk
        obtain ⟨-, rfl, hsk, -⟩ := hk
        obtain ⟨δ₀, δ, tp₀', tp', vc', rfl, hp⟩ := WeakHeads.mutBorrow hb'
        exact ⟨π_b, δ₀, δ, tp₀', tp', vc', Or.inl hbr',
          BC.Compat.ofShapeRec (hr.weak_value hb).1.toL (hbr'.weak_value hb).2.2.1.toL
            (hr.weak_value hb).1.closed (hbr'.weak_value hb).2.2.1.closed
            (hf.symm.trans (hc.toShape.trans (hsk.trans hp.symm)))⟩
  · intro π k β₀ β pin tp vc hr
    obtain ⟨v₀, h₀, he₀, hb₀⟩ := hback hr
    rcases hb₀ with hb₀ | ⟨hb₀, hk⟩
    · obtain ⟨γ₀, γ, pin₀, tp₀, vc₀, rfl, hp⟩ := WeakHeads.mutBorrow hb₀
      obtain ⟨π_l, vis, α₀, α, tf, ts, hl, hc⟩ := hs.mbToMl h₀
      obtain ⟨v', hl', hloanEq, hborrow⟩ := hforward hl
      obtain ⟨vis', δ₀, δ, tf', ts', rfl, hf⟩ := WeakHeads.mutLoan hloanEq.symm
      exact ⟨π_l, vis', δ₀, δ, tf', ts', hl',
        BC.Compat.ofShapeRec (hl'.weak_value hb).1.toL (hr.weak_value hb).2.2.1.toL
          (hl'.weak_value hb).1.closed (hr.weak_value hb).2.2.1.closed
          (hf.trans (hc.toShape.trans hp))⟩
    · simp only [WeakHeads.borrow, Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨-, rfl, hsk, -⟩ := hk
      obtain ⟨π_l, vis, α₀, α, tf, ts, hl, hshape⟩ := hloan
      obtain ⟨v', hl', hloanEq, hborrow⟩ := hforward hl
      obtain ⟨vis', δ₀, δ, tf', ts', rfl, hf⟩ := WeakHeads.mutLoan hloanEq.symm
      exact ⟨π_l, vis', δ₀, δ, tf', ts', hl',
        BC.Compat.ofShapeRec (hl'.weak_value hb).1.toL (hr.weak_value hb).2.2.1.toL
          (hl'.weak_value hb).1.closed (hr.weak_value hb).2.2.1.closed
          (hf.trans (hshape.trans hsk.symm))⟩
  · intro π vis k A α tf ts hr
    obtain ⟨v₀, h₀, he₀, hb₀⟩ := hback hr
    obtain ⟨vis₀, γ, tf₀, ts₀, rfl, hf⟩ := WeakHeads.cyclicLoan he₀
    obtain ⟨π_b, β, tp₀, tp, tc₀, tc, vc, hbr, hc⟩ := hs.cmlToCmb h₀
    obtain ⟨v', hbr', hl', hb'⟩ := hforward hbr
    have hb' := hb'.eq_of_left (by simp [WeakHeads.borrow])
    obtain ⟨δ, tp'₀, tp', tc'₀, tc', vc', rfl, hp⟩ := WeakHeads.cyclicBorrow hb'.symm
    exact ⟨π_b, δ, tp'₀, tp', tc'₀, tc', vc', hbr',
      BC.Compat.ofShapeRec (hbr'.weak_value hb).2.2.1.toBC ((hr.weak_value hb).1).toL
        (hbr'.weak_value hb).2.2.1.toBC_closed ((hr.weak_value hb).1).closed
        (hp.trans (hc.toShape.trans hf))⟩
  · intro π k A β tp₀ tp tc₀ tc vc hr
    obtain ⟨v₀, h₀, he₀, hb₀⟩ := hback hr
    have hb₀ := hb₀.eq_of_right (by simp [WeakHeads.borrow])
    obtain ⟨γ, sp₀, sp, sc₀, sc, vc₀, rfl, hp⟩ := WeakHeads.cyclicBorrow hb₀
    obtain ⟨π_l, vis, α, tf, ts, hl, hc⟩ := hs.cmbToCml h₀
    obtain ⟨v', hl', hloanEq, hborrow⟩ := hforward hl
    obtain ⟨vis', δ, tf', ts', rfl, hf⟩ := WeakHeads.cyclicLoan hloanEq.symm
    exact ⟨π_l, vis', δ, tf', ts', hl',
      BC.Compat.ofShapeRec (hr.weak_value hb).2.2.1.toBC ((hl'.weak_value hb).1).toL
        (hr.weak_value hb).2.2.1.toBC_closed ((hl'.weak_value hb).1).closed
        (hp.symm.trans (hc.toShape.trans hf.symm))⟩
  · intros; rename_i hl hr
    obtain ⟨vl, hl₀, he_l, hm_l⟩ := hback hl
    obtain ⟨vr, hr₀, he_r, hm_r⟩ := hback hr
    have hm_r := hm_r.eq_of_right (by simp [WeakHeads.borrow])
    have hwl := hl.weak_value hb
    have hwr := hr.weak_value hb
    exact hs.reserved_heads hl₀ hr₀ he_l hm_r hwl.2.2.2.2.1 hwr.1 hwr.2.2.1
  · intros; rename_i hl hr
    obtain ⟨vl, hl₀, he_l, hm_l⟩ := hback hl
    obtain ⟨vr, hr₀, he_r, hm_r⟩ := hback hr
    have hm_r := hm_r.eq_of_right (by simp [WeakHeads.borrow])
    have hwl := hl.weak_value hb
    have hwr := hr.weak_value hb
    exact hs.cyclic_reserved_heads hl₀ hr₀ he_l hm_r hwl.2.1 hwr.1 hwr.2.1

/-- Unpinning a pinned mutable borrow whose loan is present: the mutable borrow with the same
    content and promise keeps weak well-formedness. -/
theorem Env.WeakWellFormed.unpin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π π_l : Path} {ℓ : LoanId} {α₀ α_l₀ α_l : Lifetime} {β_c : Option Lifetime} {vis : Bool}
    {τ_p_0 τ_p τ_c τ_f : BC.Value} {τs : List BC.Value} {v_c : Value}
    (hs : Ω.WeakWellFormed D Δ Γ) (hr : EnvRead Ω π (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c))
    (hl : EnvRead Ω π_l (.mutLoan vis ℓ α_l₀ α_l τ_f τs))
    (hw : EnvWrite Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) Ω') :
    Ω'.WeakWellFormed D Δ Γ := by
  have hold := hs.read hr
  have hnew : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).WeakWellFormed D Δ :=
    ⟨hold.2.1.trans hold.1.symm, hold.2.2.1, hold.2.2.2.1, hold.2.2.2.2.2.1,
      hold.2.2.2.2.2.2⟩
  have hc : BC.Compat D (Value.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c).toBC
      (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).toBC := by
    simp only [Value.toBC]
    exact .mutBorrow rfl rfl (.refl rfl) hold.2.1.symm
  have hchildren : ∀ e, (Value.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c).childAt e =
      (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).childAt e := by
    intro e
    cases e with
    | var | deref | loan | bot | cycle | field | ifThenElse => rfl
  have hheads : WeakHeads.UnpinRel ℓ τ_p.shape
      (WeakHeads.borrow (Value.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c))
      (WeakHeads.borrow (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c)) :=
    Or.inr ⟨rfl, rfl⟩
  have hloan : ∃ (π_l : Path) (vis : Bool) (α₀ α : Lifetime) (τ_f : BC.Value)
      (τs : List BC.Value), EnvRead Ω π_l (.mutLoan vis ℓ α₀ α τ_f τs) ∧
        τ_f.shape = τ_p.shape := by
    obtain ⟨π_b, β₀, β, σ_p_0, σ_p, w, hbr, hcompat⟩ := hs.mlToMb hl
    rcases hbr with hbr | ⟨σ_c, hbr⟩
    · have hpath := hs.borrowUnique hr hbr rfl rfl
      subst hpath
      cases hr.det hbr
    · have hpath := hs.borrowUnique hr hbr rfl rfl
      subst hpath
      cases hr.det hbr
      exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hl, hcompat.toShape⟩
  have hb := hw.weak_bindings hs.declsWf hs.tyVarsWf hs.bindingsWf hnew hr hc
  apply hs.heads_transport_unpin hb hloan
  · intro π' v hread
    obtain ⟨u, hu, hlEq, hm⟩ := (hw.reverse hr).read_heads_rel
      (R := fun a b => WeakHeads.UnpinRel ℓ τ_p.shape b a) (fun b => Or.inl rfl) hs.declsWf
      hs.tyVarsWf hb hw.readback (BC.Compat.symm hc) (fun e => (hchildren e).symm)
      ⟨rfl, hheads⟩ hread
    exact ⟨u, hu, hlEq.symm, hm⟩
  · intro π' v hread
    exact hw.read_heads_rel (R := WeakHeads.UnpinRel ℓ τ_p.shape) (fun b => Or.inl rfl)
      hs.declsWf hs.tyVarsWf hs.bindingsWf hr hc hchildren ⟨rfl, hheads⟩ hread

theorem Read.pointer_leaf_pinnedMutBorrow_bot {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime}
    {tp₀ tp tc τ : BC.Value} {P : PathElems} {r : Value}
    (h : Read (.pinnedMutBorrow ℓ α₀ β_c tp₀ tp tc (.bot none τ)) P r)
    (hp : r.loanId ≠ none ∨ r.mutBorrowId ≠ none) :
    r = .pinnedMutBorrow ℓ α₀ β_c tp₀ tp tc (.bot none τ) := by
  cases P with
  | nil => exact h.det (.base rfl rfl)
  | cons e P =>
      obtain ⟨u, hu, hr⟩ := Read.cons_iff.mp h
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hu
          subst u
          obtain ⟨hP, rfl⟩ := OperandSafety.read_leaf_self (by simp [Value.childAt]) hr
          simp [Value.loanId, Value.mutBorrowId] at hp
      | var | loan | bot | cycle | field i | ifThenElse => simp [Value.childAt] at hu

/-- `ReorgEnd-PinnedMutableBorrow-Kill` keeps weak well-formedness. -/
theorem Env.WeakWellFormed.pinnedMutBorrow_giveBack
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ Ω' : Env}
    {π_b π_l : Path} {vis : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime}
    {β : Option Lifetime} {tp₀ tp tc tf : BC.Value} {ts : List BC.Value}
    {vc vf : Value} {Α : BC.LftSet}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hb : EnvRead Ω π_b (.pinnedMutBorrow ℓ α₀ β_c tp₀ tp tc vc))
    (hl : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l tf ts))
    (hd : Path.Disjoint π_b π_l)
    (hwb : EnvWrite Ω π_b (.deadMutBorrow none tp₀ tp (vc.sharedCore D) tc) Ω₁)
    (hseq : subtypedValSequence D Δ Γ Α Ω.loanSet vc (tf :: ts) vf)
    (hwl : EnvWrite Ω₁ π_l (if vis then .fakeMutLoan β vf else vf) Ω') :
    Ω'.WeakWellFormed D Δ Γ := by
  have hv := hs.read hb
  have hcore := hv.2.2.1.sharedCore_compat
  have hdead : (Value.deadMutBorrow none tp₀ tp (vc.sharedCore D) tc).WeakWellFormed D Δ :=
    ⟨hv.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2, hcore.trans hv.2.1,
      hv.2.2.1.sharedCoreWF hs.declsWf⟩
  refine hs.giveBack_extracted hb hl hd
    (Read.pinnedMutBorrow rfl rfl (.base rfl rfl))
    (Write.pinnedMutBorrow rfl rfl rfl (.base rfl rfl)) rfl rfl
    (fun hr hp => hr.pointer_leaf_pinnedMutBorrow_bot hp)
    (fun hr hp => (OperandSafety.read_leaf_self (by simp [Value.childAt]) hr).2)
    hdead ?_ ?_ hwb hseq ?_ ?_ hwl
  · exact BC.Compat.ofShapeRec hv.toBC hdead.toBC hv.toBC_closed hdead.toBC_closed
      (by simp [Value.toBC, BC.Value.shape])
  · intro Q r hr
    obtain ⟨hQ, rfl⟩ := OperandSafety.read_leaf_self (by simp [Value.childAt]) hr
    exact ⟨rfl, rfl⟩
  · intro Λ
    cases vis with
    | false => exact .refl rfl
    | true => exact .fakeMutLoanRight rfl rfl (.refl rfl)
  · cases vis with
    | false => simp [Value.toBC, hseq.latest_toBC]
    | true => simp [Value.toBC, BC.Value.shape, hseq.latest_toBC]

/-- `ReorgEnd-PinnedMutableBorrow-Cyclic` keeps weak well-formedness. -/
theorem Env.WeakWellFormed.create_cyclic_pair_pinned
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π_b : Path} {P_l : PathElems} {vis : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {β_c : Option Lifetime} {β : Option Lifetime} {tp₀ tp tc tf : BC.Value} {ts : List BC.Value}
    {vc vc' : Value}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hb : EnvRead Ω π_b (.pinnedMutBorrow ℓ α₀ β_c tp₀ tp tc vc))
    (hl : EnvRead Ω (π_b ++ (PathElem.deref :: P_l)) (.mutLoan vis ℓ α₀ α_l tf ts))
    (hinner : Write vc P_l (.cyclicMutLoan vis ℓ Α_c β tf ts) vc')
    (hw : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none tp₀ tp (vc.sharedCore D) tc vc') Ω') :
    Ω'.WeakWellFormed D Δ Γ := by
  have hold := hs.read hb
  obtain ⟨Ωa, hwa⟩ := hb.write_exists (new := .mutBorrow ℓ α₀ none tp₀ tp vc)
  have hsa := hs.unpin hb hl hwa
  have hba : EnvRead Ωa π_b (.mutBorrow ℓ α₀ none tp₀ tp vc) := hwa.readback
  obtain ⟨root, hr₀, hr₁⟩ := hl.split
  have he := hr₀.det hb
  subst root
  have hri : Read vc P_l (.mutLoan vis ℓ α₀ α_l tf ts) := hr₁.after_child rfl
  have hla : EnvRead Ωa (π_b ++ (PathElem.deref :: P_l)) (.mutLoan vis ℓ α₀ α_l tf ts) :=
    hba.append (.derefMutBorrow rfl rfl hri)
  obtain ⟨Ωb, hwb⟩ := hba.write_exists
    (new := .cyclicMutBorrow ℓ Α_c none tp₀ tp (vc.sharedCore D) vc'.toBC vc')
  have hsb := hsa.create_cyclic_pair hba hla hinner hwb
  have hwc : EnvWrite Ωb π_b (.cyclicMutBorrow ℓ Α_c none tp₀ tp (vc.sharedCore D) tc vc') Ω' :=
    hwb.replace (hwa.replace hw)
  have hcmb := hsb.read hwb.readback
  have hview : BC.Compat D vc'.toBC tc := hcmb.1.symm.trans hold.1
  have hnew : (Value.cyclicMutBorrow ℓ Α_c none tp₀ tp (vc.sharedCore D) tc vc').WeakWellFormed
      D Δ :=
    ⟨hold.1, hview, hcmb.2.2.1, hold.2.2.2.1, hold.2.2.2.2.1, hold.2.2.2.2.2.1,
      hold.2.2.2.2.2.2, hcmb.2.2.2.2.2.2.2.1.trans hview, hcmb.2.2.2.2.2.2.2.2⟩
  have hc : BC.Compat D
      (Value.cyclicMutBorrow ℓ Α_c none tp₀ tp (vc.sharedCore D) vc'.toBC vc').toBC
      (Value.cyclicMutBorrow ℓ Α_c none tp₀ tp (vc.sharedCore D) tc vc').toBC := by
    simp only [Value.toBC]
    exact .mutBorrow rfl rfl (.refl rfl) hview
  apply hwc.weak_runtime_metadata hwb.readback hsb hnew hc
  · intro e
    cases e with
    | var | deref | loan | bot | cycle | field | ifThenElse => rfl
  · exact ⟨rfl, rfl⟩

end BorrowCheck.LLBCA

end
