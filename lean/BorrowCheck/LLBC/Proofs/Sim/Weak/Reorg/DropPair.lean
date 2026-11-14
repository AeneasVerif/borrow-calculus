module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.FutureSequence
public import BorrowCheck.BC.Proofs.Basic
@[expose] public section

namespace BorrowCheck.LLBCA

private theorem heads_ids {v w : Value}
    (hl : WeakHeads.loan v = WeakHeads.loan w)
    (hb : WeakHeads.borrow v = WeakHeads.borrow w) :
    v.loanId = w.loanId ∧ v.mutBorrowId = w.mutBorrowId := by
  constructor
  · simp only [WeakHeads.loan_id, hl]
  · simp only [WeakHeads.borrow_id, hb]

private theorem read_heads_avoiding
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {p : Path} {old new : Value} {P : Value → Prop}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (hb : ∀ q ∈ Ω.bindings, q.2.WeakWellFormed D Δ)
    (hw : EnvWrite Ω p new Ω') (hr : EnvRead Ω p old)
    (hc : BC.Compat D old.toBC new.toBC)
    (hreject : ∀ {Q r}, Read new Q r → P r → False)
    {π : Path} {v : Value} (hv : EnvRead Ω' π v) (hP : P v) :
    ∃ u, EnvRead Ω π u ∧
      WeakHeads.loan u = WeakHeads.loan v ∧ WeakHeads.borrow u = WeakHeads.borrow v := by
  rcases hw.read_cases hv with ⟨hdisj, hold⟩ | ⟨S, he, hnew⟩ |
    ⟨S, hp, hS, u, hu, hwrite⟩
  · exact ⟨v, hold, rfl, rfl⟩
  · exact (hreject hnew hP).elim
  · have hr' : EnvRead Ω (π ++ S) old := hp ▸ hr
    obtain ⟨u₀, hu₀, hread⟩ := hr'.split
    have he := hu₀.det hu
    subst u₀
    exact ⟨u, hu, hwrite.weak_heads_ancestor hD hΔ hread hS (hu.weak_value hb) hc⟩

private theorem weak_heads_except
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {k : LoanId}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hb : ∀ p ∈ Ω'.bindings, p.2.WeakWellFormed D Δ)
    (hforward : ∀ {π v}, EnvRead Ω π v → (v.loanId ≠ none ∨ v.mutBorrowId ≠ none) →
      v.loanId ≠ some k → v.mutBorrowId ≠ some k →
      ∃ w, EnvRead Ω' π w ∧
        WeakHeads.loan v = WeakHeads.loan w ∧ WeakHeads.borrow v = WeakHeads.borrow w)
    (hback : ∀ {π w}, EnvRead Ω' π w → (w.loanId ≠ none ∨ w.mutBorrowId ≠ none) →
      ∃ v, EnvRead Ω π v ∧
        WeakHeads.loan v = WeakHeads.loan w ∧ WeakHeads.borrow v = WeakHeads.borrow w)
    (hgone : ∀ {π w}, EnvRead Ω' π w → w.loanId ≠ some k ∧ w.mutBorrowId ≠ some k) :
    Ω'.WeakWellFormed D Δ Γ := by
  refine ⟨hs.declsWf, hs.tyVarsWf, hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨v₀, h₀, he₀, hb₀⟩ := hback hr (.inl (by rw [hid]; simp))
    obtain ⟨v₁, h₁, he₁, hb₁⟩ := hback hr' (.inl (by rw [hid']; simp))
    exact hs.loanUnique h₀ h₁ ((heads_ids he₀ hb₀).1.trans hid) ((heads_ids he₁ hb₁).1.trans hid')
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨v₀, h₀, he₀, hb₀⟩ := hback hr (.inr (by rw [hid]; simp))
    obtain ⟨v₁, h₁, he₁, hb₁⟩ := hback hr' (.inr (by rw [hid']; simp))
    exact hs.borrowUnique h₀ h₁ ((heads_ids he₀ hb₀).2.trans hid) ((heads_ids he₁ hb₁).2.trans hid')
  · intro π vis ℓ α₀ α tf ts hr
    have hne : ℓ ≠ k := by intro he; subst ℓ; exact (hgone hr).1 rfl
    obtain ⟨v₀, h₀, he₀, hb₀⟩ := hback hr (.inl (by simp [Value.loanId]))
    obtain ⟨vis₀, γ₀, γ, tf₀, ts₀, rfl, hf⟩ := WeakHeads.mutLoan he₀
    obtain ⟨π_b, β₀, β, tp₀, tp, vc, hbr, hc⟩ := hs.mlToMb h₀
    rcases hbr with hbr | ⟨τ_c, hbr⟩
    · obtain ⟨v', hbr', hl', hb'⟩ := hforward hbr (.inr (by simp [Value.mutBorrowId]))
        (by simp [Value.loanId]) (by simpa [Value.mutBorrowId] using hne)
      obtain ⟨δ₀, δ, tp₀', tp', vc', rfl, hp⟩ := WeakHeads.mutBorrow hb'.symm
      exact ⟨π_b, δ₀, δ, tp₀', tp', vc', Or.inl hbr',
        BC.Compat.ofShapeRec (hr.weak_value hb).1.toL (hbr'.weak_value hb).2.2.1.toL
          (hr.weak_value hb).1.closed (hbr'.weak_value hb).2.2.1.closed
          (hf.symm.trans (hc.toShape.trans hp.symm))⟩
    · obtain ⟨v', hbr', hl', hb'⟩ := hforward hbr (.inr (by simp [Value.mutBorrowId]))
        (by simp [Value.loanId]) (by simpa [Value.mutBorrowId] using hne)
      obtain ⟨δ₀, δ, tp₀', tp', tc', vc', rfl, hp⟩ := WeakHeads.pinnedBorrow hb'.symm
      exact ⟨π_b, δ₀, δ, tp₀', tp', vc', Or.inr ⟨tc', hbr'⟩,
        BC.Compat.ofShapeRec (hr.weak_value hb).1.toL (hbr'.weak_value hb).2.2.2.1.toL
          (hr.weak_value hb).1.closed (hbr'.weak_value hb).2.2.2.1.closed
          (hf.symm.trans (hc.toShape.trans hp.symm))⟩
  · intro π ℓ β₀ β pin tp vc hr
    have hne : ℓ ≠ k := by intro he; subst ℓ; exact (hgone hr).2 rfl
    obtain ⟨v₀, h₀, he₀, hb₀⟩ := hback hr (.inr (by simp [Value.mutBorrowId]))
    obtain ⟨γ₀, γ, pin₀, tp₀, vc₀, rfl, hp⟩ := WeakHeads.mutBorrow hb₀
    obtain ⟨π_l, vis, α₀, α, tf, ts, hl, hc⟩ := hs.mbToMl h₀
    obtain ⟨v', hl', hloan, hborrow⟩ := hforward hl (.inl (by simp [Value.loanId]))
      (by simpa [Value.loanId] using hne) (by simp [Value.mutBorrowId])
    obtain ⟨vis', δ₀, δ, tf', ts', rfl, hf⟩ := WeakHeads.mutLoan hloan.symm
    exact ⟨π_l, vis', δ₀, δ, tf', ts', hl',
      BC.Compat.ofShapeRec (hl'.weak_value hb).1.toL (hr.weak_value hb).2.2.1.toL
        (hl'.weak_value hb).1.closed (hr.weak_value hb).2.2.1.closed
        (hf.trans (hc.toShape.trans hp))⟩
  · intro π vis ℓ A α tf ts hr
    have hne : ℓ ≠ k := by intro he; subst ℓ; exact (hgone hr).1 rfl
    obtain ⟨v₀, h₀, he₀, hb₀⟩ := hback hr (.inl (by simp [Value.loanId]))
    obtain ⟨vis₀, γ, tf₀, ts₀, rfl, hf⟩ := WeakHeads.cyclicLoan he₀
    obtain ⟨π_b, β, tp₀, tp, tc₀, tc, vc, hbr, hc⟩ := hs.cmlToCmb h₀
    obtain ⟨v', hbr', hl', hb'⟩ := hforward hbr (.inr (by simp [Value.mutBorrowId]))
      (by simp [Value.loanId]) (by simpa [Value.mutBorrowId] using hne)
    obtain ⟨δ, tp'₀, tp', tc'₀, tc', vc', rfl, hp⟩ := WeakHeads.cyclicBorrow hb'.symm
    exact ⟨π_b, δ, tp'₀, tp', tc'₀, tc', vc', hbr',
      BC.Compat.ofShapeRec (hbr'.weak_value hb).2.2.1.toBC ((hr.weak_value hb).1).toL
        (hbr'.weak_value hb).2.2.1.toBC_closed ((hr.weak_value hb).1).closed
        (hp.trans (hc.toShape.trans hf))⟩
  · intro π ℓ A β tp₀ tp tc₀ tc vc hr
    have hne : ℓ ≠ k := by intro he; subst ℓ; exact (hgone hr).2 rfl
    obtain ⟨v₀, h₀, he₀, hb₀⟩ := hback hr (.inr (by simp [Value.mutBorrowId]))
    obtain ⟨γ, sp₀, sp, sc₀, sc, vc₀, rfl, hp⟩ := WeakHeads.cyclicBorrow hb₀
    obtain ⟨π_l, vis, α, tf, ts, hl, hc⟩ := hs.cmbToCml h₀
    obtain ⟨v', hl', hloan, hborrow⟩ := hforward hl (.inl (by simp [Value.loanId]))
      (by simpa [Value.loanId] using hne) (by simp [Value.mutBorrowId])
    obtain ⟨vis', δ, tf', ts', rfl, hf⟩ := WeakHeads.cyclicLoan hloan.symm
    exact ⟨π_l, vis', δ, tf', ts', hl',
      BC.Compat.ofShapeRec (hr.weak_value hb).2.2.1.toBC ((hl'.weak_value hb).1).toL
        (hr.weak_value hb).2.2.1.toBC_closed ((hl'.weak_value hb).1).closed
        (hp.symm.trans (hc.toShape.trans hf.symm))⟩

  · intros; rename_i hl hr
    obtain ⟨vl, hl₀, he_l, hm_l⟩ := hback hl (.inl (by simp [Value.loanId]))
    obtain ⟨vr, hr₀, he_r, hm_r⟩ := hback hr (.inr (by simp [Value.mutBorrowId]))
    have hwl := hl.weak_value hb
    have hwr := hr.weak_value hb
    exact hs.reserved_heads hl₀ hr₀ he_l hm_r hwl.2.2.2.2.1 hwr.1 hwr.2.2.1
  · intros; rename_i hl hr
    obtain ⟨vl, hl₀, he_l, hm_l⟩ := hback hl (.inl (by simp [Value.loanId]))
    obtain ⟨vr, hr₀, he_r, hm_r⟩ := hback hr (.inr (by simp [Value.mutBorrowId]))
    have hwl := hl.weak_value hb
    have hwr := hr.weak_value hb
    exact hs.cyclic_reserved_heads hl₀ hr₀ he_l hm_r hwl.2.1 hwr.1 hwr.2.1

theorem Env.WeakWellFormed.clear_pair
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env}
    {π_b π_l : Path} {b l b' l' : Value} {ℓ : LoanId}
    (hs : Ω.WeakWellFormed D Δ Γ) (hb : EnvRead Ω π_b b) (hl : EnvRead Ω π_l l)
    (hbid : b.mutBorrowId = some ℓ) (hlid : l.loanId = some ℓ)
    (hdisj : Path.Disjoint π_b π_l)
    (hwrite_b : EnvWrite Ω π_b b' Ω₁) (hwrite_l : EnvWrite Ω₁ π_l l' Ω₂)
    (hwb : b'.WeakWellFormed D Δ) (hwl : l'.WeakWellFormed D Δ)
    (hcb : BC.Compat D b.toBC b'.toBC) (hcl : BC.Compat D l.toBC l'.toBC)
    (hleafb : ∀ {P r}, Read b P r → (r.loanId ≠ none ∨ r.mutBorrowId ≠ none) → r = b)
    (hleafl : ∀ {P r}, Read l P r → (r.loanId ≠ none ∨ r.mutBorrowId ≠ none) → r = l)
    (hnob : ∀ {P r}, Read b' P r → r.loanId = none ∧ r.mutBorrowId = none)
    (hnol : ∀ {P r}, Read l' P r → r.loanId = none ∧ r.mutBorrowId = none) :
    Ω₂.WeakWellFormed D Δ Γ := by
  have hl₁ := (EnvWrite.read_disjoint hwrite_b hdisj).mpr hl
  have hbindings₁ := hwrite_b.weak_bindings hs.declsWf hs.tyVarsWf hs.bindingsWf hwb hb hcb
  have hbindings₂ := hwrite_l.weak_bindings hs.declsWf hs.tyVarsWf hbindings₁ hwl hl₁ hcl
  have hback : ∀ {π v}, EnvRead Ω₂ π v → (v.loanId ≠ none ∨ v.mutBorrowId ≠ none) →
      ∃ u, EnvRead Ω π u ∧ WeakHeads.loan u = WeakHeads.loan v ∧
        WeakHeads.borrow u = WeakHeads.borrow v := by
    intro π v hr hptr
    obtain ⟨v₁, hr₁, hloan₁, hborrow₁⟩ :=
      read_heads_avoiding hs.declsWf hs.tyVarsWf hbindings₁ hwrite_l hl₁ hcl
        (P := fun r => r.loanId ≠ none ∨ r.mutBorrowId ≠ none)
        (fun hr hp => by
          rcases hp with hp | hp
          · exact hp (hnol hr).1
          · exact hp (hnol hr).2) hr hptr
    have hids := heads_ids hloan₁ hborrow₁
    have hptr₁ : v₁.loanId ≠ none ∨ v₁.mutBorrowId ≠ none := by
      rw [hids.1, hids.2]
      exact hptr
    obtain ⟨v₀, hr₀, hloan₀, hborrow₀⟩ :=
      read_heads_avoiding hs.declsWf hs.tyVarsWf hs.bindingsWf hwrite_b hb hcb
        (P := fun r => r.loanId ≠ none ∨ r.mutBorrowId ≠ none)
        (fun hr hp => by
          rcases hp with hp | hp
          · exact hp (hnob hr).1
          · exact hp (hnob hr).2) hr₁ hptr₁
    exact ⟨v₀, hr₀, hloan₀.trans hloan₁, hborrow₀.trans hborrow₁⟩
  refine weak_heads_except (k := ℓ) hs hbindings₂ ?_ hback ?_
  · intro π v hr hptr hnloan hnborrow
    obtain ⟨v₁, hr₁, hloan₁, hborrow₁⟩ :=
      read_heads_avoiding hs.declsWf hs.tyVarsWf hbindings₁ (hwrite_b.reverse hb)
        hwrite_b.readback hcb.symm (P := fun r =>
          (r.loanId ≠ none ∨ r.mutBorrowId ≠ none) ∧ r.mutBorrowId ≠ some ℓ)
        (fun hr hp => by
          have he := hleafb hr hp.1
          exact hp.2 (he.symm ▸ hbid)) hr ⟨hptr, hnborrow⟩
    have hids₁ := heads_ids hloan₁ hborrow₁
    have hp₁ : v₁.loanId ≠ none ∨ v₁.mutBorrowId ≠ none := by
      rw [hids₁.1, hids₁.2]
      exact hptr
    have hn₁ : v₁.loanId ≠ some ℓ := by rw [hids₁.1]; exact hnloan
    obtain ⟨v₂, hr₂, hloan₂, hborrow₂⟩ :=
      read_heads_avoiding hs.declsWf hs.tyVarsWf hbindings₂ (hwrite_l.reverse hl₁)
        hwrite_l.readback hcl.symm (P := fun r =>
          (r.loanId ≠ none ∨ r.mutBorrowId ≠ none) ∧ r.loanId ≠ some ℓ)
        (fun hr hp => by
          have he := hleafl hr hp.1
          exact hp.2 (he.symm ▸ hlid)) hr₁ ⟨hp₁, hn₁⟩
    exact ⟨v₂, hr₂, (hloan₂.trans hloan₁).symm, (hborrow₂.trans hborrow₁).symm⟩
  · intro π v hr
    constructor
    · intro hid
      obtain ⟨v₀, hr₀, hloan, hborrow⟩ := hback hr (.inl (by rw [hid]; simp))
      have hid₀ := (heads_ids hloan hborrow).1.trans hid
      have hpath := hs.loanUnique hl hr₀ hlid hid₀
      subst π
      have he := hr.det hwrite_l.readback
      subst v
      have hfalse := (hnol (.base rfl rfl)).1.symm.trans hid
      cases hfalse
    · intro hid
      obtain ⟨v₀, hr₀, hloan, hborrow⟩ := hback hr (.inr (by rw [hid]; simp))
      have hid₀ := (heads_ids hloan hborrow).2.trans hid
      have hpath := hs.borrowUnique hb hr₀ hbid hid₀
      subst π
      have hb₂ := (EnvWrite.read_disjoint hwrite_l hdisj.symm).mpr hwrite_b.readback
      have he := hr.det hb₂
      subst v
      have hfalse := (hnob (.base rfl rfl)).2.symm.trans hid
      cases hfalse

end BorrowCheck.LLBCA

end
