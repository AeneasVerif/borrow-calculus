module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.RuntimeMetadata
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Operands
public import BorrowCheck.BC.Proofs.Basic
@[expose] public section

namespace BorrowCheck.LLBCA

theorem EnvWrite.weak_heads_back_or_new
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {slot π : Path} {old new v : Value}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (hbindings : ∀ b ∈ Ω.bindings, b.2.WeakWellFormed D Δ)
    (hold : EnvRead Ω slot old) (hw : EnvWrite Ω slot new Ω')
    (hc : BC.Compat D old.toBC new.toBC) (hr : EnvRead Ω' π v) :
    (∃ before, EnvRead Ω π before ∧
      WeakHeads.loan before = WeakHeads.loan v ∧
      WeakHeads.borrow before = WeakHeads.borrow v) ∨
    ∃ Q, Read new Q v := by
  rcases hw.read_cases hr with ⟨hd, hs⟩ | ⟨Q, he, hs⟩ |
    ⟨Q, he, hn, before, hs, hwrite⟩
  · exact .inl ⟨v, hs, rfl, rfl⟩
  · exact .inr ⟨Q, hs⟩
  · have hi := EnvRead.inside_from_prefix hs hold he
    exact .inl ⟨before, hs,
      hwrite.weak_heads_ancestor hD hΔ hi hn (hs.weak_value hbindings) hc⟩

theorem EnvWrite.weak_heads_outside
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {slot π : Path} {old new v : Value}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (hbindings : ∀ b ∈ Ω'.bindings, b.2.WeakWellFormed D Δ)
    (hold : EnvRead Ω slot old) (hw : EnvWrite Ω slot new Ω')
    (hc : BC.Compat D old.toBC new.toBC)
    (hr : EnvRead Ω π v) (hn : ¬ slot.IsPrefix π) :
    ∃ after, EnvRead Ω' π after ∧
      WeakHeads.loan v = WeakHeads.loan after ∧
      WeakHeads.borrow v = WeakHeads.borrow after := by
  rcases (hw.reverse hold).read_cases hr with ⟨hd, hs⟩ | ⟨Q, he, hs⟩ |
    ⟨Q, he, hQ, after, hs, hwrite⟩
  · exact ⟨v, hs, rfl, rfl⟩
  · exact (hn (he ▸ ⟨rfl, ⟨Q, rfl⟩⟩)).elim
  · have hi := EnvRead.inside_from_prefix hs hw.read_written he
    have he := hwrite.weak_heads_ancestor hD hΔ hi hQ (hs.weak_value hbindings) hc.symm
    exact ⟨after, hs, he.1.symm, he.2.symm⟩

theorem Env.WeakWellFormed.relocate_ordinary_heads
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hb : ∀ p ∈ Ω'.bindings, p.2.WeakWellFormed D Δ)
    (R : Path → Path → Prop)
    (hforward : ∀ {π v}, EnvRead Ω π v →
      (match v with
        | .mutLoan .. | .cyclicMutLoan .. | .mutBorrow .. | .cyclicMutBorrow ..
        | .pinnedMutBorrow .. => True
        | _ => False) →
      ∃ ρ w, EnvRead Ω' ρ w ∧ R π ρ ∧
        WeakHeads.loan v = WeakHeads.loan w ∧ WeakHeads.borrow v = WeakHeads.borrow w)
    (hback : ∀ {ρ w}, EnvRead Ω' ρ w → (w.loanId ≠ none ∨ w.mutBorrowId ≠ none) →
      ∃ π v, EnvRead Ω π v ∧ R π ρ ∧
        WeakHeads.loan v = WeakHeads.loan w ∧ WeakHeads.borrow v = WeakHeads.borrow w)
    (hinj : ∀ {π ρ ρ' v v'}, R π ρ → R π ρ' →
      EnvRead Ω' ρ v → EnvRead Ω' ρ' v' →
      (∀ ov τ, v ≠ .bot ov τ) → (∀ ov τ, v' ≠ .bot ov τ) → ρ' = ρ) :
    Ω'.WeakWellFormed D Δ Γ := by
  refine ⟨hs.declsWf, hs.tyVarsWf, hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨π₀, v₀, h₀, hR₀, he₀, hb₀⟩ := hback hr (.inl (by rw [hid]; simp))
    obtain ⟨π₁, v₁, h₁, hR₁, he₁, hb₁⟩ := hback hr' (.inl (by rw [hid']; simp))
    have h0 : v₀.loanId = some ℓ := by simpa only [WeakHeads.loan_id, he₀] using hid
    have h1 : v₁.loanId = some ℓ := by simpa only [WeakHeads.loan_id, he₁] using hid'
    have hpath := hs.loanUnique h₀ h₁ h0 h1
    subst π₁
    apply hinj hR₀ hR₁ hr hr'
    · intro ov τ he
      rw [he] at hid
      cases hid
    · intro ov τ he
      rw [he] at hid'
      cases hid'
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨π₀, v₀, h₀, hR₀, he₀, hb₀⟩ := hback hr (.inr (by rw [hid]; simp))
    obtain ⟨π₁, v₁, h₁, hR₁, he₁, hb₁⟩ := hback hr' (.inr (by rw [hid']; simp))
    have h0 : v₀.mutBorrowId = some ℓ := by simpa only [WeakHeads.borrow_id, hb₀] using hid
    have h1 : v₁.mutBorrowId = some ℓ := by simpa only [WeakHeads.borrow_id, hb₁] using hid'
    have hpath := hs.borrowUnique h₀ h₁ h0 h1
    subst π₁
    apply hinj hR₀ hR₁ hr hr'
    · intro ov τ he
      rw [he] at hid
      cases hid
    · intro ov τ he
      rw [he] at hid'
      cases hid'
  · intro π vis ℓ α₀ α tf ts hr
    obtain ⟨π₀, v₀, h₀, hR₀, he₀, hb₀⟩ := hback hr (.inl (by simp [Value.loanId]))
    obtain ⟨vis₀, γ₀, γ, tf₀, ts₀, rfl, hf⟩ := WeakHeads.mutLoan he₀
    obtain ⟨π_b, β₀, β, tp₀, tp, vc, hbr, hc⟩ := hs.mlToMb h₀
    rcases hbr with hbr | ⟨τ_c, hbr⟩
    · obtain ⟨ρ, v', hbr', hR', hl', hb'⟩ :=
        hforward hbr trivial
      obtain ⟨δ₀, δ, tp₀', tp', vc', rfl, hp⟩ := WeakHeads.mutBorrow hb'.symm
      exact ⟨ρ, δ₀, δ, tp₀', tp', vc', Or.inl hbr',
        BC.Compat.ofShapeRec (hr.weak_value hb).1.toL (hbr'.weak_value hb).2.2.1.toL
          (hr.weak_value hb).1.closed (hbr'.weak_value hb).2.2.1.closed
          (hf.symm.trans (hc.toShape.trans hp.symm))⟩
    · obtain ⟨ρ, v', hbr', hR', hl', hb'⟩ :=
        hforward hbr trivial
      obtain ⟨δ₀, δ, tp₀', tp', tc', vc', rfl, hp⟩ := WeakHeads.pinnedBorrow hb'.symm
      exact ⟨ρ, δ₀, δ, tp₀', tp', vc', Or.inr ⟨tc', hbr'⟩,
        BC.Compat.ofShapeRec (hr.weak_value hb).1.toL (hbr'.weak_value hb).2.2.2.1.toL
          (hr.weak_value hb).1.closed (hbr'.weak_value hb).2.2.2.1.closed
          (hf.symm.trans (hc.toShape.trans hp.symm))⟩
  · intro π ℓ β₀ β pin tp vc hr
    obtain ⟨π₀, v₀, h₀, hR₀, he₀, hb₀⟩ := hback hr (.inr (by simp [Value.mutBorrowId]))
    obtain ⟨γ₀, γ, pin₀, tp₀, vc₀, rfl, hp⟩ := WeakHeads.mutBorrow hb₀
    obtain ⟨π_l, vis, α₀, α, tf, ts, hl, hc⟩ := hs.mbToMl h₀
    obtain ⟨ρ, v', hl', hR', hloan, hborrow⟩ := hforward hl trivial
    obtain ⟨vis', δ₀, δ, tf', ts', rfl, hf⟩ := WeakHeads.mutLoan hloan.symm
    exact ⟨ρ, vis', δ₀, δ, tf', ts', hl',
      BC.Compat.ofShapeRec (hl'.weak_value hb).1.toL (hr.weak_value hb).2.2.1.toL
        (hl'.weak_value hb).1.closed (hr.weak_value hb).2.2.1.closed
        (hf.trans (hc.toShape.trans hp))⟩
  · intro π vis ℓ A α tf ts hr
    obtain ⟨π₀, v₀, h₀, hR₀, he₀, hb₀⟩ := hback hr (.inl (by simp [Value.loanId]))
    obtain ⟨vis₀, γ, tf₀, ts₀, rfl, hf⟩ := WeakHeads.cyclicLoan he₀
    obtain ⟨π_b, β, tp₀, tp, tc₀, tc, vc, hbr, hc⟩ := hs.cmlToCmb h₀
    obtain ⟨ρ, v', hbr', hR', hl', hb'⟩ :=
      hforward hbr trivial
    obtain ⟨δ, tp'₀, tp', tc'₀, tc', vc', rfl, hp⟩ := WeakHeads.cyclicBorrow hb'.symm
    exact ⟨ρ, δ, tp'₀, tp', tc'₀, tc', vc', hbr',
      BC.Compat.ofShapeRec (hbr'.weak_value hb).2.2.1.toBC ((hr.weak_value hb).1).toL
        (hbr'.weak_value hb).2.2.1.toBC_closed ((hr.weak_value hb).1).closed
        (hp.trans (hc.toShape.trans hf))⟩
  · intro π ℓ A β tp₀ tp tc₀ tc vc hr
    obtain ⟨π₀, v₀, h₀, hR₀, he₀, hb₀⟩ := hback hr (.inr (by simp [Value.mutBorrowId]))
    obtain ⟨γ, sp₀, sp, sc₀, sc, vc₀, rfl, hp⟩ := WeakHeads.cyclicBorrow hb₀
    obtain ⟨π_l, vis, α, tf, ts, hl, hc⟩ := hs.cmbToCml h₀
    obtain ⟨ρ, v', hl', hR', hloan, hborrow⟩ := hforward hl trivial
    obtain ⟨vis', δ, tf', ts', rfl, hf⟩ := WeakHeads.cyclicLoan hloan.symm
    exact ⟨ρ, vis', δ, tf', ts', hl',
      BC.Compat.ofShapeRec (hr.weak_value hb).2.2.1.toBC ((hl'.weak_value hb).1).toL
        (hr.weak_value hb).2.2.1.toBC_closed ((hl'.weak_value hb).1).closed
        (hp.symm.trans (hc.toShape.trans hf.symm))⟩

  · intros; rename_i hl hr
    obtain ⟨π_l, vl, hl₀, hRl, he_l, hm_l⟩ := hback hl (.inl (by simp [Value.loanId]))
    obtain ⟨π_r, vr, hr₀, hRr, he_r, hm_r⟩ := hback hr (.inr (by simp [Value.mutBorrowId]))
    have hwl := hl.weak_value hb
    have hwr := hr.weak_value hb
    exact hs.reserved_heads hl₀ hr₀ he_l hm_r hwl.2.2.2.2.1 hwr.1 hwr.2.2.1
  · intros; rename_i hl hr
    obtain ⟨π_l, vl, hl₀, hRl, he_l, hm_l⟩ := hback hl (.inl (by simp [Value.loanId]))
    obtain ⟨π_r, vr, hr₀, hRr, he_r, hm_r⟩ := hback hr (.inr (by simp [Value.mutBorrowId]))
    have hwl := hl.weak_value hb
    have hwr := hr.weak_value hb
    exact hs.cyclic_reserved_heads hl₀ hr₀ he_l hm_r hwl.2.1 hwr.1 hwr.2.1

theorem Env.WeakWellFormed.relocate_heads
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hb : ∀ p ∈ Ω'.bindings, p.2.WeakWellFormed D Δ)
    (R : Path → Path → Prop)
    (hforward : ∀ {π v}, EnvRead Ω π v → (v.loanId ≠ none ∨ v.mutBorrowId ≠ none) →
      ∃ ρ w, EnvRead Ω' ρ w ∧ R π ρ ∧
        WeakHeads.loan v = WeakHeads.loan w ∧ WeakHeads.borrow v = WeakHeads.borrow w)
    (hback : ∀ {ρ w}, EnvRead Ω' ρ w → (w.loanId ≠ none ∨ w.mutBorrowId ≠ none) →
      ∃ π v, EnvRead Ω π v ∧ R π ρ ∧
        WeakHeads.loan v = WeakHeads.loan w ∧ WeakHeads.borrow v = WeakHeads.borrow w)
    (hinj : ∀ {π ρ ρ' v v'}, R π ρ → R π ρ' →
      EnvRead Ω' ρ v → EnvRead Ω' ρ' v' →
      (∀ ov τ, v ≠ .bot ov τ) → (∀ ov τ, v' ≠ .bot ov τ) → ρ' = ρ) :
    Ω'.WeakWellFormed D Δ Γ := by
  apply hs.relocate_ordinary_heads hb R ?_ hback hinj
  intro π v hr hv
  apply hforward hr
  cases v with
  | mutLoan | cyclicMutLoan => exact .inl (by simp [Value.loanId])
  | mutBorrow | cyclicMutBorrow | pinnedMutBorrow => exact .inr (by simp [Value.mutBorrowId])
  | lit | var | tuple | deadMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | box | adt | bot | ifThenElse | fnPtr | variants => exact hv.elim

theorem extract_heads_forward
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {Pi : PathElems} {root out v : Value} {τ : BC.Ty}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (hb : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ)
    (hl : Ω.lookup i = some root) (hread : Read root Pi v)
    (hw : Write root Pi (.bot none τ) out) (hc : BC.Compat D v.toBC τ)
    {π : Path} {r : Value} (hr : EnvRead Ω π r) :
    ∃ ρ r', EnvRead (Env.consAnon v (Ω.update i out)) ρ r' ∧
      Relocated i Pi π ρ ∧
      WeakHeads.loan r = WeakHeads.loan r' ∧ WeakHeads.borrow r = WeakHeads.borrow r' := by
  have hslot : EnvRead Ω ⟨i, Pi⟩ v := .base hl hread
  have hwrite : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ) (Ω.update i out) := .base hl hw rfl
  have hcompat : BC.Compat D v.toBC (Value.bot none τ).toBC := by
    simp only [Value.toBC]
    exact hc.trans (BC.Compat.bot rfl (.refl)).symm
  by_cases hunder : Path.IsPrefix ⟨i, Pi⟩ π
  · obtain ⟨S, hS⟩ := PathElems.isPrefix_exists_append hunder.2
    have hπ : π = (⟨i, Pi⟩ : Path) ++ S := congrArg₂ Path.mk hunder.1.symm hS
    subst π
    obtain ⟨mid, hmid, hchild⟩ := hr.split
    have he := hmid.det hslot
    subst mid
    exact ⟨⟨0, S⟩, r, consAnon_envRead_zero.mpr hchild,
      .inr ⟨rfl, S, rfl, rfl⟩, rfl, rfl⟩
  · by_cases habove : Path.IsPrefix π ⟨i, Pi⟩
    · obtain ⟨S, hS⟩ := PathElems.isPrefix_exists_append habove.2
      have hp : (⟨i, Pi⟩ : Path) = π ++ S := congrArg₂ Path.mk habove.1.symm hS
      have hwrite' : EnvWrite Ω (π ++ S) (.bot none τ) (Ω.update i out) := hp ▸ hwrite
      obtain ⟨mid, mid', hmid, hwInner, hwOuter⟩ := hwrite'.split
      have he := hmid.det hr
      subst mid
      have hslot' : EnvRead Ω (π ++ S) v := hp ▸ hslot
      obtain ⟨u, hu, hinner⟩ := hslot'.split
      have he := hu.det hr
      subst u
      have hnon : S ≠ [] := by
        intro he
        subst S
        apply hunder
        rw [hp]
        exact ⟨rfl, by simp⟩
      have hheads := hwInner.weak_heads_ancestor hD hΔ hinner hnon (hr.weak_value hb) hcompat
      exact ⟨shiftPath π, mid', consAnon_envRead_succ.mpr hwOuter.readback,
        .inl rfl, hheads⟩
    · have hnew := (EnvWrite.read_disjoint hwrite ⟨hunder, habove⟩).mpr hr
      exact ⟨shiftPath π, r, consAnon_envRead_succ.mpr hnew, .inl rfl, rfl, rfl⟩

theorem extract_heads_back
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {Pi : PathElems} {root out v : Value} {τ : BC.Ty}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (hb : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ)
    (hl : Ω.lookup i = some root) (hread : Read root Pi v)
    (hw : Write root Pi (.bot none τ) out) (hc : BC.Compat D v.toBC τ)
    {ρ : Path} {r : Value}
    (hr : EnvRead (Env.consAnon v (Ω.update i out)) ρ r)
    (hptr : r.loanId ≠ none ∨ r.mutBorrowId ≠ none) :
    ∃ π r₀, EnvRead Ω π r₀ ∧ Relocated i Pi π ρ ∧
      WeakHeads.loan r₀ = WeakHeads.loan r ∧ WeakHeads.borrow r₀ = WeakHeads.borrow r := by
  have hslot : EnvRead Ω ⟨i, Pi⟩ v := .base hl hread
  have hwrite : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ) (Ω.update i out) := .base hl hw rfl
  have hcompat : BC.Compat D v.toBC (Value.bot none τ).toBC := by
    simp only [Value.toBC]
    exact hc.trans (BC.Compat.bot rfl (.refl)).symm
  rcases ρ with ⟨j, Q⟩
  cases j with
  | zero =>
      have hchild := consAnon_envRead_zero.mp hr
      exact ⟨(⟨i, Pi⟩ : Path) ++ Q, r, hslot.append hchild,
        .inr ⟨rfl, Q, rfl, rfl⟩, rfl, rfl⟩
  | succ j =>
      have htail := consAnon_envRead_succ.mp hr
      rcases hwrite.read_cases htail with ⟨hdisj, hold⟩ | ⟨S, he, hbot⟩ |
        ⟨S, hp, hS, old, hold, hinner⟩
      · exact ⟨⟨j, Q⟩, r, hold, .inl rfl, rfl, rfl⟩
      · have hv := (OperandSafety.read_leaf_self (by simp [Value.childAt]) hbot).2
        subst r
        simp [Value.loanId, Value.mutBorrowId] at hptr
      · have hslot' : EnvRead Ω ((⟨j, Q⟩ : Path) ++ S) v := hp ▸ hslot
        obtain ⟨u, hu, hsub⟩ := hslot'.split
        have he := hu.det hold
        subst u
        exact ⟨⟨j, Q⟩, old, hold, .inl rfl,
          hinner.weak_heads_ancestor hD hΔ hsub hS (hold.weak_value hb) hcompat⟩

theorem EnvWrite.weak_extract
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {v : Value} {τ : BC.Ty}
    (hs : Ω.WeakWellFormed D Δ Γ) (hr : EnvRead Ω π v)
    (hc : BC.Compat D v.toBC τ) (hτ : BC.Ty.WellFormed D Δ.toBC τ)
    (hw : EnvWrite Ω π (.bot none τ) Ω') :
    (Env.consAnon v Ω').WeakWellFormed D Δ Γ := by
  have hv := hs.read hr
  have hcompat : BC.Compat D v.toBC (Value.bot none τ).toBC := by
    simp only [Value.toBC]
    exact hc.trans (BC.Compat.bot rfl (.refl)).symm
  have hb := hw.weak_bindings hs.declsWf hs.tyVarsWf hs.bindingsWf hτ hr hcompat
  cases π with
  | mk i Pi =>
      cases hw with
      | @base root out hl hwrite hΩ =>
          subst Ω'
          cases hr with
          | @base root' hl' hread =>
              have he := Option.some.inj (hl'.symm.trans hl)
              subst root'
              apply hs.relocate_heads (WeakOperands.bindings_cons hb hv) (Relocated i Pi)
              · intro π u hreadRoot hptr
                exact extract_heads_forward hs.declsWf hs.tyVarsWf hs.bindingsWf
                  hl hread hwrite hc hreadRoot
              · intro ρ u hreadRoot hptr
                exact extract_heads_back hs.declsWf hs.tyVarsWf hs.bindingsWf
                  hl hread hwrite hc hreadRoot hptr
              · intro π ρ ρ' u u' hR hR' hu hu' hn hn'
                exact (reloc_read_inj hl hwrite hR hR' hu hu' hn hn').symm

theorem Env.WeakWellFormed.restore_read
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {v : Value} {τ : BC.Ty}
    (hs : (Env.consAnon v Ω').WeakWellFormed D Δ Γ)
    (hr : EnvRead Ω π v) (hc : BC.Compat D v.toBC τ)
    (hw : EnvWrite Ω π (.bot none τ) Ω') : Ω.WeakWellFormed D Δ Γ := by
  have hv : v.WeakWellFormed D Δ := hs.bindingsWf (.anon, v) (by simp)
  have htail : ∀ p ∈ Ω'.bindings, p.2.WeakWellFormed D Δ := by
    intro p hp
    exact hs.bindingsWf p (by simp only [Env.bindings_consAnon, List.mem_cons]; exact .inr hp)
  have hcompat : BC.Compat D (Value.bot none τ).toBC v.toBC := by
    simp only [Value.toBC]
    exact .bot rfl hc.symm
  have hb := (hw.reverse hr).weak_bindings hs.declsWf hs.tyVarsWf htail hv hw.readback hcompat
  cases π with
  | mk i Pi =>
      cases hw with
      | @base root out hl hwrite hΩ =>
          subst Ω'
          cases hr with
          | @base root' hl' hread =>
              have he := Option.some.inj (hl'.symm.trans hl)
              subst root'
              apply hs.relocate_heads hb (fun ρ π => Relocated i Pi π ρ)
              · intro ρ u hu hptr
                obtain ⟨π, v₀, hv₀, hR, hloan, hborrow⟩ :=
                  extract_heads_back hs.declsWf hs.tyVarsWf hb hl hread hwrite hc hu hptr
                exact ⟨π, v₀, hv₀, hR, hloan.symm, hborrow.symm⟩
              · intro π u hu hptr
                obtain ⟨ρ, v₀, hv₀, hR, hloan, hborrow⟩ :=
                  extract_heads_forward hs.declsWf hs.tyVarsWf hb hl hread hwrite hc hu
                exact ⟨ρ, v₀, hv₀, hR, hloan.symm, hborrow.symm⟩
              · intro ρ π π' u u' hR hR' hu hu' hn hn'
                exact (hR.source_inj hR').symm

theorem EnvWrite.replace {Ω Ω₁ Ω₂ : Env} {π : Path} {v₁ v₂ : Value}
    (h₁ : EnvWrite Ω π v₁ Ω₁) (h₂ : EnvWrite Ω π v₂ Ω₂) :
    EnvWrite Ω₁ π v₂ Ω₂ := by
  cases h₁ with
  | @base root out₁ hl hw₁ hΩ₁ =>
      subst Ω₁
      cases h₂ with
      | @base root' out₂ hl' hw₂ hΩ₂ =>
          have he := Option.some.inj (hl'.symm.trans hl)
          subst root'
          subst Ω₂
          exact .base (Env.lookup_update_self hl) (hw₁.replace hw₂) Env.update_override.symm

theorem EnvWrite.weak_restore_held
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ωhole Ω' : Env} {π : Path} {v : Value} {τ : BC.Ty}
    (herase : EnvWrite Ω π (.bot none τ) Ωhole)
    (hwrite : EnvWrite Ω π v Ω')
    (hs : (Env.consAnon v Ωhole).WeakWellFormed D Δ Γ)
    (hc : BC.Compat D v.toBC τ) : Ω'.WeakWellFormed D Δ Γ :=
  hs.restore_read hwrite.readback hc (hwrite.replace herase)

end BorrowCheck.LLBCA

end
