/-
  The owned case of the symbolic SWITCH refinement.

  BC's access reaches the observed literal `.lit (some (s, true)) ⟨false, .bool c⟩`
  through a physical spine (`SpineCtx`) of the current-frame binding of the
  switched variable. The refinement makes the literal transparent
  (`EqModComp-Literal`) and then hides its tag (`Subtype-Symbolic-Elim`), so that
  its image becomes BC's written singleton `.lit (.val (.bool c))`. The full
  invariant is preserved: the replacement is a leaf with the same concrete
  literal and the same symbol, so every read, typing and shared-typing fact of
  the environment transports along `LeafSwap`.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Switch.SymbolicDescent
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceFreshSymbolic
public import BorrowCheck.LLBCA.Proofs.RawRepresentationWrites
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Statements.MatchFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameTransport

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! ### Literal leaves -/

private theorem literal_ty_shape (x : BC.Literal.Val) : x.ty.shape = x.ty := by
  cases x with
  | bool | u32 | i32 => rfl

private theorem literal_val_shape (x : BC.Literal.Val) :
    (BC.Literal.Ty.val x).shape = x.ty := rfl

private theorem lit_toBC_props {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    (x : BC.Literal.Val) :
    ∀ (q : Option (SymbolId × Bool)) (t : Bool),
      (Value.lit q ⟨t, x⟩).toBC.WellFormed D Δ ∧
        (Value.lit q ⟨t, x⟩).toBC.shape = .lit x.ty
  | none, true | none, false | some (_, true), true | some (_, true), false
  | some (_, false), true | some (_, false), false => by
      simp [Value.toBC, Literal.toBC, BC.Value.shape,
        literal_ty_shape, literal_val_shape]

/-- Two literal leaves with the same concrete literal have compatible images. -/
theorem lit_toBC_compat {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (q q' : Option (SymbolId × Bool))
    (t t' : Bool) (x : BC.Literal.Val) :
    BC.Compat D (Value.lit q ⟨t, x⟩).toBC (Value.lit q' ⟨t', x⟩).toBC := by
  have h := lit_toBC_props (D := D) (Δ := Δ) x q t
  have h' := lit_toBC_props (D := D) (Δ := Δ) x q' t'
  exact BC.Compat.ofShape h.1 h'.1 (h.2.trans h'.2.symm)

/-- Shared typing of a literal leaf ignores its transparency and the visibility
    of its tag. -/
theorem SharedSubtypeVT.lit_retag {D : BC.DeclCtx} {Δ : TyVarCtx}
    {x : BC.Literal.Val} {Γ : LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ v τ) :
    ∀ {q : Option (SymbolId × Bool)} {t : Bool}, v = .lit q ⟨t, x⟩ →
      ∀ {q' : Option (SymbolId × Bool)} {t' : Bool}, q'.map Prod.fst = q.map Prod.fst →
        SharedSubtypeVT D Δ Γ (.lit q' ⟨t', x⟩) τ := by
  induction h with
  | lit hv hτ hss =>
      intro q t he q' t' hq
      subst hv
      cases he
      cases q' with
      | none => exact .lit rfl hτ hss
      | some p => simp at hq
  | symbolicElim hv hτ _ ih =>
      intro q t he q' t' hq
      subst hv
      cases he
      cases q' with
      | none => simp at hq
      | some p =>
          obtain ⟨s', vis'⟩ := p
          simp only [Option.map_some, Option.some.injEq] at hq
          subst hq
          exact .symbolicElim rfl hτ (ih rfl (q' := none) rfl)
  | symbolicSubtype hv hτ _ ih =>
      intro q t he q' t' hq
      subst hv
      cases he
      cases q' with
      | none => simp at hq
      | some p =>
          obtain ⟨s', vis'⟩ := p
          simp only [Option.map_some, Option.some.injEq] at hq
          subst hq
          exact .symbolicSubtype rfl hτ (ih rfl (q' := none) rfl)
  | var hv | cyclicMutBorrow hv | deadMutBorrow hv | deadMutBorrowSkip hv | shrBorrow hv
  | deadShrBorrow hv | deadShrBorrowSkip hv | mutLoan hv | virtualMutLoan hv
  | cyclicMutLoan hv | virtualMutLoanSkip hv | resBorrow hv | cyclicResBorrow hv
  | activatedResBorrow hv | activatedResBorrowSkip hv | cyclicResLoan hv
  | activatedResLoan hv | activatedResLoanSkip hv | botBot hv | botEnter hv
  | ifThenElseTrue hv | ifThenElseFalse hv | mutBorrow hv | fakeMutLoan hv
  | fakeMutLoanSkip hv | shrLoan hv | shrLoanLeft hv | resLoan hv | box hv | tuple hv
  | adt hv | cons hv =>
      intro q t he
      subst hv
      cases he
  | resBorrowDeadRight hτ _ ih =>
      intro q t he q' t' hq
      exact .resBorrowDeadRight hτ (ih he hq)
  | resLoanDeadRight hτ hdead hc₁ hc₂ _ ih =>
      intro q t he q' t' hq
      exact .resLoanDeadRight hτ hdead hc₁ hc₂ (ih he hq)
  | mutLoanRight hτ _ ih =>
      intro q t he q' t' hq
      exact .mutLoanRight hτ (ih he hq)
  | shrLoanRight hτ _ ih =>
      intro q t he q' t' hq
      exact .shrLoanRight hτ (ih he hq)
  | bot hτ hcompat =>
      intro q t he q' t' _
      subst he
      exact .bot hτ (.trans (lit_toBC_compat (Δ := Δ.toBC) _ _ _ _ _) hcompat)
  | mutBorrowDeadRight hτ hdead hcompat =>
      intro q t he q' t' _
      subst he
      exact .mutBorrowDeadRight hτ hdead (.trans (lit_toBC_compat (Δ := Δ.toBC) _ _ _ _ _) hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      intro q t he q' t' _
      subst he
      exact .shrBorrowDeadRight hτ hdead (.trans (lit_toBC_compat (Δ := Δ.toBC) _ _ _ _ _) hcompat)

/-! ### Identifiers along a swap -/

namespace LeafSwap

variable {D : BC.DeclCtx} {qa qb : Option (SymbolId × Bool)} {la lb : Literal}

theorem loanId_eq {r r' : Value} (hs : LeafSwap D (.lit qa la) (.lit qb lb) r r') :
    r.loanId = r'.loanId := by
  cases hs with
  | refl => rfl
  | here => rfl
  | box _ => rfl
  | mutBorrow _ => rfl
  | fakeMutLoan _ => rfl
  | shrLoan _ => rfl
  | resLoan _ _ => rfl
  | tuple _ _ _ => rfl
  | adt _ _ _ _ => rfl

theorem mutBorrowId_eq {r r' : Value} (hs : LeafSwap D (.lit qa la) (.lit qb lb) r r') :
    r.mutBorrowId = r'.mutBorrowId := by
  cases hs with
  | refl => rfl
  | here => rfl
  | box _ => rfl
  | mutBorrow _ => rfl
  | fakeMutLoan _ => rfl
  | shrLoan _ => rfl
  | resLoan _ _ => rfl
  | tuple _ _ _ => rfl
  | adt _ _ _ _ => rfl

theorem lit_target {r : Value} {q : Option (SymbolId × Bool)} {l : Literal}
    (hs : LeafSwap D (.lit qa la) (.lit qb lb) r (.lit q l)) :
    r = .lit q l ∨ (r = .lit qa la ∧ q = qb ∧ l = lb) := by
  cases hs with
  | refl => exact Or.inl rfl
  | here => exact Or.inr ⟨rfl, rfl, rfl⟩

end LeafSwap

theorem Env.updateElems_updateElems (es : List EnvElem) (i : Nat) (a b : Value) :
    Env.updateElems (Env.updateElems es i a) i b = Env.updateElems es i b := by
  induction es generalizing i with
  | nil => rfl
  | cons e es ih =>
      cases e with
      | frame => simp only [Env.updateElems, ih]
      | binding x w =>
          cases i with
          | zero => rfl
          | succ i => simp only [Env.updateElems, ih]

theorem Env.update_update_same (Ω : Env) (i : Nat) (a b : Value) :
    (Ω.update i a).update i b = Ω.update i b :=
  congrArg Env.mk (Env.updateElems_updateElems Ω.elems i a b)

/-! ### Preservation -/

/-- Replacing the observed opaque visible literal by its transparent hidden
    version, along a physical spine of a named current-frame binding, preserves
    the full simulation invariant. -/
theorem owned_switch_invariant {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {x : String} {i : Nat} {C : SpineCtx} {s : SymbolId} {c : Bool}
    (hD : D.WellFormed)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hfind : Ω.findVarPos x = some i)
    (hl : Ω.lookup i = some (C.plug (.lit (some (s, true)) ⟨false, .bool c⟩)))
    (hC : C.Valid) :
    Env.SimInvariant D Δ Γ []
      (Ω.update i (C.plug (.lit (some (s, false)) ⟨true, .bool c⟩))) := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨q, hq, hroot⟩ := Option.map_eq_some_iff.mp hl
  obtain ⟨binder, root⟩ := q
  change root = _ at hroot
  subst root
  have hmem := List.mem_of_getElem? hq
  have hrootWf := hwf.bindingsWf _ hmem
  have hab := lit_toBC_compat (D := D) (Δ := Δ.toBC) (some (s, true)) (some (s, false)) false true
    (.bool c)
  have hs := SpineCtx.swap hD hab hC hrootWf
  have hvt : ∀ {Γ' : LftCtx} {τ : BC.Value},
      SharedSubtypeVT D Δ Γ' (.lit (some (s, true)) ⟨false, .bool c⟩) τ →
      SharedSubtypeVT D Δ Γ' (.lit (some (s, false)) ⟨true, .bool c⟩) τ :=
    fun h => SharedSubtypeVT.lit_retag h rfl rfl
  have houtWf := hs.wellFormed hab (fun _ _ => trivial) hrootWf
  have back {π : Path} {r' : Value}
      (hr : EnvRead (Ω.update i (C.plug (.lit (some (s, false)) ⟨true, .bool c⟩))) π r') :
      ∃ r, EnvRead Ω π r ∧
        LeafSwap D (.lit (some (s, true)) ⟨false, .bool c⟩)
          (.lit (some (s, false)) ⟨true, .bool c⟩) r r' :=
    hs.envRead_back hl hr
  have fwd {π : Path} {r : Value} (hr : EnvRead Ω π r) :
      ∃ r', EnvRead (Ω.update i (C.plug (.lit (some (s, false)) ⟨true, .bool c⟩))) π r' ∧
        LeafSwap D (.lit (some (s, true)) ⟨false, .bool c⟩)
          (.lit (some (s, false)) ⟨true, .bool c⟩) r r' :=
    hs.envRead hl hr
  have backEq {π : Path} {r' : Value}
      (hr : EnvRead (Ω.update i (C.plug (.lit (some (s, false)) ⟨true, .bool c⟩))) π r')
      (hn : ¬ r'.IsSwapSpine) (hb : r' ≠ .lit (some (s, false)) ⟨true, .bool c⟩) :
      EnvRead Ω π r' := by
    obtain ⟨r, hr₀, hsr⟩ := back hr
    obtain rfl := hsr.eq_of_target hn hb
    exact hr₀
  have fwdEq {π : Path} {r : Value} (hr : EnvRead Ω π r)
      (hn : ¬ r.IsSwapSpine) (ha : r ≠ .lit (some (s, true)) ⟨false, .bool c⟩) :
      EnvRead (Ω.update i (C.plug (.lit (some (s, false)) ⟨true, .bool c⟩))) π r := by
    obtain ⟨r', hr', hsr⟩ := fwd hr
    obtain rfl := hsr.eq_of_source hn ha
    exact hr'
  have symbolOrigin {π : Path} {s₁ : SymbolId} {vis : Bool} {l : Literal}
      (hr : EnvRead (Ω.update i (C.plug (.lit (some (s, false)) ⟨true, .bool c⟩))) π
        (.lit (some (s₁, vis)) l)) :
      ∃ vis₀ l₀, EnvRead Ω π (.lit (some (s₁, vis₀)) l₀) ∧ l₀.lit = l.lit := by
    obtain ⟨r, hr₀, hsr⟩ := back hr
    rcases hsr.lit_target with rfl | ⟨rfl, hq, rfl⟩
    · exact ⟨vis, l, hr₀, rfl⟩
    · cases hq
      exact ⟨true, _, hr₀, rfl⟩
  have hloanT {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v : Value}
      (hr : EnvRead Ω π (.shrLoan vis ℓ α v)) :
      ∃ v', EnvRead (Ω.update i (C.plug (.lit (some (s, false)) ⟨true, .bool c⟩))) π
          (.shrLoan vis ℓ α v') ∧
        LeafSwap D (.lit (some (s, true)) ⟨false, .bool c⟩)
          (.lit (some (s, false)) ⟨true, .bool c⟩) v v' := by
    obtain ⟨r', hr', hsr⟩ := fwd hr
    obtain ⟨v', rfl, hsv⟩ := hsr.shrLoan_source
    exact ⟨v', hr', hsv⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine {
      declsWf := hwf.declsWf
      tyVarsWf := hwf.tyVarsWf
      bindingsWf := update_forall (P := fun v => Value.WellFormed D Δ Γ ∅ v)
        hq hwf.bindingsWf houtWf
      mlToMb := ?_
      mbToMl := ?_
      cmlToCmb := ?_
      cmbToCml := ?_
      rlToRb := ?_
      rbToRl := ?_
      crlToCrb := ?_
      crbToCrl := ?_
      loanUnique := ?_
      borrowUnique := ?_
      sbToSl := ?_
      symbolicAgreement := ?_
      symbolicConditionalAgreement := ?_
      conditionalAgreement := ?_
      allLive := ?_ }
    · intro π vis ℓ a₀ a f fs hr
      obtain ⟨π', b₀, b, p, c₀, hr', hrel⟩ :=
        hwf.mlToMb (backEq hr (by simp [Value.IsSwapSpine]) (by simp))
      obtain ⟨r', hr'', hsr⟩ := fwd hr'
      obtain ⟨c', rfl⟩ := hsr.mutBorrow_source
      exact ⟨π', b₀, b, p, c', hr'', hrel⟩
    · intro π ℓ a₀ a p c₀ hr
      obtain ⟨r, hr₀, hsr⟩ := back hr
      obtain ⟨c₁, rfl⟩ := hsr.mutBorrow_target
      obtain ⟨π', vis, b₀, b, f, fs, hr', hrel⟩ := hwf.mbToMl hr₀
      exact ⟨π', vis, b₀, b, f, fs, fwdEq hr' (by simp [Value.IsSwapSpine]) (by simp), hrel⟩
    · intro π vis ℓ a f fs hr
      obtain ⟨π', b, p, c₀, v, hr', hty⟩ :=
        hwf.cmlToCmb (backEq hr (by simp [Value.IsSwapSpine]) (by simp))
      exact ⟨π', b, p, c₀, v, fwdEq hr' (by simp [Value.IsSwapSpine]) (by simp), hty⟩
    · intro π ℓ b p c₀ v hr
      obtain ⟨π', vis, a, f, fs, hr', hty⟩ :=
        hwf.cmbToCml (backEq hr (by simp [Value.IsSwapSpine]) (by simp))
      exact ⟨π', vis, a, f, fs, fwdEq hr' (by simp [Value.IsSwapSpine]) (by simp), hty⟩
    · intro π res vis ℓ a₀ b₀ b a p f fs c₀ hr
      obtain ⟨r, hr₀, hsr⟩ := back hr
      obtain ⟨c₁, rfl⟩ := hsr.resLoan_target
      obtain ⟨π', res', a', b', p', f', fs', hr', hp, hf⟩ := hwf.rlToRb hr₀
      exact ⟨π', res', a', b', p', f', fs',
        fwdEq hr' (by simp [Value.IsSwapSpine]) (by simp), hp, hf⟩
    · intro π res ℓ a₀ a b₀ b p f fs hr
      obtain ⟨π', res', vis, a', b', p', f', fs', c₀, hr', hp, hf⟩ :=
        hwf.rbToRl (backEq hr (by simp [Value.IsSwapSpine]) (by simp))
      obtain ⟨r', hr'', hsr⟩ := fwd hr'
      obtain ⟨c', rfl⟩ := hsr.resLoan_source
      exact ⟨π', res', vis, a', b', p', f', fs', c', hr'', hp, hf⟩
    · intro π vis ℓ b₀ b f fs c₀ hr
      obtain ⟨π', b', f', p, fs', hr', hty, hf⟩ :=
        hwf.crlToCrb (backEq hr (by simp [Value.IsSwapSpine]) (by simp))
      exact ⟨π', b', f', p, fs', fwdEq hr' (by simp [Value.IsSwapSpine]) (by simp), hty, hf⟩
    · intro π ℓ b₀ b f p fs hr
      obtain ⟨π', vis, b', f', fs', c₀, hr', hty, hf⟩ :=
        hwf.crbToCrl (backEq hr (by simp [Value.IsSwapSpine]) (by simp))
      exact ⟨π', vis, b', f', fs', c₀, fwdEq hr' (by simp [Value.IsSwapSpine]) (by simp),
        hty, hf⟩
    · intro π π' ℓ v v' hr hr' hi hi'
      obtain ⟨v₀, hr₀, hs₀⟩ := back hr
      obtain ⟨v₁, hr₁, hs₁⟩ := back hr'
      exact hwf.loanUnique hr₀ hr₁ (hs₀.loanId_eq.trans hi) (hs₁.loanId_eq.trans hi')
    · intro π π' ℓ v v' hr hr' hi hi'
      obtain ⟨v₀, hr₀, hs₀⟩ := back hr
      obtain ⟨v₁, hr₁, hs₁⟩ := back hr'
      exact hwf.borrowUnique hr₀ hr₁ (hs₀.mutBorrowId_eq.trans hi)
        (hs₁.mutBorrowId_eq.trans hi')
    · intro π ℓ P α₀ τ₀ α τ hr
      obtain ⟨π_l, π', vis, β, v_l, v', hl', hle, hp, hsub⟩ :=
        hwf.sbToSl (backEq hr (by simp [Value.IsSwapSpine]) (by simp))
      obtain ⟨v_l', hl'', hsv⟩ := hloanT hl'
      obtain ⟨w', hp', hsw⟩ := LeafSwap.placeEval (fun h => hloanT h)
        (fun h => fwdEq h (by simp [Value.IsSwapSpine]) (by simp))
        (fun h => fwdEq h (by simp [Value.IsSwapSpine]) (by simp)) hp hsv
      exact ⟨π_l, π', vis, β, v_l', w', hl'', hle, hp', hsw.sharedSubtypeVT hab hvt hsub⟩
    · intro π π' s₁ lit lit' vis vis' hr hr'
      obtain ⟨vis₀, l₀, hr₀, he₀⟩ := symbolOrigin hr
      obtain ⟨vis₁, l₁, hr₁, he₁⟩ := symbolOrigin hr'
      rw [← he₀, ← he₁]
      exact hwf.symbolicAgreement hr₀ hr₁
    · intro π π' s₁ lit vis b v τ hr hr'
      obtain ⟨vis₀, l₀, hr₀, he₀⟩ := symbolOrigin hr
      rw [← he₀]
      exact hwf.symbolicConditionalAgreement hr₀
        (backEq hr' (by simp [Value.IsSwapSpine]) (by simp))
    · intro π π' s₁ b b' v v' τ τ' hr hr'
      exact hwf.conditionalAgreement (backEq hr (by simp [Value.IsSwapSpine]) (by simp))
        (backEq hr' (by simp [Value.IsSwapSpine]) (by simp))
    · exact update_forall (P := Value.AllValidLifetimes Γ) hq hwf.allLive
        ((hwf.allLive _ hmem).write (SpineCtx.write hC) (by trivial))
  · intro b v hmem' hbanon
    have hnamed := Env.binder_of_findVarPos hfind hq
    rw [Env.bindings_update _ _ _ hq] at hmem'
    rcases List.mem_or_eq_of_mem_set hmem' with hmem' | he
    · exact hinv.core.anonDroppable hmem' hbanon
    · cases he
      rw [hnamed] at hbanon
      cases hbanon
  · exact hinv.core.outerFrozen.envWrite (π := ⟨i, C.path⟩) (.base hl (SpineCtx.read hC))
      (.base hl (SpineCtx.write hC) rfl) (fun _ => trivial)
  · exact hinv.closedCycles.envWrite (π := ⟨i, C.path⟩) (.base hl (SpineCtx.write hC) rfl)
      Value.ClosedCycles.lit (fun root hl' => by
        rw [Env.consAnonList_nil, hl] at hl'
        cases hl'
        exact SpineCtx.cycleFreePath hC)
  · exact Env.BorrowBound.acyclic_of_origin
      (Env.BorrowBound.write (Env.borrowBound_self _) (π := ⟨i, C.path⟩)
        (.base hl (SpineCtx.write hC) rfl) (.base hl (SpineCtx.read hC))
        (fun _ _ => by simp [Value.ZeroBound, Value.zeroLoans]) (by trivial))
      hinv.borrowDepAcyclic

/-- **The owned refinement.** The observed literal is made transparent
    (`EqModComp-Literal`) and its tag hidden (`Subtype-Symbolic-Elim`); the
    result keeps the full invariant, a physical literal tagged by the guard,
    the outer frames and the frozen type-variable payloads. -/
theorem owned_switch_refinement {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {x : String} {i : Nat} {C : SpineCtx} {s : SymbolId} {c : Bool}
    (hD : D.WellFormed)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hfind : Ω.findVarPos x = some i)
    (hl : Ω.lookup i = some (C.plug (.lit (some (s, true)) ⟨false, .bool c⟩)))
    (hC : C.Valid) :
    RawRefine D Δ Γ Ω (Ω.update i (C.plug (.lit (some (s, false)) ⟨true, .bool c⟩))) ∧
      Env.SimInvariant D Δ Γ []
        (Ω.update i (C.plug (.lit (some (s, false)) ⟨true, .bool c⟩))) ∧
      EnvRead (Ω.update i (C.plug (.lit (some (s, false)) ⟨true, .bool c⟩))) ⟨i, C.path⟩
        (.lit (some (s, false)) ⟨true, .bool c⟩) ∧
      Call.FrameTransport Ω.outFrames
        (Ω.update i (C.plug (.lit (some (s, false)) ⟨true, .bool c⟩))).outFrames ∧
      ∀ Γ₀ : LftCtx,
        (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ q ∈ (Ω.update i (C.plug (.lit (some (s, false)) ⟨true, .bool c⟩))).bindings,
          ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀ := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨q, hq, hroot⟩ := Option.map_eq_some_iff.mp hl
  obtain ⟨binder, root⟩ := q
  change root = _ at hroot
  subst root
  have hmem := List.mem_of_getElem? hq
  have hrootWf := hwf.bindingsWf _ hmem
  -- `EqModComp-Literal`: make the observed literal transparent.
  have hraw : EqModComp D (C.plug (.lit (some (s, true)) ⟨false, .bool c⟩))
      (C.plug (.lit (some (s, true)) ⟨true, .bool c⟩)) :=
    Write.raw_repr (SpineCtx.write hC) (hrootWf.weak hD) (SpineCtx.read hC) (.lit rfl rfl)
  have h₁ := EnvEqModComp.update (fun p hp => (hwf.bindingsWf p hp).weak hD) hl hraw
  -- `Subtype-Symbolic-Elim`: hide its tag.
  have habM := lit_toBC_compat (D := D) (Δ := Δ.toBC) (some (s, true)) (some (s, true))
    false true (.bool c)
  have hwfM := (SpineCtx.swap hD habM hC hrootWf).wellFormed habM (fun _ _ => trivial)
    hrootWf
  have hl₁ := Env.lookup_update_self (t' := C.plug (.lit (some (s, true)) ⟨true, .bool c⟩)) hl
  obtain ⟨b₁, hmem₁⟩ := Env.mem_bindings_of_lookup hl₁
  have hsub := SpineCtx.subtype (Δ := Δ) (Γ := Γ)
    (x := .lit (some (s, true)) ⟨true, .bool c⟩) (y := .lit (some (s, false)) ⟨true, .bool c⟩)
    (fun _ _ => .symbolicElim rfl rfl) hC hwfM (Env.loanSet_subset_of_mem_bindings hmem₁)
  have h₂ := EnvSubtype.update_lookup hl₁ hsub
  rw [Env.update_update_same] at h₂
  refine ⟨.trans (.eqModComp h₁) (.subtype h₂), owned_switch_invariant hD hinv hfind hl hC,
    .base (Env.lookup_update_self hl) (SpineCtx.read hC), ?_, ?_⟩
  · rw [Call.update_outFrames_current Ω i _ (Env.lt_curFrame_length_of_findVarPos hfind)]
    exact Call.FrameTransport.refl _
  · intro Γ₀ hv q' hq' P name w hr
    rw [Env.bindings_update _ _ _ hq] at hq'
    rcases List.mem_or_eq_of_mem_set hq' with hq' | he
    · exact hv q' hq' hr
    · subst he
      have hab := lit_toBC_compat (D := D) (Δ := Δ.toBC) (some (s, true)) (some (s, false))
        false true (.bool c)
      obtain ⟨r, hr₀, hsr⟩ := (SpineCtx.swap hD hab hC hrootWf).read_back hr
      obtain rfl := hsr.eq_of_target (by simp [Value.IsSwapSpine]) (by simp)
      exact hv _ hmem hr₀

end BorrowCheck.LLBCA

end
