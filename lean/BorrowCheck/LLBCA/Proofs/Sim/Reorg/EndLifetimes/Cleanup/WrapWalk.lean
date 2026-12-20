module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WrapPending
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.RetargetOne
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndPins
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetMBReveal

/-!
# The wrap walk of the post-phase eager ⊥-wrap

Design v17, R10.4. The position transports of a ⊥-wrap at depth below a folded value, in the
current frame or in an outer one, used by the post-phase walk (`Env.PostWalkStep`,
`Cleanup/PostWalk.lean`; round 40: the old step `Env.PostWrapStep` is deleted): the pre-wrap form
of `frozen_kill_steps` (`Env.FrozenKillStepsPreWrap.wrapAt`: a borrow below the new `⊥` is the
source's, inside no folded value not hiding a lifetime; a borrow crossed by the wrap path inside
the wrapped field is retyped by the crossing fact; a borrow above the folded value keeps its BC
view) and the pin premises (`Env.EndPinPremises.wrapAt`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- A write through a folded value at `R` keeps the BC view of the written value. -/
theorem Write.toBC_through_folded {w w' new : Value} {R P : PathElems} {k : Nat}
    {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hK : Read w R (.adt T n false h τs vs ηs ζ φ)) (hw : Write w (R ++ .field k :: P) new w') :
    w'.toBC = w.toBC := by
  have hw' : Write w ((R ++ [.field k]) ++ P) new w' := by simpa using hw
  obtain ⟨v₁, v₁', -, -, hwo⟩ := Write.split hw'
  exact Write.toBC_through hwo hK (by simp [Value.IsContentContainer])

/-- **A borrow crossed by a ⊥-wrap at depth** below the folded value read at `⟨p, Q⟩`: it lies in
    the wrapped field, at a path `P₁` of it, or above the folded value, and then the write keeps
    the BC view of its content. -/
theorem Call.wrapAt_crossed {Ω : Env} {p : Nat} {Q P : PathElems} {k : Nat}
    {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hk : k < vs.length) (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    {q : Path} {P₂ : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w w' nv : Value}
    (hπ : (⟨p, Q ++ .field k :: P⟩ : Path) = q ++ (PathElem.deref :: P₂))
    (hx₀ : EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hwr : Write w P₂ nv w') :
    (∃ P₁, q = ⟨p, Q ++ .field k :: P₁⟩ ∧ P = P₁ ++ .deref :: P₂ ∧
      Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) ∨ w'.toBC = w.toBC := by
  obtain ⟨qp, qQ⟩ := q
  have hπ' : Q ++ .field k :: P = qQ ++ .deref :: P₂ ∧ p = qp :=
    ⟨congrArg Path.projs hπ, congrArg Path.pos hπ⟩
  obtain ⟨hπ', rfl⟩ := hπ'
  rcases List.append_eq_append_iff.mp hπ' with ⟨a', rfl, ha'⟩ | ⟨c', rfl, hc'⟩
  · cases a' with
    | nil => simp at ha'
    | cons e P₁ =>
        simp only [List.cons_append, List.cons.injEq] at ha'
        obtain ⟨rfl, rfl⟩ := ha'
        obtain ⟨K', hK', hKr⟩ := EnvRead.split (π₀ := Q) (π₁ := .field k :: P₁) hx₀
        obtain rfl := EnvRead.det hK' hr
        obtain ⟨u, hu, huP⟩ := Read.cons_iff.mp hKr
        simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hu
        subst hu
        exact .inl ⟨P₁, rfl, rfl, huP⟩
  · cases c' with
    | nil => simp at hc'
    | cons e R =>
        simp only [List.cons_append, List.cons.injEq] at hc'
        obtain ⟨rfl, rfl⟩ := hc'
        obtain ⟨E, hE, hER⟩ := EnvRead.split (π₀ := qQ) (π₁ := .deref :: R) hr
        obtain rfl := EnvRead.det hE hx₀
        obtain ⟨u, hu, huR⟩ := Read.cons_iff.mp hER
        simp only [Value.childAt, Option.some.injEq] at hu
        subst hu
        exact .inr (Write.toBC_through_folded huR hwr)

/-- A box/tuple/borrow path enters no variable value. -/
theorem Value.BoxBorrowAlong.var_not_mem : ∀ {v : Value} {P : PathElems}, v.BoxBorrowAlong P →
    PathElem.var ∉ P
  | _, [], _ => by simp
  | .box _, .deref :: _, h => by
      simp only [List.mem_cons, reduceCtorEq, false_or]
      exact Value.BoxBorrowAlong.var_not_mem (v := _) h
  | .mutBorrow _ _ _ _ _ _, .deref :: _, h => by
      simp only [List.mem_cons, reduceCtorEq, false_or]
      exact Value.BoxBorrowAlong.var_not_mem (v := _) h
  | .tuple _, .field _ :: _, h => by
      obtain ⟨w, -, hw⟩ := h
      simp only [List.mem_cons, reduceCtorEq, false_or]
      exact Value.BoxBorrowAlong.var_not_mem hw

/-- The spine of a wrap below folded values enters no variable value. -/
theorem Value.FoldedSpineAlong.var_not_mem : ∀ {v : Value} {P : PathElems},
    v.FoldedSpineAlong P → PathElem.var ∉ P
  | _, [], _ => by simp
  | .box _, .deref :: _, h | .mutBorrow _ _ _ _ _ _, .deref :: _, h
  | .fakeMutLoan _ _, .loan :: _, h | .shrLoan _ _ _ _, .loan :: _, h
  | .resLoan true _ _ _ _ _ _ _ _ _ _, .loan :: _, h
  | .activatedResLoan _ _ _ _ _ _, .loan :: _, h
  | .activatedResBorrow _ _ _ _ _, .loan :: _, h
  | .ifThenElse _ _ _ _ _, .ifThenElse :: _, h => by
      simp only [List.mem_cons, reduceCtorEq, false_or]
      exact Value.FoldedSpineAlong.var_not_mem (v := _) h
  | .tuple _, .field _ :: _, h | .adt _ _ _ _ _ _ _ _ _, .field _ :: _, h
  | .variants _ _ _ _ _, .field _ :: _, h => by
      obtain ⟨w, -, hw⟩ := h
      simp only [List.mem_cons, reduceCtorEq, false_or]
      exact Value.FoldedSpineAlong.var_not_mem hw

/-- **A mutable borrow BC does not see after a ⊥-wrap at depth** (any frame) is one of the source,
    at the same binding, which BC does not see either, whose folded ancestors hiding a lifetime
    remain, inside a folded value not hiding a lifetime, or revealable, only if the source is;
    its content is the source's, or, if the wrap crosses it, typed against its promise wherever
    the source's is (for a crossed borrow in the wrapped field, by the crossing transfer `hcross`
    when `Tr` holds of its initial lifetime; above the folded value, the BC view is kept). -/
theorem Call.wrapAt_back' {Δ : TyVarCtx} {Ω Ω' : Env}
    {p : Nat} {Q P : PathElems} {c f' : Value} {τ_b : BC.Ty} {k : Nat}
    {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {Tr : Lifetime → Prop}
    {Θ : BC.LftCtx}
    (hk : k < vs.length) (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hcross : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Write w P₂ (.bot (some c) τ_b) w' →
      Tr α₀ → Value.CrossTransfer D Δ Θ w w' τ_p)
    {q : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w' : Value} (hx : EnvRead Ω' q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w'))
    (hnv : ¬ Ω'.VisiblePath q) :
    ∃ (q₀ : Path) (w : Value), q₀.pos = q.pos ∧
      EnvRead Ω q₀ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath q₀ ∧
      (∀ β, Ω.InsideFoldedHiding q₀ β → Ω'.InsideFoldedHiding q β) ∧
      (∀ β, Ω'.InsideFoldedNotHiding q β → Ω.InsideFoldedNotHiding q₀ β) ∧
      (Ω'.RevealablePath q → Ω.RevealablePath q₀) ∧
      ((∀ P₁, q₀ = ⟨p, Q ++ .field k :: P₁⟩ → Tr α₀) → Value.CrossTransfer D Δ Θ w w' τ_p) := by
  obtain ⟨hrπ, hwπ⟩ := Call.EnvWrite.wrapAt_insert hk hr hw hrc hwP
  rcases Call.EnvWrite.insertBot_back hrπ hwπ hx with ⟨T', rfl, hx₀, hIFH, hIFNH⟩ |
    ⟨hne, w, hx₀, hcase⟩
  · refine Exists.intro ((⟨p, Q ++ .field k :: P⟩ : Path) ++ T') ⟨w', rfl, hx₀, ?_, hIFH,
      fun β hi => absurd hi (hIFNH β),
      fun hrv => absurd hrv (Env.not_revealablePath_below_bot hwπ.read_written .bot T'),
      fun _ _ _ hG => hG⟩
    have h₀ := Call.Env.not_visiblePath_field hr k (P ++ T')
    change ¬ Ω.VisiblePath ⟨p, (Q ++ .field k :: P) ++ T'⟩
    rw [List.append_assoc, List.cons_append]
    exact h₀
  · refine ⟨q, w, rfl, hx₀, fun hv => hnv ((EnvWrite.visiblePath_iff hwπ q hne).mpr hv),
      fun β hi => (EnvWrite.insideFoldedHiding_iff hwπ q hne).mpr hi,
      fun β hi => (EnvWrite.insideFoldedNotHiding_iff hwπ q hne).mp hi,
      fun hrv => (EnvWrite.revealablePath_iff hwπ q hne).mp hrv, ?_⟩
    intro hTr₀
    rcases hcase with rfl | ⟨P₂, hπ, hwr⟩
    · exact fun _ _ h => h
    rcases Call.wrapAt_crossed hk hr hπ hx₀ hwr with ⟨P₁, rfl, hP, huP⟩ | hto
    · exact hcross P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP huP hwr (hTr₀ P₁ rfl)
    · intro G _ hG
      unfold HasType at hG ⊢
      rw [hto]
      exact hG

/-- The current-frame length, the protected lifetimes and the anchor chains across a write that
    keeps the hidden lifetimes and the anchor pairs. -/
theorem Call.wrapAt_envFacts {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {nv : Value}
    (hw : EnvWrite Ω π nv Ω') (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors) :
    Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length ∧
      Env.prot Γ Ω' = Env.prot Γ Ω ∧ ∀ a, Env.chain Ω a = Env.chain Ω' a := by
  refine ⟨?_, Env.prot_congr_perm rfl fun q => by rw [ha],
    Env.chain_congr_perm (fun x => by rw [hh]) fun q => by rw [ha]⟩
  obtain ⟨-, -, hE⟩ := hw
  rw [hE, Env.curFrame_bindings_length_update]

/-- The subject premise of `frozen_kill_steps` at a path of the same binding, across a step that
    keeps the current-frame length, the hidden lifetimes and the protected lifetimes. -/
theorem Env.wrapAt_subject {Γ : BC.LftCtx} {Ω Ω' : Env} {q q' : Path} {α₀ : Lifetime}
    (hh : Ω'.hidden = Ω.hidden) (hP' : Env.prot Γ Ω' = Env.prot Γ Ω)
    (hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length) (hpos : q'.pos = q.pos)
    (hc : α₀ ∈ Ω'.hidden.toFinset \ Env.prot Γ Ω' ∨
      (Ω'.OutsideCurFrame q ∧ α₀ ∉ Γ.frozen ∪ Ω'.hidden.toFinset)) :
    α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨
      (Ω.OutsideCurFrame q' ∧ α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset) := by
  rw [hh, hP'] at hc
  unfold Env.OutsideCurFrame at hc ⊢
  rw [hlen] at hc
  rw [hpos]
  exact hc

/-- A subject of `frozen_kill_steps` has an initial lifetime that is not hidden or not
    protected. -/
theorem Env.wrapAt_subject_tracked {Γ : BC.LftCtx} {Ω Ω' : Env} {q : Path} {α₀ : Lifetime}
    (hh : Ω'.hidden = Ω.hidden) (hP' : Env.prot Γ Ω' = Env.prot Γ Ω)
    (hc : α₀ ∈ Ω'.hidden.toFinset \ Env.prot Γ Ω' ∨
      (Ω'.OutsideCurFrame q ∧ α₀ ∉ Γ.frozen ∪ Ω'.hidden.toFinset)) :
    α₀ ∉ Ω.hidden.toFinset ∨ α₀ ∉ Env.prot Γ Ω := by
  rw [hh, hP'] at hc
  rcases hc with hc | hc
  · exact .inr (Finset.mem_sdiff.mp hc).2
  · exact .inl fun hm => hc.2 (Finset.mem_union_right _ hm)

mutual
/-- The closing drop keeps the variable payloads: it stops at the variable values. -/
theorem Value.varPayloads_dropDeadHidden :
    ∀ v : Value, Call.varPayloads v.dropDeadHidden = Call.varPayloads v
  | .lit .. | .fnPtr .. | .resBorrow .. | .cyclicResLoan .. | .cyclicResBorrow .. | .var .. => rfl
  | .mutLoan .. | .pinnedMutBorrow .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan .. => rfl
  | .cyclicMutBorrow .. | .shrBorrow .. | .deadShrBorrow _ _ _ none | .bot none _ => rfl
  | .resLoan _ _ _ _ _ c _ _ _ _ _ | .activatedResLoan _ _ _ _ _ c
  | .activatedResBorrow _ _ _ _ c | .mutBorrow _ _ _ _ _ c | .virtualMutLoan _ _ c _ _
  | .fakeMutLoan _ c | .shrLoan false _ none c | .shrLoan false _ (some _) c
  | .shrLoan true _ _ c | .box c | .bot (some c) _ | .ifThenElse _ _ c _ _
  | .deadMutBorrow _ _ _ _ _ (some c) | .deadShrBorrow _ _ _ (some c) => by
      simp only [Value.dropDeadHidden, Call.varPayloads]
      exact Value.varPayloads_dropDeadHidden c
  | .tuple vs | .adt _ _ _ _ _ vs _ _ _ | .variants _ _ _ vs _ => by
      simp only [Value.dropDeadHidden, Call.varPayloads]
      exact Values.varPayloads_dropDeadHidden vs

theorem Values.varPayloads_dropDeadHidden :
    ∀ vs : List Value,
      (Values.dropDeadHidden vs).flatMap Call.varPayloads = vs.flatMap Call.varPayloads
  | [] => rfl
  | v :: vs => by
      simp only [Values.dropDeadHidden, List.flatMap_cons]
      rw [Value.varPayloads_dropDeadHidden v, Values.varPayloads_dropDeadHidden vs]
end

/-- The closing drop keeps the frozenness of the variable payloads, in any context. -/
theorem Env.VarPayloadsFrozen.dropDeadHidden {Γ₀ : BC.LftCtx} {Ω : Env}
    (h : Env.VarPayloadsFrozen Γ₀ Ω) : Env.VarPayloadsFrozen Γ₀ Ω.dropDeadHidden :=
  h.transport subset_rfl fun p' hp' w hw => by
    rw [Env.bindings_dropDeadHidden] at hp'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
    exact ⟨p, hp, by simpa only [Value.varPayloads_dropDeadHidden] using hw⟩

/-- **A fold hiding the chain at a prefix of the anchor's spine hides it for every position below
    the anchor** (round m440B; the prefix argument of m429I's scratch `Env.WalkGateNH_m429I.of_fks`):
    the folds at the prefixes of `Q` are strict prefixes of `⟨i, Q⟩ ++ (e :: S)`. -/
theorem Env.InsideFoldedHidingChain.field0_m440B {Ω : Env} {i : Nat} {Q S : PathElems}
    {e : PathElem} {α₀ : Lifetime}
    (h : Ω.InsideFoldedHidingChain ⟨i, Q ++ [.field 0]⟩ α₀) :
    Ω.InsideFoldedHidingChain ((⟨i, Q⟩ : Path) ++ (e :: S)) α₀ := by
  obtain ⟨π_f, e', S', Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hπ, hr, hη⟩ := h
  have hπ' : π_f.projs ++ e' :: S' = Q ++ [.field 0] := hπ.symm
  have hlen : π_f.projs.length ≤ Q.length := by
    have := congrArg List.length hπ'
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  obtain ⟨R, hR⟩ : π_f.projs <+: Q :=
    List.prefix_of_prefix_length_le (hπ' ▸ List.prefix_append _ _) (List.prefix_append _ _) hlen
  cases R with
  | nil =>
      refine ⟨π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, ?_, hr, hη⟩
      change Q ++ (e :: S) = _
      rw [← hR, List.append_nil]
  | cons e₁ R₁ =>
      refine ⟨π_f, e₁, R₁ ++ e :: S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, ?_, hr, hη⟩
      change Q ++ (e :: S) = _
      rw [← hR]
      simp

/-- **The same at a mutable borrow read at or below the anchor** (round m440B): at `S = []` the
    anchor itself reads the borrow, so the hiding fold is strictly above it. -/
theorem Env.InsideFoldedHidingChain.field0_read_m440B {Ω : Env} {i : Nat} {Q S : PathElems}
    {α₀ : Lifetime} {ℓ : LoanId} {a₀ : Lifetime} {a : Option Lifetime} {t₀ t : BC.Ty} {w : Value}
    (h : Ω.InsideFoldedHidingChain ⟨i, Q ++ [.field 0]⟩ α₀)
    (hr : EnvRead Ω ((⟨i, Q⟩ : Path) ++ S) (.mutBorrow ℓ a₀ a t₀ t w)) :
    Ω.InsideFoldedHidingChain ((⟨i, Q⟩ : Path) ++ S) α₀ := by
  cases S with
  | cons e S => exact h.field0_m440B
  | nil =>
      obtain ⟨π_f, e', S', Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hπ, hrf, hη⟩ := h
      have hπ' : π_f.projs ++ e' :: S' = Q ++ [.field 0] := hπ.symm
      have hlen : π_f.projs.length ≤ Q.length := by
        have := congrArg List.length hπ'
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        omega
      obtain ⟨R, hR⟩ : π_f.projs <+: Q :=
        List.prefix_of_prefix_length_le (hπ' ▸ List.prefix_append _ _) (List.prefix_append _ _)
          hlen
      cases R with
      | nil =>
          exfalso
          have hπf : π_f = ⟨i, Q⟩ := by
            obtain ⟨pf, Pf⟩ := π_f
            simp only [List.append_nil] at hR
            simp only at hpos hR
            rw [hpos, hR]
          subst hπf
          have hr' : EnvRead Ω ⟨i, Q⟩ (.mutBorrow ℓ a₀ a t₀ t w) := by
            have e : ((⟨i, Q⟩ : Path) ++ ([] : PathElems)) = ⟨i, Q⟩ := by
              change (⟨i, Q ++ []⟩ : Path) = ⟨i, Q⟩
              rw [List.append_nil]
            rw [← e]
            exact hr
          cases EnvRead.det hrf hr'
      | cons e₁ R₁ =>
          refine ⟨π_f, e₁, R₁, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, ?_, hrf, hη⟩
          change Q ++ [] = _
          rw [← hR, List.append_nil]

/-- **The pre-wrap `frozen_kill_steps` across a ⊥-wrap at depth** below the folded value read at
    `⟨p, Q⟩` (any frame), given the crossing transfer of the crossed borrows of the wrapped field
    whose initial lifetime is tracked by `Tr`, which covers every initial lifetime that is not
    hidden and protected. -/
theorem Env.FrozenKillStepsPreWrap.wrapAt {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {p : Nat} {Q P : PathElems} {c f' : Value} {τ_b : BC.Ty} {k : Nat}
    {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (hk : k < vs.length) (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hK : Env.hctx Γ Ω' = Env.hctx Γ Ω) (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors)
    (hcross : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Write w P₂ (.bot (some c) τ_b) w' →
      Env.FksSubject Γ Ω ⟨p, Q⟩ α₀ ∧ ¬ Ω.InsideFoldedHidingChain ⟨p, Q ++ [.field 0]⟩ α₀ →
      Value.CrossTransfer D Δ (Env.hctx Γ Ω) w w' τ_p) :
    Env.FrozenKillStepsPreWrap D Δ Γ Ω' := by
  obtain ⟨hlen, hP', hch⟩ := Call.wrapAt_envFacts (Γ := Γ) hw hh ha
  rintro q ℓ α₀ α τ_p_0 τ_p w' ⟨hx, hnv, hc, hex⟩
  rw [hK]
  obtain ⟨q₀, w, hpos, hx₀, hnv₀, hIFH, -, -, htr⟩ := Call.wrapAt_back' hk hr hw hrc hwP hcross hx hnv
  have hex₀ : ¬ Ω.InsideFoldedHidingChain q₀ α₀ :=
    fun hi => hex (Env.InsideFoldedHidingChain.transport
      (fun η hη => (hch α₀) ▸ hη) hIFH hi)
  obtain ⟨hl, hkl⟩ := hfks q₀ ℓ α₀ α τ_p_0 τ_p w
    ⟨hx₀, hnv₀, Env.wrapAt_subject hh hP' hlen hpos hc, hex₀⟩
  have hS : ∀ P₁, q₀ = ⟨p, Q ++ .field k :: P₁⟩ →
      Env.FksSubject Γ Ω ⟨p, Q⟩ α₀ ∧ ¬ Ω.InsideFoldedHidingChain ⟨p, Q ++ [.field 0]⟩ α₀ :=
    fun P₁ hq => ⟨Env.wrapAt_subject (q' := ⟨p, Q⟩) hh hP' hlen (by rw [← hpos, hq]) hc,
      fun hI => hex₀ (by rw [hq]; exact hI.field0_m440B)⟩
  exact ⟨fun h0 => htr hS _ (BC.Ctx.Le.refl _) (hl h0),
    fun h0 => htr hS _ (BC.Ctx.Le.kill_self _ _) (hkl h0)⟩

/-- **A ⊥-wrap at depth keeps the pin premises** (`Env.EndPinPremises`): the visible dead mutable
    borrows are the source's, with the same content or, above the folded value, a content with
    the same BC view; the borrows below the new `⊥` and in the wrapped field are invisible. -/
theorem Env.EndPinPremises.wrapAt {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {p : Nat} {Q P : PathElems} {c f' : Value} {τ_b : BC.Ty} {k : Nat}
    {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hpre : Env.EndPinPremises D Δ Γ Ω)
    (hk : k < vs.length) (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hK : Env.hctx Γ Ω' = Env.hctx Γ Ω) (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) :
    Env.EndPinPremises D Δ Γ Ω' := by
  obtain ⟨hrπ, hwπ⟩ := Call.EnvWrite.wrapAt_insert hk hr hw hrc hwP
  have hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
    obtain ⟨-, -, hE⟩ := hw
    rw [hE, Env.curFrame_bindings_length_update]
  have hP' : Env.prot Γ Ω' = Env.prot Γ Ω := Env.prot_congr_perm rfl fun q => by rw [ha]
  intro q ℓ α₀ τ_p_0 τ_p w' hx hvis hcur hα hnp
  rw [hK]
  rcases Call.EnvWrite.insertBot_back hrπ hwπ hx with ⟨T', rfl, -, -, -⟩ | ⟨hne, w, hx₀, hcase⟩
  · exfalso
    have h₀ := Call.Env.not_visiblePath_field hw.read_written k (P ++ PathElem.bot :: T')
    apply h₀
    change Ω'.VisiblePath ⟨p, (Q ++ .field k :: P) ++ PathElem.bot :: T'⟩ at hvis
    rw [List.append_assoc, List.cons_append] at hvis
    exact hvis
  · have hvis₀ : Ω.VisiblePath q := (EnvWrite.visiblePath_iff hwπ q hne).mp hvis
    have hcur₀ : ¬ Ω.OutsideCurFrame q := by
      unfold Env.OutsideCurFrame at hcur ⊢
      rw [hlen] at hcur
      exact hcur
    have hpw := hpre hx₀ hvis₀ hcur₀ (hh ▸ hα) (hP' ▸ hnp)
    rcases hcase with rfl | ⟨P₂, hπ, hwr⟩
    · exact hpw
    rcases Call.wrapAt_crossed hk hr hπ hx₀ hwr with ⟨P₁, rfl, -, -⟩ | hto
    · exact absurd hvis₀ (Call.Env.not_visiblePath_field hr k P₁)
    · rw [hto]
      exact hpw

/-- **The end of the wrap walk** (R10.4, `S = ∅`; design v17.1 §3.3): the live form of
    `frozen_kill_steps` holds at every subject inside a folded value not hiding its initial
    lifetime (the wrapped ones are below a `⊥`, the others have it from the phase's evidence),
    and the FKS v2 deltas hold (`Env.FksV2Deltas`). -/
def Env.WrapDone (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  (∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath π_b ∧
    (α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨
      (Ω.OutsideCurFrame π_b ∧ α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset)) ∧
    (¬ Ω.InsideFoldedHidingChain π_b α₀) →
    Ω.InsideFoldedNotHiding π_b α₀ → HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p) ∧
  Env.FksV2Deltas D Δ Γ Ω

/-- Proof-only (round m136D, `reports/m135D-part-D.md` D4): **the TC-L half of `Env.WrapDone`**
    (the live form of `frozen_kill_steps` at the subjects inside a folded value not hiding their
    initial lifetime) — what a walk step can repair; `Env.WrapDone` is it and the FKS v2 deltas
    `Env.FksV2Deltas` (`Env.WrapDone.of_L_m136D`). -/
def Env.WrapDoneL (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath π_b ∧
    (α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨
      (Ω.OutsideCurFrame π_b ∧ α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset)) ∧
    (¬ Ω.InsideFoldedHidingChain π_b α₀) →
    Ω.InsideFoldedNotHiding π_b α₀ → HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p

/-- `Env.WrapDone` is its TC-L half and the FKS v2 deltas. -/
theorem Env.WrapDone.of_L_m136D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hL : Env.WrapDoneL D Δ Γ Ω) (hF : Env.FksV2Deltas D Δ Γ Ω) : Env.WrapDone D Δ Γ Ω :=
  ⟨hL, hF⟩

/-- The pre-wrap `frozen_kill_steps` at the end of the walk is `frozen_kill_steps` (v1). -/
theorem Env.FrozenKillStepsPreWrap.toV1 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.FrozenKillStepsPreWrap D Δ Γ Ω) (hd : Env.WrapDone D Δ Γ Ω) :
    Env.FrozenKillStepsV1 D Δ Γ Ω := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hp
  obtain ⟨hl, hk⟩ := h π_b ℓ α₀ α τ_p_0 τ_p w hp
  refine ⟨fun hc => ?_, hk⟩
  rcases hc with hc | hc
  · exact hl hc
  · exact hd.1 π_b ℓ α₀ α τ_p_0 τ_p w hp hc

/-- **`sim_inv` with pins pending at the end of the walk.** -/
theorem Env.SimInvariantCore.toPending_wrapDone {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimInvariantCore D Δ Γ Ω) (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (hd : Env.WrapDone D Δ Γ Ω) : Env.SimInvariantPending D Δ Γ Ω :=
  h.toPending (hfks.toV1 hd) (Env.FrozenKillSteps2W.ofReal (hd.2.held2 (hfks.toV1 hd)))

/-- The FKS-free part of `sim_inv⁻`. -/
theorem Env.SimInvariantPreWrap.toCore {Δ : TyVarCtx} {Γ : BC.LftCtx} {S : Set Path} {Ω : Env}
    (h : Env.SimInvariantPreWrap D Δ Γ S Ω) : Env.SimInvariantCore D Δ Γ Ω :=
  ⟨h.core, h.closedCycles, h.borrowDepAcyclic, h.hiddenWf, h.hiddenPinnedPending, h.pinnedLinks,
    h.outerRevealedCovered, h.anchorsContained, h.varFrozen, h.anchorsAcyclic, h.upWf⟩

/-! ### Revealable paths, IFR positions and the split of (R) (round m141A)

Port of m140D's W3 scratch (`reports/bc3-wD-m140.md` Checkpoint 1, §1, §2, §4 of
`Tests/M140DW3Scratch.lean`): a revealable non-visible path is classified by its last invisible
step (IFR: a field of a folded value read at a revealable path; or directly in the content of an
activated reserved borrow); the (R) delta of FKS v2 is split into its walkable part (current
frame, IFR: `Env.FksV2RW_m140D`, part of the walk's `Done`, `Env.WrapDoneRW_m140D`) and the rest
(`Env.FksV2RRest_m140D`, a row of `Env.ProgressOpen`). Proof-only. -/

section
variable {Δ : TyVarCtx}


/-- The children a revealable path enters. -/
def Value.revealChildAt_m140D : Value → PathElem → Option Value
  | .tuple vs, .field i => vs[i]?
  | .mutBorrow _ _ _ _ _ v, .deref => some v
  | .fakeMutLoan _ v, .loan => some v
  | .shrLoan _ _ _ v, .loan => some v
  | .resLoan true _ _ _ _ v _ _ _ _ _, .loan => some v
  | .box v, .deref => some v
  | .adt _ _ _ _ _ vs _ _ _, .field i => vs[i]?
  | .variants _ _ _ vs _, .field i => vs[i]?
  | .ifThenElse _ _ v _ _, .ifThenElse => some v
  | .activatedResBorrow _ _ _ _ v, .loan => some v
  | _, _ => none

theorem Value.revealableAlong_cons_m140D {v : Value} {e : PathElem} {P : PathElems} :
    v.RevealableAlong (e :: P) ↔
      ∃ c, v.revealChildAt_m140D e = some c ∧ c.RevealableAlong P := by
  cases v with
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.RevealableAlong, Value.revealChildAt_m140D]
      | false => simp [Value.RevealableAlong, Value.revealChildAt_m140D]
  | tuple | mutBorrow | fakeMutLoan | shrLoan | box | adt | ifThenElse | activatedResBorrow
  | variants =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.RevealableAlong, Value.revealChildAt_m140D]
  | _ => simp [Value.RevealableAlong, Value.revealChildAt_m140D]

/-- A revealable step is a visible step, a field of a folded value, or the content of an
    activated reserved borrow. -/
theorem Value.revealChildAt_cases_m140D {v c : Value} {e : PathElem}
    (h : v.revealChildAt_m140D e = some c)
    (hg : ∀ T n τs vs V, v = .variants T n τs vs V → n < V.length) :
    v.visibleChildAt e = some c ∨
      (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat),
        v = .adt T n false hd τs vs ηs ζ φ ∧ e = .field k ∧ vs[k]? = some c) ∨
      (∃ (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty),
        v = .activatedResBorrow α τ_p β τ_f c ∧ e = .loan) := by
  cases v with
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse => simp_all [Value.revealChildAt_m140D, Value.visibleChildAt]
      | false => simp_all [Value.revealChildAt_m140D]
  | adt T n cons hd τs vs ηs ζ φ =>
      cases cons with
      | true | false =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse => simp_all [Value.revealChildAt_m140D, Value.visibleChildAt]
  | tuple | mutBorrow | fakeMutLoan | shrLoan | box | ifThenElse | activatedResBorrow =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse => simp_all [Value.revealChildAt_m140D, Value.visibleChildAt]
  | variants T n τs vs V =>
      have hn := hg T n τs vs V rfl
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
          simp_all [Value.revealChildAt_m140D, Value.visibleChildAt]
  | _ => simp_all [Value.revealChildAt_m140D]

theorem Value.childAt_of_revealChildAt_m140D {v c : Value} {e : PathElem}
    (h : v.revealChildAt_m140D e = some c) : v.childAt e = some c := by
  cases v with
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              simp_all [Value.revealChildAt_m140D, Value.childAt]
      | false => simp_all [Value.revealChildAt_m140D]
  | tuple | mutBorrow | fakeMutLoan | shrLoan | box | adt | ifThenElse | activatedResBorrow
  | variants =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
          simp_all [Value.revealChildAt_m140D, Value.childAt]
  | _ => simp_all [Value.revealChildAt_m140D]

theorem Value.revealChildAt_of_upToFolded_m140D {v c : Value} {e : PathElem}
    (h : v.upToFoldedChildAt e = some c) : v.revealChildAt_m140D e = some c := by
  cases v with
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse => simp_all [Value.revealChildAt_m140D, Value.upToFoldedChildAt]
      | false => simp_all [Value.upToFoldedChildAt]
  | tuple | mutBorrow | fakeMutLoan | shrLoan | box | adt | ifThenElse | activatedResBorrow
  | variants =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse => simp_all [Value.revealChildAt_m140D, Value.upToFoldedChildAt]
  | _ => simp_all [Value.upToFoldedChildAt]

/-- A path visible up to folded values is revealable. -/
theorem Value.VisibleAlongUpToFolded.revealable_m140D :
    ∀ (P : PathElems) {v : Value}, v.VisibleAlongUpToFolded P → v.RevealableAlong P
  | [], _, _ => by simp [Value.RevealableAlong]
  | e :: P, v, h => by
      obtain ⟨c, hc, hP⟩ := Value.visibleAlongUpToFolded_cons.mp h
      exact Value.revealableAlong_cons_m140D.mpr
        ⟨c, Value.revealChildAt_of_upToFolded_m140D hc,
          Value.VisibleAlongUpToFolded.revealable_m140D P hP⟩

/-- A revealable path is a folded spine (the anchor paths of a walk step): it may pass activated
    reserved borrows. -/
theorem Value.RevealableAlong.foldedSpine_m140D :
    ∀ (P : PathElems) {v : Value}, v.RevealableAlong P → v.FoldedSpineAlong P
  | [], _, _ => by simp [Value.FoldedSpineAlong]
  | e :: P, v, h => by
      obtain ⟨c, hc, hP⟩ := Value.revealableAlong_cons_m140D.mp h
      have ih := Value.RevealableAlong.foldedSpine_m140D P hP
      cases v with
      | resLoan res =>
          cases res with
          | true =>
              cases e with
              | deref | loan | bot | var | cycle | field | ifThenElse => simp_all [Value.revealChildAt_m140D, Value.FoldedSpineAlong]
          | false => simp_all [Value.revealChildAt_m140D]
      | tuple | mutBorrow | fakeMutLoan | shrLoan | box | adt | ifThenElse | activatedResBorrow
      | variants =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse => simp_all [Value.revealChildAt_m140D, Value.FoldedSpineAlong]
      | _ => simp_all [Value.revealChildAt_m140D]

/-- Reading along a revealable path. -/
theorem Value.RevealableAlong.append_m140D :
    ∀ (P : PathElems) {v r : Value} {S : PathElems}, v.RevealableAlong P → Read v P r →
      r.RevealableAlong S → v.RevealableAlong (P ++ S)
  | [], v, r, S, _, hr, hS => by
      obtain rfl := Read.det hr (.base rfl rfl)
      simpa using hS
  | e :: P, v, r, S, h, hr, hS => by
      obtain ⟨c, hc, hP⟩ := Value.revealableAlong_cons_m140D.mp h
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      rw [Value.childAt_of_revealChildAt_m140D hc] at hc'
      obtain rfl := Option.some.inj hc'
      exact Value.revealableAlong_cons_m140D.mpr
        ⟨c, hc, Value.RevealableAlong.append_m140D P hP hr' hS⟩

/-- **Classification of a revealable path** by its LAST invisible step: visible; or fold-rooted
    (the last invisible step is a field of a folded value); or directly in the content of an
    activated reserved borrow (the last invisible step enters an activated reserved borrow). -/
theorem Value.RevealableAlong.classify_m140D :
    ∀ (P : PathElems) {v : Value}, v.RevealableAlong P → v.VariantsGuarded_m637 →
      v.VisibleAlong P ∨
      (∃ (Q : PathElems) (k : Nat) (S : PathElems) (T : String) (n : Nat)
        (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
        (ζ : Option Lifetime) (φ : Bool) (c : Value),
        P = Q ++ .field k :: S ∧ v.RevealableAlong Q ∧
        Read v Q (.adt T n false hd τs vs ηs ζ φ) ∧ vs[k]? = some c ∧ c.VisibleAlong S) ∨
      (∃ (P₁ P₂ : PathElems) (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime)
        (τ_f : BC.Ty) (v_b : Value),
        P = P₁ ++ .loan :: P₂ ∧ v.RevealableAlong P₁ ∧
        Read v P₁ (.activatedResBorrow α τ_p β τ_f v_b) ∧ v_b.VisibleAlong P₂)
  | [], _, _, _ => .inl (by simp [Value.VisibleAlong])
  | e :: P, v, h, hg => by
      obtain ⟨c, hc, hP⟩ := Value.revealableAlong_cons_m140D.mp h
      have hch := Value.childAt_of_revealChildAt_m140D hc
      have hgc : c.VariantsGuarded_m637 := fun Q T n τs vs V hq =>
        hg (e :: Q) T n τs vs V (Read.cons_iff.mpr ⟨c, hch, hq⟩)
      rcases Value.RevealableAlong.classify_m140D P hP hgc with hvis |
        ⟨Q, k, S, T, n, hd, τs, vs, ηs, ζ, φ, c', rfl, hQ, hrQ, hk, hS⟩ |
        ⟨P₁, P₂, α, τ_p, β, τ_f, v_b, rfl, hP₁, hr₁, hP₂⟩
      · rcases Value.revealChildAt_cases_m140D hc (fun T n τs vs V he => hg [] T n τs vs V
            (by subst he; exact .base rfl rfl)) with hv |
          ⟨T, n, hd, τs, vs, ηs, ζ, φ, k, rfl, rfl, hk⟩ | ⟨α, τ_p, β, τ_f, rfl, rfl⟩
        · exact .inl (Value.visibleAlong_cons.mpr ⟨c, hv, hvis⟩)
        · exact .inr (.inl ⟨[], k, P, T, n, hd, τs, vs, ηs, ζ, φ, c, rfl,
            by simp [Value.RevealableAlong], .base rfl rfl, hk, hvis⟩)
        · exact .inr (.inr ⟨[], P, α, τ_p, β, τ_f, c, rfl, by simp [Value.RevealableAlong],
            .base rfl rfl, hvis⟩)
      · exact .inr (.inl ⟨e :: Q, k, S, T, n, hd, τs, vs, ηs, ζ, φ, c', rfl,
          Value.revealableAlong_cons_m140D.mpr ⟨c, hc, hQ⟩,
          Read.cons_iff.mpr ⟨c, hch, hrQ⟩, hk, hS⟩)
      · exact .inr (.inr ⟨e :: P₁, P₂, α, τ_p, β, τ_f, v_b, rfl,
          Value.revealableAlong_cons_m140D.mpr ⟨c, hc, hP₁⟩,
          Read.cons_iff.mpr ⟨c, hch, hr₁⟩, hP₂⟩)

/-! #### IFR: inside a folded value, at a revealable anchor -/

/-- **IFR** (`Env.InsideFoldedNotHiding` with the fold at a REVEALABLE path, not only a path
    visible up to folded values): `π` is a visible position of the field `k` of a folded value
    not hiding `α₀`, read at a revealable path of a named binding. The fold may lie in the
    content of an activated reserved borrow. -/
def Env.InsideFoldedRevealable_m140D (Ω : Env) (π : Path) (α₀ : Lifetime) : Prop :=
  ∃ (π_f : Path) (k : Nat) (S : List PathElem) (Tau : String) (n : Nat)
    (αs : Option AdtHeader) (τs : List BC.Ty) (υs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (υ : Value),
    π_f.pos = π.pos ∧ π.projs = π_f.projs ++ .field k :: S ∧ Ω.RevealablePath π_f ∧
    EnvRead Ω π_f (.adt Tau n false αs τs υs ηs ζ φ) ∧ α₀ ∉ ηs ∧ υs[k]? = some υ ∧
    υ.VisibleAlong S

/-- IFNH is IFR. -/
theorem Env.InsideFoldedNotHiding.toIFR_m140D {Ω : Env} {π : Path} {α₀ : Lifetime}
    (h : Ω.InsideFoldedNotHiding π α₀) : Ω.InsideFoldedRevealable_m140D π α₀ := by
  obtain ⟨π_f, k, S, T, n, hd, τs, υs, ηs, ζ, φ, υ, hpos, hπ, ⟨x, v, hbv, hv⟩, hrf, hη, hυ, hS⟩ := h
  exact ⟨π_f, k, S, T, n, hd, τs, υs, ηs, ζ, φ, υ, hpos, hπ,
    ⟨x, v, hbv, Value.VisibleAlongUpToFolded.revealable_m140D _ hv⟩, hrf, hη, hυ, hS⟩

/-- **Normal form of an IFR position**: a named binding, a fold on a folded spine, a field, a
    loan-spine path of the field: a position a walk leaf can write. -/
theorem Env.InsideFoldedRevealable_m140D.normal {Ω : Env} {π : Path} {α₀ : Lifetime}
    (h : Ω.InsideFoldedRevealable_m140D π α₀) :
    ∃ (x : String) (root : Value) (Q : PathElems) (T : String) (n : Nat)
      (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
      (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length) (S : PathElems),
      π.projs = Q ++ .field k :: S ∧ Ω.bindings[π.pos]? = some (.named x, root) ∧
      root.FoldedSpineAlong Q ∧ root.RevealableAlong Q ∧
      Read root Q (.adt T n false hd τs vs ηs ζ φ) ∧
      vs[k].VisibleAlong S ∧ vs[k].LoanSpineAlong false S ∧ α₀ ∉ ηs := by
  obtain ⟨π_f, k, S, T, n, hd, τs, υs, ηs, ζ, φ, υ, hpos, hπ, ⟨x, v, hbv, hv⟩, hrf, hη, hυ, hS⟩ := h
  have hl : Ω.lookup π_f.pos = some v := by simp [Env.lookup, hbv]
  have hrf' : Read v π_f.projs (.adt T n false hd τs υs ηs ζ φ) := by
    cases hrf with
    | base hl' hr' =>
        rw [hl] at hl'
        cases hl'
        exact hr'
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hυ
  exact ⟨x, v, π_f.projs, T, n, hd, τs, υs, ηs, ζ, φ, k, hk, S, hπ, hpos ▸ hbv,
    Value.RevealableAlong.foldedSpine_m140D _ hv, hv, hrf', hS,
    Value.VisibleAlong.loanSpine S hS, hη⟩

/-- `π` lies **directly in the content of an activated reserved borrow**: the last invisible step
    of the revealable path enters an activated reserved borrow (no fold between it and `π`). -/
def Env.ArbDirectPath_m140D (Ω : Env) (π : Path) : Prop :=
  ∃ (x : String) (root : Value) (P₁ P₂ : PathElems) (α : Option Lifetime) (τ_p : BC.Ty)
    (β : Option Lifetime) (τ_f : BC.Ty) (v_b : Value),
    Ω.bindings[π.pos]? = some (.named x, root) ∧ π.projs = P₁ ++ .loan :: P₂ ∧
    root.RevealableAlong P₁ ∧ Read root P₁ (.activatedResBorrow α τ_p β τ_f v_b) ∧
    v_b.VisibleAlong P₂

/-- **The (R) positions**: a revealable, non-visible path not inside a fold hiding the chain of
    `α₀` is IFR or directly in the content of an activated reserved borrow. -/
theorem Env.RevealablePath.classify_m140D {Ω : Env} {π : Path} {α₀ : Lifetime}
    (hr : Ω.RevealablePath π) (hnv : ¬ Ω.VisiblePath π)
    (hch : ¬ Ω.InsideFoldedHidingChain π α₀)
    (hg : ∀ x root, (BC.Binder.named x, root) ∈ Ω.bindings → root.VariantsGuarded_m637) :
    Ω.InsideFoldedRevealable_m140D π α₀ ∨ Ω.ArbDirectPath_m140D π := by
  obtain ⟨x, root, hb, hrev⟩ := hr
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hb]
  rcases Value.RevealableAlong.classify_m140D π.projs hrev
      (hg x root (List.mem_of_getElem? hb)) with hvis |
    ⟨Q, k, S, T, n, hd, τs, vs, ηs, ζ, φ, c, hπ, hQ, hrQ, hk, hS⟩ |
    ⟨P₁, P₂, α, τ_p, β, τ_f, v_b, hπ, hP₁, hr₁, hP₂⟩
  · exact absurd ⟨x, root, hb, hvis⟩ hnv
  · have hrE : EnvRead Ω ⟨π.pos, Q⟩ (.adt T n false hd τs vs ηs ζ φ) := .base hl hrQ
    refine .inl ⟨⟨π.pos, Q⟩, k, S, T, n, hd, τs, vs, ηs, ζ, φ, c, rfl, hπ, ⟨x, root, hb, hQ⟩,
      hrE, fun hη => hch ⟨⟨π.pos, Q⟩, .field k, S, T, n, hd, τs, vs, ηs, ζ, φ, rfl, hπ, hrE,
        .inl hη⟩, hk, hS⟩
  · exact .inr ⟨x, root, P₁, P₂, α, τ_p, β, τ_f, v_b, hb, hπ, hP₁, hr₁, hP₂⟩

/-- An IFR position is revealable and not visible. -/
theorem Env.InsideFoldedRevealable_m140D.revealable {Ω : Env} {π : Path} {α₀ : Lifetime}
    (h : Ω.InsideFoldedRevealable_m140D π α₀) : Ω.RevealablePath π ∧ ¬ Ω.VisiblePath π := by
  obtain ⟨x, root, Q, T, n, hd, τs, vs, ηs, ζ, φ, k, hk, S, hπ, hb, -, hQ, hrK, hS, -, -⟩ :=
    h.normal
  have hfield : (Value.adt T n false hd τs vs ηs ζ φ).RevealableAlong (.field k :: S) :=
    Value.revealableAlong_cons_m140D.mpr ⟨vs[k], by simp [Value.revealChildAt_m140D, hk],
      Value.VisibleAlongUpToFolded.revealable_m140D S hS.upToFolded⟩
  refine ⟨⟨x, root, hb, hπ ▸ Value.RevealableAlong.append_m140D Q hQ hrK hfield⟩, ?_⟩
  rintro ⟨x', root', hb', hvis⟩
  rw [hb] at hb'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  rw [hπ] at hvis
  exact Call.Env.not_visiblePath_field (E := Ω) (p := π.pos) (Q := Q)
    (.base (by simp [Env.lookup, hb]) hrK) k S ⟨x, root, hb, hvis⟩

/-! #### `Done`: the TC-L clause and the walkable part of (R) -/

/-- The (R) delta of FKS v2 (first conjunct of `Env.FksV2Deltas`). -/
def Env.FksV2R_m140D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω → ¬ Ω.InsideFoldedHidingChain π_b α₀ →
    Ω.RevealablePath π_b → HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p

/-- The (O) delta of FKS v2 (second conjunct of `Env.FksV2Deltas`). -/
def Env.FksV2O_m140D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath π_b ∧
    Ω.OutsideCurFrame π_b ∧ α₀ ∉ Ω.hidden.toFinset ∧ α ∉ Ω.hidden.toFinset ∧
    (α ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) →
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some α)) ∅ w τ_p

theorem Env.fksV2Deltas_iff_m140D {Γ : BC.LftCtx} {Ω : Env} :
    Env.FksV2Deltas D Δ Γ Ω ↔ Env.FksV2R_m140D D Δ Γ Ω ∧ Env.FksV2O_m140D D Δ Γ Ω := Iff.rfl

/-- **The walkable part of (R)**: the subjects of (R) at an IFR position of the CURRENT frame
    (a fold between the subject and every activated reserved borrow above it; §7: no walk step
    exists at such a position of an outer frame). -/
def Env.FksV2RW_m140D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω → ¬ Ω.InsideFoldedHidingChain π_b α₀ →
    π_b.pos < Ω.curFrame.bindings.length → Ω.InsideFoldedRevealable_m140D π_b α₀ →
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p

/-- **The rest of (R)** (a row, not a walk matter): the subjects of (R) that are neither IFNH
    nor at an IFR position of the current frame. -/
def Env.FksV2RRest_m140D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω → ¬ Ω.InsideFoldedHidingChain π_b α₀ →
    Ω.RevealablePath π_b → ¬ Ω.InsideFoldedNotHiding π_b α₀ →
    ¬ (π_b.pos < Ω.curFrame.bindings.length ∧ Ω.InsideFoldedRevealable_m140D π_b α₀) →
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p

/-- What the rest consists of: directly in the content of an activated reserved borrow, or an
    IFR position of an OUTER frame that is not IFNH (below an activated reserved borrow). -/
theorem Env.fksV2RRest_shape_m140D {Ω : Env} {π : Path} {α₀ : Lifetime}
    (hr : Ω.RevealablePath π) (hnv : ¬ Ω.VisiblePath π)
    (hch : ¬ Ω.InsideFoldedHidingChain π α₀)
    (hnw : ¬ (π.pos < Ω.curFrame.bindings.length ∧ Ω.InsideFoldedRevealable_m140D π α₀))
    (hg : ∀ x root, (BC.Binder.named x, root) ∈ Ω.bindings → root.VariantsGuarded_m637) :
    Ω.ArbDirectPath_m140D π ∨
      (Ω.OutsideCurFrame π ∧ Ω.InsideFoldedRevealable_m140D π α₀) := by
  rcases Env.RevealablePath.classify_m140D hr hnv hch hg with h | h
  · refine .inr ⟨?_, h⟩
    unfold Env.OutsideCurFrame
    by_contra hlt
    exact hnw ⟨by omega, h⟩
  · exact .inl h

/-- **The corrected `Done` of the walk**: the TC-L clause and the walkable part of (R). -/
def Env.WrapDoneRW_m140D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  Env.WrapDoneL D Δ Γ Ω ∧ Env.FksV2RW_m140D D Δ Γ Ω

/-- (R) from `Done` and the rest row. -/
theorem Env.FksV2R_m140D.of_RW {Γ : BC.LftCtx} {Ω : Env}
    (hd : Env.WrapDoneRW_m140D D Δ Γ Ω) (hrest : Env.FksV2RRest_m140D D Δ Γ Ω) :
    Env.FksV2R_m140D D Δ Γ Ω := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hα hch hrev
  by_cases hin : Ω.InsideFoldedNotHiding π_b α₀
  · exact hd.1 π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, .inl hα, hch⟩ hin
  · by_cases hw : π_b.pos < Ω.curFrame.bindings.length ∧ Ω.InsideFoldedRevealable_m140D π_b α₀
    · exact hd.2 π_b ℓ α₀ α τ_p_0 τ_p w hr hα hch hw.1 hw.2
    · exact hrest π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hα hch hrev hin hw

/-- **`Env.WrapDone` at the end of the walk** from `Done` and the two rows. -/
theorem Env.WrapDone.of_RW_m140D {Γ : BC.LftCtx} {Ω : Env}
    (hd : Env.WrapDoneRW_m140D D Δ Γ Ω) (hrest : Env.FksV2RRest_m140D D Δ Γ Ω)
    (hO : Env.FksV2O_m140D D Δ Γ Ω) : Env.WrapDone D Δ Γ Ω :=
  ⟨hd.1, Env.FksV2R_m140D.of_RW hd hrest, hO⟩

/-- (O) at a state from O1 at the same state and context. -/
theorem Env.FksV2O_m140D.of_O1 {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterViewKillStepsAt D Δ Γ (Env.hctx Γ Ω) Ω.hidden Ω) : Env.FksV2O_m140D D Δ Γ Ω :=
  fun π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, ho, hh, hαh, hf⟩ =>
    h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv ho (fun hm => hh (List.mem_toFinset.mpr hm))
      (fun hm => hαh (List.mem_toFinset.mpr hm)) hf

end

end BorrowCheck.LLBCA

end
