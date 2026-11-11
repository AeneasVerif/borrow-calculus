module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WrapPending
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.RetargetOne
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndPins
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetMBReveal

/-!
# The wrap walk of the post-phase eager ⊥-wrap

Design v17, R10.4. The walk of `Env.postPhaseWrap` is a sequence of ⊥-wraps at depth below folded
values (`Env.PostWrapStep`), in the current frame or in an outer one, each with the crossing fact
of the crossed borrows whose initial lifetime is tracked (`Value.WrapCrossTracked`). Each step
keeps the FKS-free part of `sim_inv` (`Env.SimInvariantCore.wrapAtDepthF_outer`) and the pre-wrap
form of `frozen_kill_steps` (`Env.FrozenKillStepsPreWrap.wrapAt`): a borrow below the new `⊥` is
the source's, inside no folded value not hiding a lifetime; a borrow crossed by the wrap path
inside the wrapped field is retyped by the crossing fact; a borrow above the folded value keeps its
BC view. Proof-only.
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
  | .tuple _, .field _ :: _, h | .adt _ _ _ _ _ _ _ _ _, .field _ :: _, h => by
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
    (hk : k < vs.length) (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hcross : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Write w P₂ (.bot (some c) τ_b) w' →
      Tr α₀ → ∀ G : BC.LftCtx, HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p)
    {q : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w' : Value} (hx : EnvRead Ω' q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w'))
    (hnv : ¬ Ω'.VisiblePath q) :
    ∃ (q₀ : Path) (w : Value), q₀.pos = q.pos ∧
      EnvRead Ω q₀ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath q₀ ∧
      (∀ β, Ω.InsideFoldedHiding q₀ β → Ω'.InsideFoldedHiding q β) ∧
      (∀ β, Ω'.InsideFoldedNotHiding q β → Ω.InsideFoldedNotHiding q₀ β) ∧
      (Ω'.RevealablePath q → Ω.RevealablePath q₀) ∧
      ((q.pos = p → Tr α₀) → ∀ G : BC.LftCtx, HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p) := by
  obtain ⟨hrπ, hwπ⟩ := Call.EnvWrite.wrapAt_insert hk hr hw hrc hwP
  rcases Call.EnvWrite.insertBot_back hrπ hwπ hx with ⟨T', rfl, hx₀, hIFH, hIFNH⟩ |
    ⟨hne, w, hx₀, hcase⟩
  · refine Exists.intro ((⟨p, Q ++ .field k :: P⟩ : Path) ++ T') ⟨w', rfl, hx₀, ?_, hIFH,
      fun β hi => absurd hi (hIFNH β),
      fun hrv => absurd hrv (Env.not_revealablePath_below_bot hwπ.read_written .bot T'),
      fun _ _ hG => hG⟩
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
    · exact fun _ h => h
    rcases Call.wrapAt_crossed hk hr hπ hx₀ hwr with ⟨P₁, rfl, hP, huP⟩ | hto
    · exact hcross P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP huP hwr (hTr₀ rfl)
    · intro G hG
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
  | .tuple vs | .adt _ _ _ _ _ vs _ _ _ => by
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
      Env.FksSubject Γ Ω ⟨p, Q⟩ α₀ →
      ∀ G : BC.LftCtx, HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p) :
    Env.FrozenKillStepsPreWrap D Δ Γ Ω' := by
  obtain ⟨hlen, hP', hch⟩ := Call.wrapAt_envFacts (Γ := Γ) hw hh ha
  rintro q ℓ α₀ α τ_p_0 τ_p w' ⟨hx, hnv, hc, hex⟩
  rw [hK]
  obtain ⟨q₀, w, hpos, hx₀, hnv₀, hIFH, -, -, htr⟩ := Call.wrapAt_back' hk hr hw hrc hwP hcross hx hnv
  have hex₀ : α = none ∨ ¬ Ω.InsideFoldedHidingChain q₀ α₀ :=
    hex.imp_right fun hn hi => hn (Env.InsideFoldedHidingChain.transport
      (fun η hη => (hch α₀) ▸ hη) hIFH hi)
  obtain ⟨hl, hkl⟩ := hfks q₀ ℓ α₀ α τ_p_0 τ_p w
    ⟨hx₀, hnv₀, Env.wrapAt_subject hh hP' hlen hpos hc, hex₀⟩
  have hS : q.pos = p → Env.FksSubject Γ Ω ⟨p, Q⟩ α₀ := fun hqp =>
    Env.wrapAt_subject (q' := ⟨p, Q⟩) hh hP' hlen hqp.symm hc
  exact ⟨fun h0 => htr hS _ (hl h0), fun h0 => htr hS _ (hkl h0)⟩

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

/-- Proof-only: **one step of the post-phase wrap walk** (design v17.1 §3.0, R6.2, R10.4): a ⊥-wrap
    at depth below folded values (`Env.WrapStepAtDepthF`, at a box/tuple/borrow path) at a named
    binding of any frame, with the crossing fact (`Value.WrapCrossTracked`) of every crossed
    mutable borrow that is an FKS subject at the step or whose initial lifetime satisfies
    `Tr d` at a depth `d` whose frames below the current one contain the wrapped binding
    (`Call.Env.outOffset (d + 1) Ω ≤ i`: the only depths whose caller carry the wrap touches,
    `Call.Env.KillStepsCarry.outerWrapAt`; `reports/bc3-assess-g17.md` §4 (i) 1, depth-indexed
    per `reports/bc3-swap-l7l8-aliases.md` Round 64: a current-frame wrap, crate B, checks no
    `Tr`), and the tracked hard lifetimes of the wrapped content frozen or hidden
    (`Env.SimInvariantCore.wrapAtDepthF_outer`). -/
def Env.PostWrapStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (c : Value) (τ_b A : BC.Ty) (f' : Value),
    vs[k].WrapCrossTracked D
      (fun a => (∃ d, Call.Env.outOffset (d + 1) Ω ≤ i ∧ Tr d a) ∨ Env.FksSubject Γ Ω ⟨i, Q⟩ a)
      P τ_b ∧
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].BoxBorrowAlong P ∧ Read vs[k] P c ∧ Write vs[k] P (.bot (some c) τ_b) f' ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCBB P)
          (.bot A) ∧
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC) ∧
    BC.Compat D A (.bot τ_b) ∧
    c.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) false c ∧
    CompatType D c τ_b ∧ BC.Ty.WellFormed D Δ.toBC τ_b ∧
    (vs[k].ForgetFreeAlong P → ∀ a ∈ c.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) ∧
    Ω' = Ω.update i out

/-- **One step of the wrap walk** keeps the FKS-free part of `sim_inv` and the pre-wrap form of
    `frozen_kill_steps`, the BC view, the hidden lifetimes, the anchor pairs, the variable
    payloads' frozenness and the pin premises; its outer frames are related by outer ⊥-wraps
    (hence transported), and it carries the kill-steps of every tracked set satisfying `Tr`. The
    retyping of the wrapped field needs the wrap path to cross no dead mutable borrow of the
    declared field type (`Env.WrapStepPathLive`: Subtype-MutableBorrow-Dead-Right does not compare
    the contents, and the crossing fact covers only the tracked borrows). -/
theorem Env.PostWrapStep.carry {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) (h : Env.PostWrapStep D Δ Γ Tr Ω Ω')
    (hlive : Env.WrapStepPathLive D Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantCore D Δ Γ Ω' ∧
      Env.FrozenKillStepsPreWrap D Δ Γ Ω' ∧ Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧
      Ω'.anchors = Ω.anchors ∧
      (∀ Γ₀ : BC.LftCtx, Env.VarPayloadsFrozen Γ₀ Ω → Env.VarPayloadsFrozen Γ₀ Ω') ∧
      (Env.EndPinPremises D Δ Γ Ω → Env.EndPinPremises D Δ Γ Ω') ∧
      Env.OuterWrapped Ω Ω' ∧ Call.FrameTransport Ω.outFrames Ω'.outFrames ∧
      ∀ (L Φ : Nat → Finset Lifetime) (Ξ : BC.LftCtx), (∀ k a, a ∈ L k → Tr k a) →
        Call.Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hcr, hget,
    hQ, hrK, hwK, hwfK, hP, hrc, hwP, hbot, hcA, hcwf, hforg, hcomp, hτb, hP37, rfl⟩ := h
  have hbot' : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
          (.bot A) ∧
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC := by
    intro T_d hT hk'
    rw [← PathElems.toBCBB_eq_toBCS]
    exact hbot T_d hT hk'
  have hPs := Value.BoxBorrowAlong.structAlong P hP
  obtain ⟨hr, hf, hto, ha⟩ := Env.RetargetFacts.wrapAtDepthF_outer hinv hk hget hQ hrK hwK hwfK
    hPs hrc hwP hbot'
    (fun T_d hT hk' => hlive i x root out Q T n αs θ₀ τs vs ηs ζ φ k hk P c τ_b f' T_d hget hrK hwK
      hrc hwP rfl hT hk')
    hcA hcwf hforg hcomp hτb hP37
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrE : EnvRead Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) := .base hl hrK
  have hwE : EnvWrite Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
      (Ω.update i out) := .base hl hwK rfl
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω := hf.bindings.hctx_eq
  have hwff := (hwfK.foldedField hk).1
  have htr := hcr.transfer hD hwff hP hrc hcomp
  have hvar : PathElem.var ∉ (⟨i, Q ++ .field k :: P⟩ : Path).projs := by
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hQ.var_not_mem hm
    · rcases List.mem_cons.mp hm with hm | hm
      · cases hm
      · exact hP.var_not_mem hm
  obtain ⟨hrπ, hwπ⟩ := Call.EnvWrite.wrapAt_insert hk hrE hwE hrc hwP
  have hOF : Env.OuterWrapped Ω (Ω.update i out) ∧
      Call.FrameTransport Ω.outFrames (Ω.update i out).outFrames := by
    by_cases hi : i < Ω.curFrame.bindings.length
    · have he := Env.outFrames_update_of_lt Ω i out hi
      unfold Env.OuterWrapped
      rw [he]
      exact ⟨.refl, Call.FrameTransport.refl _⟩
    · have hstep : Env.OuterWrapStepAtDepthF D Δ Γ
          (fun a => (∃ d, Call.Env.outOffset (d + 1) Ω ≤ i ∧ Tr d a) ∨ Env.FksSubject Γ Ω ⟨i, Q⟩ a)
          Ω (Ω.update i out) :=
        ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f',
          Nat.le_of_not_lt hi, hcr, hget, hQ, hrK, hwK, hwfK, hP, hrc, hwP, hbot, hcA, hcwf,
          hforg, hcomp, hτb, rfl⟩
      obtain ⟨-, -, -, -, -, -, -, -, hO⟩ :=
        hstep.reorg hwf hinv.borrowDepAcyclic hinv.closedCycles hlive
      exact ⟨.single hO, hO.frameTransport⟩
  refine ⟨hr, hf.simInvariantCore hinv,
    hfks.wrapAt hk hrE hwE hrc hwP hK hf.hidden ha
      (fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ h₂ hS => htr P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ h₂ (.inr hS)),
    hto, hf.hidden, ha,
    fun Γ₀ hvf => hvf.write_samePayloads hrπ hwπ hvar (by simp [Call.varPayloads]),
    fun hpre => hpre.wrapAt hk hrE hwE hrc hwP hK hf.hidden ha, ?_, ?_, ?_⟩
  · exact hOF.1
  · exact hOF.2
  · intro L Φ Ξ hL
    by_cases hi : i < Ω.curFrame.bindings.length
    · exact Call.Env.KillCarry.of_outFrames_eq (Env.outFrames_update_of_lt Ω i out hi)
        (fun a h => by rwa [hf.hidden] at h) fun q h => by rwa [ha]
    · exact Call.Env.KillCarry.outerWrapAt hD hk (p := i) (Q := Q) hrE hwE
        (hwff.weak hD) hP hrc hwP hf.hidden ha htr
        fun d a ha' hoff => .inl ⟨d, hoff, hL d a ha'⟩

/-- **The wrap walk** (R10.4): a walk of `Env.PostWrapStep`s from a state of the FKS-free part of
    `sim_inv` with the pre-wrap `frozen_kill_steps` keeps both, the BC view, the hidden lifetimes,
    the anchor pairs, the variable payloads' frozenness and the pin premises; it is a composite
    `Reorg`, its outer frames are related by outer ⊥-wraps (hence transported), and it carries
    the kill-steps of every tracked set satisfying `Tr`. Each step crosses no dead mutable borrow
    of the declared field type (`Env.WrapStepPathLive`, `Env.PostWrapStep.carry`). -/
theorem Env.postWrapWalk_carry {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω Ω_w : Env}
    (hwalk : Relation.ReflTransGen
      (fun Ω₁ Ω₂ => Env.PostWrapStep D Δ Γ Tr Ω₁ Ω₂ ∧ Env.WrapStepPathLive D Γ Ω₁ Ω₂) Ω Ω_w)
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) :
    Reorg D Δ Γ Ω Γ Ω_w ∧ Env.SimInvariantCore D Δ Γ Ω_w ∧
      Env.FrozenKillStepsPreWrap D Δ Γ Ω_w ∧ Ω_w.toBC = Ω.toBC ∧ Ω_w.hidden = Ω.hidden ∧
      Ω_w.anchors = Ω.anchors ∧
      (∀ Γ₀ : BC.LftCtx, Env.VarPayloadsFrozen Γ₀ Ω → Env.VarPayloadsFrozen Γ₀ Ω_w) ∧
      (Env.EndPinPremises D Δ Γ Ω → Env.EndPinPremises D Δ Γ Ω_w) ∧
      Env.OuterWrapped Ω Ω_w ∧ Call.FrameTransport Ω.outFrames Ω_w.outFrames ∧
      ∀ (L Φ : Nat → Finset Lifetime) (Ξ : BC.LftCtx), (∀ k a, a ∈ L k → Tr k a) →
        Call.Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω_w := by
  induction hwalk with
  | refl =>
      exact ⟨.refl, hinv, hfks, rfl, rfl, rfl, fun _ h => h, id, .refl,
        Call.FrameTransport.refl _, fun _ _ Ξ _ => Call.Env.KillCarry.refl Ξ _⟩
  | tail _ hstep ih =>
      obtain ⟨hr₁, hinv₁, hfks₁, ht₁, hh₁, ha₁, hv₁, hp₁, hO₁, hF₁, hK₁⟩ := ih
      obtain ⟨hr₂, hinv₂, hfks₂, ht₂, hh₂, ha₂, hv₂, hp₂, hO₂, hF₂, hK₂⟩ :=
        hstep.1.carry hinv₁ hfks₁ hstep.2
      exact ⟨hr₁.trans hr₂, hinv₂, hfks₂, ht₂.trans ht₁, hh₂.trans hh₁, ha₂.trans ha₁,
        fun Γ₀ h => hv₂ Γ₀ (hv₁ Γ₀ h), fun h => hp₂ (hp₁ h), Relation.ReflTransGen.trans hO₁ hO₂,
        hF₁.trans hF₂, fun L Φ Ξ hL => (hK₁ L Φ Ξ hL).trans (hK₂ L Φ Ξ hL)⟩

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
    (α = none ∨ ¬ Ω.InsideFoldedHidingChain π_b α₀) →
    Ω.InsideFoldedNotHiding π_b α₀ → HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p) ∧
  Env.FksV2Deltas D Δ Γ Ω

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
    h.outerRevealedCovered, h.anchorsContained, h.varFrozen, h.anchorsAcyclic⟩

end BorrowCheck.LLBCA

end
