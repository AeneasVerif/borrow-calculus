module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsOrdinary
public import BorrowCheck.LLBCA.Proofs.Typing.LatestFuture
public import BorrowCheck.LLBCA.Proofs.Typing.TransportMeasures
public import BorrowCheck.BC.Proofs.SnapErase
public import BorrowCheck.LLBCA.Proofs.Typing.HideSubsumed

@[expose] public section

/-! # Realizing a guided erasure inside cyclic content

At a hidden-mode exposure of an abstract ADT, the proof-only snapshot must lower
the BC image of every field to its declared field type at the empty index. The
field image is only below that type at the ADT's own index; a guided erasure
(`BC.SnapErasure`) bridges the gap, and this file *realizes* such an erasure on the
value: it appends the erased view to the suffix of the loans and reserved borrows
it enters, replaces the activated and conditional annotations it enters, and hides
the visible shared loans it drops (`Value.WellFormed.hideSubsumed`).

`Value.Realized` records one such realization; `Value.exists_realize` is the
existence lemma. Every move is allowed by the reference relation `EqModComp`. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- A finite family of existentials yields a list of witnesses. -/
theorem List.exists_of_forall_lt {α : Type} {n : Nat} {P : Nat → α → Prop}
    (h : ∀ i, i < n → ∃ y, P i y) :
    ∃ ys : List α, ys.length = n ∧ ∀ i (hi : i < ys.length), P i ys[i] := by
  refine ⟨List.ofFn (fun i : Fin n => Classical.choose (h i i.2)), by simp, ?_⟩
  intro i hi
  simp only [List.getElem_ofFn]
  exact Classical.choose_spec (h i (by simpa using hi))

/-! ### Exposed values -/

mutual
/-- Every ADT of the value, at every position, is seen by BC as a constructor
    application. Hidden-mode snapshots have this shape. -/
def Value.Exposed : Value → Prop
  | .lit _ _ => True
  | .var _ v => v.Exposed
  | .tuple vs => Values.Exposed vs
  | .mutLoan .. => True
  | .mutBorrow _ _ _ _ _ v => v.Exposed
  | .deadMutBorrow _ _ _ _ _ => True
  | .cyclicMutLoan .. => True
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => v.Exposed
  | .virtualMutLoan _ _ v _ _ => v.Exposed
  | .fakeMutLoan _ v => v.Exposed
  | .shrLoan _ _ _ v => v.Exposed
  | .shrBorrow .. => True
  | .deadShrBorrow _ _ _ => True
  | .resBorrow .. => True
  | .activatedResBorrow _ _ _ _ v => v.Exposed
  | .cyclicResBorrow .. => True
  | .resLoan _ _ _ _ _ c _ _ _ _ _ => c.Exposed
  | .activatedResLoan _ _ _ _ _ v => v.Exposed
  | .cyclicResLoan _ _ _ _ _ _ _ c => c.Exposed
  | .box v => v.Exposed
  | .adt _ _ cons _ _ vs => cons = true ∧ Values.Exposed vs
  | .bot none _ => True
  | .bot (some v) _ => v.Exposed
  | .ifThenElse _ _ v _ _ => v.Exposed
  | .fnPtr .. => True

/-- Pointwise `Value.Exposed`. -/
def Values.Exposed : List Value → Prop
  | [] => True
  | v :: vs => v.Exposed ∧ Values.Exposed vs
end

theorem Values.Exposed.get {vs : List Value} (h : Values.Exposed vs) :
    ∀ i (hi : i < vs.length), vs[i].Exposed := by
  induction vs with
  | nil => intro i hi; cases hi
  | cons v vs ih =>
      intro i hi
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

theorem Values.Exposed.of_get {vs : List Value} (h : ∀ i (hi : i < vs.length), vs[i].Exposed) :
    Values.Exposed vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simpa using hi))⟩

/-! ### One realization step -/

/-- An annotation is replaced by one of its erasures. -/
def AnnotStep (D : BC.DeclCtx) (Γ : LftCtx) (x x' : BC.Value) : Prop :=
  ∃ F, BC.SnapErasure D Γ F x x'

/-- A view sequence is kept, or extended by one erasure of its latest view. -/
def SuffixStep (D : BC.DeclCtx) (Γ : LftCtx) (b : BC.Value) (τs τs' : List BC.Value) :
    Prop :=
  τs' = τs ∨ ∃ e, τs' = τs ++ [e] ∧ AnnotStep D Γ (latestFuture b τs) e

theorem AnnotStep.refl {D : BC.DeclCtx} {Γ : LftCtx} {x : BC.Value} : AnnotStep D Γ x x :=
  ⟨∅, .refl⟩

theorem SuffixStep.refl {D : BC.DeclCtx} {Γ : LftCtx} {b : BC.Value} {τs : List BC.Value} :
    SuffixStep D Γ b τs τs :=
  Or.inl rfl

/-- One realization of a guided erasure: the value keeps its skeleton, its
    identifiers and its payloads; it may append one erased view to the suffix of
    each (cyclic, virtual) mutable loan, (cyclic) reserved loan and (cyclic)
    reserved borrow, replace the future of an activated reserved loan, the promise
    of an activated reserved borrow and the alternative of a conditional by an
    erasure, and hide visible shared loans. Payloads invisible to BC are kept. -/
inductive Value.Realized (D : BC.DeclCtx) (Γ : LftCtx) : Value → Value → Prop where
  | refl : ∀ {v w : Value}, w = v → Value.Realized D Γ v w
  | tuple : ∀ {v w : Value} {vs ws : List Value},
      v = .tuple vs → w = .tuple ws →
      (hlen : vs.length = ws.length) →
      (∀ i (hi : i < vs.length), Value.Realized D Γ vs[i] (ws[i]'(hlen ▸ hi))) →
      Value.Realized D Γ v w
  | box : ∀ {v w c c' : Value},
      v = .box c → w = .box c' → Value.Realized D Γ c c' → Value.Realized D Γ v w
  | fakeMutLoan : ∀ {v w c c' : Value} {α : Option Lifetime},
      v = .fakeMutLoan α c → w = .fakeMutLoan α c' → Value.Realized D Γ c c' →
      Value.Realized D Γ v w
  | mutBorrow : ∀ {v w c c' : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Value},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p c → w = .mutBorrow ℓ α₀ α τ_p_0 τ_p c' →
      Value.Realized D Γ c c' → Value.Realized D Γ v w
  | shrLoan : ∀ {v w c c' : Value} {vis vis' : Bool} {ℓ : LoanId} {α : Option Lifetime},
      v = .shrLoan vis ℓ α c → w = .shrLoan vis' ℓ α c' →
      (vis' = vis ∨ vis' = false) → Value.Realized D Γ c c' → Value.Realized D Γ v w
  | adt : ∀ {v w : Value} {T : String} {n : Nat} {cons : Bool}
      {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {vs ws : List Value},
      v = .adt T n cons αs τs vs → w = .adt T n cons αs τs ws →
      (hlen : vs.length = ws.length) →
      (∀ i (hi : i < vs.length), Value.Realized D Γ vs[i] (ws[i]'(hlen ▸ hi))) →
      Value.Realized D Γ v w
  | ifThenElse : ∀ {v w c c' : Value} {s : SymbolId} {b : Bool} {τ_i_0 τ τ' : BC.Value},
      v = .ifThenElse s b c τ_i_0 τ → w = .ifThenElse s b c' τ_i_0 τ' →
      Value.Realized D Γ c c' → AnnotStep D Γ τ τ' → Value.Realized D Γ v w
  | mutLoan : ∀ {v w : Value} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
      {τ_f : BC.Value} {τs τs' : List BC.Value},
      v = .mutLoan vis ℓ α₀ α τ_f τs → w = .mutLoan vis ℓ α₀ α τ_f τs' →
      SuffixStep D Γ τ_f τs τs' → Value.Realized D Γ v w
  | virtualMutLoan : ∀ {v w c : Value} {α₀ α : Lifetime}
      {τ_f : BC.Value} {τs τs' : List BC.Value},
      v = .virtualMutLoan α₀ α c τ_f τs → w = .virtualMutLoan α₀ α c τ_f τs' →
      SuffixStep D Γ τ_f τs τs' → Value.Realized D Γ v w
  | cyclicMutLoan : ∀ {v w : Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_f : BC.Value} {τs τs' : List BC.Value},
      v = .cyclicMutLoan vis ℓ Α_c α τ_f τs → w = .cyclicMutLoan vis ℓ Α_c α τ_f τs' →
      SuffixStep D Γ τ_f τs τs' → Value.Realized D Γ v w
  | resLoan : ∀ {v w c c' : Value} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
      {α β : Option Lifetime} {p f : BC.Value} {ts ts' : List BC.Value},
      v = .resLoan res ℓ α₀ α p c vis β₀ β f ts →
      w = .resLoan res ℓ α₀ α p c' vis β₀ β f ts' →
      Value.Realized D Γ c c' → SuffixStep D Γ f ts ts' → Value.Realized D Γ v w
  | cyclicResLoan : ∀ {v w c : Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {β₀ β : Lifetime} {f : BC.Value} {ts ts' : List BC.Value},
      v = .cyclicResLoan vis ℓ Α_c β₀ β f ts c → w = .cyclicResLoan vis ℓ Α_c β₀ β f ts' c →
      SuffixStep D Γ f ts ts' → Value.Realized D Γ v w
  | resBorrow : ∀ {v w : Value} {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
      {β : Option Lifetime} {p f₀ f : BC.Value} {ts ts' : List BC.Value},
      v = .resBorrow res ℓ α₀ α p ts β₀ β f₀ f → w = .resBorrow res ℓ α₀ α p ts' β₀ β f₀ f →
      SuffixStep D Γ p ts ts' → Value.Realized D Γ v w
  | cyclicResBorrow : ∀ {v w : Value} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
      {β : Option Lifetime} {f₀ f p : BC.Value} {ts ts' : List BC.Value},
      v = .cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts → w = .cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts' →
      SuffixStep D Γ p ts ts' → Value.Realized D Γ v w
  | activatedResLoan : ∀ {v w u : Value} {α β : Option Lifetime} {p c f f' : BC.Value},
      v = .activatedResLoan α p c β f u → w = .activatedResLoan α p c β f' u →
      AnnotStep D Γ f f' → Value.Realized D Γ v w
  | activatedResBorrow : ∀ {v w u : Value} {α β : Option Lifetime} {p p' f : BC.Value},
      v = .activatedResBorrow α p β f u → w = .activatedResBorrow α p' β f u →
      AnnotStep D Γ p p' → Value.Realized D Γ v w

/-! ### Existence of a realization -/

theorem Values.WellFormed.of_forall_get {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allow : Bool} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), vs[i].WellFormed D Δ Γ Α allow) :
    Values.WellFormed D Δ Γ Α vs allow := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simpa using hi))⟩

/-- A shared loan dropped by an erasure at an index covered by `Α` may be hidden in
    permissive mode. -/
theorem HiddenJustified.of_subsumed {Γ : LftCtx} {F Α : BC.LftSet} {α : Option Lifetime}
    (hsub : BC.LftSubsumed Γ F α) (hFA : BC.AlphaRetarget Γ F Α) :
    HiddenJustified Γ Α true α := by
  classical
  obtain ⟨γ, hγ, hle⟩ := hsub
  rcases hFA γ hγ with hdead | ⟨x, hx, hγx⟩
  · exact Or.inl ⟨rfl, hdead.leDead hle⟩
  · by_cases hxd : BC.LftDead Γ x
    · exact Or.inl ⟨rfl, hxd.leDead (hle.trans hγx)⟩
    · exact Or.inr ⟨x, hx, hle.trans hγx, hxd⟩

/-- The latest view of a well-formed view sequence is well formed. -/
theorem latestFuture_bcWellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {b : BC.Value}
    {τs : List BC.Value} (hb : b.WellFormed D Δ) (hτs : ∀ τ ∈ τs, τ.WellFormed D Δ) :
    (latestFuture b τs).WellFormed D Δ := by
  rcases List.mem_cons.mp (latestFuture_mem b τs) with h | h
  · rw [h]; exact hb
  · exact hτs _ h

/-- `latestFuture_bcWellFormed` for a suffix whose entries are well formed alongside
    another fact (as in the weak invariant of loans and reserved borrows). -/
theorem latestFuture_bcWellFormed_and {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {b : BC.Value}
    {τs : List BC.Value} {P : BC.Value → Prop} (hb : b.WellFormed D Δ)
    (hτs : ∀ τ ∈ τs, τ.WellFormed D Δ ∧ P τ) : (latestFuture b τs).WellFormed D Δ :=
  latestFuture_bcWellFormed hb fun τ hτ => (hτs τ hτ).1

/-- Appending an erasure of the latest view to a well-formed view sequence. -/
theorem SuffixStep.realize {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α F : BC.LftSet} {b e : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed) (hseq : subtypeSequence D Δ Γ Α b τs)
    (hb : b.WellFormed D Δ.toBC) (hτs : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC)
    (hFA : BC.AlphaRetarget Γ F Α) (he : BC.SnapErasure D Γ F (latestFuture b τs) e) :
    SuffixStep D Γ b τs (τs ++ [e]) ∧ subtypeSequence D Δ Γ Α b (τs ++ [e]) ∧
      (∀ τ ∈ τs ++ [e], τ.WellFormed D Δ.toBC) ∧
      BC.Compat D (latestFuture b τs) e := by
  have hl := latestFuture_bcWellFormed hb hτs
  refine ⟨Or.inr ⟨e, rfl, F, he⟩, hseq.snoc ((he.sound hD hl).retarget_alpha hFA),
    ?_, he.compat hD hl⟩
  intro τ hτ
  rcases List.mem_append.mp hτ with hτ | hτ
  · exact hτs τ hτ
  · rw [List.mem_singleton.mp hτ]
    exact he.wellFormed hD hl

/-- A realized value lies below the erasure it realizes; with well-formed images this
    makes it compatible with the source image. -/
theorem realize_compat {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {F : BC.LftSet}
    {x y e : BC.Value} (hD : D.WellFormed) (hy : BC.Subtype D Δ.toBC Γ ∅ y e)
    (he : BC.SnapErasure D Γ F x e) (hx : x.WellFormed D Δ.toBC)
    (hyw : y.WellFormedL D Δ.toBC) (hyc : y.Closed := by lcv_close) : BC.Compat D y x :=
  .trans (hy.toCompatRec hD hyw hyc) (he.compat hD hx).symm

/-- **Existence of a realization.** Every erasure of the image of a well-formed,
    exposed value in permissive mode, at an index covered by the value's local index,
    is realized by a well-formed value whose image lies below it at the empty index. -/
theorem Value.exists_realize {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) (s : Value) {Α F : BC.LftSet} {e : BC.Value}
    (hs : s.WellFormed D Δ Γ Α true) (hx : s.Exposed) (hFA : BC.AlphaRetarget Γ F Α)
    (he : BC.SnapErasure D Γ F s.toBC e) :
    ∃ d, Value.Realized D Γ s d ∧ BC.Subtype D Δ.toBC Γ ∅ d.toBC e ∧
      d.WellFormed D Δ Γ Α true := by
  cases s with
  | lit q l =>
      refine ⟨_, .refl rfl, ?_, hs⟩
      rcases q with _ | ⟨σ, _ | _⟩
      · simp only [Value.toBC] at he ⊢
        rw [he.inv_lit]
        exact .refl rfl
      · simp only [Value.toBC] at he ⊢
        rw [he.inv_lit]
        exact .refl rfl
      · simp only [Value.toBC] at he ⊢
        rw [he.inv_symbolic]
        exact .refl rfl
  | var x c =>
      refine ⟨_, .refl rfl, ?_, hs⟩
      simp only [Value.toBC] at he ⊢
      cases he
      exact .refl rfl
  | fnPtr f τs τ_fn =>
      refine ⟨_, .refl rfl, ?_, hs⟩
      simp only [Value.toBC] at he ⊢
      cases he with
      | refl => exact .refl rfl
      | _ => exact (Value.WellFormed.visibleFnPtr_foreign_absurd hs rfl).elim
  | shrBorrow ℓ α₀ τ₀ α τ =>
      refine ⟨_, .refl rfl, ?_, hs⟩
      simp only [Value.toBC] at he ⊢
      rw [he.inv_shrBorrow]
      exact .refl rfl
  | deadShrBorrow α τ₀ τ =>
      refine ⟨_, .refl rfl, ?_, hs⟩
      simp only [Value.toBC] at he ⊢
      rw [he.inv_shrBorrow]
      exact .refl rfl
  | bot c τ =>
      refine ⟨_, .refl rfl, ?_, hs⟩
      simp only [Value.toBC] at he ⊢
      rw [he.inv_bot]
      exact .refl rfl
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
      have hdead : BC.LftDead Γ α := hs.2.1
      refine ⟨_, .refl rfl, ?_, hs⟩
      simp only [Value.toBC] at he ⊢
      obtain ⟨c', rfl, hc⟩ := he.inv_mutBorrow
      exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl) hs.2.2.1
        ((hc.sound hD (hs.weak hD).2.2.1).retarget_alpha (BC.AlphaRetarget.filterLe_dead hdead))
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c =>
      refine ⟨_, .refl rfl, ?_, hs⟩
      simp only [Value.toBC] at he ⊢
      obtain ⟨c', rfl, hc⟩ := he.inv_mutBorrow
      exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl) hs.2.2.2.2.1
        ((hc.sound hD (hs.weak hD).2.2.2.2.1).retarget_alpha
          (BC.AlphaRetarget.filterLe_dead hs.2.1))
  | activatedResLoan α p c β f u =>
      obtain ⟨hdead, hbc, hu, ht⟩ := hs
      simp only [Value.toBC] at he
      obtain ⟨c', f', rfl, hc, hf⟩ := he.inv_resLoan
      rw [BC.Value.WellFormed.resLoan_iff] at hbc
      obtain ⟨hpc, hpf, hpw, hcw, hfw, hα, hβ⟩ := hbc
      refine ⟨.activatedResLoan α p c β f' u, .activatedResLoan rfl rfl ⟨F, hf⟩, ?_, ?_⟩
      · simp only [Value.toBC]
        exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) hpw
          ((hc.sound hD hcw).retarget_alpha (BC.AlphaRetarget.filterLe_dead hdead))
          (.refl rfl)
      · refine ⟨hdead, ?_, hu, ?_⟩
        · exact BC.Value.WellFormed.resLoan_iff.mpr
            ⟨hpc, hpf.trans (hf.compat hD hfw), hpw, hcw, hf.wellFormed hD hfw, hα, hβ⟩
        · exact .transRule ht (.mutLoan rfl rfl (.refl rfl)
            ((hf.sound hD hfw).retarget_alpha hFA))
  | activatedResBorrow α p β f u =>
      obtain ⟨hbc, hu, ht⟩ := hs
      simp only [Value.toBC] at he
      obtain ⟨p', rfl, hp⟩ := he.inv_resBorrow
      rw [BC.Value.WellFormed.resBorrow_iff] at hbc
      obtain ⟨hpf, hpw, hfw, hα, hβ⟩ := hbc
      refine ⟨.activatedResBorrow α p' β f u, .activatedResBorrow rfl rfl ⟨_, hp⟩, ?_, ?_⟩
      · simp only [Value.toBC]
        exact .refl rfl
      · refine ⟨?_, hu, ?_⟩
        · exact BC.Value.WellFormed.resBorrow_iff.mpr
            ⟨(hp.compat hD hpw).symm.trans hpf, hp.wellFormed hD hpw, hfw, hα, hβ⟩
        · exact .transRule ht (.mutBorrow rfl rfl (.refl rfl) (.refl rfl) hfw
            ((hp.sound hD hpw).retarget_alpha hFA.filterLe))
  | mutLoan vis ℓ α₀ α τ_f τs =>
      obtain ⟨hα, hvis, hseq, hfw, hτs⟩ := hs
      cases vis with
      | false =>
          simp only [Value.toBC] at he
          obtain ⟨hstep, hseq', hτs', -⟩ := SuffixStep.realize hD hseq hfw hτs hFA he
          refine ⟨_, .mutLoan rfl rfl hstep, ?_, ⟨hα, hvis, hseq', hfw, hτs'⟩⟩
          simp only [Value.toBC, latestFuture_append_one]
          exact .refl rfl
      | true =>
          simp only [Value.toBC] at he
          obtain ⟨e', rfl, he'⟩ := he.inv_mutLoan (α := some α)
          obtain ⟨hstep, hseq', hτs', -⟩ := SuffixStep.realize hD hseq hfw hτs hFA he'
          refine ⟨_, .mutLoan rfl rfl hstep, ?_, ⟨hα, hvis, hseq', hfw, hτs'⟩⟩
          simp only [Value.toBC, latestFuture_append_one]
          exact .refl rfl
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      obtain ⟨hvis, hcov, hseq, hfw, hτs⟩ := hs
      cases vis with
      | false =>
          simp only [Value.toBC] at he
          obtain ⟨hstep, hseq', hτs', -⟩ := SuffixStep.realize hD hseq hfw hτs hFA he
          refine ⟨_, .cyclicMutLoan rfl rfl hstep, ?_, ⟨hvis, hcov, hseq', hfw, hτs'⟩⟩
          simp only [Value.toBC, latestFuture_append_one]
          exact .refl rfl
      | true =>
          simp only [Value.toBC] at he
          obtain ⟨e', rfl, he'⟩ := he.inv_mutLoan
          obtain ⟨hstep, hseq', hτs', -⟩ := SuffixStep.realize hD hseq hfw hτs hFA he'
          refine ⟨_, .cyclicMutLoan rfl rfl hstep, ?_, ⟨hvis, hcov, hseq', hfw, hτs'⟩⟩
          simp only [Value.toBC, latestFuture_append_one]
          exact .refl rfl
  | virtualMutLoan α₀ α c τ_f τs =>
      obtain ⟨hc, hα, ht, hseq, hforget, hfw, hτs⟩ := hs
      simp only [Value.toBC] at he
      obtain ⟨e', rfl, he'⟩ := he.inv_mutLoan (α := some α)
      obtain ⟨hstep, hseq', hτs', -⟩ := SuffixStep.realize hD hseq hfw hτs hFA he'
      refine ⟨_, .virtualMutLoan rfl rfl hstep, ?_, ⟨hc, hα, ht, hseq', hforget, hfw, hτs'⟩⟩
      simp only [Value.toBC, latestFuture_append_one]
      exact .refl rfl
  | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
      obtain ⟨hβ, hvis, hseq, hc, hforget, hfw, hτs⟩ := hs
      cases vis with
      | false =>
          simp only [Value.toBC] at he
          obtain ⟨hstep, hseq', hτs', -⟩ := SuffixStep.realize hD hseq hfw hτs hFA he
          refine ⟨_, .cyclicResLoan rfl rfl hstep, ?_, ⟨hβ, hvis, hseq', hc, hforget, hfw, hτs'⟩⟩
          simp only [Value.toBC, latestFuture_append_one]
          exact .refl rfl
      | true =>
          simp only [Value.toBC] at he
          obtain ⟨e', rfl, he'⟩ := he.inv_mutLoan (α := some β)
          obtain ⟨hstep, hseq', hτs', -⟩ := SuffixStep.realize hD hseq hfw hτs hFA he'
          refine ⟨_, .cyclicResLoan rfl rfl hstep, ?_, ⟨hβ, hvis, hseq', hc, hforget, hfw, hτs'⟩⟩
          simp only [Value.toBC, latestFuture_append_one]
          exact .refl rfl
  | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
      obtain ⟨hβ, hcov, hcompat, hpin, hseq, hfw, hpw, hτs⟩ := hs
      simp only [Value.toBC] at he
      obtain ⟨e', rfl, he'⟩ := he.inv_mutBorrow
      obtain ⟨hstep, hseq', hτs', hc'⟩ := SuffixStep.realize hD hseq hpw hτs
        (hFA.filterLe.trans (BC.AlphaRetarget.filterLe_le hβ)) he'
      refine ⟨_, .cyclicResBorrow rfl rfl hstep, ?_,
        ⟨hβ, hcov, ?_, hpin, hseq', hfw, hpw, hτs'⟩⟩
      · simp only [Value.toBC, latestFuture_append_one]
        exact .refl rfl
      · rw [latestFuture_append_one]
        exact hcompat.trans hc'
  | resBorrow res ℓ α₀ α p ts β₀ β f₀ f =>
      obtain ⟨hα, hβ, hαβ, hres, hseq, hcompat, hpin, hpw, hfw, hτs⟩ := hs
      cases res with
      | false =>
          simp only [Value.toBC] at he
          obtain ⟨e', rfl, he'⟩ := he.inv_mutBorrow
          obtain ⟨hstep, hseq', hτs', hc'⟩ := SuffixStep.realize hD hseq hpw hτs
            (hFA.filterLe.trans (BC.AlphaRetarget.filterLe_le hβ)) he'
          refine ⟨_, .resBorrow rfl rfl hstep, ?_,
            ⟨hα, hβ, hαβ, hres, hseq', ?_, hpin, hpw, hfw, hτs'⟩⟩
          · simp only [Value.toBC, latestFuture_append_one]
            exact .refl rfl
          · rw [latestFuture_append_one]
            exact hc'.symm.trans hcompat
      | true =>
          simp only [Value.toBC] at he
          obtain ⟨e', rfl, he'⟩ := he.inv_resBorrow (α := some α) (β := β)
          obtain ⟨hstep, hseq', hτs', hc'⟩ := SuffixStep.realize hD hseq hpw hτs
            (hFA.filterLe.trans (BC.AlphaRetarget.filterLe_le hβ)) he'
          refine ⟨_, .resBorrow rfl rfl hstep, ?_,
            ⟨hα, hβ, hαβ, hres, hseq', ?_, hpin, hpw, hfw, hτs'⟩⟩
          · simp only [Value.toBC, latestFuture_append_one]
            exact .refl rfl
          · rw [latestFuture_append_one]
            exact hc'.symm.trans hcompat
  | box c =>
      simp only [Value.toBC] at he
      obtain ⟨c', rfl, hc⟩ := he.inv_box
      obtain ⟨d, hr, hle, hw⟩ := c.exists_realize hD hs hx hFA hc
      refine ⟨.box d, .box rfl rfl hr, ?_, hw⟩
      simp only [Value.toBC]
      exact .box rfl rfl hle
  | fakeMutLoan α c =>
      simp only [Value.toBC] at he
      obtain ⟨c', rfl, hc⟩ := he.inv_mutLoan
      obtain ⟨d, hr, hle, hw⟩ := c.exists_realize hD hs hx hFA hc
      refine ⟨.fakeMutLoan α d, .fakeMutLoan rfl rfl hr, ?_, hw⟩
      simp only [Value.toBC]
      exact .mutLoan rfl rfl (.refl rfl) hle
  | mutBorrow ℓ α₀ α τ_p_0 τ_p c =>
      obtain ⟨hα, hcompat, hpin, hc, hpw⟩ := hs
      simp only [Value.toBC] at he
      obtain ⟨c', rfl, he'⟩ := he.inv_mutBorrow
      obtain ⟨d, hr, hle, hw⟩ := c.exists_realize hD hc hx
        (hFA.filterLe.trans (BC.AlphaRetarget.filterLe_le hα)) he'
      refine ⟨.mutBorrow ℓ α₀ α τ_p_0 τ_p d, .mutBorrow rfl rfl hr, ?_, ⟨hα, ?_, hpin, hw, hpw⟩⟩
      · simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl) hpw hle.of_empty_alpha
      · exact (realize_compat hD hle he' (hc.weak hD).toBCWF hw.toBC).trans hcompat
  | shrLoan vis ℓ α c =>
      obtain ⟨hvis, hc⟩ := hs
      cases vis with
      | false =>
          simp only [Value.toBC] at he
          simp only [Bool.false_eq_true, ↓reduceIte] at hc
          obtain ⟨d, hr, hle, hw⟩ := c.exists_realize hD hc hx hFA he
          refine ⟨.shrLoan false ℓ α d, .shrLoan rfl rfl (Or.inl rfl) hr, ?_, ⟨hvis, ?_⟩⟩
          · simpa only [Value.toBC] using hle
          · simpa only [Bool.false_eq_true, ↓reduceIte] using hw
      | true =>
          simp only [↓reduceIte] at hc
          simp only [Value.toBC] at he
          rcases he.inv_shrLoan with ⟨c', rfl, he'⟩ | ⟨hsub, he'⟩
          · obtain ⟨d, hr, hle, hw⟩ := c.exists_realize hD hc hx (hFA.insert_right α) he'
            refine ⟨.shrLoan true ℓ α d, .shrLoan rfl rfl (Or.inl rfl) hr, ?_, ⟨hvis, ?_⟩⟩
            · simp only [Value.toBC]
              exact .shrLoan rfl rfl (.refl rfl) hle.of_empty_alpha
            · simpa only [↓reduceIte] using hw
          · obtain ⟨d, hr, hle, hw⟩ := c.exists_realize hD hc hx (hFA.insert_right α) he'
            refine ⟨.shrLoan false ℓ α d, .shrLoan rfl rfl (Or.inr rfl) hr, ?_, ?_⟩
            · simpa only [Value.toBC] using hle
            · refine Value.WellFormed.hideSubsumed ?_ (HiddenJustified.of_subsumed hsub hFA)
              simp only [Value.WellFormed, ↓reduceIte]
              exact ⟨(by intro h; cases h), hw⟩
  | ifThenElse σ b c τ_i_0 τ =>
      obtain ⟨hc, hτw, hcompat, hpin, hpinw⟩ := hs
      cases b with
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte] at he
          obtain ⟨τ', c', rfl, hτ, he'⟩ := he.inv_ifThenElse
          obtain ⟨d, hr, hle, hw⟩ := c.exists_realize hD hc hx hFA he'
          have hsub : BC.SharedSubtype D Δ.toBC Γ τ τ' :=
            (hτ.sound hD hτw).toSharedRec
          refine ⟨.ifThenElse σ false d τ_i_0 τ', .ifThenElse rfl rfl hr ⟨F, hτ⟩, ?_,
            ⟨hw, hτ.wellFormed hD hτw, ?_, BC.SubtypeM.transRule hpin hsub, hpinw⟩⟩
          · simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]
            exact .ifThenElse rfl rfl (.refl rfl) hle
          · exact (realize_compat hD hle he' (hc.weak hD).toBCWF hw.toBC).trans
              (hcompat.trans (hτ.compat hD hτw))
      | true =>
          simp only [Value.toBC, ↓reduceIte] at he
          obtain ⟨c', τ', rfl, he', hτ⟩ := he.inv_ifThenElse
          obtain ⟨d, hr, hle, hw⟩ := c.exists_realize hD hc hx hFA he'
          have hsub : BC.SharedSubtype D Δ.toBC Γ τ τ' :=
            (hτ.sound hD hτw).toSharedRec
          refine ⟨.ifThenElse σ true d τ_i_0 τ', .ifThenElse rfl rfl hr ⟨F, hτ⟩, ?_,
            ⟨hw, hτ.wellFormed hD hτw, ?_, BC.SubtypeM.transRule hpin hsub, hpinw⟩⟩
          · simp only [Value.toBC, ↓reduceIte]
            exact .ifThenElse rfl rfl hle (.refl rfl)
          · exact (realize_compat hD hle he' (hc.weak hD).toBCWF hw.toBC).trans
              (hcompat.trans (hτ.compat hD hτw))
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      obtain ⟨hα, hβ, hαβ, hc, hcompat, hpf, hseq, hres, hvis, hpw, hfw, hτs⟩ := hs
      cases res with
      | false =>
          cases vis with
          | false =>
              simp only [Value.toBC] at he
              obtain ⟨hstep, hseq', hτs', -⟩ := SuffixStep.realize hD hseq hfw hτs hFA he
              refine ⟨_, .resLoan rfl rfl (.refl rfl) hstep, ?_,
                ⟨hα, hβ, hαβ, hc, hcompat, hpf, hseq', hres, hvis, hpw, hfw, hτs'⟩⟩
              simp only [Value.toBC, latestFuture_append_one]
              exact .refl rfl
          | true =>
              simp only [Value.toBC] at he
              obtain ⟨e', rfl, he'⟩ := he.inv_mutLoan
              obtain ⟨hstep, hseq', hτs', -⟩ := SuffixStep.realize hD hseq hfw hτs hFA he'
              refine ⟨_, .resLoan rfl rfl (.refl rfl) hstep, ?_,
                ⟨hα, hβ, hαβ, hc, hcompat, hpf, hseq', hres, hvis, hpw, hfw, hτs'⟩⟩
              simp only [Value.toBC, latestFuture_append_one]
              exact .refl rfl
      | true =>
          simp only [Value.toBC] at he
          obtain ⟨c', f', rfl, hce, hfe⟩ := he.inv_resLoan
          obtain ⟨d, hr, hle, hw⟩ := c.exists_realize hD hc hx
            (hFA.filterLe.trans (BC.AlphaRetarget.filterLe_le hα)) hce
          obtain ⟨hstep, hseq', hτs', -⟩ := SuffixStep.realize hD hseq hfw hτs hFA hfe
          refine ⟨.resLoan true ℓ α₀ α p d vis β₀ β f (ts ++ [f']), .resLoan rfl rfl hr hstep,
            ?_, ⟨hα, hβ, hαβ, hw, ?_, hpf, hseq', (by intro h; cases h), hvis, hpw, hfw,
              hτs'⟩⟩
          · simp only [Value.toBC, latestFuture_append_one]
            exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) hpw hle.of_empty_alpha
              (.refl rfl)
          · exact (realize_compat hD hle hce (hc.weak hD).toBCWF hw.toBC).trans hcompat
  | tuple cs =>
      simp only [Value.toBC] at he
      obtain ⟨es, rfl, hlen, hes⟩ := he.inv_tuple
      have hlen' : cs.length = es.length := by simpa using hlen
      have hall : ∀ i, i < cs.length → ∃ d, ∀ hi : i < cs.length,
          Value.Realized D Γ cs[i] d ∧
          BC.Subtype D Δ.toBC Γ ∅ d.toBC (es[i]'(hlen' ▸ hi)) ∧
          d.WellFormed D Δ Γ Α true := by
        intro i hi
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        have hei := hes i (by simpa using hi)
        simp only [List.getElem_map] at hei
        obtain ⟨d, hd⟩ := cs[i].exists_realize hD (Values.WellFormed.get hs i hi)
          (Values.Exposed.get hx i hi) hFA hei
        exact ⟨d, fun _ => hd⟩
      obtain ⟨ds, hdlen, hds'⟩ := List.exists_of_forall_lt hall
      have hds := fun i (hi : i < ds.length) => hds' i hi (by omega)
      refine ⟨.tuple ds, .tuple rfl rfl hdlen.symm ?_, ?_, ?_⟩
      · intro i hi
        exact (hds i (by omega)).1
      · simp only [Value.toBC]
        refine .tuple rfl rfl (by simp [hdlen, hlen']) ?_
        intro i hi
        have hi' : i < ds.length := by simpa using hi
        simpa only [List.getElem_map] using (hds i hi').2.1
      · exact Values.WellFormed.of_forall_get (fun i hi => (hds i hi).2.2)
  | adt T n cons αs τs cs =>
      obtain ⟨hcons, hxs⟩ := hx
      subst hcons
      obtain ⟨⟨T_d, hT, hshape, hαs, hτs, hcall, hn, hfields⟩, hcs, hhead⟩ := hs
      simp only [Value.toBC] at he
      obtain ⟨es, rfl, hlen, hes⟩ := he.inv_cons
      have hlen' : cs.length = es.length := by simpa using hlen
      have hall : ∀ i, i < cs.length → ∃ d, ∀ hi : i < cs.length,
          Value.Realized D Γ cs[i] d ∧
          BC.Subtype D Δ.toBC Γ ∅ d.toBC (es[i]'(hlen' ▸ hi)) ∧
          d.WellFormed D Δ Γ Α true := by
        intro i hi
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        have hei := hes i (by simpa using hi)
        simp only [List.getElem_map] at hei
        obtain ⟨d, hd⟩ := cs[i].exists_realize hD (Values.WellFormed.get hcs i hi)
          (Values.Exposed.get hxs i hi) hFA hei
        exact ⟨d, fun _ => hd⟩
      obtain ⟨ds, hdlen, hds'⟩ := List.exists_of_forall_lt hall
      have hds := fun i (hi : i < ds.length) => hds' i hi (by omega)
      refine ⟨.adt T n true αs τs ds, .adt rfl rfl hdlen.symm ?_, ?_, ?_⟩
      · intro i hi
        exact (hds i (by omega)).1
      · simp only [Value.toBC]
        refine .cons rfl rfl rfl (fun _ _ => .refl rfl)
          (fun _ _ => hhead _ (List.getElem_mem _)) (by simp [hdlen, hlen']) ?_
        intro i hi
        have hi' : i < ds.length := by simpa using hi
        simpa only [List.getElem_map] using (hds i hi').2.1
      · refine ⟨⟨T_d, hT, hshape, hαs, hτs, hcall, hn, ?_⟩, Values.WellFormed.of_forall_get fun i hi =>
          (hds i hi).2.2, hhead⟩
        intro _ τf hτf
        obtain ⟨hl, hcompat, -⟩ := hfields τf hτf
        refine ⟨by omega, ?_, (by intro h; cases h)⟩
        intro k hk hk'
        have hk₀ : k < cs.length := by omega
        have hek := hes k (by simpa using hk₀)
        simp only [List.getElem_map] at hek
        have h := (hds k hk).2.1
        exact (realize_compat hD h hek ((Values.WellFormed.get hcs k hk₀).weak hD).toBCWF
          (hds k hk).2.2.toBC (hds k hk).2.2.toBC_closed).trans (hcompat k hk₀ hk')
termination_by sizeOf s
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

/-! ### The realization toolkit -/

theorem AnnotStep.le {D : BC.DeclCtx} {Γ : LftCtx} {x x' : BC.Value}
    (h : AnnotStep D Γ x x') (Δ : BC.TyVarCtx) (hD : D.WellFormed) (hx : x.WellFormed D Δ)
    (Γ' : LftCtx) (G : BC.LftSet) :
    BC.Subtype D Δ Γ' G x' x := by
  obtain ⟨F, he⟩ := h
  exact he.le hD hx Γ' G

theorem AnnotStep.shared {D : BC.DeclCtx} {Γ : LftCtx} {x x' : BC.Value}
    (h : AnnotStep D Γ x x') (Δ : BC.TyVarCtx) (hD : D.WellFormed) (hx : x.WellFormed D Δ)
    (Γ' : LftCtx) :
    BC.SharedSubtype D Δ Γ' x' x := by
  obtain ⟨F, he⟩ := h
  exact he.shared hD hx Γ'

theorem SuffixStep.le {D : BC.DeclCtx} {Γ : LftCtx} {b : BC.Value} {τs τs' : List BC.Value}
    (h : SuffixStep D Γ b τs τs') (Δ : BC.TyVarCtx) (hD : D.WellFormed)
    (hb : (latestFuture b τs).WellFormed D Δ) (Γ' : LftCtx) (G : BC.LftSet) :
    BC.Subtype D Δ Γ' G (latestFuture b τs') (latestFuture b τs) := by
  rcases h with rfl | ⟨e, rfl, he⟩
  · exact .refl rfl
  · rw [latestFuture_append_one]
    exact he.le Δ hD hb Γ' G

theorem SuffixStep.shared {D : BC.DeclCtx} {Γ : LftCtx} {b : BC.Value}
    {τs τs' : List BC.Value} (h : SuffixStep D Γ b τs τs') (Δ : BC.TyVarCtx)
    (hD : D.WellFormed) (hb : (latestFuture b τs).WellFormed D Δ) (Γ' : LftCtx) :
    BC.SharedSubtype D Δ Γ' (latestFuture b τs') (latestFuture b τs) := by
  rcases h with rfl | ⟨e, rfl, he⟩
  · exact .refl rfl
  · rw [latestFuture_append_one]
    exact he.shared Δ hD hb Γ'

theorem AnnotStep.wellFormed {D : BC.DeclCtx} {Γ : LftCtx} {x x' : BC.Value}
    (h : AnnotStep D Γ x x') {Δ : BC.TyVarCtx} (hD : D.WellFormed) (hx : x.WellFormed D Δ) :
    x'.WellFormed D Δ := by
  obtain ⟨F, he⟩ := h
  exact he.wellFormed hD hx

theorem SuffixStep.wellFormed {D : BC.DeclCtx} {Γ : LftCtx} {b : BC.Value}
    {τs τs' : List BC.Value} (h : SuffixStep D Γ b τs τs') {Δ : BC.TyVarCtx}
    (hD : D.WellFormed) (hx : (latestFuture b τs).WellFormed D Δ) :
    (latestFuture b τs').WellFormed D Δ := by
  rcases h with rfl | ⟨e, rfl, he⟩
  · exact hx
  · rw [latestFuture_append_one]
    exact he.wellFormed hD hx

/-- An extension keeps every old view and the base. -/
theorem SuffixStep.mem {D : BC.DeclCtx} {Γ : LftCtx} {b τ : BC.Value}
    {τs τs' : List BC.Value} (h : SuffixStep D Γ b τs τs') (hτ : τ ∈ b :: τs) :
    τ ∈ b :: τs' := by
  rcases h with rfl | ⟨e, rfl, -⟩
  · exact hτ
  · rcases List.mem_cons.mp hτ with rfl | hτ
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hτ)

/-- A realization step lowers the image, at every context and index. -/
theorem Value.Realized.toBC_le {D : BC.DeclCtx} {Γ : LftCtx} {s d : Value}
    (h : Value.Realized D Γ s d) (Δ : BC.TyVarCtx) (hD : D.WellFormed) :
    s.toBC.WellFormed D Δ → ∀ (Γ' : LftCtx) (G : BC.LftSet),
      BC.Subtype D Δ Γ' G d.toBC s.toBC := by
  induction h with
  | refl he =>
      subst he
      exact fun _ _ _ => .refl rfl
  | @tuple v w vs ws hv hw hlen _ ih =>
      subst hv hw
      intro hwS Γ' G
      simp only [Value.toBC] at hwS ⊢
      refine .tuple rfl rfl (by simp [hlen]) ?_
      intro i hi
      have hi' : i < vs.length := by simpa [hlen] using hi
      have hiW : i < ws.length := by simpa using hi
      simpa only [List.getElem_map] using ih i hi'
        (BC.Value.WellFormed.tuple_iff.mp hwS _ (List.mem_map_of_mem (List.getElem_mem hi')))
        Γ' G
  | box hv hw _ ih =>
      subst hv hw
      intro hwS Γ' G
      simp only [Value.toBC] at hwS ⊢
      exact .box rfl rfl
        (ih (BC.Value.WellFormed.box_iff.mp hwS) Γ' G)
  | fakeMutLoan hv hw _ ih =>
      subst hv hw
      intro hwS Γ' G
      simp only [Value.toBC] at hwS ⊢
      exact .mutLoan rfl rfl (.refl rfl)
        (ih ((BC.Value.WellFormed.mutLoan_iff.mp hwS).1) Γ' G)
  | mutBorrow hv hw _ ih =>
      subst hv hw
      intro hwS Γ' G
      simp only [Value.toBC] at hwS ⊢
      exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
        ((BC.Value.WellFormed.mutBorrow_iff.mp hwS).2.1)
        (ih ((BC.Value.WellFormed.mutBorrow_iff.mp hwS).2.2.1) Γ' _)
  | @shrLoan v w c c' vis vis' ℓ α hv hw hvis _ ih =>
      subst hv hw
      intro hwS Γ' G
      have hc : c.toBC.WellFormed D Δ := by
        cases vis with
        | false => simpa only [Value.toBC] using hwS
        | true =>
            simp only [Value.toBC] at hwS
            exact (BC.Value.WellFormed.shrLoan_iff.mp hwS).1
      rcases hvis with rfl | rfl
      · cases vis' with
        | false => simpa only [Value.toBC] using ih hc Γ' G
        | true =>
            simp only [Value.toBC]
            exact .shrLoan rfl rfl (.refl rfl) (ih hc Γ' _)
      · cases vis with
        | false => simpa only [Value.toBC] using ih hc Γ' G
        | true =>
            simp only [Value.toBC]
            exact .shrLoanRight rfl rfl (ih hc Γ' _)
  | @adt v w T n cons αs τs vs ws hv hw hlen _ ih =>
      subst hv hw
      intro hwS Γ' G
      cases cons with
      | true =>
          simp only [Value.toBC] at hwS ⊢
          refine .cons rfl rfl rfl (fun _ _ => .refl rfl)
            (fun _ _ => ((BC.Value.WellFormed.cons_iff.mp hwS).1 _ (List.getElem_mem _)))
            (by simp [hlen]) ?_
          intro i hi
          have hi' : i < vs.length := by simpa [hlen] using hi
          have hiW : i < ws.length := by simpa using hi
          simpa only [List.getElem_map] using ih i hi'
            ((BC.Value.WellFormed.cons_iff.mp hwS).2.2 _
                (List.mem_map_of_mem (List.getElem_mem hi'))) Γ' G
      | false =>
          cases αs with
          | none => exact .refl (by simp only [Value.toBC])
          | some αs => exact .refl (by simp only [Value.toBC])
  | @ifThenElse v w c c' s b τ_i_0 τ τ' hv hw _ hτ ih =>
      subst hv hw
      intro hwS Γ' G
      cases b with
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte] at hwS ⊢
          exact .ifThenElse rfl rfl
            (hτ.le Δ hD (BC.Value.WellFormed.ifThenElse_iff.mp hwS).2.1 Γ' G)
            (ih ((BC.Value.WellFormed.ifThenElse_iff.mp hwS).2.2) Γ' G)
      | true =>
          simp only [Value.toBC, ↓reduceIte] at hwS ⊢
          exact .ifThenElse rfl rfl
            (ih ((BC.Value.WellFormed.ifThenElse_iff.mp hwS).2.1) Γ' G)
            (hτ.le Δ hD (BC.Value.WellFormed.ifThenElse_iff.mp hwS).2.2 Γ' G)
  | @mutLoan v w vis ℓ α₀ α τ_f τs τs' hv hw hs =>
      subst hv hw
      intro hwS Γ' G
      cases vis with
      | false =>
          simp only [Value.toBC] at hwS ⊢
          exact hs.le Δ hD hwS Γ' G
      | true =>
          simp only [Value.toBC] at hwS ⊢
          exact .mutLoan (α := some α) (β := some α) rfl rfl (.refl rfl)
            (hs.le Δ hD (BC.Value.WellFormed.mutLoan_iff.mp hwS).1 Γ' G)
  | virtualMutLoan hv hw hs =>
      subst hv hw
      intro hwS Γ' G
      simp only [Value.toBC] at hwS ⊢
      exact .mutLoan (α := some _) (β := some _) rfl rfl (.refl rfl)
        (hs.le Δ hD (BC.Value.WellFormed.mutLoan_iff.mp hwS).1 Γ' G)
  | @cyclicMutLoan v w vis ℓ Α_c α τ_f τs τs' hv hw hs =>
      subst hv hw
      intro hwS Γ' G
      cases vis with
      | false =>
          simp only [Value.toBC] at hwS ⊢
          exact hs.le Δ hD hwS Γ' G
      | true =>
          simp only [Value.toBC] at hwS ⊢
          exact .mutLoan rfl rfl (.refl rfl)
            (hs.le Δ hD (BC.Value.WellFormed.mutLoan_iff.mp hwS).1 Γ' G)
  | @resLoan v w c c' res vis ℓ α₀ β₀ α β p f ts ts' hv hw _ hs ih =>
      subst hv hw
      intro hwS Γ' G
      cases res with
      | false =>
          cases vis with
          | false =>
              simp only [Value.toBC] at hwS ⊢
              exact hs.le Δ hD hwS Γ' G
          | true =>
              simp only [Value.toBC] at hwS ⊢
              exact .mutLoan rfl rfl (.refl rfl)
                (hs.le Δ hD (BC.Value.WellFormed.mutLoan_iff.mp hwS).1 Γ' G)
      | true =>
          simp only [Value.toBC] at hwS ⊢
          exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl)
            ((BC.Value.WellFormed.resLoan_iff.mp hwS).2.2.1)
            (ih ((BC.Value.WellFormed.resLoan_iff.mp hwS).2.2.2.1) Γ' _)
            (hs.le Δ hD (BC.Value.WellFormed.resLoan_iff.mp hwS).2.2.2.2.1 Γ' G)
  | @cyclicResLoan v w c vis ℓ Α_c β₀ β f ts ts' hv hw hs =>
      subst hv hw
      intro hwS Γ' G
      cases vis with
      | false =>
          simp only [Value.toBC] at hwS ⊢
          exact hs.le Δ hD hwS Γ' G
      | true =>
          simp only [Value.toBC] at hwS ⊢
          exact .mutLoan (α := some β) (β := some β) rfl rfl (.refl rfl)
            (hs.le Δ hD (BC.Value.WellFormed.mutLoan_iff.mp hwS).1 Γ' G)
  | @resBorrow v w res ℓ α₀ α β₀ β p f₀ f ts ts' hv hw hs =>
      subst hv hw
      intro hwS Γ' G
      cases res with
      | false =>
          simp only [Value.toBC] at hwS ⊢
          exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
            ((BC.Value.WellFormed.mutBorrow_iff.mp hwS).2.1)
            (hs.le Δ hD (BC.Value.WellFormed.mutBorrow_iff.mp hwS).2.2.1 Γ' _)
      | true =>
          simp only [Value.toBC] at hwS ⊢
          exact .resBorrow (α := some α) (α' := some α) (β := β) (β' := β) rfl rfl (.refl rfl)
            (.refl rfl) (hs.le Δ hD (BC.Value.WellFormed.resBorrow_iff.mp hwS).2.1 Γ' _)
            (.refl rfl)
            ((BC.Value.WellFormed.resBorrow_iff.mp hwS).2.2.1)
  | cyclicResBorrow hv hw hs =>
      subst hv hw
      intro hwS Γ' G
      simp only [Value.toBC] at hwS ⊢
      exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
            ((BC.Value.WellFormed.mutBorrow_iff.mp hwS).2.1)
            (hs.le Δ hD (BC.Value.WellFormed.mutBorrow_iff.mp hwS).2.2.1 Γ' _)
  | activatedResLoan hv hw hf =>
      subst hv hw
      intro hwS Γ' G
      simp only [Value.toBC] at hwS ⊢
      exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl)
            ((BC.Value.WellFormed.resLoan_iff.mp hwS).2.2.1) (.refl rfl)
            (hf.le Δ hD (BC.Value.WellFormed.resLoan_iff.mp hwS).2.2.2.2.1 Γ' G)
  | activatedResBorrow hv hw hp =>
      subst hv hw
      intro hwS Γ' G
      simp only [Value.toBC] at hwS ⊢
      exact .resBorrow rfl rfl (.refl rfl) (.refl rfl)
            (hp.le Δ hD (BC.Value.WellFormed.resBorrow_iff.mp hwS).2.1 Γ' _) (.refl rfl)
            ((BC.Value.WellFormed.resBorrow_iff.mp hwS).2.2.1)

/-- A realization step lowers the image sharedly. -/
theorem Value.Realized.toBC_shared {D : BC.DeclCtx} {Γ : LftCtx} {s d : Value}
    (h : Value.Realized D Γ s d) (Δ : BC.TyVarCtx) (hD : D.WellFormed) :
    s.toBC.WellFormed D Δ → ∀ Γ' : LftCtx, BC.SharedSubtype D Δ Γ' d.toBC s.toBC := by
  induction h with
  | refl he =>
      subst he
      exact fun _ _  => .refl rfl
  | @tuple v w vs ws hv hw hlen _ ih =>
      subst hv hw
      intro hwS Γ'
      simp only [Value.toBC] at hwS ⊢
      refine .tuple rfl rfl (by simp [hlen]) ?_
      intro i hi
      have hi' : i < vs.length := by simpa [hlen] using hi
      have hiW : i < ws.length := by simpa using hi
      simpa only [List.getElem_map] using ih i hi'
        (BC.Value.WellFormed.tuple_iff.mp hwS _ (List.mem_map_of_mem (List.getElem_mem hi')))
        Γ'
  | box hv hw _ ih =>
      subst hv hw
      intro hwS Γ'
      simp only [Value.toBC] at hwS ⊢
      exact .box rfl rfl
        (ih (BC.Value.WellFormed.box_iff.mp hwS) Γ')
  | fakeMutLoan hv hw _ ih =>
      subst hv hw
      intro hwS Γ'
      simp only [Value.toBC] at hwS ⊢
      exact .mutLoan rfl rfl (.refl rfl)
        (ih ((BC.Value.WellFormed.mutLoan_iff.mp hwS).1) Γ')
  | mutBorrow hv hw _ ih =>
      subst hv hw
      intro hwS Γ'
      simp only [Value.toBC] at hwS ⊢
      exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
        ((BC.Value.WellFormed.mutBorrow_iff.mp hwS).2.1)
        (ih ((BC.Value.WellFormed.mutBorrow_iff.mp hwS).2.2.1) Γ').of_empty_alpha
  | @shrLoan v w c c' vis vis' ℓ α hv hw hvis _ ih =>
      subst hv hw
      intro hwS Γ'
      have hc : c.toBC.WellFormed D Δ := by
        cases vis with
        | false => simpa only [Value.toBC] using hwS
        | true =>
            simp only [Value.toBC] at hwS
            exact (BC.Value.WellFormed.shrLoan_iff.mp hwS).1
      rcases hvis with rfl | rfl
      · cases vis' with
        | false => simpa only [Value.toBC] using ih hc Γ'
        | true =>
            simp only [Value.toBC]
            exact BC.SubtypeM.shrLoan_shared (ih hc Γ')
      · cases vis with
        | false => simpa only [Value.toBC] using ih hc Γ'
        | true =>
            simp only [Value.toBC]
            exact .shrLoanRight rfl rfl (ih hc Γ').of_empty_alpha
  | @adt v w T n cons αs τs vs ws hv hw hlen _ ih =>
      subst hv hw
      intro hwS Γ'
      cases cons with
      | true =>
          simp only [Value.toBC] at hwS ⊢
          refine .cons rfl rfl rfl (fun _ _ => .refl rfl)
            (fun _ _ => ((BC.Value.WellFormed.cons_iff.mp hwS).1 _ (List.getElem_mem _)))
            (by simp [hlen]) ?_
          intro i hi
          have hi' : i < vs.length := by simpa [hlen] using hi
          have hiW : i < ws.length := by simpa using hi
          simpa only [List.getElem_map] using ih i hi'
            ((BC.Value.WellFormed.cons_iff.mp hwS).2.2 _
                (List.mem_map_of_mem (List.getElem_mem hi'))) Γ'
      | false =>
          cases αs with
          | none => exact .refl (by simp only [Value.toBC])
          | some αs => exact .refl (by simp only [Value.toBC])
  | @ifThenElse v w c c' s b τ_i_0 τ τ' hv hw _ hτ ih =>
      subst hv hw
      intro hwS Γ'
      cases b with
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte] at hwS ⊢
          exact .ifThenElse rfl rfl
            (hτ.shared Δ hD (BC.Value.WellFormed.ifThenElse_iff.mp hwS).2.1 Γ')
            (ih ((BC.Value.WellFormed.ifThenElse_iff.mp hwS).2.2) Γ')
      | true =>
          simp only [Value.toBC, ↓reduceIte] at hwS ⊢
          exact .ifThenElse rfl rfl
            (ih ((BC.Value.WellFormed.ifThenElse_iff.mp hwS).2.1) Γ')
            (hτ.shared Δ hD (BC.Value.WellFormed.ifThenElse_iff.mp hwS).2.2 Γ')
  | @mutLoan v w vis ℓ α₀ α τ_f τs τs' hv hw hs =>
      subst hv hw
      intro hwS Γ'
      cases vis with
      | false =>
          simp only [Value.toBC] at hwS ⊢
          exact hs.shared Δ hD hwS Γ'
      | true =>
          simp only [Value.toBC] at hwS ⊢
          exact .mutLoan (α := some α) (β := some α) rfl rfl (.refl rfl)
            (hs.shared Δ hD (BC.Value.WellFormed.mutLoan_iff.mp hwS).1 Γ')
  | virtualMutLoan hv hw hs =>
      subst hv hw
      intro hwS Γ'
      simp only [Value.toBC] at hwS ⊢
      exact .mutLoan (α := some _) (β := some _) rfl rfl (.refl rfl)
        (hs.shared Δ hD (BC.Value.WellFormed.mutLoan_iff.mp hwS).1 Γ')
  | @cyclicMutLoan v w vis ℓ Α_c α τ_f τs τs' hv hw hs =>
      subst hv hw
      intro hwS Γ'
      cases vis with
      | false =>
          simp only [Value.toBC] at hwS ⊢
          exact hs.shared Δ hD hwS Γ'
      | true =>
          simp only [Value.toBC] at hwS ⊢
          exact .mutLoan rfl rfl (.refl rfl)
            (hs.shared Δ hD (BC.Value.WellFormed.mutLoan_iff.mp hwS).1 Γ')
  | @resLoan v w c c' res vis ℓ α₀ β₀ α β p f ts ts' hv hw _ hs ih =>
      subst hv hw
      intro hwS Γ'
      cases res with
      | false =>
          cases vis with
          | false =>
              simp only [Value.toBC] at hwS ⊢
              exact hs.shared Δ hD hwS Γ'
          | true =>
              simp only [Value.toBC] at hwS ⊢
              exact .mutLoan rfl rfl (.refl rfl)
                (hs.shared Δ hD (BC.Value.WellFormed.mutLoan_iff.mp hwS).1 Γ')
      | true =>
          simp only [Value.toBC] at hwS ⊢
          exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl)
            ((BC.Value.WellFormed.resLoan_iff.mp hwS).2.2.1)
            (ih ((BC.Value.WellFormed.resLoan_iff.mp hwS).2.2.2.1) Γ').of_empty_alpha
            (hs.shared Δ hD (BC.Value.WellFormed.resLoan_iff.mp hwS).2.2.2.2.1 Γ')
  | @cyclicResLoan v w c vis ℓ Α_c β₀ β f ts ts' hv hw hs =>
      subst hv hw
      intro hwS Γ'
      cases vis with
      | false =>
          simp only [Value.toBC] at hwS ⊢
          exact hs.shared Δ hD hwS Γ'
      | true =>
          simp only [Value.toBC] at hwS ⊢
          exact .mutLoan (α := some β) (β := some β) rfl rfl (.refl rfl)
            (hs.shared Δ hD (BC.Value.WellFormed.mutLoan_iff.mp hwS).1 Γ')
  | @resBorrow v w res ℓ α₀ α β₀ β p f₀ f ts ts' hv hw hs =>
      subst hv hw
      intro hwS Γ'
      cases res with
      | false =>
          simp only [Value.toBC] at hwS ⊢
          exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
            ((BC.Value.WellFormed.mutBorrow_iff.mp hwS).2.1)
            (hs.shared Δ hD (BC.Value.WellFormed.mutBorrow_iff.mp hwS).2.2.1 Γ').of_empty_alpha
      | true =>
          simp only [Value.toBC] at hwS ⊢
          exact .resBorrow (α := some α) (α' := some α) (β := β) (β' := β) rfl rfl (.refl rfl)
            (.refl rfl)
            (hs.shared Δ hD (BC.Value.WellFormed.resBorrow_iff.mp hwS).2.1 Γ').of_empty_alpha
                (.refl rfl)
            ((BC.Value.WellFormed.resBorrow_iff.mp hwS).2.2.1)
  | cyclicResBorrow hv hw hs =>
      subst hv hw
      intro hwS Γ'
      simp only [Value.toBC] at hwS ⊢
      exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
            ((BC.Value.WellFormed.mutBorrow_iff.mp hwS).2.1)
            (hs.shared Δ hD (BC.Value.WellFormed.mutBorrow_iff.mp hwS).2.2.1 Γ').of_empty_alpha
  | activatedResLoan hv hw hf =>
      subst hv hw
      intro hwS Γ'
      simp only [Value.toBC] at hwS ⊢
      exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl)
            ((BC.Value.WellFormed.resLoan_iff.mp hwS).2.2.1) (.refl rfl)
            (hf.shared Δ hD (BC.Value.WellFormed.resLoan_iff.mp hwS).2.2.2.2.1 Γ')
  | activatedResBorrow hv hw hp =>
      subst hv hw
      intro hwS Γ'
      simp only [Value.toBC] at hwS ⊢
      exact .resBorrow rfl rfl (.refl rfl) (.refl rfl)
          (hp.shared Δ hD (BC.Value.WellFormed.resBorrow_iff.mp hwS).2.1 Γ').of_empty_alpha (.refl
              rfl)
            ((BC.Value.WellFormed.resBorrow_iff.mp hwS).2.2.1)

/-! ### Inversion on the realized node -/

theorem Value.Realized.inv_cyclicMutLoan {D : BC.DeclCtx} {Γ : LftCtx} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value} {y : Value}
    (h : Value.Realized D Γ (.cyclicMutLoan vis ℓ Α_c α τ_f τs) y) :
    ∃ τs', y = .cyclicMutLoan vis ℓ Α_c α τ_f τs' ∧ SuffixStep D Γ τ_f τs τs' := by
  cases h with
  | refl he => exact ⟨τs, he, .refl⟩
  | cyclicMutLoan hv hw hs =>
      cases hv
      exact ⟨_, hw, hs⟩
  | tuple hv | box hv | fakeMutLoan hv | mutBorrow hv | shrLoan hv | adt hv | ifThenElse hv
  | mutLoan hv | virtualMutLoan hv | resLoan hv | cyclicResLoan hv | resBorrow hv
  | cyclicResBorrow hv | activatedResLoan hv | activatedResBorrow hv =>
      cases hv

theorem Value.Realized.inv_resBorrow {D : BC.DeclCtx} {Γ : LftCtx} {res : Bool} {ℓ : LoanId}
    {α₀ α β₀ : Lifetime} {β : Option Lifetime} {p f₀ f : BC.Value} {ts : List BC.Value}
    {y : Value} (h : Value.Realized D Γ (.resBorrow res ℓ α₀ α p ts β₀ β f₀ f) y) :
    ∃ ts', y = .resBorrow res ℓ α₀ α p ts' β₀ β f₀ f ∧ SuffixStep D Γ p ts ts' := by
  cases h with
  | refl he => exact ⟨ts, he, .refl⟩
  | resBorrow hv hw hs =>
      cases hv
      exact ⟨_, hw, hs⟩
  | tuple hv | box hv | fakeMutLoan hv | mutBorrow hv | shrLoan hv | adt hv | ifThenElse hv
  | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv | resLoan hv | cyclicResLoan hv
  | cyclicResBorrow hv | activatedResLoan hv | activatedResBorrow hv =>
      cases hv

theorem Value.Realized.inv_cyclicResBorrow {D : BC.DeclCtx} {Γ : LftCtx} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime} {f₀ f p : BC.Value}
    {ts : List BC.Value} {y : Value}
    (h : Value.Realized D Γ (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) y) :
    ∃ ts', y = .cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts' ∧ SuffixStep D Γ p ts ts' := by
  cases h with
  | refl he => exact ⟨ts, he, .refl⟩
  | cyclicResBorrow hv hw hs =>
      cases hv
      exact ⟨_, hw, hs⟩
  | tuple hv | box hv | fakeMutLoan hv | mutBorrow hv | shrLoan hv | adt hv | ifThenElse hv
  | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv | resLoan hv | cyclicResLoan hv
  | resBorrow hv | activatedResLoan hv | activatedResBorrow hv =>
      cases hv

/-- The children of a realized node are realized. -/
theorem Value.Realized.childAt {D : BC.DeclCtx} {Γ : LftCtx} {s d : Value}
    (h : Value.Realized D Γ s d) (e : PathElem) :
    Option.Rel (Value.Realized D Γ) (s.childAt e) (d.childAt e) := by
  have hlist : ∀ {vs ws : List Value} (hlen : List.length vs = List.length ws),
      (∀ i (hi : i < vs.length), Value.Realized D Γ vs[i] (ws[i]'(hlen ▸ hi))) →
      ∀ i : Nat, Option.Rel (Value.Realized D Γ) vs[i]? ws[i]? := by
    intro vs ws hlen hall i
    by_cases hi : i < vs.length
    · rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hlen ▸ hi)]
      exact .some (hall i hi)
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      exact .none
  cases h with
  | refl he =>
      subst he
      cases d.childAt e with
      | none => exact .none
      | some c => exact .some (.refl rfl)
  | tuple hv hw hlen hall =>
      subst hv hw
      cases e with
      | field i => exact hlist hlen hall i
      | var | deref | loan | cycle | bot | ifThenElse => exact .none
  | adt hv hw hlen hall =>
      subst hv hw
      cases e with
      | field i => exact hlist hlen hall i
      | var | deref | loan | cycle | bot | ifThenElse => exact .none
  | box hv hw hc =>
      subst hv hw
      cases e with
      | deref => exact .some hc
      | var | loan | cycle | bot | field | ifThenElse => exact .none
  | mutBorrow hv hw hc =>
      subst hv hw
      cases e with
      | deref => exact .some hc
      | var | loan | cycle | bot | field | ifThenElse => exact .none
  | fakeMutLoan hv hw hc | shrLoan hv hw _ hc | resLoan hv hw hc _ =>
      subst hv hw
      cases e with
      | loan => exact .some hc
      | var | deref | cycle | bot | field | ifThenElse => exact .none
  | ifThenElse hv hw hc _ =>
      subst hv hw
      cases e with
      | ifThenElse => exact .some hc
      | var | deref | loan | cycle | bot | field => exact .none
  | virtualMutLoan hv hw _ | cyclicResLoan hv hw _ | activatedResLoan hv hw _
  | activatedResBorrow hv hw _ =>
      subst hv hw
      cases e with
      | loan => exact .some (.refl rfl)
      | var | deref | cycle | bot | field | ifThenElse => exact .none
  | mutLoan hv hw _ | cyclicMutLoan hv hw _ | resBorrow hv hw _ | cyclicResBorrow hv hw _ =>
      subst hv hw
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => exact .none

theorem Value.Realized.read {D : BC.DeclCtx} {Γ : LftCtx} {s d x : Value} {P : PathElems}
    (h : Value.Realized D Γ s d) (hr : Read s P x) :
    ∃ y, Read d P y ∧ Value.Realized D Γ x y := by
  induction P generalizing s d with
  | nil =>
      have heq := hr.det (.base rfl rfl)
      subst x
      exact ⟨d, .base rfl rfl, h⟩
  | cons e P ih =>
      obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hr
      have hp := h.childAt e
      rw [hc] at hp
      cases hd : d.childAt e with
      | none =>
          rw [hd] at hp
          cases hp
      | some c' =>
          rw [hd] at hp
          cases hp with
          | some hrel =>
              obtain ⟨y, hy, hrel⟩ := ih hrel hr
              exact ⟨y, Read.cons_iff.mpr ⟨c', hd, hy⟩, hrel⟩

theorem Value.Realized.read_back {D : BC.DeclCtx} {Γ : LftCtx} {s d y : Value}
    {P : PathElems} (h : Value.Realized D Γ s d) (hr : Read d P y) :
    ∃ x, Read s P x ∧ Value.Realized D Γ x y := by
  induction P generalizing s d with
  | nil =>
      have heq := hr.det (.base rfl rfl)
      subst y
      exact ⟨s, .base rfl rfl, h⟩
  | cons e P ih =>
      obtain ⟨c', hc', hr⟩ := Read.cons_iff.mp hr
      have hp := h.childAt e
      rw [hc'] at hp
      cases hc : s.childAt e with
      | none =>
          rw [hc] at hp
          cases hp
      | some c =>
          rw [hc] at hp
          cases hp with
          | some hrel =>
              obtain ⟨x, hx, hrel⟩ := ih hrel hr
              exact ⟨x, Read.cons_iff.mpr ⟨c, hc, hx⟩, hrel⟩

/-- Realization keeps every ADT exposed. -/
theorem Value.Realized.exposed {D : BC.DeclCtx} {Γ : LftCtx} {s d : Value}
    (h : Value.Realized D Γ s d) (hx : s.Exposed) : d.Exposed := by
  induction h with
  | refl he =>
      subst he
      exact hx
  | tuple hv hw hlen _ ih =>
      subst hv hw
      simp only [Value.Exposed] at hx ⊢
      exact Values.Exposed.of_get fun i hi =>
        ih i (by omega) (Values.Exposed.get hx i (by omega))
  | adt hv hw hlen _ ih =>
      subst hv hw
      simp only [Value.Exposed] at hx ⊢
      exact ⟨hx.1, Values.Exposed.of_get fun i hi =>
        ih i (by omega) (Values.Exposed.get hx.2 i (by omega))⟩
  | box hv hw _ ih | fakeMutLoan hv hw _ ih | mutBorrow hv hw _ ih | shrLoan hv hw _ _ ih
  | ifThenElse hv hw _ _ ih | resLoan hv hw _ _ ih =>
      subst hv hw
      simp only [Value.Exposed] at hx ⊢
      exact ih hx
  | mutLoan hv hw _ | cyclicMutLoan hv hw _ | resBorrow hv hw _ | cyclicResBorrow hv hw _ =>
      subst hv hw
      simp only [Value.Exposed]
  | virtualMutLoan hv hw _ | cyclicResLoan hv hw _ | activatedResLoan hv hw _
  | activatedResBorrow hv hw _ =>
      subst hv hw
      exact hx

/-! ### Realizing a cyclic representation -/

theorem ViewExt.suffixStep {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {b : BC.Value} {τs τs' τs'' : List BC.Value} (h : ViewExt D Δ Γ b τs τs')
    (hs : SuffixStep D Γ' b τs' τs'') (hD : D.WellFormed)
    (hw : (latestFuture b τs').WellFormed D Δ.toBC) : ViewExt D Δ Γ b τs τs'' := by
  obtain ⟨xs, rfl, hle⟩ := h
  rcases hs with rfl | ⟨e, rfl, he⟩
  · exact ⟨xs, rfl, hle⟩
  · refine ⟨xs ++ [e], by simp, ?_⟩
    rw [latestFuture_append_one]
    exact (he.le Δ.toBC hD hw Γ ∅).trans hle

theorem CyclicReprList.of_getElem {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {vs ws : List Value} (hlen : vs.length = ws.length)
    (h : ∀ i (hi : i < vs.length), CyclicRepr D Δ Γ vs[i] (ws[i]'(hlen ▸ hi))) :
    CyclicReprList D Δ Γ vs ws := by
  induction vs generalizing ws with
  | nil =>
      cases ws with
      | nil => trivial
      | cons w ws => cases hlen
  | cons v vs ih =>
      cases ws with
      | nil => cases hlen
      | cons w ws =>
          exact ⟨h 0 (by simp), ih (by simpa using hlen)
            (fun i hi => h (i + 1) (by simpa using hi))⟩

/-- **Composition.** Realizing the target of a cyclic representation keeps it a
    cyclic representation. -/
theorem CyclicRepr.realized {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v s d : Value} (hrel : CyclicRepr D Δ Γ v s) (h : Value.Realized D Γ s d)
    (hws : s.WeakWellFormed D Δ) (hD : D.WellFormed := by assumption) :
    CyclicRepr D Δ Γ v d := by
  revert hws
  induction h generalizing v with
  | refl he =>
      subst he
      exact fun _ => hrel
  | tuple hv hw hlen _ ih =>
      subst hv hw
      intro hws
      obtain ⟨cs, rfl, hcs⟩ := hrel.invert_back
      have hlen' := hcs.forall₂.length_eq
      exact CyclicReprList.of_getElem (hlen'.trans hlen) fun i hi =>
        ih i (by omega) (hcs.forall₂.get hi (by omega))
          (Values.WeakWellFormed.mem hws (List.getElem_mem _))
  | adt hv hw hlen _ ih =>
      subst hv hw
      intro hws
      obtain ⟨q, αs₀, cs, rfl, hq, hcs⟩ := hrel.invert_back
      have hlen' := hcs.forall₂.length_eq
      exact ⟨rfl, rfl, rfl, hq, CyclicReprList.of_getElem (hlen'.trans hlen) fun i hi =>
        ih i (by omega) (hcs.forall₂.get hi (by omega))
          (Values.WeakWellFormed.mem hws.2.1 (List.getElem_mem _))⟩
  | box hv hw _ ih =>
      subst hv hw
      intro hws
      obtain ⟨c, rfl, hc⟩ := hrel.invert_back
      exact ih hc hws
  | fakeMutLoan hv hw _ ih =>
      subst hv hw
      intro hws
      obtain ⟨c, rfl, hc⟩ := hrel.invert_back
      exact ⟨rfl, ih hc hws⟩
  | mutBorrow hv hw _ ih =>
      subst hv hw
      intro hws
      obtain ⟨c, rfl, hc⟩ := hrel.invert_back
      exact ⟨rfl, rfl, rfl, rfl, rfl, ih hc hws.2.1⟩
  | shrLoan hv hw hvis _ ih =>
      subst hv hw
      intro hws
      obtain ⟨vis₀, c, rfl, hvis₀, hc⟩ := hrel.invert_back
      refine ⟨?_, rfl, rfl, ih hc hws⟩
      rcases hvis with rfl | rfl
      · exact hvis₀
      · exact Or.inr rfl
  | ifThenElse hv hw _ hτ ih =>
      subst hv hw
      intro hws
      obtain ⟨c, τ₀, rfl, ⟨F, hF⟩, hc⟩ := hrel.invert_back
      obtain ⟨G, hG⟩ := hτ
      exact ⟨rfl, rfl, rfl, ⟨F ∪ G, hF.trans hG⟩, ih hc hws.1⟩
  | mutLoan hv hw hs =>
      subst hv hw
      intro hws
      obtain ⟨τs₀, rfl, hx⟩ := hrel.invert_back
      exact ⟨rfl, rfl, rfl, rfl, rfl, hx.suffixStep hs hD
        (latestFuture_bcWellFormed_and hws.1 hws.2)⟩
  | virtualMutLoan hv hw hs =>
      subst hv hw
      intro hws
      obtain ⟨c, τs₀, rfl, hx, hc⟩ := hrel.invert_back
      exact ⟨rfl, rfl, rfl, hx.suffixStep hs hD
        (latestFuture_bcWellFormed_and hws.2.2.1 hws.2.2.2), hc⟩
  | cyclicMutLoan hv hw hs =>
      subst hv hw
      intro hws
      obtain ⟨τ_f₀, τs₀, rfl, hb, σs₀, hσ, hx⟩ := hrel.invert_back
      exact ⟨rfl, rfl, rfl, rfl, hb, σs₀, hσ, hx.suffixStep hs hD
        (latestFuture_bcWellFormed_and hws.1 hws.2)⟩
  | resLoan hv hw _ hs ih =>
      subst hv hw
      intro hws
      obtain ⟨c, ts₀, rfl, hx, hc⟩ := hrel.invert_back
      exact ⟨rfl, hx.suffixStep hs hD
        (latestFuture_bcWellFormed_and hws.2.2.2.2.1 hws.2.2.2.2.2),
        ih hc hws.1⟩
  | cyclicResLoan hv hw hs =>
      subst hv hw
      intro hws
      obtain ⟨c, ts₀, rfl, hx, hc⟩ := hrel.invert_back
      exact ⟨rfl, hx.suffixStep hs hD
        (latestFuture_bcWellFormed_and hws.2.1 hws.2.2), hc⟩
  | resBorrow hv hw hs =>
      subst hv hw
      intro hws
      obtain ⟨ts₀, rfl, σs, hσ, hx⟩ := hrel.invert_back
      exact ⟨rfl, σs, hσ, hx.suffixStep hs hD
        (latestFuture_bcWellFormed_and hws.2.1 hws.2.2.2.2.2)⟩
  | cyclicResBorrow hv hw hs =>
      subst hv hw
      intro hws
      obtain ⟨p₀, ts₀, rfl, hp, σs, hσ, hx⟩ := hrel.invert_back
      exact ⟨rfl, hp, σs, hσ, hx.suffixStep hs hD
        (latestFuture_bcWellFormed_and hws.2.2.2.2.1 hws.2.2.2.2.2)⟩
  | activatedResLoan hv hw hf =>
      subst hv hw
      intro hws
      have hwf := (BC.Value.WellFormed.resLoan_iff.mp hws.1).2.2.2.2.1
      obtain ⟨u₀, f₀, rfl, hf₀, hu⟩ := hrel.invert_back
      refine ⟨rfl, Or.inr ?_, hu⟩
      rcases hf₀ with rfl | hf₀
      · exact hf.le Δ.toBC hD hwf Γ ∅
      · exact (hf.le Δ.toBC hD hwf Γ ∅).trans hf₀
  | activatedResBorrow hv hw hp =>
      subst hv hw
      intro hws
      have hwp := (BC.Value.WellFormed.resBorrow_iff.mp hws.1).2.1
      obtain ⟨u₀, p₀, rfl, hp₀, hu⟩ := hrel.invert_back
      exact ⟨rfl, (hp.le Δ.toBC hD hwp Γ ∅).trans hp₀, hu⟩

/-- Realizing the target of a cyclic representation keeps its image facts. -/
theorem CyclicRepr.OrdinaryBases.realized {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {v s d : Value} (hb : CyclicRepr.OrdinaryBases D Δ Γ v s)
    (h : Value.Realized D Γ' s d) (hws : s.WeakWellFormed D Δ)
    (hD : D.WellFormed := by assumption) :
    CyclicRepr.OrdinaryBases D Δ Γ v d where
  cml hr := by
    obtain ⟨σ, σs, hs, hle⟩ := hb.cml hr
    obtain ⟨y, hy, hrel⟩ := h.read hs
    obtain ⟨σs', rfl, hstep⟩ := hrel.inv_cyclicMutLoan
    have hw := hws.read hs
    exact ⟨σ, σs', hy, (hstep.le Δ.toBC hD
      (latestFuture_bcWellFormed_and hw.1 hw.2) Γ ∅).trans hle⟩
  rb hr := by
    obtain ⟨ts', hs, hle⟩ := hb.rb hr
    obtain ⟨y, hy, hrel⟩ := h.read hs
    obtain ⟨ts'', rfl, hstep⟩ := hrel.inv_resBorrow
    have hw := hws.read hs
    exact ⟨ts'', hy, (hstep.le Δ.toBC hD
      (latestFuture_bcWellFormed_and hw.2.1 hw.2.2.2.2.2) Γ ∅).trans hle⟩
  crb hr := by
    obtain ⟨p', ts', hs, hle⟩ := hb.crb hr
    obtain ⟨y, hy, hrel⟩ := h.read hs
    obtain ⟨ts'', rfl, hstep⟩ := hrel.inv_cyclicResBorrow
    have hw := hws.read hs
    exact ⟨p', ts'', hy, (hstep.le Δ.toBC hD
      (latestFuture_bcWellFormed_and hw.2.2.2.2.1 hw.2.2.2.2.2) Γ ∅).trans hle⟩
  adt hr hd := by
    obtain ⟨x, hx, hrel⟩ := h.read_back hd
    exact (hrel.toBC_le Δ.toBC hD (hws.read hx).toBCWF Γ ∅).trans (hb.adt hr hx)

/-- **Realization oracle.** One function realizing, in the snapshot `s` of the `k`-th
    field of an exposed abstract ADT `T n αs τs` at index `A`, an erasure of its image
    towards the declared field type: it is always a realization of `s`, and its image
    lies below the field type at `∅` whenever `s` is well formed, exposed and typed at
    `A` against it. -/
theorem Value.exists_realize_oracle {D : BC.DeclCtx} (hD : D.WellFormed) (Δ : TyVarCtx)
    (Γ : LftCtx) :
    ∃ R : BC.LftSet → String → Nat → List (Option Lifetime) → List BC.Value → Nat → Value →
        Value,
      (∀ A T n αs τs k s, Value.Realized D Γ s (R A T n αs τs k s)) ∧
      ∀ A T T_d n αs τs k s φ, D.HasTypeDecl T T_d → (T_d.fieldTypes n αs τs)[k]? = some φ →
        s.WellFormed D Δ Γ A true → s.Exposed → BC.Subtype D Δ.toBC Γ A s.toBC φ →
        s.toBC.LCv [] → φ.LCv [] →
        BC.Subtype D Δ.toBC Γ ∅ (R A T n αs τs k s).toBC φ ∧
          (R A T n αs τs k s).WellFormed D Δ Γ A true := by
  classical
  have h : ∀ (A : BC.LftSet) (T : String) (n : Nat) (αs : List (Option Lifetime))
      (τs : List BC.Value) (k : Nat) (s : Value), ∃ d, Value.Realized D Γ s d ∧
        ∀ T_d φ, D.HasTypeDecl T T_d → (T_d.fieldTypes n αs τs)[k]? = some φ →
          s.WellFormed D Δ Γ A true → s.Exposed → BC.Subtype D Δ.toBC Γ A s.toBC φ →
          s.toBC.LCv [] → φ.LCv [] →
          BC.Subtype D Δ.toBC Γ ∅ d.toBC φ ∧ d.WellFormed D Δ Γ A true := by
    intro A T n αs τs k s
    by_cases hpre : ∃ T_d φ, D.HasTypeDecl T T_d ∧ (T_d.fieldTypes n αs τs)[k]? = some φ ∧
        s.WellFormed D Δ Γ A true ∧ s.Exposed ∧ BC.Subtype D Δ.toBC Γ A s.toBC φ ∧
        s.toBC.LCv [] ∧ φ.LCv []
    · obtain ⟨T_d, φ, hT, hφ, hs, hx, hle, hl₀, hl₁⟩ := hpre
      obtain ⟨e, he, hel⟩ := hle.erasure_pullback hD (hs.weak hD).toBCWF
        (fun a ha => Or.inl (BC.SnapErasure.subsumed_self a ha)) .refl
      obtain ⟨d, hr, hde, hdw⟩ := s.exists_realize hD hs hx BC.AlphaRetarget.same he
      refine ⟨d, hr, ?_⟩
      intro T_d' φ' hT' hφ' _ _ _ _ _
      have hTd : T_d' = T_d := Option.some.inj (hT'.symm.trans hT)
      subst hTd
      have hφe : φ' = φ := Option.some.inj (hφ'.symm.trans hφ)
      subst hφe
      exact ⟨hde.trans hel, hdw⟩
    · refine ⟨s, .refl rfl, ?_⟩
      intro T_d φ hT hφ hs hx hle hl₀ hl₁
      exact (hpre ⟨T_d, φ, hT, hφ, hs, hx, hle, hl₀, hl₁⟩).elim
  choose R hR using h
  exact ⟨R, fun A T n αs τs k s => (hR A T n αs τs k s).1,
    fun A T T_d n αs τs k s φ hT hφ hs hx hle hl₀ hl₁ =>
      (hR A T n αs τs k s).2 T_d φ hT hφ hs hx hle hl₀ hl₁⟩

/-! ### Local assembly of image facts and exposure -/

/-- The image facts of a cyclic representation follow from the facts at the root and
    the facts of the children. -/
theorem CyclicRepr.OrdinaryBases.of_childAt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v w : Value}
    (hcml : ∀ {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value}, v = .cyclicMutLoan vis ℓ Α_c α τ_f τs →
      ∃ σ σs, w = .cyclicMutLoan vis ℓ Α_c α σ σs ∧
        BC.Subtype D Δ.toBC Γ ∅ (latestFuture σ σs) (latestFuture τ_f τs))
    (hrb : ∀ {res : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {p : BC.Value}
      {ts : List BC.Value} {β₀ : Lifetime} {β : Option Lifetime} {f₀ f : BC.Value},
      v = .resBorrow res ℓ α₀ α p ts β₀ β f₀ f →
      ∃ ts', w = .resBorrow res ℓ α₀ α p ts' β₀ β f₀ f ∧
        BC.Subtype D Δ.toBC Γ ∅ (latestFuture p ts') (latestFuture p ts))
    (hcrb : ∀ {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {f₀ f p : BC.Value} {ts : List BC.Value}, v = .cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts →
      ∃ p' ts', w = .cyclicResBorrow ℓ Α_c β₀ β f₀ f p' ts' ∧
        BC.Subtype D Δ.toBC Γ ∅ (latestFuture p' ts') (latestFuture p ts))
    (hadt : ∀ {T : String} {n : Nat} {αs : Option (List (Option Lifetime))}
      {τs : List BC.Value} {cs : List Value}, v = .adt T n false αs τs cs →
      BC.Subtype D Δ.toBC Γ ∅ w.toBC (Value.adt T n false αs τs cs).toBC)
    (hchild : ∀ e c, v.childAt e = some c →
      ∃ d, w.childAt e = some d ∧ CyclicRepr.OrdinaryBases D Δ Γ c d) :
    CyclicRepr.OrdinaryBases D Δ Γ v w where
  cml := by
    intro P vis ℓ Α_c α τ_f τs hr
    cases P with
    | nil =>
        have he := hr.det (.base rfl rfl)
        obtain ⟨σ, σs, hw, hle⟩ := hcml he.symm
        exact ⟨σ, σs, hw ▸ .base rfl rfl, hle⟩
    | cons e P =>
        obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hr
        obtain ⟨d, hd, hb⟩ := hchild e c hc
        obtain ⟨σ, σs, hs, hle⟩ := hb.cml hr
        exact ⟨σ, σs, Read.cons_iff.mpr ⟨d, hd, hs⟩, hle⟩
  rb := by
    intro P res ℓ α₀ α p ts β₀ β f₀ f hr
    cases P with
    | nil =>
        have he := hr.det (.base rfl rfl)
        obtain ⟨ts', hw, hle⟩ := hrb he.symm
        exact ⟨ts', hw ▸ .base rfl rfl, hle⟩
    | cons e P =>
        obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hr
        obtain ⟨d, hd, hb⟩ := hchild e c hc
        obtain ⟨ts', hs, hle⟩ := hb.rb hr
        exact ⟨ts', Read.cons_iff.mpr ⟨d, hd, hs⟩, hle⟩
  crb := by
    intro P ℓ Α_c β₀ β f₀ f p ts hr
    cases P with
    | nil =>
        have he := hr.det (.base rfl rfl)
        obtain ⟨p', ts', hw, hle⟩ := hcrb he.symm
        exact ⟨p', ts', hw ▸ .base rfl rfl, hle⟩
    | cons e P =>
        obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hr
        obtain ⟨d, hd, hb⟩ := hchild e c hc
        obtain ⟨p', ts', hs, hle⟩ := hb.crb hr
        exact ⟨p', ts', Read.cons_iff.mpr ⟨d, hd, hs⟩, hle⟩
  adt := by
    intro P T n αs τs cs d hr hd
    cases P with
    | nil =>
        have he := hr.det (.base rfl rfl)
        have hw := hd.det (.base rfl rfl)
        subst hw
        exact hadt he.symm
    | cons e P =>
        obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hr
        obtain ⟨d', hd', hrd⟩ := Read.cons_iff.mp hd
        obtain ⟨d, hdc, hb⟩ := hchild e c hc
        rw [hdc] at hd'
        cases hd'
        exact hb.adt hr hrd

/-- Exposure follows from the root and the children. -/
theorem Value.Exposed.of_childAt {v : Value}
    (hroot : ∀ {T : String} {n : Nat} {cons : Bool} {αs : Option (List (Option Lifetime))}
      {τs : List BC.Value} {vs : List Value}, v = .adt T n cons αs τs vs → cons = true)
    (hchild : ∀ e c, v.childAt e = some c → c.Exposed) : v.Exposed := by
  cases v with
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
      simp only [Value.Exposed]
  | var x c => exact hchild .var c rfl
  | box c => exact hchild .deref c rfl
  | mutBorrow ℓ α₀ α τ_0 τ c => exact hchild .deref c rfl
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c => exact hchild .cycle c rfl
  | virtualMutLoan α₀ α c τ_f τs => exact hchild .loan c rfl
  | fakeMutLoan α c => exact hchild .loan c rfl
  | shrLoan vis ℓ α c => exact hchild .loan c rfl
  | resLoan res ℓ α₀ α p c vis β₀ β f ts => exact hchild .loan c rfl
  | activatedResLoan α p c β f u => exact hchild .loan u rfl
  | activatedResBorrow α p β f u => exact hchild .loan u rfl
  | cyclicResLoan vis ℓ Α_c β₀ β f ts c => exact hchild .loan c rfl
  | ifThenElse s b c τ_i_0 τ => exact hchild .ifThenElse c rfl
  | deadMutBorrow | deadShrBorrow =>
      simp only [Value.Exposed]
  | bot o τ =>
      cases o with
      | none => simp only [Value.Exposed]
      | some c => exact hchild .bot c rfl
  | tuple vs =>
      exact Values.Exposed.of_get fun i hi =>
        hchild (.field i) vs[i] (by simp only [Value.childAt, List.getElem?_eq_getElem hi])
  | adt T n cons αs τs vs =>
      exact ⟨hroot rfl, Values.Exposed.of_get fun i hi =>
        hchild (.field i) vs[i] (by simp only [Value.childAt, List.getElem?_eq_getElem hi])⟩

/-- A child is smaller than its parent. -/
theorem Value.sizeOf_childAt {v c : Value} {e : PathElem} (h : v.childAt e = some c) :
    sizeOf c < sizeOf v := by
  cases v with
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | var x u =>
      cases e with
      | var =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          simp only [Value.var.sizeOf_spec]
          omega
      | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | box u =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          simp only [Value.box.sizeOf_spec]
          omega
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | mutBorrow ℓ α₀ α τ_0 τ u =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          simp only [Value.mutBorrow.sizeOf_spec]
          omega
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c u =>
      cases e with
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          simp only [Value.cyclicMutBorrow.sizeOf_spec]
          omega
      | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at h
  | virtualMutLoan α₀ α u τ_f τs =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          simp only [Value.virtualMutLoan.sizeOf_spec]
          omega
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | fakeMutLoan α u =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          simp only [Value.fakeMutLoan.sizeOf_spec]
          omega
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | shrLoan vis ℓ α u =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          simp only [Value.shrLoan.sizeOf_spec]
          omega
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | resLoan res ℓ α₀ α p u vis β₀ β f ts =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          simp only [Value.resLoan.sizeOf_spec]
          omega
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | activatedResLoan α p c₀ β f u =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          simp only [Value.activatedResLoan.sizeOf_spec]
          omega
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | activatedResBorrow α p β f u =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          simp only [Value.activatedResBorrow.sizeOf_spec]
          omega
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | cyclicResLoan vis ℓ Α_c β₀ β f ts u =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          simp only [Value.cyclicResLoan.sizeOf_spec]
          omega
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | ifThenElse σ b u τ_i_0 τ =>
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          simp only [Value.ifThenElse.sizeOf_spec]
          omega
      | var | deref | loan | cycle | bot | field => simp [Value.childAt] at h
  | deadMutBorrow | deadShrBorrow =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | bot o τ =>
      cases e with
      | bot =>
          cases o with
          | none => simp [Value.childAt] at h
          | some u =>
              simp only [Value.childAt, Option.some.injEq] at h
              subst h
              simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
              omega
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h
  | tuple vs | adt _ _ _ _ _ vs =>
      cases e with
      | field i =>
          simp only [Value.childAt] at h
          have hm := List.sizeOf_lt_of_mem (List.mem_of_getElem? h)
          simp only [Value.tuple.sizeOf_spec, Value.adt.sizeOf_spec]
          omega
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at h

/-! ### Chains of realizations -/

/-- A chain of realization steps. -/
abbrev Value.RealizedStar (D : BC.DeclCtx) (Γ : LftCtx) : Value → Value → Prop :=
  Relation.ReflTransGen (Value.Realized D Γ)

/-- A realization step keeps the `callable` part of the well-formedness of the image:
    it only erases annotations and extends view sequences by erasures. -/
theorem Value.Realized.toBC_CS {D : BC.DeclCtx} {Γ : LftCtx} {s d : Value}
    (h : Value.Realized D Γ s d) {Δ : BC.TyVarCtx} (hD : D.WellFormed) :
    s.toBC.WellFormed D Δ → d.toBC.WellFormedCS D Δ := by
  induction h with
  | refl he =>
      subst he
      exact fun hwS => hwS.toCS
  | @tuple v w vs ws hv hw hlen _ ih =>
      subst hv hw
      intro hwS
      simp only [Value.toBC] at hwS ⊢
      refine BC.Value.WellFormedCS.tuple_iff.mpr fun τ hτ => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hτ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      have hi' : i < vs.length := by omega
      exact ih i hi' (BC.Value.WellFormed.tuple_iff.mp hwS _
        (List.mem_map_of_mem (List.getElem_mem hi')))
  | box hv hw _ ih =>
      subst hv hw
      intro hwS
      simp only [Value.toBC] at hwS ⊢
      exact BC.Value.WellFormedCS.box_iff.mpr (ih (BC.Value.WellFormed.box_iff.mp hwS))
  | fakeMutLoan hv hw _ ih =>
      subst hv hw
      intro hwS
      simp only [Value.toBC] at hwS ⊢
      exact BC.Value.WellFormedCS.mutLoan_iff.mpr (ih (BC.Value.WellFormed.mutLoan_iff.mp hwS).1)
  | mutBorrow hv hw _ ih =>
      subst hv hw
      intro hwS
      simp only [Value.toBC] at hwS ⊢
      have h := BC.Value.WellFormed.mutBorrow_iff.mp hwS
      exact BC.Value.WellFormedCS.mutBorrow_iff.mpr ⟨h.2.1.toCS, ih h.2.2.1⟩
  | @shrLoan v w c c' vis vis' ℓ α hv hw hvis _ ih =>
      subst hv hw
      intro hwS
      have hc : c.toBC.WellFormed D Δ := by
        cases vis with
        | false => simpa only [Value.toBC] using hwS
        | true =>
            simp only [Value.toBC] at hwS
            exact (BC.Value.WellFormed.shrLoan_iff.mp hwS).1
      cases vis' with
      | false => simpa only [Value.toBC] using ih hc
      | true =>
          simp only [Value.toBC]
          exact BC.Value.WellFormedCS.shrLoan_iff.mpr (ih hc)
  | @adt v w T n cons αs τs vs ws hv hw hlen _ ih =>
      subst hv hw
      intro hwS
      cases cons with
      | true =>
          simp only [Value.toBC] at hwS ⊢
          have h := BC.Value.WellFormed.cons_iff.mp hwS
          refine BC.Value.WellFormedCS.cons_iff.mpr ⟨fun τ hτ => (h.1 τ hτ).toCS, fun τ hτ => ?_⟩
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hτ
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
          have hi' : i < vs.length := by omega
          exact ih i hi' (h.2.2 _ (List.mem_map_of_mem (List.getElem_mem hi')))
      | false =>
          cases αs with
          | none => simpa only [Value.toBC] using hwS.toCS
          | some αs => simpa only [Value.toBC] using hwS.toCS
  | @ifThenElse v w c c' s b τ_i_0 τ τ' hv hw _ hτ ih =>
      subst hv hw
      intro hwS
      cases b with
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte] at hwS ⊢
          have h := BC.Value.WellFormed.ifThenElse_iff.mp hwS
          exact BC.Value.WellFormedCS.ifThenElse_iff.mpr
            ⟨(hτ.wellFormed hD h.2.1).toCS, ih h.2.2⟩
      | true =>
          simp only [Value.toBC, ↓reduceIte] at hwS ⊢
          have h := BC.Value.WellFormed.ifThenElse_iff.mp hwS
          exact BC.Value.WellFormedCS.ifThenElse_iff.mpr
            ⟨ih h.2.1, (hτ.wellFormed hD h.2.2).toCS⟩
  | @mutLoan v w vis ℓ α₀ α τ_f τs τs' hv hw hs =>
      subst hv hw
      intro hwS
      cases vis with
      | false =>
          simp only [Value.toBC] at hwS ⊢
          exact (hs.wellFormed hD hwS).toCS
      | true =>
          simp only [Value.toBC] at hwS ⊢
          exact BC.Value.WellFormedCS.mutLoan_iff.mpr
            (hs.wellFormed hD (BC.Value.WellFormed.mutLoan_iff.mp hwS).1).toCS
  | virtualMutLoan hv hw hs =>
      subst hv hw
      intro hwS
      simp only [Value.toBC] at hwS ⊢
      exact BC.Value.WellFormedCS.mutLoan_iff.mpr
        (hs.wellFormed hD (BC.Value.WellFormed.mutLoan_iff.mp hwS).1).toCS
  | @cyclicMutLoan v w vis ℓ Α_c α τ_f τs τs' hv hw hs =>
      subst hv hw
      intro hwS
      cases vis with
      | false =>
          simp only [Value.toBC] at hwS ⊢
          exact (hs.wellFormed hD hwS).toCS
      | true =>
          simp only [Value.toBC] at hwS ⊢
          exact BC.Value.WellFormedCS.mutLoan_iff.mpr
            (hs.wellFormed hD (BC.Value.WellFormed.mutLoan_iff.mp hwS).1).toCS
  | @resLoan v w c c' res vis ℓ α₀ β₀ α β p f ts ts' hv hw _ hs ih =>
      subst hv hw
      intro hwS
      cases res with
      | false =>
          cases vis with
          | false =>
              simp only [Value.toBC] at hwS ⊢
              exact (hs.wellFormed hD hwS).toCS
          | true =>
              simp only [Value.toBC] at hwS ⊢
              exact BC.Value.WellFormedCS.mutLoan_iff.mpr
                (hs.wellFormed hD (BC.Value.WellFormed.mutLoan_iff.mp hwS).1).toCS
      | true =>
          simp only [Value.toBC] at hwS ⊢
          have h := BC.Value.WellFormed.resLoan_iff.mp hwS
          exact BC.Value.WellFormedCS.resLoan_iff.mpr
            ⟨h.2.2.1.toCS, ih h.2.2.2.1, (hs.wellFormed hD h.2.2.2.2.1).toCS⟩
  | @cyclicResLoan v w c vis ℓ Α_c β₀ β f ts ts' hv hw hs =>
      subst hv hw
      intro hwS
      cases vis with
      | false =>
          simp only [Value.toBC] at hwS ⊢
          exact (hs.wellFormed hD hwS).toCS
      | true =>
          simp only [Value.toBC] at hwS ⊢
          exact BC.Value.WellFormedCS.mutLoan_iff.mpr
            (hs.wellFormed hD (BC.Value.WellFormed.mutLoan_iff.mp hwS).1).toCS
  | @resBorrow v w res ℓ α₀ α β₀ β p f₀ f ts ts' hv hw hs =>
      subst hv hw
      intro hwS
      cases res with
      | false =>
          simp only [Value.toBC] at hwS ⊢
          have h := BC.Value.WellFormed.mutBorrow_iff.mp hwS
          exact BC.Value.WellFormedCS.mutBorrow_iff.mpr
            ⟨h.2.1.toCS, (hs.wellFormed hD h.2.2.1).toCS⟩
      | true =>
          simp only [Value.toBC] at hwS ⊢
          have h := BC.Value.WellFormed.resBorrow_iff.mp hwS
          exact BC.Value.WellFormedCS.resBorrow_iff.mpr
            ⟨(hs.wellFormed hD h.2.1).toCS, h.2.2.1.toCS⟩
  | cyclicResBorrow hv hw hs =>
      subst hv hw
      intro hwS
      simp only [Value.toBC] at hwS ⊢
      have h := BC.Value.WellFormed.mutBorrow_iff.mp hwS
      exact BC.Value.WellFormedCS.mutBorrow_iff.mpr
        ⟨h.2.1.toCS, (hs.wellFormed hD h.2.2.1).toCS⟩
  | activatedResLoan hv hw hf =>
      subst hv hw
      intro hwS
      simp only [Value.toBC] at hwS ⊢
      have h := BC.Value.WellFormed.resLoan_iff.mp hwS
      exact BC.Value.WellFormedCS.resLoan_iff.mpr
        ⟨h.2.2.1.toCS, h.2.2.2.1.toCS, (hf.wellFormed hD h.2.2.2.2.1).toCS⟩
  | activatedResBorrow hv hw hp =>
      subst hv hw
      intro hwS
      simp only [Value.toBC] at hwS ⊢
      have h := BC.Value.WellFormed.resBorrow_iff.mp hwS
      exact BC.Value.WellFormedCS.resBorrow_iff.mpr
        ⟨(hp.wellFormed hD h.2.1).toCS, h.2.2.1.toCS⟩

/-- A realization step keeps the image well formed. -/
theorem Value.Realized.toBC_wellFormed {D : BC.DeclCtx} {Γ : LftCtx} {s d : Value}
    (h : Value.Realized D Γ s d) {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    (hwS : s.toBC.WellFormed D Δ) : d.toBC.WellFormed D Δ :=
  (h.toBC_le Δ hD hwS Γ ∅).wf_bwd hD hwS (h.toBC_CS hD hwS)

theorem Value.RealizedStar.toBC_wellFormed {D : BC.DeclCtx} {Γ : LftCtx} {s d : Value}
    (h : Value.RealizedStar D Γ s d) {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    (hwS : s.toBC.WellFormed D Δ) : d.toBC.WellFormed D Δ := by
  induction h with
  | refl => exact hwS
  | tail _ hstep ih => exact hstep.toBC_wellFormed hD ih

theorem Value.RealizedStar.toBC_le {D : BC.DeclCtx} {Γ : LftCtx} {s d : Value}
    (h : Value.RealizedStar D Γ s d) (Δ : BC.TyVarCtx) (hD : D.WellFormed)
    (hwS : s.toBC.WellFormed D Δ) (Γ' : LftCtx) (G : BC.LftSet) :
    BC.Subtype D Δ Γ' G d.toBC s.toBC := by
  induction h with
  | refl => exact .refl rfl
  | tail hpre hstep ih =>
      exact (hstep.toBC_le Δ hD (Value.RealizedStar.toBC_wellFormed hpre hD hwS) Γ' G).trans ih

theorem Value.RealizedStar.toBC_shared {D : BC.DeclCtx} {Γ : LftCtx} {s d : Value}
    (h : Value.RealizedStar D Γ s d) (Δ : BC.TyVarCtx) (hD : D.WellFormed)
    (hwS : s.toBC.WellFormed D Δ) (Γ' : LftCtx) :
    BC.SharedSubtype D Δ Γ' d.toBC s.toBC := by
  induction h with
  | refl => exact .refl rfl
  | tail hpre hstep ih =>
      exact .transRule
        (hstep.toBC_shared Δ hD (Value.RealizedStar.toBC_wellFormed hpre hD hwS) Γ') ih

theorem Value.Realized.inv_cyclicMutBorrow {D : BC.DeclCtx} {Γ : LftCtx} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {c y : Value}
    (h : Value.Realized D Γ (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c) y) :
    y = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c := by
  cases h with
  | refl he => exact he
  | tuple hv | box hv | fakeMutLoan hv | mutBorrow hv | shrLoan hv | adt hv | ifThenElse hv
  | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv | resLoan hv | cyclicResLoan hv
  | resBorrow hv | cyclicResBorrow hv | activatedResLoan hv | activatedResBorrow hv => cases hv

theorem Value.Realized.inv_cyclicResLoan {D : BC.DeclCtx} {Γ : LftCtx} {vis : Bool}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {f : BC.Value} {ts : List BC.Value}
    {c y : Value} (h : Value.Realized D Γ (.cyclicResLoan vis ℓ Α_c β₀ β f ts c) y) :
    ∃ ts', y = .cyclicResLoan vis ℓ Α_c β₀ β f ts' c ∧ SuffixStep D Γ f ts ts' := by
  cases h with
  | refl he => exact ⟨ts, he, .refl⟩
  | cyclicResLoan hv hw hs =>
      cases hv
      exact ⟨_, hw, hs⟩
  | tuple hv | box hv | fakeMutLoan hv | mutBorrow hv | shrLoan hv | adt hv | ifThenElse hv
  | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv | resLoan hv | resBorrow hv
  | cyclicResBorrow hv | activatedResLoan hv | activatedResBorrow hv => cases hv

theorem Value.RealizedStar.inv_cyclicMutBorrow {D : BC.DeclCtx} {Γ : LftCtx} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {c y : Value}
    (h : Value.RealizedStar D Γ (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c) y) :
    y = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
      subst ih
      exact hstep.inv_cyclicMutBorrow

theorem Value.RealizedStar.inv_cyclicMutLoan {D : BC.DeclCtx} {Γ : LftCtx} {vis : Bool}
    {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value} {y : Value}
    (h : Value.RealizedStar D Γ (.cyclicMutLoan vis ℓ Α_c α τ_f τs) y) :
    ∃ τs', y = .cyclicMutLoan vis ℓ Α_c α τ_f τs' ∧ ∃ xs, τs' = τs ++ xs ∧
      ∀ (Δ : BC.TyVarCtx), D.WellFormed → (latestFuture τ_f τs).WellFormed D Δ →
        (latestFuture τ_f τs').WellFormed D Δ ∧ ∀ (Γ' : LftCtx) (G : BC.LftSet),
          BC.Subtype D Δ Γ' G (latestFuture τ_f τs') (latestFuture τ_f τs) := by
  induction h with
  | refl => exact ⟨τs, rfl, [], by simp, fun _ _ hw => ⟨hw, fun _ _ => .refl rfl⟩⟩
  | tail _ hstep ih =>
      obtain ⟨τs', rfl, xs, rfl, hle⟩ := ih
      obtain ⟨τs'', rfl, hs⟩ := hstep.inv_cyclicMutLoan
      rcases hs with rfl | ⟨e, rfl, he⟩
      · exact ⟨_, rfl, xs, rfl, hle⟩
      · refine ⟨_, rfl, xs ++ [e], by simp, fun Δ hD hw => ?_⟩
        obtain ⟨hw', hle'⟩ := hle Δ hD hw
        rw [latestFuture_append_one]
        exact ⟨he.wellFormed hD hw', fun Γ' G => (he.le Δ hD hw' Γ' G).trans (hle' Γ' G)⟩

theorem Value.RealizedStar.inv_cyclicResLoan {D : BC.DeclCtx} {Γ : LftCtx} {vis : Bool}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {f : BC.Value} {ts : List BC.Value}
    {c y : Value} (h : Value.RealizedStar D Γ (.cyclicResLoan vis ℓ Α_c β₀ β f ts c) y) :
    ∃ ts', y = .cyclicResLoan vis ℓ Α_c β₀ β f ts' c := by
  induction h with
  | refl => exact ⟨ts, rfl⟩
  | tail _ hstep ih =>
      obtain ⟨ts', rfl⟩ := ih
      obtain ⟨ts'', rfl, -⟩ := hstep.inv_cyclicResLoan
      exact ⟨ts'', rfl⟩

theorem Value.RealizedStar.inv_cyclicResBorrow {D : BC.DeclCtx} {Γ : LftCtx} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime} {f₀ f p : BC.Value}
    {ts : List BC.Value} {y : Value}
    (h : Value.RealizedStar D Γ (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) y) :
    ∃ ts', y = .cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts' ∧
      ∀ (Δ : BC.TyVarCtx), D.WellFormed → (latestFuture p ts).WellFormed D Δ →
        (latestFuture p ts').WellFormed D Δ ∧ ∀ (Γ' : LftCtx) (G : BC.LftSet),
          BC.Subtype D Δ Γ' G (latestFuture p ts') (latestFuture p ts) := by
  induction h with
  | refl => exact ⟨ts, rfl, fun _ _ hw => ⟨hw, fun _ _ => .refl rfl⟩⟩
  | tail _ hstep ih =>
      obtain ⟨ts', rfl, hle⟩ := ih
      obtain ⟨ts'', rfl, hs⟩ := hstep.inv_cyclicResBorrow
      refine ⟨ts'', rfl, fun Δ hD hw => ?_⟩
      obtain ⟨hw', hle'⟩ := hle Δ hD hw
      exact ⟨hs.wellFormed hD hw', fun Γ' G => (hs.le Δ hD hw' Γ' G).trans (hle' Γ' G)⟩

theorem Value.RealizedStar.inv_resBorrow {D : BC.DeclCtx} {Γ : LftCtx} {res : Bool}
    {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β : Option Lifetime} {p f₀ f : BC.Value}
    {ts : List BC.Value} {y : Value}
    (h : Value.RealizedStar D Γ (.resBorrow res ℓ α₀ α p ts β₀ β f₀ f) y) :
    ∃ ts', y = .resBorrow res ℓ α₀ α p ts' β₀ β f₀ f ∧
      ∀ (Δ : BC.TyVarCtx), D.WellFormed → (latestFuture p ts).WellFormed D Δ →
        (latestFuture p ts').WellFormed D Δ ∧ ∀ (Γ' : LftCtx) (G : BC.LftSet),
          BC.Subtype D Δ Γ' G (latestFuture p ts') (latestFuture p ts) := by
  induction h with
  | refl => exact ⟨ts, rfl, fun _ _ hw => ⟨hw, fun _ _ => .refl rfl⟩⟩
  | tail _ hstep ih =>
      obtain ⟨ts', rfl, hle⟩ := ih
      obtain ⟨ts'', rfl, hs⟩ := hstep.inv_resBorrow
      refine ⟨ts'', rfl, fun Δ hD hw => ?_⟩
      obtain ⟨hw', hle'⟩ := hle Δ hD hw
      exact ⟨hs.wellFormed hD hw', fun Γ' G => (hs.le Δ hD hw' Γ' G).trans (hle' Γ' G)⟩

theorem Value.Realized.inv_var {D : BC.DeclCtx} {Γ : BC.LftCtx} {x : String} {c y : Value}
    (h : Value.Realized D Γ (.var x c) y) : y = .var x c := by
  cases h with
  | refl he => exact he
  | tuple hv | box hv | fakeMutLoan hv | mutBorrow hv | shrLoan hv | adt hv | ifThenElse hv
  | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv | resLoan hv | cyclicResLoan hv
  | resBorrow hv | cyclicResBorrow hv | activatedResLoan hv | activatedResBorrow hv => cases hv

theorem Value.RealizedStar.inv_var {D : BC.DeclCtx} {Γ : BC.LftCtx} {x : String}
    {c y : Value} (h : Value.RealizedStar D Γ (.var x c) y) : y = .var x c := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
      subst ih
      exact hstep.inv_var

theorem Value.Realized.inv_activatedResLoan {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {α β : Option Lifetime} {p c f : BC.Value} {u y : Value}
    (h : Value.Realized D Γ (.activatedResLoan α p c β f u) y) :
    ∃ f', y = .activatedResLoan α p c β f' u ∧ AnnotStep D Γ f f' := by
  cases h with
  | refl he => exact ⟨f, he, .refl⟩
  | activatedResLoan hv hw hs =>
      cases hv
      exact ⟨_, hw, hs⟩
  | tuple hv | box hv | fakeMutLoan hv | mutBorrow hv | shrLoan hv | adt hv | ifThenElse hv
  | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv | resLoan hv | cyclicResLoan hv
  | resBorrow hv | cyclicResBorrow hv | activatedResBorrow hv => cases hv

/-- A chain of realizations of an activated reserved loan only changes its future, by
    a shared-decreasing chain of erasures. -/
theorem Value.RealizedStar.inv_activatedResLoan {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {α β : Option Lifetime} {p c f : BC.Value} {u y : Value}
    (h : Value.RealizedStar D Γ (.activatedResLoan α p c β f u) y) :
    ∃ f', y = .activatedResLoan α p c β f' u ∧
      ∀ (Δ : BC.TyVarCtx), D.WellFormed → f.WellFormed D Δ →
        f'.WellFormed D Δ ∧ ∀ Γ' : BC.LftCtx, BC.SharedSubtype D Δ Γ' f' f := by
  induction h with
  | refl => exact ⟨f, rfl, fun _ _ hw => ⟨hw, fun _ => .refl rfl⟩⟩
  | tail _ hstep ih =>
      obtain ⟨f', rfl, hle⟩ := ih
      obtain ⟨f'', rfl, hs⟩ := hstep.inv_activatedResLoan
      refine ⟨f'', rfl, fun Δ hD hw => ?_⟩
      obtain ⟨hw', hle'⟩ := hle Δ hD hw
      exact ⟨hs.wellFormed hD hw', fun Γ' => .transRule (hs.shared Δ hD hw' Γ') (hle' Γ')⟩

theorem Value.Realized.inv_deadMutBorrow {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value}
    {y : Value} (h : Value.Realized D Γ (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c) y) :
    y = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c := by
  cases h with
  | refl he => exact he
  | tuple hv | box hv | fakeMutLoan hv | mutBorrow hv | shrLoan hv | adt hv
  | ifThenElse hv | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv
  | resLoan hv | cyclicResLoan hv | resBorrow hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv => cases hv

theorem Value.RealizedStar.inv_deadMutBorrow {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value}
    {y : Value} (h : Value.RealizedStar D Γ (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c) y) :
    y = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
      subst ih
      exact hstep.inv_deadMutBorrow

theorem Value.Realized.inv_deadShrBorrow {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {τ₀ τ : BC.Value}
    {y : Value} (h : Value.Realized D Γ (.deadShrBorrow α τ₀ τ) y) :
    y = .deadShrBorrow α τ₀ τ := by
  cases h with
  | refl he => exact he
  | tuple hv | box hv | fakeMutLoan hv | mutBorrow hv | shrLoan hv | adt hv
  | ifThenElse hv | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv
  | resLoan hv | cyclicResLoan hv | resBorrow hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv => cases hv

theorem Value.RealizedStar.inv_deadShrBorrow {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {τ₀ τ : BC.Value}
    {y : Value} (h : Value.RealizedStar D Γ (.deadShrBorrow α τ₀ τ) y) :
    y = .deadShrBorrow α τ₀ τ := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
      subst ih
      exact hstep.inv_deadShrBorrow

theorem Value.Realized.inv_bot {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {o : Option Value} {τ : BC.Value}
    {y : Value} (h : Value.Realized D Γ (.bot o τ) y) :
    y = .bot o τ := by
  cases h with
  | refl he => exact he
  | tuple hv | box hv | fakeMutLoan hv | mutBorrow hv | shrLoan hv | adt hv
  | ifThenElse hv | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv
  | resLoan hv | cyclicResLoan hv | resBorrow hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv => cases hv

theorem Value.RealizedStar.inv_bot {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {o : Option Value} {τ : BC.Value}
    {y : Value} (h : Value.RealizedStar D Γ (.bot o τ) y) :
    y = .bot o τ := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
      subst ih
      exact hstep.inv_bot

theorem Value.Realized.inv_shrLoan {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {c : Value}
    {y : Value} (h : Value.Realized D Γ (.shrLoan vis ℓ α c) y) :
    ∃ vis' c', y = .shrLoan vis' ℓ α c' ∧ (vis' = vis ∨ vis' = false) := by
  cases h with
  | refl he => exact ⟨vis, c, he, .inl rfl⟩
  | shrLoan hv hw hvis _ =>
      cases hv
      exact ⟨_, _, hw, hvis⟩
  | tuple hv | box hv | fakeMutLoan hv | mutBorrow hv | adt hv | ifThenElse hv
  | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv | resLoan hv
  | cyclicResLoan hv | resBorrow hv | cyclicResBorrow hv | activatedResLoan hv
  | activatedResBorrow hv => cases hv

theorem Value.RealizedStar.inv_shrLoan {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {c : Value}
    {y : Value} (h : Value.RealizedStar D Γ (.shrLoan vis ℓ α c) y) :
    ∃ vis' c', y = .shrLoan vis' ℓ α c' ∧ (vis' = vis ∨ vis' = false) := by
  induction h with
  | refl => exact ⟨vis, c, rfl, .inl rfl⟩
  | tail _ hstep ih =>
      obtain ⟨vis₁, c₁, rfl, hv₁⟩ := ih
      obtain ⟨vis₂, c₂, rfl, hv₂⟩ := hstep.inv_shrLoan
      refine ⟨vis₂, c₂, rfl, ?_⟩
      rcases hv₂ with rfl | rfl
      · exact hv₁
      · exact .inr rfl

theorem Value.Realized.inv_fakeMutLoan {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {c : Value}
    {y : Value} (h : Value.Realized D Γ (.fakeMutLoan α c) y) :
    ∃ c', y = .fakeMutLoan α c' := by
  cases h with
  | refl he => exact ⟨c, he⟩
  | fakeMutLoan hv hw _ =>
      cases hv
      exact ⟨_, hw⟩
  | tuple hv | box hv | mutBorrow hv | shrLoan hv | adt hv | ifThenElse hv
  | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv | resLoan hv
  | cyclicResLoan hv | resBorrow hv | cyclicResBorrow hv | activatedResLoan hv
  | activatedResBorrow hv => cases hv

theorem Value.RealizedStar.inv_fakeMutLoan {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {c : Value}
    {y : Value} (h : Value.RealizedStar D Γ (.fakeMutLoan α c) y) :
    ∃ c', y = .fakeMutLoan α c' := by
  induction h with
  | refl => exact ⟨c, rfl⟩
  | tail _ hstep ih =>
      obtain ⟨x0, rfl⟩ := ih
      obtain ⟨y0, rfl⟩ := hstep.inv_fakeMutLoan
      exact ⟨y0, rfl⟩

theorem Value.Realized.inv_virtualMutLoan {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {α₀ α : Lifetime} {c : Value} {τ_f : BC.Value} {τs : List BC.Value}
    {y : Value} (h : Value.Realized D Γ (.virtualMutLoan α₀ α c τ_f τs) y) :
    ∃ c' τs', y = .virtualMutLoan α₀ α c' τ_f τs' := by
  cases h with
  | refl he => exact ⟨c, τs, he⟩
  | virtualMutLoan hv hw _ =>
      cases hv
      exact ⟨_, _, hw⟩
  | tuple hv | box hv | fakeMutLoan hv | mutBorrow hv | shrLoan hv | adt hv
  | ifThenElse hv | mutLoan hv | cyclicMutLoan hv | resLoan hv
  | cyclicResLoan hv | resBorrow hv | cyclicResBorrow hv | activatedResLoan hv
  | activatedResBorrow hv => cases hv

theorem Value.RealizedStar.inv_virtualMutLoan {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {α₀ α : Lifetime} {c : Value} {τ_f : BC.Value} {τs : List BC.Value}
    {y : Value} (h : Value.RealizedStar D Γ (.virtualMutLoan α₀ α c τ_f τs) y) :
    ∃ c' τs', y = .virtualMutLoan α₀ α c' τ_f τs' := by
  induction h with
  | refl => exact ⟨c, τs, rfl⟩
  | tail _ hstep ih =>
      obtain ⟨x0, x1, rfl⟩ := ih
      obtain ⟨y0, y1, rfl⟩ := hstep.inv_virtualMutLoan
      exact ⟨y0, y1, rfl⟩

theorem Value.Realized.inv_activatedResBorrow {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {α β : Option Lifetime} {p f : BC.Value} {c : Value}
    {y : Value} (h : Value.Realized D Γ (.activatedResBorrow α p β f c) y) :
    ∃ p' c', y = .activatedResBorrow α p' β f c' := by
  cases h with
  | refl he => exact ⟨p, c, he⟩
  | activatedResBorrow hv hw _ =>
      cases hv
      exact ⟨_, _, hw⟩
  | tuple hv | box hv | fakeMutLoan hv | mutBorrow hv | shrLoan hv | adt hv
  | ifThenElse hv | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv
  | resLoan hv | cyclicResLoan hv | resBorrow hv | cyclicResBorrow hv
  | activatedResLoan hv => cases hv

theorem Value.RealizedStar.inv_activatedResBorrow {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {α β : Option Lifetime} {p f : BC.Value} {c : Value}
    {y : Value} (h : Value.RealizedStar D Γ (.activatedResBorrow α p β f c) y) :
    ∃ p' c', y = .activatedResBorrow α p' β f c' := by
  induction h with
  | refl => exact ⟨p, c, rfl⟩
  | tail _ hstep ih =>
      obtain ⟨x0, x1, rfl⟩ := ih
      obtain ⟨y0, y1, rfl⟩ := hstep.inv_activatedResBorrow
      exact ⟨y0, y1, rfl⟩

theorem Value.RealizedStar.inv_cyclicMutLoan_shared {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value} {y : Value}
    (h : Value.RealizedStar D Γ (.cyclicMutLoan vis ℓ Α_c α τ_f τs) y) :
    ∃ xs, y = .cyclicMutLoan vis ℓ Α_c α τ_f (τs ++ xs) ∧
      ∀ (Δ : BC.TyVarCtx), D.WellFormed → (latestFuture τ_f τs).WellFormed D Δ →
        (latestFuture τ_f (τs ++ xs)).WellFormed D Δ ∧ ∀ Γ' : BC.LftCtx,
          BC.SharedSubtype D Δ Γ' (latestFuture τ_f (τs ++ xs)) (latestFuture τ_f τs) := by
  induction h with
  | refl =>
      exact ⟨[], by simp, fun _ _ hw =>
        ⟨by simpa using hw, fun _ => by simpa using BC.SubtypeM.refl rfl⟩⟩
  | tail _ hstep ih =>
      obtain ⟨xs, rfl, hle⟩ := ih
      obtain ⟨τs'', rfl, hs⟩ := hstep.inv_cyclicMutLoan
      rcases hs with rfl | ⟨e, rfl, he⟩
      · exact ⟨xs, rfl, hle⟩
      · refine ⟨xs ++ [e], by simp, fun Δ hD hw => ?_⟩
        obtain ⟨hw', hle'⟩ := hle Δ hD hw
        rw [← List.append_assoc, latestFuture_append_one]
        exact ⟨he.wellFormed hD hw', fun Γ' => .transRule (he.shared Δ hD hw' Γ') (hle' Γ')⟩

end BorrowCheck.LLBCA

end
