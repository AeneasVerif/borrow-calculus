module

public import BorrowCheck.LLBCA.Proofs.Sim.Paths.PlacePrefixComparison
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SelectedCycles
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.E2Core
public import BorrowCheck.LLBCA.Proofs.Sim.Move.Moveable

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # Mutable place results are prefixes of the ADT-valued one (W-ACC, round 14)

`reports/bc3-w2-r14.md` Checkpoint 3. Place evaluation may stop at a transparent wrapper or enter
it (`PlaceEval.prefix_compare`); a mutable place never crosses a cyclic mutable loan
(`Place.mutable_no_cycle`), so every result of a mutable place is a path prefix of a result
reading a constructor ADT (`Place.prefix_agree`). Proof-only. -/

/-- A zero-projection evaluation whose endpoint has no `cycle` element extends its start path:
    with no projection left, only the transparent steps apply, and the cyclic mutable loan's jump
    records a `cycle` element. -/
theorem PlaceEval.empty_prefix {Γ : BC.LftCtx} {Ω : Env} {π π' : Path} {v w : Value} {P : Projs}
    {k : Capa} (hp : PlaceEval Γ Ω π v P k w π') (hP : P = [])
    (hc : PathElem.cycle ∉ π'.projs) : π.pos = π'.pos ∧ π.projs <+: π'.projs := by
  induction hp with
  | base _ _ => exact ⟨rfl, List.prefix_refl _⟩
  | ifThenElse _ _ ih =>
      obtain ⟨h1, h2⟩ := ih hP hc
      exact ⟨h1, (List.prefix_append _ _).trans h2⟩
  | derefBox _ hQ _ _ => subst hP; cases hQ
  | derefMutBorrow _ hQ _ _ _ => subst hP; cases hQ
  | derefMutBorrowDerefCapa _ hQ _ _ _ _ => subst hP; cases hQ
  | derefPinnedMutBorrow _ hQ _ _ _ => subst hP; cases hQ
  | derefShrBorrow _ _ _ _ _ => cases hP
  | enterSharedLoan _ _ _ ih =>
      obtain ⟨h1, h2⟩ := ih hP hc
      exact ⟨h1, (List.prefix_append _ _).trans h2⟩
  | enterVirtualMutLoan _ _ _ ih =>
      obtain ⟨h1, h2⟩ := ih hP hc
      exact ⟨h1, (List.prefix_append _ _).trans h2⟩
  | enterFakeMutLoan _ _ ih =>
      obtain ⟨h1, h2⟩ := ih hP hc
      exact ⟨h1, (List.prefix_append _ _).trans h2⟩
  | cyclicMutLoan _ _ _ ih =>
      obtain ⟨-, h2⟩ := ih hP hc
      exact absurd (h2.subset (by simp)) hc
  | enterVirtualBottom _ _ ih =>
      obtain ⟨h1, h2⟩ := ih hP hc
      exact ⟨h1, (List.prefix_append _ _).trans h2⟩
  | enterDeadMutBorrow _ _ ih =>
      obtain ⟨h1, h2⟩ := ih hP hc
      exact ⟨h1, (List.prefix_append _ _).trans h2⟩
  | enterDeadShrBorrow _ _ ih =>
      obtain ⟨h1, h2⟩ := ih hP hc
      exact ⟨h1, (List.prefix_append _ _).trans h2⟩
  | enterActivatedResBorrow _ _ ih =>
      obtain ⟨h1, h2⟩ := ih hP hc
      exact ⟨h1, (List.prefix_append _ _).trans h2⟩
  | cyclicResBorrow _ hQ _ _ _ _ => subst hP; cases hQ
  | enterReservedLoan _ _ _ ih =>
      obtain ⟨h1, h2⟩ := ih hP hc
      exact ⟨h1, (List.prefix_append _ _).trans h2⟩
  | enterActivatedResLoan _ _ ih =>
      obtain ⟨h1, h2⟩ := ih hP hc
      exact ⟨h1, (List.prefix_append _ _).trans h2⟩
  | fieldTuple _ _ hQ _ _ => subst hP; cases hQ
  | fieldAdt _ _ hQ _ _ => subst hP; cases hQ
  | fieldVariants _ _ hQ _ _ => subst hP; cases hQ

/-- A zero-projection evaluation starting at an ADT stops there: no transparent step applies to
    an ADT, and its field step needs a projection. -/
theorem PlaceEval.empty_adt {Γ : BC.LftCtx} {Ω : Env} {π π' : Path} {v w : Value} {P : Projs}
    {k : Capa} (hp : PlaceEval Γ Ω π v P k w π') (hP : P = []) {T : String} {n : Nat}
    {cons : Bool} {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hv : v = .adt T n cons hdr τs vs ηs ζ φ) : π' = π := by
  cases hp with
  | base _ _ => rfl
  | fieldAdt _ _ hQ _ => subst hP; cases hQ
  | ifThenElse h _ | derefBox h _ _ | derefMutBorrow h _ _ _ | derefMutBorrowDerefCapa h _ _ _ _
  | derefPinnedMutBorrow h _ _ _ | derefShrBorrow h _ _ _ | enterSharedLoan h _ _
  | enterVirtualMutLoan h _ _ | enterFakeMutLoan h _ | cyclicMutLoan h _ _
  | enterVirtualBottom h _ | enterDeadMutBorrow h _ | enterDeadShrBorrow h _
  | enterActivatedResBorrow h _ | cyclicResBorrow h _ _ _ _
  | enterReservedLoan h _ _ | enterActivatedResLoan h _ | fieldTuple h _ _ _
  | fieldVariants h _ _ _ =>
      rw [hv] at h
      cases h

/-- **`Place.prefix_agree`**: any result `π_U` of a mutable place is a path prefix of a result
    `π_l` of the same place reading an ADT. -/
theorem Place.prefix_agree {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ₀ : BC.LftCtx} {Ω : Env}
    {allow : Bool} (hwf : Env.WellFormed D Δ Γ₀ Ω allow) (hcc : Ω.ClosedCycles) {p : BC.Place}
    {v : Value} {π_U π_l : Path} {T : String} {n : Nat} {cons : Bool} {hdr : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (h₁ : Place Γ Ω p .mut v π_U) (h₂ : Place Γ Ω p .mut (.adt T n cons hdr τs vs ηs ζ φ) π_l) :
    π_U.pos = π_l.pos ∧ π_U.projs <+: π_l.projs := by
  have hc₂ := h₂.mutable_no_cycle hcc
  cases h₁ with
  | base hpos₁ hlookup₁ heval₁ =>
      cases h₂ with
      | base hpos₂ hlookup₂ heval₂ =>
          cases Option.some.inj (hpos₁.symm.trans hpos₂)
          cases Option.some.inj (hlookup₁.symm.trans hlookup₂)
          rcases heval₁.prefix_compare hwf heval₂ with h | h
          · exact h.empty_prefix rfl hc₂
          · have he := h.empty_adt rfl rfl
            subst he
            exact ⟨rfl, List.prefix_refl _⟩

/-- Reading below a node with a single child `v₀` at `e` enters that child. -/
theorem Read.cons_single_w2 {w v₀ r : Value} {e e' : PathElem} {S : PathElems}
    (hch : ∀ e'' c, w.childAt e'' = some c → e'' = e ∧ c = v₀) (h : Read w (e' :: S) r) :
    e' = e ∧ Read v₀ S r := by
  obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp h
  obtain ⟨rfl, rfl⟩ := hch e' c hc
  exact ⟨rfl, hr⟩

/-! Each transparent wrapper has a single child. -/

theorem Value.childAt_ite_w2 {s : SymbolicId} {b : Bool} {v₀ : Value} {τ_i_0 τ : BC.Ty} {e : PathElem} {c : Value}
    (h : (Value.ifThenElse s b v₀ τ_i_0 τ).childAt e = some c) : e = .ifThenElse ∧ c = v₀ := by
  cases e with
  | ifThenElse => exact ⟨rfl, (Option.some.inj h).symm⟩
  | var | deref | loan | cycle | bot | field _ => simp [Value.childAt] at h

theorem Value.childAt_shrLoan_w2 {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v₀ : Value} {e : PathElem} {c : Value}
    (h : (Value.shrLoan vis ℓ α v₀).childAt e = some c) : e = .loan ∧ c = v₀ := by
  cases e with
  | loan => exact ⟨rfl, (Option.some.inj h).symm⟩
  | var | deref | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at h

theorem Value.childAt_vml_w2 {α₀ α : Lifetime} {v₀ : Value} {τ_f : BC.Ty} {τ_seq : List BC.Ty} {e : PathElem} {c : Value}
    (h : (Value.virtualMutLoan α₀ α v₀ τ_f τ_seq).childAt e = some c) : e = .loan ∧ c = v₀ := by
  cases e with
  | loan => exact ⟨rfl, (Option.some.inj h).symm⟩
  | var | deref | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at h

theorem Value.childAt_fml_w2 {α : Option Lifetime} {v₀ : Value} {e : PathElem} {c : Value}
    (h : (Value.fakeMutLoan α v₀).childAt e = some c) : e = .loan ∧ c = v₀ := by
  cases e with
  | loan => exact ⟨rfl, (Option.some.inj h).symm⟩
  | var | deref | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at h

theorem Value.childAt_vbot_w2 {v₀ : Value} {τ : BC.Ty} {e : PathElem} {c : Value}
    (h : (Value.bot (some v₀) τ).childAt e = some c) : e = .bot ∧ c = v₀ := by
  cases e with
  | bot => exact ⟨rfl, (Option.some.inj h).symm⟩
  | var | deref | loan | cycle | field _ | ifThenElse => simp [Value.childAt] at h

theorem Value.childAt_deadMut_w2 {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    {v₀ : Value} {e : PathElem} {c : Value}
    (h : (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v₀)).childAt e = some c) :
    e = .bot ∧ c = v₀ := by
  cases e with
  | bot => exact ⟨rfl, (Option.some.inj h).symm⟩
  | var | deref | loan | cycle | field _ | ifThenElse => simp [Value.childAt] at h

theorem Value.childAt_deadShr_w2 {α : Option Lifetime} {τ₀ τ : BC.Ty} {v₀ : Value}
    {e : PathElem} {c : Value} (h : (Value.deadShrBorrow α τ₀ τ (some v₀)).childAt e = some c) :
    e = .bot ∧ c = v₀ := by
  cases e with
  | bot => exact ⟨rfl, (Option.some.inj h).symm⟩
  | var | deref | loan | cycle | field _ | ifThenElse => simp [Value.childAt] at h

theorem Value.childAt_arb_w2 {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v₀ : Value} {e : PathElem} {c : Value}
    (h : (Value.activatedResBorrow α τ_p β τ_f v₀).childAt e = some c) : e = .loan ∧ c = v₀ := by
  cases e with
  | loan => exact ⟨rfl, (Option.some.inj h).symm⟩
  | var | deref | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at h

theorem Value.childAt_resLoan_w2 {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v₀ : Value} {e : PathElem} {c : Value}
    (h : (Value.resLoan res ℓ α₀ α τ_p v₀ vis β₀ β τ_f τs).childAt e = some c) : e = .loan ∧ c = v₀ := by
  cases e with
  | loan => exact ⟨rfl, (Option.some.inj h).symm⟩
  | var | deref | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at h

theorem Value.childAt_arl_w2 {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} {v₀ : Value} {e : PathElem} {c : Value}
    (h : (Value.activatedResLoan α τ_p τ_c β τ_f v₀).childAt e = some c) : e = .loan ∧ c = v₀ := by
  cases e with
  | loan => exact ⟨rfl, (Option.some.inj h).symm⟩
  | var | deref | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at h

/-- **A mutable borrow below the start of a zero-projection evaluation lies below its endpoint**:
    the evaluation only enters single-child transparent wrappers (no wrapper is a mutable borrow)
    and, its endpoint having no `cycle` element, never jumps at a cyclic mutable loan. -/
theorem PlaceEval.empty_below {Γ : BC.LftCtx} {Ω : Env} {π π' : Path} {w v' : Value}
    {P : Projs} {k : Capa} (hp : PlaceEval Γ Ω π w P k v' π') (hP : P = [])
    (hc : PathElem.cycle ∉ π'.projs) :
    ∀ {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
      {u : Value}, Read w S (.mutBorrow ℓ α₀ α τ_p_0 τ_p u) →
      ∃ T, π.projs ++ S = π'.projs ++ T := by
  induction hp with
  | base _ _ => exact fun _ => ⟨_, rfl⟩
  | @ifThenElse π₀ _ source v₀ _ s b τ_i_0 τ _ _ hv _ ih =>
      intro S ℓ α₀ α τ_p_0 τ_p u hr
      subst hv
      cases S with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e' S =>
          obtain ⟨rfl, hr'⟩ := Read.cons_single_w2 (e := .ifThenElse) (v₀ := v₀)
            (fun _ _ h => Value.childAt_ite_w2 h) hr
          obtain ⟨T, hT⟩ := ih hP hc hr'
          exact ⟨T, by rw [← List.singleton_append, ← List.append_assoc]; exact hT⟩
  | derefBox _ hQ _ _ => subst hP; cases hQ
  | derefMutBorrow _ hQ _ _ _ => subst hP; cases hQ
  | derefMutBorrowDerefCapa _ hQ _ _ _ _ => subst hP; cases hQ
  | derefPinnedMutBorrow _ hQ _ _ _ => subst hP; cases hQ
  | derefShrBorrow _ _ _ _ _ => cases hP
  | @enterSharedLoan π₀ _ _ v₀ _ vis ℓ' α' _ _ hv _ _ ih =>
      intro S ℓ α₀ α τ_p_0 τ_p u hr
      subst hv
      cases S with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e' S =>
          obtain ⟨rfl, hr'⟩ := Read.cons_single_w2 (e := .loan) (v₀ := v₀)
            (fun _ _ h => Value.childAt_shrLoan_w2 h) hr
          obtain ⟨T, hT⟩ := ih hP hc hr'
          exact ⟨T, by rw [← List.singleton_append, ← List.append_assoc]; exact hT⟩
  | @enterVirtualMutLoan π₀ _ _ v₀ _ α₀' α' τ_f τ_seq _ _ hv _ _ ih =>
      intro S ℓ α₀ α τ_p_0 τ_p u hr
      subst hv
      cases S with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e' S =>
          obtain ⟨rfl, hr'⟩ := Read.cons_single_w2 (e := .loan) (v₀ := v₀)
            (fun _ _ h => Value.childAt_vml_w2 h) hr
          obtain ⟨T, hT⟩ := ih hP hc hr'
          exact ⟨T, by rw [← List.singleton_append, ← List.append_assoc]; exact hT⟩
  | @enterFakeMutLoan π₀ _ _ v₀ _ α' _ _ hv _ ih =>
      intro S ℓ α₀ α τ_p_0 τ_p u hr
      subst hv
      cases S with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e' S =>
          obtain ⟨rfl, hr'⟩ := Read.cons_single_w2 (e := .loan) (v₀ := v₀)
            (fun _ _ h => Value.childAt_fml_w2 h) hr
          obtain ⟨T, hT⟩ := ih hP hc hr'
          exact ⟨T, by rw [← List.singleton_append, ← List.append_assoc]; exact hT⟩
  | cyclicMutLoan _ _ hp' _ =>
      intro _ _ _ _ _ _ _ _
      obtain ⟨-, h2⟩ := hp'.empty_prefix hP hc
      exact absurd (h2.subset (by simp)) hc
  | @enterVirtualBottom π₀ _ _ v₀ _ τ _ _ hv _ ih =>
      intro S ℓ α₀ α τ_p_0 τ_p u hr
      subst hv
      cases S with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e' S =>
          obtain ⟨rfl, hr'⟩ := Read.cons_single_w2 (e := .bot) (v₀ := v₀)
            (fun _ _ h => Value.childAt_vbot_w2 h) hr
          obtain ⟨T, hT⟩ := ih hP hc hr'
          exact ⟨T, by rw [← List.singleton_append, ← List.append_assoc]; exact hT⟩
  | @enterDeadMutBorrow π₀ _ _ v₀ _ _ _ _ _ _ _ _ hv _ ih =>
      intro S ℓ α₀ α τ_p_0 τ_p u hr
      subst hv
      cases S with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e' S =>
          obtain ⟨rfl, hr'⟩ := Read.cons_single_w2 (e := .bot) (v₀ := v₀)
            (fun _ _ h => Value.childAt_deadMut_w2 h) hr
          obtain ⟨T, hT⟩ := ih hP hc hr'
          exact ⟨T, by rw [← List.singleton_append, ← List.append_assoc]; exact hT⟩
  | @enterDeadShrBorrow π₀ _ _ v₀ _ _ _ _ _ _ hv _ ih =>
      intro S ℓ α₀ α τ_p_0 τ_p u hr
      subst hv
      cases S with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e' S =>
          obtain ⟨rfl, hr'⟩ := Read.cons_single_w2 (e := .bot) (v₀ := v₀)
            (fun _ _ h => Value.childAt_deadShr_w2 h) hr
          obtain ⟨T, hT⟩ := ih hP hc hr'
          exact ⟨T, by rw [← List.singleton_append, ← List.append_assoc]; exact hT⟩
  | @enterActivatedResBorrow π₀ _ _ v_b _ α' β' τ_p' τ_f _ _ hv _ ih =>
      intro S ℓ α₀ α τ_p_0 τ_p u hr
      subst hv
      cases S with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e' S =>
          obtain ⟨rfl, hr'⟩ := Read.cons_single_w2 (e := .loan) (v₀ := v_b)
            (fun _ _ h => Value.childAt_arb_w2 h) hr
          obtain ⟨T, hT⟩ := ih hP hc hr'
          exact ⟨T, by rw [← List.singleton_append, ← List.append_assoc]; exact hT⟩
  | cyclicResBorrow _ hQ _ _ _ _ => subst hP; cases hQ
  | @enterReservedLoan π₀ _ _ v_c _ res vis ℓ' α₀' β₀ α' β τ_p' τ_f τs _ _ hv _ _ ih =>
      intro S ℓ α₀ α τ_p_0 τ_p u hr
      subst hv
      cases S with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e' S =>
          obtain ⟨rfl, hr'⟩ := Read.cons_single_w2 (e := .loan) (v₀ := v_c)
            (fun _ _ h => Value.childAt_resLoan_w2 h) hr
          obtain ⟨T, hT⟩ := ih hP hc hr'
          exact ⟨T, by rw [← List.singleton_append, ← List.append_assoc]; exact hT⟩
  | @enterActivatedResLoan π₀ _ _ v_l _ α' β τ_p' τ_c τ_f _ _ hv _ ih =>
      intro S ℓ α₀ α τ_p_0 τ_p u hr
      subst hv
      cases S with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e' S =>
          obtain ⟨rfl, hr'⟩ := Read.cons_single_w2 (e := .loan) (v₀ := v_l)
            (fun _ _ h => Value.childAt_arl_w2 h) hr
          obtain ⟨T, hT⟩ := ih hP hc hr'
          exact ⟨T, by rw [← List.singleton_append, ← List.append_assoc]; exact hT⟩
  | fieldTuple _ _ hQ _ _ => subst hP; cases hQ
  | fieldAdt _ _ hQ _ _ => subst hP; cases hQ
  | fieldVariants _ _ hQ _ _ => subst hP; cases hQ

/-- **A mutable borrow below one result of a mutable place lies below every result**
    (`Place.below_agree`, W-ACC): two results are related by a zero-projection evaluation
    (`PlaceEval.prefix_compare`); neither crosses a cyclic mutable loan
    (`Place.mutable_no_cycle`). -/
theorem Place.below_agree {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ₀ : BC.LftCtx} {Ω : Env}
    {allow : Bool} (hwf : Env.WellFormed D Δ Γ₀ Ω allow) (hcc : Ω.ClosedCycles) {p : BC.Place}
    {v v' : Value} {π_U π_l : Path} (h₁ : Place Γ Ω p .mut v π_U) (h₂ : Place Γ Ω p .mut v' π_l)
    {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {u : Value} (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p u))
    (hbelow : ∃ S : PathElems, π_b = π_l ++ S) : ∃ S : PathElems, π_b = π_U ++ S := by
  obtain ⟨S, rfl⟩ := hbelow
  have hc₁ := h₁.mutable_no_cycle hcc
  have hc₂ := h₂.mutable_no_cycle hcc
  have hr₂ := place_envRead h₂
  cases h₁ with
  | base hpos₁ hlookup₁ heval₁ =>
      cases h₂ with
      | base hpos₂ hlookup₂ heval₂ =>
          cases Option.some.inj (hpos₁.symm.trans hpos₂)
          cases Option.some.inj (hlookup₁.symm.trans hlookup₂)
          rcases heval₁.prefix_compare hwf heval₂ with h | h
          · obtain ⟨hpos, ⟨T, hT⟩⟩ := h.empty_prefix rfl hc₂
            refine ⟨T ++ S, ?_⟩
            obtain ⟨pl, Pl⟩ := π_l
            obtain ⟨pu, Pu⟩ := π_U
            simp only at hpos hT
            subst hpos hT
            show (⟨pu, (Pu ++ T) ++ S⟩ : Path) = ⟨pu, Pu ++ (T ++ S)⟩
            rw [List.append_assoc]
          · obtain ⟨b, root, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
            obtain ⟨b', root', hb', hrd'⟩ := EnvRead.iff_bindings.mp hr₂
            have hpos : (π_l ++ S).pos = π_l.pos := rfl
            rw [hpos, hb'] at hb
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
            have hprj : (π_l ++ S).projs = π_l.projs ++ S := rfl
            rw [hprj] at hrd
            obtain ⟨m, hm, hmS⟩ := Read.split hrd
            obtain rfl := Read.det hm hrd'
            obtain ⟨T, hT⟩ := h.empty_below rfl hc₁ hmS
            have hpos' := (h.empty_prefix rfl hc₁).1
            refine ⟨T, ?_⟩
            obtain ⟨pl, Pl⟩ := π_l
            obtain ⟨pu, Pu⟩ := π_U
            simp only at hpos' hT
            subst hpos'
            show (⟨pl, Pl ++ S⟩ : Path) = ⟨pl, Pu ++ T⟩
            rw [hT]

end BorrowCheck.LLBCA

end
