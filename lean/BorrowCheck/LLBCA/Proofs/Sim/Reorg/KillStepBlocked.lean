module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetReach
public import BorrowCheck.BC.Proofs.ForgetDescend

/-!
# Kill-steps below a forgettable context

`Forgettable.killStep_or_blocked` and its helpers (R14.2), moved from
`EndLifetimes/Core/FksExit.lean` (design v17 R19.3) so that `Reorg/Subtype.lean` can use them.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}


/-- The nodes whose content is reached neither by BC nor by forgettability nor through a
    forgettable well-formedness clause: the typed containers (PMB, CMB, ARL, ARB) and the folded or
    anchored ADT values. -/
def Value.IsTypedContainer : Value → Prop
  | .pinnedMutBorrow .. | .cyclicMutBorrow .. | .activatedResLoan ..
  | .activatedResBorrow .. => True
  | .adt _ _ cons _ _ _ _ ζ _ => cons = false ∨ ζ.isSome
  /- A set of variants whose actual constructor has no entry: its BC view shows no field (never
     the case in a well-formed value). -/
  | .variants _ n _ _ V => V.length ≤ n
  | _ => False

/-- A read either follows forgettability steps, or enters a child that forgettability skips. -/
theorem Read.forgetAlong_cover : ∀ {P : PathElems} {v x : Value}, Read v P x →
    v.ForgetAlong P ∨ ∃ Q e R y c, P = Q ++ e :: R ∧ Read v Q y ∧ y.childAt e = some c ∧
      y.forgetChildAt e = none ∧ Read c R x
  | [], _, _, _ => .inl trivial
  | e :: P, v, x, h => by
      obtain ⟨c, hc, hcx⟩ := Read.cons_iff.mp h
      cases hf : v.forgetChildAt e with
      | none => exact .inr ⟨[], e, P, v, c, rfl, .base rfl rfl, hc, hf, hcx⟩
      | some c' =>
          obtain rfl : c' = c :=
            Option.some.inj ((Value.childAt_of_forgetChildAt hf).symm.trans hc)
          rcases Read.forgetAlong_cover hcx with h' | ⟨Q, e', R, y, d, hP, hQ, hy, hyf, hR⟩
          · exact .inl ⟨c', hf, h'⟩
          · exact .inr ⟨e :: Q, e', R, y, d, by simp [hP], Read.cons_iff.mpr ⟨c', hc, hQ⟩, hy,
              hyf, hR⟩

/-- An ADT value with a fold anchor. -/
def Value.IsAnchored : Value → Prop
  | .adt _ _ _ _ _ _ _ ζ _ => ζ.isSome
  | _ => False

/-- `Read.visibleAlong_cover`, recording that the prefix is visible. -/
theorem Read.visibleAlong_cover' : ∀ {P : PathElems} {v x : Value}, Read v P x →
    v.VisibleAlong P ∨ ∃ Q e R y c, P = Q ++ e :: R ∧ v.VisibleAlong Q ∧ Read v Q y ∧
      y.childAt e = some c ∧ y.visibleChildAt e = none ∧ Read c R x
  | [], v, _, _ => .inl (Value.visibleAlong_nil v)
  | e :: P, v, x, h => by
      obtain ⟨c, hc, hcx⟩ := Read.cons_iff.mp h
      cases hf : v.visibleChildAt e with
      | none => exact .inr ⟨[], e, P, v, c, rfl, Value.visibleAlong_nil v, .base rfl rfl, hc, hf,
          hcx⟩
      | some c' =>
          obtain rfl : c' = c :=
            Option.some.inj ((Value.childAt_of_visibleChildAt hf).symm.trans hc)
          rcases Read.visibleAlong_cover' hcx with h' | ⟨Q, e', R, y, d, hP, hQv, hQ, hy, hyf, hR⟩
          · exact .inl (Value.visibleAlong_cons.mpr ⟨c', hf, h'⟩)
          · exact .inr ⟨e :: Q, e', R, y, d, by simp [hP], Value.visibleAlong_cons.mpr ⟨c', hf, hQv⟩,
              Read.cons_iff.mpr ⟨c', hc, hQ⟩, hy, hyf, hR⟩

/-- A read either is visible, or enters a child that `toBC` does not convert. -/
theorem Read.visibleAlong_cover : ∀ {P : PathElems} {v x : Value}, Read v P x →
    v.VisibleAlong P ∨ ∃ Q e R y c, P = Q ++ e :: R ∧ Read v Q y ∧ y.childAt e = some c ∧
      y.visibleChildAt e = none ∧ Read c R x
  | [], v, _, _ => .inl (Value.visibleAlong_nil v)
  | e :: P, v, x, h => by
      obtain ⟨c, hc, hcx⟩ := Read.cons_iff.mp h
      cases hf : v.visibleChildAt e with
      | none => exact .inr ⟨[], e, P, v, c, rfl, .base rfl rfl, hc, hf, hcx⟩
      | some c' =>
          obtain rfl : c' = c :=
            Option.some.inj ((Value.childAt_of_visibleChildAt hf).symm.trans hc)
          rcases Read.visibleAlong_cover hcx with h' | ⟨Q, e', R, y, d, hP, hQ, hy, hyf, hR⟩
          · exact .inl (Value.visibleAlong_cons.mpr ⟨c', hf, h'⟩)
          · exact .inr ⟨e :: Q, e', R, y, d, by simp [hP], Read.cons_iff.mpr ⟨c', hc, hQ⟩, hy,
              hyf, hR⟩

theorem Value.forgetBlocked_cases {y c : Value} {e : PathElem} (hc : y.childAt e = some c)
    (hf : y.forgetChildAt e = none) : (∃ name, y = .var name c) ∨ y.IsTypedContainer := by
  cases y with
  | var name v =>
      cases e with
      | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
      | var => ?_
      simp [Value.childAt] at hc
      exact .inl ⟨name, by rw [hc]⟩
  | adt T n cons αs τs vs ηs ζ φ =>
      right
      cases ζ with
      | none =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
            simp_all [Value.childAt, Value.forgetChildAt]
      | some z => exact .inr rfl
  | pinnedMutBorrow | cyclicMutBorrow | activatedResLoan | activatedResBorrow => exact .inr trivial
  | bot o τ =>
      cases o with
      | none | some =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              simp_all [Value.childAt, Value.forgetChildAt]
  | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none | some =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              simp_all [Value.childAt, Value.forgetChildAt]
  | variants T n τs vs V =>
      right
      cases e with
      | field k =>
          by_cases hn : n < V.length
          · simp only [Value.childAt] at hc
            have hk := (List.getElem?_eq_some_iff.mp hc).1
            simp [Value.forgetChildAt, hn] at hf
            omega
          · simp only [Value.IsTypedContainer]
            omega
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.childAt] at hc
  | _ =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
        simp_all [Value.childAt, Value.forgetChildAt]

theorem Value.visibleBlocked_cases {y c : Value} {e : PathElem} (hc : y.childAt e = some c)
    (hv : y.visibleChildAt e = none) :
    (∃ name, y = .var name c) ∨ y.IsTypedContainer ∨
      (∃ α₀ α τ_f τs, y = .virtualMutLoan α₀ α c τ_f τs) ∨
      (∃ ℓ α₀ α τ_p vis β₀ β τ_f τs, y = .resLoan false ℓ α₀ α τ_p c vis β₀ β τ_f τs) ∨
      (∃ vis ℓ Α_c β₀ β τ_f τs, y = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c) ∨
      (∃ τ, y = .bot (some c) τ) ∨
      (∃ α τ_p_0 τ_p τ_c_0 τ_c, y = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some c)) ∨
      (∃ α τ₀ τ, y = .deadShrBorrow α τ₀ τ (some c)) := by
  cases y with
  | var name v =>
      cases e with
      | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
      | var => ?_
      simp [Value.childAt] at hc
      exact .inl ⟨name, by rw [hc]⟩
  | adt T n cons αs τs vs ηs ζ φ =>
      cases cons with
      | false => exact .inr (.inl (.inl rfl))
      | true =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
            simp_all [Value.childAt, Value.visibleChildAt]
  | pinnedMutBorrow | cyclicMutBorrow | activatedResLoan | activatedResBorrow =>
      exact .inr (.inl trivial)
  | virtualMutLoan α₀ α v τ_f τs =>
      cases e with
      | deref | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
      | loan => ?_
      simp [Value.childAt] at hc
      subst hc
      exact .inr (.inr (.inl ⟨_, _, _, _, rfl⟩))
  | resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs =>
      cases res with
      | true =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
            simp_all [Value.childAt, Value.visibleChildAt]
      | false =>
          cases e with
          | deref | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
          | loan => ?_
          simp [Value.childAt] at hc
          subst hc
          exact .inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, _, _, rfl⟩)))
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v =>
      cases e with
      | deref | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
      | loan => ?_
      simp [Value.childAt] at hc
      subst hc
      exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, rfl⟩))))
  | bot o τ =>
      cases o with
      | none =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
      | some v =>
          cases e with
          | deref | loan | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
          | bot => ?_
          simp [Value.childAt] at hc
          subst hc
          exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩)))))
  | deadMutBorrow α a b c' d o =>
      cases o with
      | none =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
      | some v =>
          cases e with
          | deref | loan | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
          | bot => ?_
          simp [Value.childAt] at hc
          subst hc
          exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl⟩))))))
  | deadShrBorrow α a b o =>
      cases o with
      | none =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
      | some v =>
          cases e with
          | deref | loan | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
          | bot => ?_
          simp [Value.childAt] at hc
          subst hc
          exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, rfl⟩))))))
  | variants T n τs vs V =>
      right
      left
      cases e with
      | field k =>
          by_cases hn : n < V.length
          · simp only [Value.childAt] at hc
            have hk := (List.getElem?_eq_some_iff.mp hc).1
            simp [Value.visibleChildAt, hn] at hv
            omega
          · simp only [Value.IsTypedContainer]
            omega
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.childAt] at hc
  | _ =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
        simp_all [Value.childAt, Value.visibleChildAt]

/-- The children forgettability does not reach, in detail. -/
theorem Value.forgetBlocked_cases' {y c : Value} {e : PathElem} (hc : y.childAt e = some c)
    (hf : y.forgetChildAt e = none) :
    (∃ name, y = .var name c) ∨
      (∃ T n cons αs τs υs ηs z φ, y = .adt T n cons αs τs υs ηs (some z) φ) ∨
      (∃ ℓ α₀ β_c τ_p_0 τ_p τ_c, y = .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c ∧ e = .deref) ∨
      (∃ ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c,
        y = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c ∧ e = .cycle) ∨
      (∃ T n τs vs V, y = .variants T n τs vs V ∧ V.length ≤ n) := by
  cases y with
  | var name v =>
      cases e with
      | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
      | var => ?_
      simp [Value.childAt] at hc
      exact .inl ⟨name, by rw [hc]⟩
  | adt T n cons αs τs vs ηs ζ φ =>
      cases ζ with
      | none =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
            simp_all [Value.childAt, Value.forgetChildAt]
      | some z => exact .inr (.inl ⟨T, n, cons, αs, τs, vs, ηs, z, φ, rfl⟩)
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v =>
      cases e with
      | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
      | deref => ?_
      simp [Value.childAt] at hc
      subst hc
      exact .inr (.inr (.inl ⟨ℓ, α₀, β_c, τ_p_0, τ_p, τ_c, rfl, rfl⟩))
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      cases e with
      | deref | loan | bot | var | field | ifThenElse => simp [Value.childAt] at hc
      | cycle => ?_
      simp [Value.childAt] at hc
      subst hc
      exact .inr (.inr (.inr (.inl ⟨ℓ, Α_c, β, τ_p_0, τ_p, τ_c_0, τ_c, rfl, rfl⟩)))
  | bot o τ =>
      cases o with
      | none | some =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              simp_all [Value.childAt, Value.forgetChildAt]
  | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none | some =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              simp_all [Value.childAt, Value.forgetChildAt]
  | variants T n τs vs V =>
      cases e with
      | field k =>
          by_cases hn : n < V.length
          · simp only [Value.childAt] at hc
            have hk := (List.getElem?_eq_some_iff.mp hc).1
            simp [Value.forgetChildAt, hn] at hf
            omega
          · exact .inr (.inr (.inr (.inr ⟨T, n, τs, vs, V, rfl, by omega⟩)))
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.childAt] at hc
  | _ =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
        simp_all [Value.childAt, Value.forgetChildAt]

/-- `Read.forgetAlong_cover`, recording that the prefix follows forgettability steps. -/
theorem Read.forgetAlong_cover' : ∀ {P : PathElems} {v x : Value}, Read v P x →
    v.ForgetAlong P ∨ ∃ Q e R y c, P = Q ++ e :: R ∧ v.ForgetAlong Q ∧ Read v Q y ∧
      y.childAt e = some c ∧ y.forgetChildAt e = none ∧ Read c R x
  | [], _, _, _ => .inl trivial
  | e :: P, v, x, h => by
      obtain ⟨c, hc, hcx⟩ := Read.cons_iff.mp h
      cases hf : v.forgetChildAt e with
      | none => exact .inr ⟨[], e, P, v, c, rfl, trivial, .base rfl rfl, hc, hf, hcx⟩
      | some c' =>
          obtain rfl : c' = c :=
            Option.some.inj ((Value.childAt_of_forgetChildAt hf).symm.trans hc)
          rcases Read.forgetAlong_cover' hcx with h' | ⟨Q, e', R, y, d, hP, hFQ, hQ, hy, hyf, hR⟩
          · exact .inl ⟨c', hf, h'⟩
          · exact .inr ⟨e :: Q, e', R, y, d, by simp [hP], ⟨c', hf, hFQ⟩,
              Read.cons_iff.mpr ⟨c', hc, hQ⟩, hy, hyf, hR⟩

/-- Forgettability reaches every position along forgettability steps. -/
theorem Forgettable.forgetAlong_read {Δ : TyVarCtx} {K : BC.LftCtx} (hD : D.WellFormed) :
    ∀ {Q : PathElems} {c y : Value} {Α Α' : BC.LftSet} {inside a : Bool},
    Forgettable D Δ K Α inside c → c.WellFormed D Δ K Α' a → (∀ η ∈ c.hidden, η ∈ K.live) →
    c.ForgetAlong Q → Read c Q y → ∃ Α'' inside', Forgettable D Δ K Α'' inside' y
  | [], c, y, Α, _, inside, _, hf, _, _, _, hr => by
      obtain rfl := Read.det hr (.base rfl rfl)
      exact ⟨Α, inside, hf⟩
  | e :: Q, c, y, Α, Α', inside, a, hf, hwf, hlive, hP, hr => by
      obtain ⟨d, hd, hdQ⟩ := hP
      have hch := Value.childAt_of_forgetChildAt hd
      obtain ⟨d', hd', hrd⟩ := Read.cons_iff.mp hr
      rw [hch] at hd'
      cases hd'
      have hr1 : Read c [e] d := Read.cons_iff.mpr ⟨d, hch, .base rfl rfl⟩
      obtain ⟨Α'', inside', hfd⟩ := hf.forgetChild hd hwf hlive
      exact Forgettable.forgetAlong_read hD hfd (hwf.read_at hr1)
        (fun η hη => hlive η (hr1.hidden_subset η hη)) hdQ hrd

/-- The actual constructor of a well-formed set of variants has an entry. -/
theorem Value.WellFormed.variants_lt_length_ksb {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {a : Bool} {T : String} {n : Nat} {τs : List BC.Ty} {vs : List Value}
    {V : List (Option (List BC.Ty))}
    (hw : (Value.variants T n τs vs V).WellFormed D Δ Γ Α a) : n < V.length := by
  obtain ⟨-, ⟨T_d, hd, hn, hVwf, -⟩, -⟩ := hw
  obtain ⟨-, ⟨T_d', hd', -, hlenV, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hVwf.toL
  obtain rfl := hd.unique hd'
  rw [List.length_set] at hlenV
  omega

/-- **Where the forgettability of a value comes from** (proof-only;
    `reports/bc3-hcs-design-v17.md` R14.2): LLBCα forgettability, or a BC view below a forgettable
    type (the stored view of a pinned or cyclic mutable borrow, the declared type of a field). -/
def Value.ForgetSource (D : BC.DeclCtx) (Δ : TyVarCtx) (K : BC.LftCtx) (c : Value) : Prop :=
  (∃ Α inside, Forgettable D Δ K Α inside c) ∨
    ∃ τ, BC.Forgettable D Δ.toBC K ∅ true τ ∧ HasType D Δ K ∅ c τ

theorem Value.ForgetSource.of_bc {Δ : TyVarCtx} {K : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {c : Value} (h : BC.Forgettable D Δ.toBC K Α inside c.toBC) : c.ForgetSource D Δ K := by
  refine .inr ⟨c.toBC, ?_, .reflOld rfl⟩
  cases inside with
  | false => exact (h.to_inside (inside := true)).change_alpha_inside
  | true => exact h.change_alpha_inside

/-- **One step of a forgettability source** (R14.2): the child of a node other than a var payload
    or an anchored ADT value has a forgettability source. From LLBCα forgettability, along the
    steps forgettability reaches (`Forgettable.forgetChild`), and at a pinned or cyclic mutable
    borrow through its forgettable stored view. From a BC view, at a forgettability source of local
    WF (switching to LLBCα), along the BC view (`BC.Forgettable.forgetHead`), and at a typed
    container through its stored view or the declared field types. -/
theorem Value.ForgetSource.child {Δ : TyVarCtx} {K : BC.LftCtx} (hD : D.WellFormed)
    {y d : Value} {e : PathElem} {Α' : BC.LftSet} {a : Bool} (hs : y.ForgetSource D Δ K)
    (hwf : y.WellFormed D Δ K Α' a) (hlive : ∀ η ∈ y.hidden, η ∈ K.live)
    (hyd : y.childAt e = some d) (hnv : ∀ name, y ≠ .var name d)
    (hna : ∀ T n cons αs τs υs ηs z φ, y ≠ .adt T n cons αs τs υs ηs (some z) φ) :
    d.ForgetSource D Δ K := by
  rcases hs with ⟨Α, inside, hf⟩ | ⟨τ, hfτ, hty⟩
  · cases hfc : y.forgetChildAt e with
    | some d' =>
        obtain rfl : d' = d :=
          Option.some.inj ((Value.childAt_of_forgetChildAt hfc).symm.trans hyd)
        exact .inl (hf.forgetChild hfc hwf hlive)
    | none =>
        rcases Value.forgetBlocked_cases' hyd hfc with ⟨name, rfl⟩ |
            ⟨T, n, cons, αs, τs, υs, ηs, z, φ, rfl⟩ |
            ⟨ℓ', α₀', β_c, τ_p_0', τ_p', τ_c, rfl, rfl⟩ |
            ⟨ℓ', Α_c, β, τ_p_0', τ_p', τ_c_0, τ_c, rfl, rfl⟩ | ⟨T, n, τs, vs, V, rfl, hle⟩
        · exact absurd rfl (hnv name)
        · exact absurd rfl (hna T n cons αs τs υs ηs z φ)
        · exact .inl ⟨∅, true, hf.pinnedMutBorrow_content⟩
        · exact .inl ⟨∅, true, hf.cyclicMutBorrow_content⟩
        · exact absurd hwf.variants_lt_length_ksb (by omega)
  · have hbc := BC.Forgettable.of_subtypeRecCS hty hfτ
    cases hfs : y.forgetSourceAt e
    case some d' =>
      obtain rfl : d' = d :=
        Option.some.inj ((Value.childAt_of_forgetSourceAt hfs).symm.trans hyd)
      exact .inl (hwf.forgetSource hfs)
    have hh := hbc.forgetHead hD (hwf.weak hD).toBCWF
    cases y with
    | var name v =>
        cases e with
        | var =>
            simp only [Value.childAt, Option.some.injEq] at hyd
            subst hyd
            exact absurd rfl (hnv name)
        | _ => simp [Value.childAt] at hyd
    | tuple vs =>
        cases e with
        | field i =>
            obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp
              (by simpa only [Value.childAt] using hyd)
            simp only [Value.toBC, BC.ForgetHead] at hh
            exact .of_bc (hh _ (List.mem_map_of_mem (List.getElem_mem hi)))
        | _ => simp [Value.childAt] at hyd
    | box v =>
        cases e with
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hyd
            subst hyd
            simp only [Value.toBC, BC.ForgetHead] at hh
            exact .of_bc hh
        | _ => simp [Value.childAt] at hyd
    | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
        cases e with
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hyd
            subst hyd
            simp only [Value.toBC, BC.ForgetHead] at hh
            exact .of_bc hh.2
        | _ => simp [Value.childAt] at hyd
    | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v =>
        cases e with
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hyd
            subst hyd
            simp only [Value.toBC, BC.ForgetHead] at hh
            obtain ⟨-, -, hty', -⟩ := hwf
            exact .inr ⟨τ_c, hh.2.change_alpha_inside, hty'⟩
        | _ => simp [Value.childAt] at hyd
    | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
        cases e with
        | cycle =>
            simp only [Value.childAt, Option.some.injEq] at hyd
            subst hyd
            simp only [Value.toBC, BC.ForgetHead] at hh
            obtain ⟨-, -, hty', -⟩ := hwf
            exact .inr ⟨τ_c, hh.2.change_alpha_inside, hty'⟩
        | _ => simp [Value.childAt] at hyd
    | virtualMutLoan α₀ α v τ_f τs =>
        cases e with
        | loan => simp [Value.forgetSourceAt] at hfs
        | _ => simp [Value.childAt] at hyd
    | fakeMutLoan α v =>
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hyd
            subst hyd
            simp only [Value.toBC, BC.ForgetHead] at hh
            exact .of_bc hh.2.1
        | _ => simp [Value.childAt] at hyd
    | shrLoan vis ℓ α v =>
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hyd
            subst hyd
            cases vis with
            | true =>
                simp only [Value.toBC, BC.ForgetHead] at hh
                exact .of_bc hh.2.1
            | false =>
                simp only [Value.toBC] at hbc
                exact .of_bc hbc
        | _ => simp [Value.childAt] at hyd
    | resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs =>
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hyd
            subst hyd
            cases res with
            | true =>
                simp only [Value.toBC, BC.ForgetHead] at hh
                exact .of_bc hh.1.2
            | false => simp [Value.forgetSourceAt] at hfs
        | _ => simp [Value.childAt] at hyd
    | activatedResLoan α τ_p τ_c β τ_f v =>
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hyd
            subst hyd
            simp only [Value.toBC, BC.ForgetHead] at hh
            obtain ⟨-, -, -, hty'⟩ := hwf
            exact .of_bc (BC.Forgettable.of_subtypeRecCS hty'
              (.mutLoan (inside := true) rfl hh.2.2.1.change_alpha_inside (.inl rfl)))
        | _ => simp [Value.childAt] at hyd
    | activatedResBorrow α τ_p β τ_f v =>
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hyd
            subst hyd
            simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hh
            obtain ⟨-, -, hty'⟩ := hwf
            exact .of_bc (BC.Forgettable.of_subtypeRecCS hty'
              (BC.Forgettable.mutBorrow (inside := true) rfl hh.1 hh.2.change_alpha_inside))
        | _ => simp [Value.childAt] at hyd
    | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v =>
        cases e with
        | loan => simp [Value.forgetSourceAt] at hfs
        | _ => simp [Value.childAt] at hyd
    | adt T n cons αs τs vs ηs ζ φ =>
        cases ζ
        case some z => exact absurd rfl (hna T n cons αs τs vs ηs z φ)
        cases e with
        | field k =>
            obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp
              (by simpa only [Value.childAt] using hyd)
            cases cons with
            | true =>
                simp only [Value.toBC, BC.ForgetHead] at hh
                exact .of_bc (hh _ (List.mem_map_of_mem (List.getElem_mem hk)))
            | false =>
                obtain ⟨T_d, hT, hcn, -, -, -, -, -, hlen, -, hty', -⟩ := hwf
                cases αs with
                | none => exact absurd (hcn.mpr rfl) Bool.false_ne_true
                | some hdr =>
                    obtain ⟨αs, θ₀⟩ := hdr
                    simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
                      at hlen hty'
                    have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
                    have hfield := hty' trivial k hk hk'
                    simp only [Value.toBC, BC.ForgetHead] at hh
                    have hft := hh T_d hT n (ηs.map some) _
                      (by
                        have hαs : List.map BC.LftVar.toFree? (αs.map BC.LftVar.ofOpt) = αs := by
                          simp [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt]
                        rw [coeLft_eq_map, hαs]
                        exact List.getElem_mem hk')
                    exact .of_bc (BC.Forgettable.of_subtypeRecCS hfield hft.change_alpha_inside)
        | _ => simp [Value.childAt] at hyd
    | bot o τ =>
        cases o with
        | some v =>
            cases e with
            | bot => simp [Value.forgetSourceAt] at hfs
            | _ => simp [Value.childAt] at hyd
        | none =>
            cases e with
            | _ => simp [Value.childAt] at hyd
    | deadMutBorrow _ _ _ _ _ o =>
        cases o with
        | some v =>
            cases e with
            | bot => simp [Value.forgetSourceAt] at hfs
            | _ => simp [Value.childAt] at hyd
        | none =>
            cases e with
            | _ => simp [Value.childAt] at hyd
    | deadShrBorrow _ _ _ o =>
        cases o with
        | some v =>
            cases e with
            | bot => simp [Value.forgetSourceAt] at hfs
            | _ => simp [Value.childAt] at hyd
        | none =>
            cases e with
            | _ => simp [Value.childAt] at hyd
    | variants T n τs vs V =>
        cases e with
        | field k =>
            simp only [Value.childAt] at hyd
            have hn := hwf.variants_lt_length_ksb
            simp only [Value.toBC, BC.ForgetHead] at hh
            exact .of_bc (hh _ (List.mem_of_getElem? (List.getElem?_set_self hn)) _
              (List.mem_map_of_mem (List.mem_of_getElem? hyd)))
        | _ => simp [Value.childAt] at hyd
    | ifThenElse s b v τ_i_0 τ =>
        cases e with
        | ifThenElse =>
            simp only [Value.childAt, Option.some.injEq] at hyd
            subst hyd
            cases b with
            | true =>
                simp only [Value.toBC, if_true, BC.ForgetHead] at hh
                exact .of_bc hh.1
            | false =>
                simp only [Value.toBC, Bool.false_eq_true, if_false, BC.ForgetHead] at hh
                exact .of_bc hh.2
        | _ => simp [Value.childAt] at hyd
    | _ =>
        cases e with
        | _ => simp [Value.childAt] at hyd

/-- **The kill-step at a mutable borrow with a forgettability source** (Forgettable-MutableBorrow,
    LLBCα or BC). -/
theorem Value.ForgetSource.mutBorrow {Δ : TyVarCtx} {K : BC.LftCtx} (hD : D.WellFormed)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {Α' : BC.LftSet} {a : Bool} (hs : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).ForgetSource D Δ K)
    (hwf : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).WellFormed D Δ K Α' a) :
    HasType D Δ (K.killOpt α) ∅ w τ_p := by
  rcases hs with ⟨Α, inside, hf⟩ | ⟨τ, hfτ, hty⟩
  · cases hf with
    | mutBorrow hv hsub _ =>
        cases hv
        exact hsub
    | _ => simp_all
  · have hh := (BC.Forgettable.of_subtypeRecCS hty hfτ).forgetHead hD (hwf.weak hD).toBCWF
    simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hh
    exact hh.1

/-- **Kill-steps through pinned and cyclic mutable borrow contents** (`reports/bc3-gframe.md`
    §1.3 step 3; `reports/bc3-hcs-design-v17.md` R14.2): from a value with a forgettability source,
    a mutable borrow has its kill-step at its current lifetime — the source descends along the path
    (`Value.ForgetSource.child`), through the contents of the pinned and cyclic mutable borrows on
    the way by their forgettable stored views — unless it lies below a var payload or an anchored
    ADT value. -/
theorem Forgettable.killStep_or_blocked {Δ : TyVarCtx} {K : BC.LftCtx} (hD : D.WellFormed)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} :
    ∀ {R : PathElems} {c : Value} {Α' : BC.LftSet} {a : Bool},
    c.ForgetSource D Δ K → c.WellFormed D Δ K Α' a → (∀ η ∈ c.hidden, η ∈ K.live) →
    Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    HasType D Δ (K.killOpt α) ∅ w τ_p ∨
      ∃ (Q : PathElems) (e : PathElem) (R' : PathElems) (y d : Value),
        R = Q ++ e :: R' ∧ Read c Q y ∧ y.childAt e = some d ∧
        Read d R' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        ((∃ name, y = .var name d) ∨
          ∃ T n cons αs τs υs ηs z φ, y = .adt T n cons αs τs υs ηs (some z) φ)
  | [], c, _, _, hs, hwf, _, hR => by
      obtain rfl := Read.det hR (.base rfl rfl)
      exact .inl (hs.mutBorrow hD hwf)
  | e :: R, c, _, _, hs, hwf, hlive, hR => by
      obtain ⟨d, hcd, hdR⟩ := Read.cons_iff.mp hR
      have hblocked : ((∃ name, c = .var name d) ∨
          ∃ T n cons αs τs υs ηs z φ, c = .adt T n cons αs τs υs ηs (some z) φ) →
          HasType D Δ (K.killOpt α) ∅ w τ_p ∨
            ∃ (Q : PathElems) (e' : PathElem) (R' : PathElems) (y d' : Value),
              e :: R = Q ++ e' :: R' ∧ Read c Q y ∧ y.childAt e' = some d' ∧
              Read d' R' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
              ((∃ name, y = .var name d') ∨
                ∃ T n cons αs τs υs ηs z φ, y = .adt T n cons αs τs υs ηs (some z) φ) :=
        fun hb => .inr ⟨[], e, R, c, d, rfl, .base rfl rfl, hcd, hdR, hb⟩
      by_cases hv : ∃ name, c = .var name d
      · exact hblocked (.inl hv)
      by_cases ha : ∃ T n cons αs τs υs ηs z φ, c = .adt T n cons αs τs υs ηs (some z) φ
      · exact hblocked (.inr ha)
      have hr1 : Read c [e] d := Read.cons_iff.mpr ⟨d, hcd, .base rfl rfl⟩
      have hsd := hs.child hD hwf hlive hcd (fun name h => hv ⟨name, h⟩)
        (fun T n cons αs τs υs ηs z φ h => ha ⟨T, n, cons, αs, τs, υs, ηs, z, φ, h⟩)
      rcases Forgettable.killStep_or_blocked hD hsd (hwf.read_at hr1)
          (fun η hη => hlive η (hr1.hidden_subset η hη)) hdR
        with hk | ⟨Q, e', R', y, d', rfl, hQ, hy, hR', hb⟩
      · exact .inl hk
      · exact .inr ⟨e :: Q, e', R', y, d', rfl, Read.cons_iff.mpr ⟨d, hcd, hQ⟩, hy, hR', hb⟩

end BorrowCheck.LLBCA

end
