module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.HiddenWrapWalk

/-! # The anchor walks across a write that keeps the walk structure

Writing a value `x` at a path `⟨i, P⟩` in place of the value `cur` stored there keeps
`cyclic_sets_covered` when `x` relates to `cur` in one of two ways (`WwShape`):

* both are inert leaves (no child, no cyclic head), e.g. a literal replaced by a tagged literal
  (Reorg-FreshSymbolic); no edge is inserted;
* `x` wraps `cur` as its only child under an edge `e₀` that an anchor walk crosses without
  changing its set, e.g. a conditional built around `cur` (Reorg-AddIfThenElse); the paths
  through the cut gain the edge `e₀`.

The values at the strict ancestors of the cut keep their constructor (the write rewrites only
below them), so every `OuterSharedLoans` walk of the source is matched by a walk of the result
with the same sets, reaching the related path (`OuterSharedLoans.ww_fwd`). The halves of a
cyclic pair of the result come from a pair of the source, so the source's anchor walk covers
them (`CyclicSetsCovered.wrapWrite`). This generalizes the hidden-loan wrap of
`HiddenWrapWalk` to an arbitrary inserted edge. -/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Path correspondence for a write at `cut` inserting the projections `W` above the old
    value: paths outside the cut are unchanged, paths inside it gain `W` right after the cut. -/
inductive WwNested (cut W source target : PathElems) : Prop where
  | outside : ¬ cut <+: source → target = source → WwNested cut W source target
  | inside : ∀ {Q}, source = cut ++ Q → target = cut ++ (W ++ Q) → WwNested cut W source target

theorem WwNested.functional {cut W source target target' : PathElems}
    (h : WwNested cut W source target) (h' : WwNested cut W source target') :
    target = target' := by
  cases h with
  | outside hn he =>
      cases h' with
      | outside _ he' => exact he.trans he'.symm
      | inside hs _ => exact (hn (hs ▸ List.prefix_append cut _)).elim
  | inside hs ht =>
      cases h' with
      | outside hn _ => exact (hn (hs ▸ List.prefix_append cut _)).elim
      | inside hs' ht' =>
          have he := List.append_cancel_left (hs.symm.trans hs')
          subst he
          exact ht.trans ht'.symm

/-- `WwNested` at the environment level: only the paths of the written root `i` move. -/
def Env.WwPath (i : Nat) (cut W : PathElems) (source target : Path) : Prop :=
  source.pos = target.pos ∧
    (source.pos = i → WwNested cut W source.projs target.projs) ∧
    (source.pos ≠ i → source.projs = target.projs)

theorem Env.WwPath.at {i : Nat} {cut W P Q : PathElems} (h : WwNested cut W P Q) :
    Env.WwPath i cut W ⟨i, P⟩ ⟨i, Q⟩ :=
  ⟨rfl, fun _ => h, fun hn => (hn rfl).elim⟩

theorem Env.WwPath.away {i : Nat} {cut W : PathElems} (π : Path) (hi : π.pos ≠ i) :
    Env.WwPath i cut W π π :=
  ⟨rfl, fun he => (hi he).elim, fun _ => rfl⟩

theorem Env.WwPath.functional {i : Nat} {cut W : PathElems} {source target target' : Path}
    (h : Env.WwPath i cut W source target) (h' : Env.WwPath i cut W source target') :
    target = target' := by
  have hpos := h.1.symm.trans h'.1
  have hprojs : target.projs = target'.projs := by
    by_cases hi : source.pos = i
    · exact (h.2.1 hi).functional (h'.2.1 hi)
    · exact (h.2.2 hi).symm.trans (h'.2.2 hi)
  cases target
  cases target'
  cases hpos
  cases hprojs
  rfl

theorem Env.WwPath.append {i : Nat} {cut W : PathElems} {source target : Path}
    (h : Env.WwPath i cut W source target ∧ Env.NotAboveCut i cut source) (e : PathElem) :
    Env.WwPath i cut W (source ++ [e]) (target ++ [e]) ∧
      Env.NotAboveCut i cut (source ++ [e]) := by
  obtain ⟨⟨hpos, hin, hout⟩, hna⟩ := h
  refine ⟨⟨by simpa using hpos, fun hi => ?_, fun hi => ?_⟩, fun ⟨hi, hp, hne⟩ => ?_⟩
  · simp only [Path.append_pos, Path.append_projs] at hi ⊢
    cases hin hi with
    | outside hn he =>
        refine .outside (fun hc => ?_) (by rw [he])
        rcases List.prefix_concat_iff.mp hc with hc | hc
        · exact hna ⟨hi, hc ▸ List.prefix_append _ _, by
            intro he'
            have := congrArg List.length hc
            rw [he', List.length_append] at this
            simp at this⟩
        · exact hn hc
    | inside hs ht => exact .inside (by rw [hs, List.append_assoc]) (by rw [ht]; simp)
  · simp only [Path.append_pos, Path.append_projs] at hi ⊢
    rw [hout hi]
  · simp only [Path.append_pos, Path.append_projs] at hi hp hne
    exact hna ⟨hi, (List.prefix_append _ _).trans hp, fun he => by
      rw [he] at hp
      have := hp.length_le
      simp only [List.length_append, List.length_singleton] at this
      omega⟩

/-- The cut itself, inside the written value, is reached after the inserted projections. -/
theorem Env.WwPath.cut {i : Nat} {cut W : PathElems} :
    Env.WwPath i cut W ⟨i, cut⟩ ⟨i, cut ++ W⟩ :=
  Env.WwPath.at (.inside (Q := []) (by simp) (by simp))

/-- How the new value `x` written at the cut relates to the old value `cur`: both are inert
    leaves (nothing inserted), or `x` has `cur` as its only child, under an edge `e₀` that a walk
    crosses from the empty set to the empty set. A walk reaches a cut at a mutable path only with
    the empty set (`OuterSharedLoans.ww_fwd`), so a filtering edge (a reserved loan) qualifies. -/
inductive WwShape (Γ : LftCtx) (cur x : Value) : PathElems → Prop where
  | leaf : (∀ e, cur.childAt e = none) → cur.cycleHead = none → (∀ e, x.childAt e = none) →
      WwShape Γ cur x []
  | wrap {e₀ : PathElem} : (∀ e c, x.childAt e = some c → e = e₀ ∧ c = cur) →
      x.childAt e₀ = some cur →
      (∀ {Ω₁ : Env} {Α' : BC.LftSet} {ρ ρ' : Path} {Ps : Projs},
        OuterSharedLoans Γ Ω₁ ∅ (ρ ++ [e₀]) cur Ps Α' ρ' →
        OuterSharedLoans Γ Ω₁ ∅ ρ x Ps Α' ρ') →
      WwShape Γ cur x [e₀]

/-- A walk from an inert leaf stops at once. -/
theorem OuterSharedLoans.of_inert {Γ : LftCtx} {Ω : Env} {Α Α' : BC.LftSet} {π π' : Path}
    {v : Value} {Ps : Projs} (hc : ∀ e, v.childAt e = none) (hh : v.cycleHead = none)
    (h : OuterSharedLoans Γ Ω Α π v Ps Α' π') : Ps = [] ∧ Α' = Α ∧ π' = π := by
  cases h with
  | base hP => exact ⟨hP, rfl, rfl⟩
  | ifThenElse hv _ =>
      subst hv
      exact absurd (hc .ifThenElse) (by simp [Value.childAt])
  | derefBox hv _ _ =>
      subst hv
      exact absurd (hc .deref) (by simp [Value.childAt])
  | derefMutBorrow hv _ _ =>
      subst hv
      exact absurd (hc .deref) (by simp [Value.childAt])
  | enterSharedLoan hv _ =>
      subst hv
      exact absurd (hc .loan) (by simp [Value.childAt])
  | enterVirtualMutLoan hv _ =>
      subst hv
      exact absurd (hc .loan) (by simp [Value.childAt])
  | enterFakeMutLoan hv _ =>
      subst hv
      exact absurd (hc .loan) (by simp [Value.childAt])
  | cyclicMutLoan hv _ _ =>
      subst hv
      simp [Value.cycleHead] at hh
  | cyclicResBorrow hv _ _ _ =>
      subst hv
      simp [Value.cycleHead] at hh
  | enterVirtualBottom hv _ =>
      subst hv
      exact absurd (hc .bot) (by simp [Value.childAt])
  | enterActivatedResBorrow hv _ =>
      subst hv
      exact absurd (hc .loan) (by simp [Value.childAt])
  | enterResLoan hv _ =>
      subst hv
      exact absurd (hc .loan) (by simp [Value.childAt])
  | enterActivatedResLoan hv _ =>
      subst hv
      exact absurd (hc .loan) (by simp [Value.childAt])
  | enterGhost hv _ =>
      subst hv
      exact absurd (hc .loan) (by simp [Value.childAt])
  | @fieldTuple _ _ _ _ _ _ _ j _ _ hv hg _ _ =>
      subst hv
      have h := hc (.field j)
      simp only [Value.childAt] at h
      rw [h] at hg
      cases hg
  | @fieldAdt _ _ _ _ _ _ _ _ _ _ _ _ _ f _ _ hv hg _ _ =>
      subst hv
      have h := hc (.field f)
      simp only [Value.childAt] at h
      rw [h] at hg
      cases hg

/-- The child of a mutable read's step is read mutably. -/
theorem MutRead.cons_child {v c w : Value} {e : PathElem} {Pi : PathElems}
    (h : MutRead v (e :: Pi) w) (hc : v.childAt e = some c) : MutRead c Pi w := by
  cases h with
  | base hP _ => cases hP
  | derefBox hv hP hi | derefMutBorrow hv hP hi | fakeMutLoan hv hP hi | resLoan hv hP hi
  | virtualBottom hv hP hi | ghost hv hP hi =>
      subst hv
      injection hP with he hQ
      subst he hQ
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hi
  | fieldTuple hv hg hP hi | fieldAdt hv hg hP hi =>
      subst hv
      injection hP with he hQ
      subst he hQ
      simp only [Value.childAt] at hc
      rw [hg] at hc
      cases hc
      exact hi

/-- A mutable read through a prefix continues mutably from the value read there. -/
theorem MutRead.of_prefix {root m w : Value} {Q S : PathElems}
    (h : MutRead root (Q ++ S) w) (hr : Read root Q m) : MutRead m S w := by
  induction Q generalizing root with
  | nil =>
      have he := hr.det (.base rfl rfl)
      subst he
      simpa using h
  | cons e Q ih =>
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      exact ih (h.cons_child hc) hr'

/-- Mutable reads compose. -/
theorem MutRead.append {a b c : Value} {P Q : PathElems} (h₁ : MutRead a P b)
    (h₂ : MutRead b Q c) : MutRead a (P ++ Q) c := by
  induction h₁ with
  | base hP hv =>
      subst hP hv
      exact h₂
  | derefBox hv hP _ ih =>
      subst hP
      exact .derefBox hv rfl (ih h₂)
  | derefMutBorrow hv hP _ ih =>
      subst hP
      exact .derefMutBorrow hv rfl (ih h₂)
  | fakeMutLoan hv hP _ ih =>
      subst hP
      exact .fakeMutLoan hv rfl (ih h₂)
  | resLoan hv hP _ ih =>
      subst hP
      exact .resLoan hv rfl (ih h₂)
  | virtualBottom hv hP _ ih =>
      subst hP
      exact .virtualBottom hv rfl (ih h₂)
  | ghost hv hP _ ih =>
      subst hP
      exact .ghost hv rfl (ih h₂)
  | fieldTuple hv hg hP _ ih =>
      subst hP
      exact .fieldTuple hv hg rfl (ih h₂)
  | fieldAdt hv hg hP _ ih =>
      subst hP
      exact .fieldAdt hv hg rfl (ih h₂)

/-- A mutable read crosses no shared loan. -/
theorem MutRead.shrLoan_nil {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {u w : Value}
    {S : PathElems} (h : MutRead (.shrLoan vis ℓ α u) S w) : S = [] := by
  cases h with
  | base hP _ => exact hP
  | derefBox hv _ _ | derefMutBorrow hv _ _ | fakeMutLoan hv _ _ | resLoan hv _ _
  | virtualBottom hv _ _ | ghost hv _ _ | fieldTuple hv _ _ _ | fieldAdt hv _ _ _ => cases hv

/-- A child of a position that is not a strict ancestor of the cut is not an ancestor of it
    (nor the cut itself). -/
theorem Env.NotAboveCut.child_empty {i : Nat} {P : PathElems} {π : Path} {B : BC.LftSet}
    (hna : Env.NotAboveCut i P π) (e : PathElem) :
    (π ++ [e]).pos = i ∧ (π ++ [e]).projs <+: P → B = ∅ := by
  rintro ⟨hi, hp⟩
  simp only [Path.append_pos, Path.append_projs] at hi hp
  refine (hna ⟨hi, (List.prefix_append _ _).trans hp, fun he => ?_⟩).elim
  rw [he] at hp
  have := hp.length_le
  simp only [List.length_append, List.length_singleton] at this
  omega

/-- Correspondence of a walk position before and after writing `x` at `⟨i, P⟩` in place of
    `cur`: off the strict ancestors of the cut the value is unchanged and the path related;
    at the cut the new value is `x`; strictly above the cut the new value is the old one with
    `x` written below. -/
inductive WwCorr (i : Nat) (P W : PathElems) (cur x : Value) :
    Path → Value → Path → Value → Prop where
  | same {π ρ : Path} {v : Value} : Env.WwPath i P W π ρ → Env.NotAboveCut i P π →
      WwCorr i P W cur x π v ρ v
  | atCut {π ρ : Path} {v v₁ : Value} : π = ⟨i, P⟩ → ρ = ⟨i, P⟩ → v = cur → v₁ = x →
      WwCorr i P W cur x π v ρ v₁
  | above {π ρ : Path} {v v₁ : Value} {Q S : PathElems} : π = ⟨i, Q⟩ → ρ = ⟨i, Q⟩ →
      S ≠ [] → P = Q ++ S → Write v S x v₁ → MutRead v S cur → WwCorr i P W cur x π v ρ v₁

namespace WwCorr

variable {i : Nat} {P W : PathElems} {cur x : Value}

theorem same_child {π ρ : Path} {c : Value} (hn : Env.WwPath i P W π ρ)
    (hna : Env.NotAboveCut i P π) (e : PathElem) :
    WwCorr i P W cur x (π ++ [e]) c (ρ ++ [e]) c :=
  have h := Env.WwPath.append ⟨hn, hna⟩ e
  .same h.1 h.2

/-- The child of the old value at the cut corresponds to the child of the inner value. -/
theorem cut_child {c : Value} (e : PathElem) :
    WwCorr i P W cur x ((⟨i, P⟩ : Path) ++ [e]) c ((⟨i, P ++ W⟩ : Path) ++ [e]) c :=
  same_child Env.WwPath.cut (HwCorr.notAbove_of_prefix i (List.prefix_refl P)) e

theorem above_child {Q S Pi : PathElems} {e : PathElem} {v c c₁ : Value}
    (hP : P = Q ++ S) (hS : S = e :: Pi) (hrd : MutRead v S cur)
    (hc : v.childAt e = some c) (hw : Write c Pi x c₁) :
    WwCorr i P W cur x ((⟨i, Q⟩ : Path) ++ [e]) c ((⟨i, Q⟩ : Path) ++ [e]) c₁ := by
  subst hS
  have hr := hrd.cons_child hc
  cases Pi with
  | nil =>
      refine .atCut ?_ ?_ (hr.toRead.det (.base rfl rfl)).symm ?_
      · rw [hP]; rfl
      · rw [hP]; rfl
      · cases hw with
        | base _ ho => exact ho
        | _ => contradiction
  | cons e' Pi =>
      exact .above (Q := Q ++ [e]) (S := e' :: Pi) rfl rfl (by simp) (by simp [hP]) hw hr

theorem above_other {Q S Pi : PathElems} {e e₀ : PathElem} {c : Value}
    (hP : P = Q ++ S) (hS : S = e₀ :: Pi) (hne : e ≠ e₀) :
    WwCorr i P W cur x ((⟨i, Q⟩ : Path) ++ [e]) c ((⟨i, Q⟩ : Path) ++ [e]) c := by
  subst hS hP
  refine .same ⟨rfl, fun _ => .outside ?_ rfl, fun _ => rfl⟩ ?_
  · intro h
    simp only [Path.append_projs] at h
    rw [List.prefix_append_right_inj, List.cons_prefix_cons] at h
    exact hne h.1.symm
  · rintro ⟨-, h, -⟩
    simp only [Path.append_projs] at h
    rw [List.prefix_append_right_inj, List.cons_prefix_cons] at h
    exact hne h.1

theorem above_base {Q S : PathElems} (hP : P = Q ++ S) (hS : S ≠ []) :
    Env.WwPath i P W ⟨i, Q⟩ ⟨i, Q⟩ := by
  refine ⟨rfl, fun _ => .outside ?_ rfl, fun _ => rfl⟩
  intro h
  have hlen : (Q ++ S).length ≤ Q.length := by rw [← hP]; exact h.length_le
  rw [List.length_append] at hlen
  exact hS (List.length_eq_zero_iff.mp (by omega))

/-- Elimination of a correspondence for a walk: at the cut the walk of the result first crosses
    the inserted edge (or, for an inert leaf, stops at once). -/
theorem fwd_elim_outer {Γ : LftCtx} {Ω₁ : Env} {π π_e ρ : Path} {v v₁ : Value}
    {Ps : Projs} {Α Α' B : BC.LftSet} (hsh : WwShape Γ cur x W) (hAB : Α ⊆ B)
    (hB : π.pos = i ∧ π.projs <+: P → B = ∅)
    (hc : WwCorr i P W cur x π v ρ v₁)
    (hsame : ∀ {ρ : Path} {B₀ : BC.LftSet}, Α ⊆ B₀ → Env.WwPath i P W π ρ →
      Env.NotAboveCut i P π →
      ∃ B' ρ_e, Env.WwPath i P W π_e ρ_e ∧ OuterSharedLoans Γ Ω₁ B₀ ρ v Ps B' ρ_e ∧
        Α' ⊆ B')
    (habove : ∀ {Q S : PathElems}, π = ⟨i, Q⟩ → S ≠ [] → P = Q ++ S →
      Write v S x v₁ → MutRead v S cur →
      ∃ B' ρ_e, Env.WwPath i P W π_e ρ_e ∧ OuterSharedLoans Γ Ω₁ B π v₁ Ps B' ρ_e ∧
        Α' ⊆ B') :
    ∃ B' ρ_e, Env.WwPath i P W π_e ρ_e ∧ OuterSharedLoans Γ Ω₁ B ρ v₁ Ps B' ρ_e ∧
      Α' ⊆ B' := by
  cases hc with
  | same hn hna => exact hsame hAB hn hna
  | atCut hπ hρ hv hv₁ =>
      subst hπ hρ hv₁ hv
      have hna : Env.NotAboveCut i P ⟨i, P⟩ := HwCorr.notAbove_of_prefix i (List.prefix_refl P)
      cases hsh with
      | leaf hc hh hx =>
          obtain ⟨B', ρ_e, hn, hp, hsub⟩ :=
            hsame hAB
              (Env.WwPath.at (cut := P) (W := []) (P := P) (Q := P)
                (.inside (Q := []) (List.append_nil P).symm (by simp))) hna
          obtain ⟨hPs, rfl, rfl⟩ := OuterSharedLoans.of_inert hc hh hp
          exact ⟨_, _, hn, .base hPs, hsub⟩
      | wrap _ _ hcross =>
          obtain rfl : B = ∅ := hB ⟨rfl, List.prefix_refl P⟩
          obtain ⟨B', ρ_e, hn, hp, hsub⟩ := hsame hAB Env.WwPath.cut hna
          exact ⟨B', ρ_e, hn, hcross hp, hsub⟩
  | above hπ hρ hS hP hw hr =>
      subst hπ hρ
      exact habove rfl hS hP hw hr

end WwCorr

theorem EnvRead.ww_child {Ω₀ : Env} {π : Path} {v c : Value} {e : PathElem}
    (hr : EnvRead Ω₀ π v) (hc : v.childAt e = some c) : EnvRead Ω₀ (π ++ [e]) c :=
  EnvRead.append (π₀ := π.projs) hr (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)

section WwWalk

variable {Γ : LftCtx} {Ω : Env} {i : Nat} {P W : PathElems} {root cur x out : Value}

theorem WwCorr.cmb_fwd {Ω₁ : Env} {π ρ : Path} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {vc u₁ : Value}
    (hsh : WwShape Γ cur x W)
    (hc : WwCorr i P W cur x π (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c vc) ρ u₁)
    (hr : EnvRead Ω₁ ρ u₁) :
    ∃ ρ'' vc₁, EnvRead Ω₁ ρ'' (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c vc₁) ∧
      WwCorr i P W cur x (π ++ [PathElem.cycle]) vc (ρ'' ++ [PathElem.cycle]) vc₁ := by
  cases hc with
  | same hn hna => exact ⟨ρ, vc, hr, WwCorr.same_child hn hna _⟩
  | atCut hπ hρ hv hv₁ =>
      subst hπ hρ hv₁
      subst hv
      cases hsh with
      | leaf _ hh _ => simp [Value.cycleHead] at hh
      | wrap _ hx _ => exact ⟨_, vc, EnvRead.ww_child hr hx, WwCorr.cut_child _⟩
  | above hπ hρ hS hP hw hr' =>
      subst hπ hρ
      cases hw with
      | cyclicMutBorrow h1 h2 h3 hw' =>
          cases h1
          subst h3
          exact ⟨_, _, hr, WwCorr.above_child hP h2 hr' rfl hw'⟩
      | base h1 _ => exact (hS h1).elim
      | _ => contradiction

theorem WwCorr.crl_fwd {Ω₁ : Env} {π ρ : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    {vc u₁ : Value}
    (hsh : WwShape Γ cur x W)
    (hc : WwCorr i P W cur x π (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs vc) ρ u₁)
    (hr : EnvRead Ω₁ ρ u₁) :
    ∃ ρ'' vc₁, EnvRead Ω₁ ρ'' (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs vc₁) ∧
      WwCorr i P W cur x (π ++ [PathElem.loan]) vc (ρ'' ++ [PathElem.loan]) vc₁ := by
  cases hc with
  | same hn hna => exact ⟨ρ, vc, hr, WwCorr.same_child hn hna _⟩
  | atCut hπ hρ hv hv₁ =>
      subst hπ hρ hv₁
      subst hv
      cases hsh with
      | leaf _ hh _ => simp [Value.cycleHead] at hh
      | wrap _ hx _ => exact ⟨_, vc, EnvRead.ww_child hr hx, WwCorr.cut_child _⟩
  | above hπ hρ hS hP hw hr' =>
      subst hπ hρ
      cases hw with
      | cyclicResLoan h1 h2 h3 hw' =>
          cases h1
          subst h3
          exact ⟨_, _, hr, WwCorr.above_child hP h2 hr' rfl hw'⟩
      | base h1 _ => exact (hS h1).elim
      | _ => contradiction

variable (hl : Ω.lookup i = some root) (hcur : MutRead root P cur)
  (hwrite : Write root P x out) (hsh : WwShape Γ cur x W)
include hl hcur hwrite hsh

omit hwrite hsh in
/-- The content of a cyclic node is never an ancestor of a cut at a mutable path (nor the cut
    itself): the cyclic node would be a strict ancestor, which a mutable read never crosses. -/
theorem Env.ww_jump_empty {σ : Path} {u : Value} {e : PathElem} {B : BC.LftSet}
    (hr : EnvRead Ω σ u) (hu : u.mutableSpineHead = false) :
    (σ ++ [e]).pos = i ∧ (σ ++ [e]).projs <+: P → B = ∅ := by
  rintro ⟨hi, hp⟩
  obtain ⟨j, R⟩ := σ
  simp only [Path.append_pos, Path.append_projs] at hi hp
  subst hi
  cases hr with
  | base hlook hread =>
      rw [hl] at hlook
      cases hlook
      have hne : R ≠ P := fun he => by
        rw [he] at hp
        have := hp.length_le
        simp only [List.length_append, List.length_singleton] at this
        omega
      have h := MutRead.ancestor_head hcur hread ((List.prefix_append _ _).trans hp) hne
      rw [hu] at h
      cases h

theorem Env.ww_corr_fwd {π : Path} {w : Value} (hr : EnvRead Ω π w) :
    ∃ ρ w', WwCorr i P W cur x π w ρ w' ∧ EnvRead (Ω.update i out) ρ w' := by
  classical
  obtain ⟨j, Q⟩ := π
  cases hr with
  | @base r hlook' hread =>
      by_cases hi : j = i
      · subst hi
        obtain rfl : r = root := Option.some.inj (hlook'.symm.trans hl)
        have hl' := Env.lookup_update_self (t' := out) hl
        by_cases hp : P <+: Q
        · obtain ⟨S, rfl⟩ := hp
          obtain ⟨mid, hleft, hright⟩ := hread.split
          have he := hleft.det hcur.toRead
          subst mid
          cases S with
          | nil =>
              have he := hright.det (.base rfl rfl)
              subst he
              exact ⟨⟨j, P⟩, x, .atCut (by simp) rfl rfl rfl,
                .base hl' hwrite.readback⟩
          | cons e S =>
              cases hsh with
              | leaf hc _ _ =>
                  obtain ⟨c, hc', -⟩ := Read.cons_iff.mp hright
                  rw [hc e] at hc'
                  cases hc'
              | @wrap e₀ _ hx _ =>
                  refine ⟨⟨j, P ++ (e₀ :: e :: S)⟩, w,
                    .same (Env.WwPath.at (.inside rfl rfl))
                      (HwCorr.notAbove_of_prefix j (List.prefix_append P _)),
                    .base hl' (hwrite.readback.append (Read.cons_iff.mpr ⟨cur, hx, hright⟩))⟩
        · by_cases hq : Q <+: P
          · obtain ⟨S, rfl⟩ := hq
            have hS : S ≠ [] := by
              rintro rfl
              exact hp (by simp)
            obtain ⟨mid, mid', hreadMid, hwriteMid, hwriteOuter⟩ := Write.split hwrite
            have he := hreadMid.det hread
            subst mid
            exact ⟨⟨j, Q⟩, mid', .above rfl rfl hS rfl hwriteMid (hcur.of_prefix hread),
              .base hl' hwriteOuter.readback⟩
          · refine ⟨⟨j, Q⟩, w, .same (Env.WwPath.at (.outside hp rfl)) ?_,
              .base hl' ((hwrite.read_disjoint_value ⟨hp, hq⟩).mpr hread)⟩
            rintro ⟨-, h, -⟩
            exact hq h
      · refine ⟨⟨j, Q⟩, w, .same (.away _ hi) (fun h => hi h.1), .base ?_ hread⟩
        simpa only [Env.lookup_update_ne (Ne.symm hi)] using hlook'

theorem Env.ww_corr_back {ρ : Path} {w' : Value} (hr : EnvRead (Ω.update i out) ρ w') :
    ∃ π w, WwCorr i P W cur x π w ρ w' ∧ EnvRead Ω π w := by
  obtain ⟨j, R⟩ := ρ
  cases hr with
  | @base r hlook' hread =>
      by_cases hi : j = i
      · subst hi
        obtain rfl : r = out :=
          Option.some.inj (hlook'.symm.trans (Env.lookup_update_self hl))
        rcases write_read_cases hwrite hread with ⟨hdisj, hold⟩ | ⟨S, rfl, hnew⟩ |
          ⟨S, hp, hS, mid, hold, hw⟩
        · refine ⟨⟨j, R⟩, w', .same (Env.WwPath.at (.outside hdisj.1 rfl)) ?_,
            .base hl hold⟩
          rintro ⟨-, h, -⟩
          exact hdisj.2 h
        · cases S with
          | nil =>
              have he := hnew.det (.base rfl rfl)
              subst he
              exact ⟨⟨j, P⟩, cur, .atCut rfl (by simp) rfl rfl, .base hl hcur.toRead⟩
          | cons e S =>
              obtain ⟨c, hc, hi'⟩ := Read.cons_iff.mp hnew
              cases hsh with
              | leaf _ _ hx =>
                  rw [hx e] at hc
                  cases hc
              | wrap hxc _ _ =>
                  obtain ⟨rfl, rfl⟩ := hxc e c hc
                  exact ⟨⟨j, P ++ S⟩, w',
                    .same (Env.WwPath.at (.inside rfl rfl))
                      (HwCorr.notAbove_of_prefix j (List.prefix_append P S)),
                    .base hl (hcur.toRead.append hi')⟩
        · subst hp
          exact ⟨⟨j, R⟩, mid, .above rfl rfl hS rfl hw (hcur.of_prefix hold), .base hl hold⟩
      · refine ⟨⟨j, R⟩, w', .same (.away _ hi) (fun h => hi h.1), .base ?_ hread⟩
        simpa only [Env.lookup_update_ne (Ne.symm hi)] using hlook'

/-- **Forward transport of an `OuterSharedLoans` walk across the write**, from a larger
    starting set: at the cut the walk crosses the inserted edge and it reaches the related path
    with a larger set. A position at or above the cut is reached only with the empty set: a
    mutable path crosses no shared loan and no cyclic node, and the filters of its mutable
    borrows and reserved loans keep the empty set empty. -/
theorem OuterSharedLoans.ww_fwd {Α Α' : BC.LftSet} {π π_e : Path}
    {v : Value} {Ps : Projs} (h : OuterSharedLoans Γ Ω Α π v Ps Α' π_e) :
    ∀ {ρ : Path} {v₁ : Value} {B : BC.LftSet}, Α ⊆ B →
      (π.pos = i ∧ π.projs <+: P → B = ∅) → WwCorr i P W cur x π v ρ v₁ →
      ∃ B' ρ_e, Env.WwPath i P W π_e ρ_e ∧
        OuterSharedLoans Γ (Ω.update i out) B ρ v₁ Ps B' ρ_e ∧ Α' ⊆ B' := by
  induction h with
  | base hP =>
      intro ρ v₁ B hAB hB hc
      refine WwCorr.fwd_elim_outer hsh hAB hB hc (fun hB₀ hn _ => ⟨_, _, hn, .base hP, hB₀⟩)
        (fun hπ hS hPeq _ _ => ?_)
      subst hπ
      exact ⟨B, _, WwCorr.above_base hPeq hS, .base hP, hAB⟩
  | ifThenElse hv _ ih =>
      intro ρ v₁ B hAB hB hc
      subst hv
      refine WwCorr.fwd_elim_outer hsh hAB hB hc (fun hB₀ hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨B', ρ_e, hne, hp, hsub⟩ := ih hB₀ (hna.child_empty _) (WwCorr.same_child hn hna _)
        exact ⟨B', ρ_e, hne, .ifThenElse rfl hp, hsub⟩
      · subst hπ
        cases hw with
        | ifThenElse h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨B', ρ_e, hne, hp, hsub⟩ :=
              ih hAB (fun _ => hB ⟨rfl, _, hPeq.symm⟩) (WwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨B', ρ_e, hne, .ifThenElse rfl hp, hsub⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | derefBox hv hP _ ih =>
      intro ρ v₁ B hAB hB hc
      subst hv
      refine WwCorr.fwd_elim_outer hsh hAB hB hc (fun hB₀ hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨B', ρ_e, hne, hp, hsub⟩ := ih hB₀ (hna.child_empty _) (WwCorr.same_child hn hna _)
        exact ⟨B', ρ_e, hne, .derefBox rfl hP hp, hsub⟩
      · subst hπ
        cases hw with
        | derefBox h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨B', ρ_e, hne, hp, hsub⟩ :=
              ih hAB (fun _ => hB ⟨rfl, _, hPeq.symm⟩) (WwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨B', ρ_e, hne, .derefBox rfl hP hp, hsub⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hP _ ih =>
      intro ρ v₁ B hAB hB hc
      subst hv
      refine WwCorr.fwd_elim_outer hsh hAB hB hc (fun hB₀ hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨B', ρ_e, hne, hp, hsub⟩ := ih (BC.LftSet.filterLe_mono hB₀)
          (hna.child_empty _) (WwCorr.same_child hn hna _)
        exact ⟨B', ρ_e, hne, .derefMutBorrow rfl hP hp, hsub⟩
      · subst hπ
        cases hw with
        | derefMutBorrow h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨B', ρ_e, hne, hp, hsub⟩ :=
              ih (BC.LftSet.filterLe_mono hAB)
                (fun _ => by rw [hB ⟨rfl, _, hPeq.symm⟩]; exact BC.LftSet.filterLe_empty)
                (WwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨B', ρ_e, hne, .derefMutBorrow rfl hP hp, hsub⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | @enterSharedLoan Α _ _ _ _ _ vis _ α _ hv _ ih =>
      intro ρ v₁ B hAB hB hc
      subst hv
      have hins : ∀ {X : BC.LftSet}, Α ⊆ X →
          (if vis then insert α Α else Α) ⊆ (if vis then insert α X else X) := by
        intro X hX
        cases vis with
        | false => exact hX
        | true => exact Finset.insert_subset_insert _ hX
      refine WwCorr.fwd_elim_outer hsh hAB hB hc (fun hB₀ hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨B', ρ_e, hne, hp, hsub⟩ := ih (hins hB₀) (hna.child_empty _) (WwCorr.same_child hn hna _)
        exact ⟨B', ρ_e, hne, .enterSharedLoan rfl hp, hsub⟩
      · exact (hS hr.shrLoan_nil).elim
  | enterVirtualMutLoan hv _ ih =>
      intro ρ v₁ B hAB hB hc
      subst hv
      refine WwCorr.fwd_elim_outer hsh hAB hB hc (fun hB₀ hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨B', ρ_e, hne, hp, hsub⟩ := ih hB₀ (hna.child_empty _) (WwCorr.same_child hn hna _)
        exact ⟨B', ρ_e, hne, .enterVirtualMutLoan rfl hp, hsub⟩
      · subst hπ
        cases hw with
        | virtualMutLoan h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨B', ρ_e, hne, hp, hsub⟩ :=
              ih hAB (fun _ => hB ⟨rfl, _, hPeq.symm⟩) (WwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨B', ρ_e, hne, .enterVirtualMutLoan rfl hp, hsub⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | enterFakeMutLoan hv _ ih =>
      intro ρ v₁ B hAB hB hc
      subst hv
      refine WwCorr.fwd_elim_outer hsh hAB hB hc (fun hB₀ hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨B', ρ_e, hne, hp, hsub⟩ := ih hB₀ (hna.child_empty _) (WwCorr.same_child hn hna _)
        exact ⟨B', ρ_e, hne, .enterFakeMutLoan rfl hp, hsub⟩
      · subst hπ
        cases hw with
        | fakeMutLoan h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨B', ρ_e, hne, hp, hsub⟩ :=
              ih hAB (fun _ => hB ⟨rfl, _, hPeq.symm⟩) (WwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨B', ρ_e, hne, .enterFakeMutLoan rfl hp, hsub⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | cyclicMutLoan hv hb _ ih =>
      intro ρ v₁ B hAB hB hc
      subst hv
      refine WwCorr.fwd_elim_outer hsh hAB hB hc (fun _ _ _ => ?_) (fun _ hS _ hw _ => ?_)
      · obtain ⟨ρ', u₁, hc', hr'⟩ := Env.ww_corr_fwd hl hcur hwrite hsh hb
        obtain ⟨ρ'', vc₁, hrb', hcc⟩ := WwCorr.cmb_fwd hsh hc' hr'
        obtain ⟨B', ρ_e, hne, hp, hsub⟩ :=
          ih (subset_refl _) (Env.ww_jump_empty hl hcur hb rfl) hcc
        exact ⟨B', ρ_e, hne, .cyclicMutLoan rfl hrb' hp, hsub⟩
      · cases hw with
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | cyclicResBorrow hv hP hrl _ ih =>
      intro ρ v₁ B hAB hB hc
      subst hv
      refine WwCorr.fwd_elim_outer hsh hAB hB hc (fun _ _ _ => ?_) (fun _ hS _ hw _ => ?_)
      · obtain ⟨ρ', u₁, hc', hr'⟩ := Env.ww_corr_fwd hl hcur hwrite hsh hrl
        obtain ⟨ρ'', vc₁, hrl', hcc⟩ := WwCorr.crl_fwd hsh hc' hr'
        obtain ⟨B', ρ_e, hne, hp, hsub⟩ :=
          ih (subset_refl _) (Env.ww_jump_empty hl hcur hrl rfl) hcc
        exact ⟨B', ρ_e, hne, .cyclicResBorrow rfl hP hrl' hp, hsub⟩
      · cases hw with
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | enterVirtualBottom hv _ ih =>
      intro ρ v₁ B hAB hB hc
      subst hv
      refine WwCorr.fwd_elim_outer hsh hAB hB hc (fun hB₀ hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨B', ρ_e, hne, hp, hsub⟩ := ih hB₀ (hna.child_empty _) (WwCorr.same_child hn hna _)
        exact ⟨B', ρ_e, hne, .enterVirtualBottom rfl hp, hsub⟩
      · subst hπ
        cases hw with
        | bot h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨B', ρ_e, hne, hp, hsub⟩ :=
              ih hAB (fun _ => hB ⟨rfl, _, hPeq.symm⟩) (WwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨B', ρ_e, hne, .enterVirtualBottom rfl hp, hsub⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | enterActivatedResBorrow hv _ ih =>
      intro ρ v₁ B hAB hB hc
      subst hv
      refine WwCorr.fwd_elim_outer hsh hAB hB hc (fun hB₀ hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨B', ρ_e, hne, hp, hsub⟩ := ih hB₀ (hna.child_empty _) (WwCorr.same_child hn hna _)
        exact ⟨B', ρ_e, hne, .enterActivatedResBorrow rfl hp, hsub⟩
      · subst hπ
        cases hw with
        | activatedResBorrow h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨B', ρ_e, hne, hp, hsub⟩ :=
              ih hAB (fun _ => hB ⟨rfl, _, hPeq.symm⟩) (WwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨B', ρ_e, hne, .enterActivatedResBorrow rfl hp, hsub⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | enterResLoan hv _ ih =>
      intro ρ v₁ B hAB hB hc
      subst hv
      refine WwCorr.fwd_elim_outer hsh hAB hB hc (fun hB₀ hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨B', ρ_e, hne, hp, hsub⟩ := ih (BC.LftSet.filterLe_mono hB₀)
          (hna.child_empty _) (WwCorr.same_child hn hna _)
        exact ⟨B', ρ_e, hne, .enterResLoan rfl hp, hsub⟩
      · subst hπ
        cases hw with
        | resLoan h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨B', ρ_e, hne, hp, hsub⟩ :=
              ih (BC.LftSet.filterLe_mono hAB)
                (fun _ => by rw [hB ⟨rfl, _, hPeq.symm⟩]; exact BC.LftSet.filterLe_empty)
                (WwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨B', ρ_e, hne, .enterResLoan rfl hp, hsub⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | enterActivatedResLoan hv _ ih =>
      intro ρ v₁ B hAB hB hc
      subst hv
      refine WwCorr.fwd_elim_outer hsh hAB hB hc (fun hB₀ hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨B', ρ_e, hne, hp, hsub⟩ := ih hB₀ (hna.child_empty _) (WwCorr.same_child hn hna _)
        exact ⟨B', ρ_e, hne, .enterActivatedResLoan rfl hp, hsub⟩
      · subst hπ
        cases hw with
        | activatedResLoan h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨B', ρ_e, hne, hp, hsub⟩ :=
              ih hAB (fun _ => hB ⟨rfl, _, hPeq.symm⟩) (WwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨B', ρ_e, hne, .enterActivatedResLoan rfl hp, hsub⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | enterGhost hv _ ih =>
      intro ρ v₁ B hAB hB hc
      subst hv
      refine WwCorr.fwd_elim_outer hsh hAB hB hc (fun hB₀ hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨B', ρ_e, hne, hp, hsub⟩ := ih hB₀ (hna.child_empty _) (WwCorr.same_child hn hna _)
        exact ⟨B', ρ_e, hne, .enterGhost rfl hp, hsub⟩
      · subst hπ
        cases hw with
        | ghost h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨B', ρ_e, hne, hp, hsub⟩ :=
              ih hAB (fun _ => hB ⟨rfl, _, hPeq.symm⟩) (WwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨B', ρ_e, hne, .enterGhost rfl hp, hsub⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | @fieldTuple _ _ _ _ _ _ vs j _ _ hv hg hP _ ih =>
      intro ρ v₁ B hAB hB hc
      subst hv
      refine WwCorr.fwd_elim_outer hsh hAB hB hc (fun hB₀ hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨B', ρ_e, hne, hp, hsub⟩ := ih hB₀ (hna.child_empty _) (WwCorr.same_child hn hna _)
        exact ⟨B', ρ_e, hne, .fieldTuple rfl hg hP hp, hsub⟩
      · subst hπ
        cases hw with
        | @fieldTuple _ _ _ _ c₁ _ j' _ _ h1 h2 h3 h4 hw' =>
            cases h1
            subst h4
            by_cases hj : j = j'
            · subst hj
              rw [hg] at h2
              cases h2
              obtain ⟨B', ρ_e, hne, hp, hsub⟩ :=
                ih hAB (fun _ => hB ⟨rfl, _, hPeq.symm⟩) (WwCorr.above_child hPeq h3 hr hg hw')
              refine ⟨B', ρ_e, hne, .fieldTuple rfl ?_ hP hp, hsub⟩
              simp [(List.getElem?_eq_some_iff.mp hg).1]
            · obtain ⟨B', ρ_e, hne, hp, hsub⟩ :=
                ih hAB (fun _ => hB ⟨rfl, _, hPeq.symm⟩) (WwCorr.above_other hPeq h3 (by simpa using hj))
              refine ⟨B', ρ_e, hne, .fieldTuple rfl ?_ hP hp, hsub⟩
              rw [List.getElem?_set_ne (Ne.symm hj)]
              exact hg
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | @fieldAdt _ _ _ _ _ _ _ _ _ _ _ υs _ f _ _ hv hg hP _ ih =>
      intro ρ v₁ B hAB hB hc
      subst hv
      refine WwCorr.fwd_elim_outer hsh hAB hB hc (fun hB₀ hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨B', ρ_e, hne, hp, hsub⟩ := ih hB₀ (hna.child_empty _) (WwCorr.same_child hn hna _)
        exact ⟨B', ρ_e, hne, .fieldAdt rfl hg hP hp, hsub⟩
      · subst hπ
        cases hw with
        | @fieldAdt _ _ _ _ c₁ _ _ _ _ _ _ _ f' _ _ h1 h2 h3 h4 hw' =>
            cases h1
            subst h4
            by_cases hj : f = f'
            · subst hj
              rw [hg] at h2
              cases h2
              obtain ⟨B', ρ_e, hne, hp, hsub⟩ :=
                ih hAB (fun _ => hB ⟨rfl, _, hPeq.symm⟩) (WwCorr.above_child hPeq h3 hr hg hw')
              refine ⟨B', ρ_e, hne, .fieldAdt rfl ?_ hP hp, hsub⟩
              simp [(List.getElem?_eq_some_iff.mp hg).1]
            · obtain ⟨B', ρ_e, hne, hp, hsub⟩ :=
                ih hAB (fun _ => hB ⟨rfl, _, hPeq.symm⟩) (WwCorr.above_other hPeq h3 (by simpa using hj))
              refine ⟨B', ρ_e, hne, .fieldAdt rfl ?_ hP hp, hsub⟩
              rw [List.getElem?_set_ne (Ne.symm hj)]
              exact hg
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *

/-- A childless cyclic value of the result is a value of the source at the related path. -/
theorem Env.ww_leaf_origin (hx : x.cycleHead = none) {ρ : Path} {w : Value}
    (hr : EnvRead (Ω.update i out) ρ w) (hleaf : ∀ e, w.childAt e = none)
    (hcyc : w.cycleHead ≠ none) :
    ∃ σ, Env.WwPath i P W σ ρ ∧ EnvRead Ω σ w := by
  obtain ⟨σ, u, hc, hr₀⟩ := Env.ww_corr_back hl hcur hwrite hsh hr
  cases hc with
  | same hn _ => exact ⟨σ, hn, hr₀⟩
  | atCut _ _ _ hv₁ =>
      subst hv₁
      exact (hcyc hx).elim
  | above _ _ hS _ hw _ =>
      obtain ⟨e, S', rfl⟩ := List.exists_cons_of_ne_nil hS
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hw.readback
      simp [hleaf e] at hc

/-- A cyclic value of the result has a source value with the same cyclic head. -/
theorem Env.ww_cycleHead_origin (hx : x.cycleHead = none) {ρ : Path} {w : Value}
    (hr : EnvRead (Ω.update i out) ρ w) (hw : w.cycleHead ≠ none) :
    ∃ σ u, EnvRead Ω σ u ∧ u.cycleHead = w.cycleHead := by
  obtain ⟨σ, u, hc, hr₀⟩ := Env.ww_corr_back hl hcur hwrite hsh hr
  cases hc with
  | same _ _ => exact ⟨σ, _, hr₀, rfl⟩
  | atCut _ _ _ hv₁ =>
      subst hv₁
      exact (hw hx).elim
  | above _ _ hS _ hW _ => exact ⟨σ, u, hr₀, hW.cycleHead_eq hS⟩

/-- **The write preserves `cyclic_sets_covered`.** The halves of a cyclic pair of the result
    come from a pair of the source with the same head, the anchors (childless) at the related
    paths, and the source's anchor walk transports with a larger set
    (`OuterSharedLoans.ww_fwd`). -/
theorem CyclicSetsCovered.wrapWrite (hx : x.cycleHead = none) (h : CyclicSetsCovered Γ Ω) :
    CyclicSetsCovered Γ (Ω.update i out) := by
  constructor
  case left =>
    intro ρ_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c ρ_l vis α τ_f τs hb hl'
    obtain ⟨σ_l, hnl, hl₀⟩ := Env.ww_leaf_origin hl hcur hwrite hsh hx hl' (fun _ => rfl)
      (by simp [Value.cycleHead])
    obtain ⟨σ_b, u, hb₀, hu⟩ :=
      Env.ww_cycleHead_origin hl hcur hwrite hsh hx hb (by simp [Value.cycleHead])
    obtain ⟨β', p₀, p, c₀, c', v', rfl⟩ := Value.cycleHead_cmb hu
    obtain ⟨π_src, v_src, P_src, Α_l, hsrc, hwalk, hcov⟩ :=
      h.1 σ_b ℓ Α_c β' p₀ p c₀ c' v' σ_l vis α τ_f τs hb₀ hl₀
    obtain ⟨ρ_src, w_src, hcorr, hr'⟩ := Env.ww_corr_fwd hl hcur hwrite hsh hsrc
    obtain ⟨B', ρ_e, hne, hwalk', hsub⟩ :=
      OuterSharedLoans.ww_fwd hl hcur hwrite hsh hwalk (subset_refl _) (fun _ => rfl) hcorr
    rw [hne.functional hnl] at hwalk'
    exact ⟨ρ_src, w_src, P_src, B', hr', hwalk',
      CyclicSetsCovered.clause_retarget hcov (fun β hβ => Or.inl (hsub hβ))⟩
  case right =>
    intro ρ_l vis ℓ Α_c β₀ β τ_f τs v_c ρ_b β_b τ_b_0 τ_b τ_p τs' hl' hb
    obtain ⟨σ_b, hnb, hb₀⟩ := Env.ww_leaf_origin hl hcur hwrite hsh hx hb (fun _ => rfl)
      (by simp [Value.cycleHead])
    obtain ⟨σ_l, u, hl₀, hu⟩ :=
      Env.ww_cycleHead_origin hl hcur hwrite hsh hx hl' (by simp [Value.cycleHead])
    obtain ⟨vis', β', f', ts', c', rfl⟩ := Value.cycleHead_crl hu
    obtain ⟨π_src, v_src, P_src, Α_b, hsrc, hwalk, hcov⟩ :=
      h.2 σ_l vis' ℓ Α_c β₀ β' f' ts' c' σ_b β_b τ_b_0 τ_b τ_p τs' hl₀ hb₀
    obtain ⟨ρ_src, w_src, hcorr, hr'⟩ := Env.ww_corr_fwd hl hcur hwrite hsh hsrc
    obtain ⟨B', ρ_e, hne, hwalk', hsub⟩ :=
      OuterSharedLoans.ww_fwd hl hcur hwrite hsh hwalk (subset_refl _) (fun _ => rfl) hcorr
    rw [hne.functional hnb] at hwalk'
    exact ⟨ρ_src, w_src, P_src, B', hr', hwalk',
      CyclicSetsCovered.clause_retarget hcov
        (fun δ hδ => Or.inl (BC.LftSet.filterLe_mono hsub hδ))⟩

end WwWalk

/-! ### Restarting an anchor walk below a mutable cut

A walk that starts at a strict ancestor of a cut at a mutable path carries the empty set down
to where it leaves the cut's spine, so it can be restarted there with the empty set. This lets
`cyclic_sets_covered` follow a value moved out of a mutable place (`CyclicSetsCovered.moveOut`):
the source walks are restarted at positions whose values survive the move. -/

section Restart

variable {Γ : LftCtx} {Ω : Env} {i : Nat} {P : PathElems} {root cur : Value}

/-- A position strictly above the cut holds a value of the mutable spine. -/
theorem Env.spineHead_of_above (hl : Ω.lookup i = some root) (hcur : MutRead root P cur)
    {π : Path} {v : Value} (hr : EnvRead Ω π v) (hna : ¬ Env.NotAboveCut i P π) :
    v.mutableSpineHead = true := by
  obtain ⟨j, R⟩ := π
  obtain ⟨hj, hp, hne⟩ := Classical.not_not.mp hna
  simp only at hj hp hne
  subst hj
  cases hr with
  | base hlook hread =>
      rw [hl] at hlook
      cases hlook
      exact MutRead.ancestor_head hcur hread hp hne

/-- A child of a position that is not a strict ancestor of the cut is not one either. -/
theorem Env.NotAboveCut.child {π : Path} (hna : Env.NotAboveCut i P π) (e : PathElem) :
    Env.NotAboveCut i P (π ++ [e]) := by
  rintro ⟨hi, hp, -⟩
  exact hna.child_empty (B := ({none} : BC.LftSet)) e ⟨hi, hp⟩ |> fun h => by simp at h

/-- A position holding a value off the mutable spine is not a strict ancestor of the cut. -/
theorem Env.NotAboveCut.of_head
    (hsp : ∀ {π : Path} {v : Value}, EnvRead Ω π v → ¬ Env.NotAboveCut i P π →
      v.mutableSpineHead = true)
    {π : Path} {v : Value} (hr : EnvRead Ω π v) (hv : v.mutableSpineHead = false) :
    Env.NotAboveCut i P π := by
  by_contra hc
  rw [hsp hr hc] at hv
  cases hv

/-- Case split on whether a read position is a strict ancestor of the cut. -/
theorem Env.NotAboveCut.byCases {π : Path} {v : Value} (_ : EnvRead Ω π v) {C : Prop}
    (h₁ : Env.NotAboveCut i P π → C) (h₂ : ¬ Env.NotAboveCut i P π → C) : C := by
  by_cases h : Env.NotAboveCut i P π
  · exact h₁ h
  · exact h₂ h

/-- **Restart of a walk below a mutable cut.** A walk from the empty set ending off the strict
    ancestors of the cut is, from the first position off them, a walk from the empty set to the
    same end. -/
theorem OuterSharedLoans.restart
    (hsp : ∀ {π : Path} {v : Value}, EnvRead Ω π v → ¬ Env.NotAboveCut i P π →
      v.mutableSpineHead = true)
    {Α Α' : BC.LftSet} {π π' : Path} {v : Value} {Ps : Projs}
    (h : OuterSharedLoans Γ Ω Α π v Ps Α' π') :
    Α = ∅ → EnvRead Ω π v → Env.NotAboveCut i P π' →
      ∃ σ u Ps', EnvRead Ω σ u ∧ Env.NotAboveCut i P σ ∧
        OuterSharedLoans Γ Ω ∅ σ u Ps' Α' π' := by
  induction h with
  | base hP =>
      intro hA hr hend
      subst hA
      exact ⟨_, _, _, hr, hend, .base hP⟩
  | ifThenElse hv hw _ =>
      intro hA hr _
      subst hA
      refine Env.NotAboveCut.byCases (i := i) (P := P) hr (fun hna => ?_) (fun hna => ?_)
      · exact ⟨_, _, _, hr, hna, .ifThenElse hv hw⟩
      · have hh := hsp hr hna
        subst hv
        simp [Value.mutableSpineHead] at hh
  | derefBox hv hP hw ih =>
      intro hA hr hend
      subst hA
      refine Env.NotAboveCut.byCases (i := i) (P := P) hr (fun hna => ?_) (fun hna => ?_)
      · exact ⟨_, _, _, hr, hna, .derefBox hv hP hw⟩
      · subst hv
        exact ih rfl (EnvRead.ww_child hr rfl) hend
  | derefMutBorrow hv hP hw ih =>
      intro hA hr hend
      subst hA
      refine Env.NotAboveCut.byCases (i := i) (P := P) hr (fun hna => ?_) (fun hna => ?_)
      · exact ⟨_, _, _, hr, hna, .derefMutBorrow hv hP hw⟩
      · subst hv
        exact ih BC.LftSet.filterLe_empty (EnvRead.ww_child hr rfl) hend
  | enterSharedLoan hv hw _ =>
      intro hA hr _
      subst hA
      refine Env.NotAboveCut.byCases (i := i) (P := P) hr (fun hna => ?_) (fun hna => ?_)
      · exact ⟨_, _, _, hr, hna, .enterSharedLoan hv hw⟩
      · have hh := hsp hr hna
        subst hv
        simp [Value.mutableSpineHead] at hh
  | enterVirtualMutLoan hv hw _ =>
      intro hA hr _
      subst hA
      refine Env.NotAboveCut.byCases (i := i) (P := P) hr (fun hna => ?_) (fun hna => ?_)
      · exact ⟨_, _, _, hr, hna, .enterVirtualMutLoan hv hw⟩
      · have hh := hsp hr hna
        subst hv
        simp [Value.mutableSpineHead] at hh
  | enterFakeMutLoan hv hw ih =>
      intro hA hr hend
      subst hA
      refine Env.NotAboveCut.byCases (i := i) (P := P) hr (fun hna => ?_) (fun hna => ?_)
      · exact ⟨_, _, _, hr, hna, .enterFakeMutLoan hv hw⟩
      · subst hv
        exact ih rfl (EnvRead.ww_child hr rfl) hend
  | cyclicMutLoan hv hb hw _ =>
      intro hA hr _
      subst hA
      refine Env.NotAboveCut.byCases (i := i) (P := P) hr (fun hna => ?_) (fun hna => ?_)
      · exact ⟨_, _, _, hr, hna, .cyclicMutLoan hv hb hw⟩
      · have hh := hsp hr hna
        subst hv
        simp [Value.mutableSpineHead] at hh
  | cyclicResBorrow hv hP hrl hw _ =>
      intro hA hr _
      subst hA
      refine Env.NotAboveCut.byCases (i := i) (P := P) hr (fun hna => ?_) (fun hna => ?_)
      · exact ⟨_, _, _, hr, hna, .cyclicResBorrow hv hP hrl hw⟩
      · have hh := hsp hr hna
        subst hv
        simp [Value.mutableSpineHead] at hh
  | enterVirtualBottom hv hw ih =>
      intro hA hr hend
      subst hA
      refine Env.NotAboveCut.byCases (i := i) (P := P) hr (fun hna => ?_) (fun hna => ?_)
      · exact ⟨_, _, _, hr, hna, .enterVirtualBottom hv hw⟩
      · subst hv
        exact ih rfl (EnvRead.ww_child hr rfl) hend
  | enterActivatedResBorrow hv hw _ =>
      intro hA hr _
      subst hA
      refine Env.NotAboveCut.byCases (i := i) (P := P) hr (fun hna => ?_) (fun hna => ?_)
      · exact ⟨_, _, _, hr, hna, .enterActivatedResBorrow hv hw⟩
      · have hh := hsp hr hna
        subst hv
        simp [Value.mutableSpineHead] at hh
  | enterResLoan hv hw ih =>
      intro hA hr hend
      subst hA
      refine Env.NotAboveCut.byCases (i := i) (P := P) hr (fun hna => ?_) (fun hna => ?_)
      · exact ⟨_, _, _, hr, hna, .enterResLoan hv hw⟩
      · subst hv
        exact ih BC.LftSet.filterLe_empty (EnvRead.ww_child hr rfl) hend
  | enterActivatedResLoan hv hw _ =>
      intro hA hr _
      subst hA
      refine Env.NotAboveCut.byCases (i := i) (P := P) hr (fun hna => ?_) (fun hna => ?_)
      · exact ⟨_, _, _, hr, hna, .enterActivatedResLoan hv hw⟩
      · have hh := hsp hr hna
        subst hv
        simp [Value.mutableSpineHead] at hh
  | enterGhost hv hw ih =>
      intro hA hr hend
      subst hA
      refine Env.NotAboveCut.byCases (i := i) (P := P) hr (fun hna => ?_) (fun hna => ?_)
      · exact ⟨_, _, _, hr, hna, .enterGhost hv hw⟩
      · subst hv
        exact ih rfl (EnvRead.ww_child hr rfl) hend
  | fieldTuple hv hg hP hw ih =>
      intro hA hr hend
      subst hA
      refine Env.NotAboveCut.byCases (i := i) (P := P) hr (fun hna => ?_) (fun hna => ?_)
      · exact ⟨_, _, _, hr, hna, .fieldTuple hv hg hP hw⟩
      · subst hv
        exact ih rfl (EnvRead.ww_child hr hg) hend
  | fieldAdt hv hg hP hw ih =>
      intro hA hr hend
      subst hA
      refine Env.NotAboveCut.byCases (i := i) (P := P) hr (fun hna => ?_) (fun hna => ?_)
      · exact ⟨_, _, _, hr, hna, .fieldAdt hv hg hP hw⟩
      · subst hv
        exact ih rfl (EnvRead.ww_child hr hg) hend

/-- `OuterSharedLoans.relocate` for a walk off the strict ancestors of a mutable cut: the path
    map need only commute with projections there. -/
theorem OuterSharedLoans.relocate_below {Ω' : Env}
    (hsp : ∀ {π : Path} {v : Value}, EnvRead Ω π v → ¬ Env.NotAboveCut i P π →
      v.mutableSpineHead = true) (f : Path → Path)
    (hf : ∀ (π : Path) (Q : PathElems), Env.NotAboveCut i P π → f (π ++ Q) = f π ++ Q)
    (hr : ∀ {π : Path} {v : Value}, v.IsCyclic → EnvRead Ω π v → EnvRead Ω' (f π) v)
    {Α Α' : BC.LftSet} {π π' : Path} {v : Value} {Ps : Projs}
    (h : OuterSharedLoans Γ Ω Α π v Ps Α' π') :
    Env.NotAboveCut i P π → OuterSharedLoans Γ Ω' Α (f π) v Ps Α' (f π') := by
  induction h with
  | base hP => exact fun _ => .base hP
  | ifThenElse hv _ ih =>
      intro hna
      have h := ih (hna.child _)
      rw [hf _ _ hna] at h
      exact .ifThenElse hv h
  | derefBox hv hP _ ih =>
      intro hna
      have h := ih (hna.child _)
      rw [hf _ _ hna] at h
      exact .derefBox hv hP h
  | derefMutBorrow hv hP _ ih =>
      intro hna
      have h := ih (hna.child _)
      rw [hf _ _ hna] at h
      exact .derefMutBorrow hv hP h
  | enterSharedLoan hv _ ih =>
      intro hna
      have h := ih (hna.child _)
      rw [hf _ _ hna] at h
      exact .enterSharedLoan hv h
  | enterVirtualMutLoan hv _ ih =>
      intro hna
      have h := ih (hna.child _)
      rw [hf _ _ hna] at h
      exact .enterVirtualMutLoan hv h
  | enterFakeMutLoan hv _ ih =>
      intro hna
      have h := ih (hna.child _)
      rw [hf _ _ hna] at h
      exact .enterFakeMutLoan hv h
  | cyclicMutLoan hv hb _ ih =>
      intro _
      have hnb := Env.NotAboveCut.of_head hsp hb rfl
      have h := ih (hnb.child _)
      rw [hf _ _ hnb] at h
      exact .cyclicMutLoan hv (hr trivial hb) h
  | cyclicResBorrow hv hP hrl _ ih =>
      intro _
      have hnb := Env.NotAboveCut.of_head hsp hrl rfl
      have h := ih (hnb.child _)
      rw [hf _ _ hnb] at h
      exact .cyclicResBorrow hv hP (hr trivial hrl) h
  | enterVirtualBottom hv _ ih =>
      intro hna
      have h := ih (hna.child _)
      rw [hf _ _ hna] at h
      exact .enterVirtualBottom hv h
  | enterActivatedResBorrow hv _ ih =>
      intro hna
      have h := ih (hna.child _)
      rw [hf _ _ hna] at h
      exact .enterActivatedResBorrow hv h
  | enterResLoan hv _ ih =>
      intro hna
      have h := ih (hna.child _)
      rw [hf _ _ hna] at h
      exact .enterResLoan hv h
  | enterActivatedResLoan hv _ ih =>
      intro hna
      have h := ih (hna.child _)
      rw [hf _ _ hna] at h
      exact .enterActivatedResLoan hv h
  | enterGhost hv _ ih =>
      intro hna
      have h := ih (hna.child _)
      rw [hf _ _ hna] at h
      exact .enterGhost hv h
  | fieldTuple hv hi hP _ ih =>
      intro hna
      have h := ih (hna.child _)
      rw [hf _ _ hna] at h
      exact .fieldTuple hv hi hP h
  | fieldAdt hv hf' hP _ ih =>
      intro hna
      have h := ih (hna.child _)
      rw [hf _ _ hna] at h
      exact .fieldAdt hv hf' hP h

/-- A cyclic value is off the mutable spine. -/
theorem Value.IsCyclic.spineHead {v : Value} (h : v.IsCyclic) : v.mutableSpineHead = false := by
  cases v with
  | cyclicMutBorrow | cyclicMutLoan | cyclicResLoan | cyclicResBorrow => rfl
  | _ => exact h.elim

/-- A value with a cyclic head is cyclic. -/
theorem Value.IsCyclic.of_cycleHead {v : Value} (h : v.cycleHead ≠ none) : v.IsCyclic := by
  cases v with
  | cyclicMutBorrow | cyclicMutLoan | cyclicResLoan | cyclicResBorrow => trivial
  | _ => exact h rfl

/-- A cyclic value has a cyclic head. -/
theorem Value.IsCyclic.cycleHead_ne {v : Value} (h : v.IsCyclic) : v.cycleHead ≠ none := by
  cases v with
  | cyclicMutBorrow | cyclicMutLoan | cyclicResLoan | cyclicResBorrow => simp [Value.cycleHead]
  | _ => exact h.elim

/-- **`cyclic_sets_covered` along a relocation off the strict ancestors of a mutable cut**: the
    path map need only commute with projections and carry the reads forward off those ancestors
    (their values may change); the source walks are restarted below them
    (`OuterSharedLoans.restart`). -/
theorem CyclicSetsCovered.relocate_mut {Γ : LftCtx} {Ω Ω' : Env} {i : Nat} {P : PathElems}
    (hsp : ∀ {π : Path} {v : Value}, EnvRead Ω π v → ¬ Env.NotAboveCut i P π →
      v.mutableSpineHead = true)
    (f : Path → Path)
    (hf : ∀ (π : Path) (Q : PathElems), Env.NotAboveCut i P π → f (π ++ Q) = f π ++ Q)
    (hfwd : ∀ {π : Path} {w : Value}, EnvRead Ω π w → Env.NotAboveCut i P π →
      EnvRead Ω' (f π) w)
    (hback : ∀ {π : Path} {w : Value}, w.IsCyclic → EnvRead Ω' π w →
      ∃ π₀, EnvRead Ω π₀ w ∧ f π₀ = π)
    (h : CyclicSetsCovered Γ Ω) : CyclicSetsCovered Γ Ω' := by
  have hcyc : ∀ {π : Path} {w : Value}, w.IsCyclic → EnvRead Ω π w →
      Env.NotAboveCut i P π :=
    fun hw hr => Env.NotAboveCut.of_head hsp hr hw.spineHead
  have htr : ∀ {π_src : Path} {v_src : Value} {P_src : Projs} {Α_l : BC.LftSet} {π_e : Path}
      {u : Value}, EnvRead Ω π_src v_src → OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_l π_e →
      u.IsCyclic → EnvRead Ω π_e u →
      ∃ σ w P', EnvRead Ω' σ w ∧
        OuterSharedLoans Γ Ω' ∅ σ w P' Α_l (f π_e) := by
    intro π_src v_src P_src Α_l π_e u hsrc hwalk hu hue
    obtain ⟨σ, w, P', hσ, hnσ, hw'⟩ := hwalk.restart hsp rfl hsrc (hcyc hu hue)
    exact ⟨f σ, w, P', hfwd hσ hnσ,
      hw'.relocate_below hsp f hf (fun hc hr => hfwd hr (hcyc hc hr)) hnσ⟩
  constructor
  case left =>
    intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c π_l vis α τ_f τs hb hl'
    obtain ⟨π_b₀, hb₀, -⟩ := hback (by trivial) hb
    obtain ⟨π_l₀, hl₀, rfl⟩ := hback (by trivial) hl'
    obtain ⟨π_src, v_src, P_src, Α_l, hsrc, hwalk, hcov⟩ :=
      h.1 π_b₀ ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c π_l₀ vis α τ_f τs hb₀ hl₀
    obtain ⟨σ, w, P', hσ, hw'⟩ := htr hsrc hwalk (by trivial) hl₀
    exact ⟨σ, w, P', Α_l, hσ, hw', hcov⟩
  case right =>
    intro π_l vis ℓ Α_c β₀ β τ_f τs v_c π_b β_b τ_b_0 τ_b τ_p τs' hl' hb
    obtain ⟨π_l₀, hl₀, -⟩ := hback (by trivial) hl'
    obtain ⟨π_b₀, hb₀, rfl⟩ := hback (by trivial) hb
    obtain ⟨π_src, v_src, P_src, Α_b, hsrc, hwalk, hcov⟩ :=
      h.2 π_l₀ vis ℓ Α_c β₀ β τ_f τs v_c π_b₀ β_b τ_b_0 τ_b τ_p τs' hl₀ hb₀
    obtain ⟨σ, w, P', hσ, hw'⟩ := htr hsrc hwalk (by trivial) hb₀
    exact ⟨σ, w, P', Α_b, hσ, hw', hcov⟩

/-- **Moving a value out of a mutable place keeps `cyclic_sets_covered`.** The value `cur` at
    `⟨i, P⟩` is replaced by `x` (which holds no cyclic value) and a value `y` is pushed as an
    anonymous binding; the part `c` of `cur` below `D` (the rest of `cur` being the spine down to
    `D`) is found in `y` below `W'`, and the cyclic values of `y` all lie in that part. The pairs
    move with `c`; an anchor walk is restarted off the strict ancestors of `⟨i, P ++ D⟩`
    (`OuterSharedLoans.restart`) and relocated (`OuterSharedLoans.relocate_below`). -/
theorem CyclicSetsCovered.moveOut {Γ : LftCtx} {Ω : Env} {i : Nat} {P D W' : PathElems}
    {root cur c x out y : Value}
    (hl : Ω.lookup i = some root) (hmr : MutRead root (P ++ D) c) (hcur : Read root P cur)
    (hwrite : Write root P x out) (hD : ∀ S w, Read cur S w → S <+: D ∨ D <+: S)
    (hy : Read y W' c) (hyc : ∀ S w, Read y S w → w.IsCyclic → W' <+: S)
    (hx : ∀ S w, Read x S w → ¬ w.IsCyclic)
    (h : CyclicSetsCovered Γ Ω) : CyclicSetsCovered Γ (Env.consAnon y (Ω.update i out)) := by
  classical
  have hsp : ∀ {π : Path} {v : Value}, EnvRead Ω π v → ¬ Env.NotAboveCut i (P ++ D) π →
      v.mutableSpineHead = true := fun hr hna => Env.spineHead_of_above hl hmr hr hna
  let f : Path → Path := fun π =>
    if π.pos = i ∧ (P ++ D) <+: π.projs then ⟨0, W' ++ π.projs.drop (P ++ D).length⟩
    else ⟨π.pos + 1, π.projs⟩
  have hfin : ∀ Q, f ⟨i, P ++ D ++ Q⟩ = ⟨0, W' ++ Q⟩ := by
    intro Q
    simp only [f, List.prefix_append, and_self, ↓reduceIte, List.drop_left']
  have hfout : ∀ π : Path, ¬ (π.pos = i ∧ (P ++ D) <+: π.projs) → f π = ⟨π.pos + 1, π.projs⟩ := by
    intro π hn
    simp only [f, hn, ↓reduceIte]
  have hf : ∀ (π : Path) (Q : PathElems), Env.NotAboveCut i (P ++ D) π →
      f (π ++ Q) = f π ++ Q := by
    intro π Q hna
    by_cases hin : π.pos = i ∧ (P ++ D) <+: π.projs
    · obtain ⟨j, R⟩ := π
      obtain ⟨hj, S, rfl⟩ := hin
      simp only at hj
      subst hj
      have e1 : (⟨j, P ++ D ++ S⟩ : Path) ++ Q = ⟨j, P ++ D ++ (S ++ Q)⟩ := by
        change (⟨j, P ++ D ++ S ++ Q⟩ : Path) = _
        simp only [List.append_assoc]
      rw [e1, hfin, hfin]
      change (⟨0, W' ++ (S ++ Q)⟩ : Path) = ⟨0, W' ++ S ++ Q⟩
      simp only [List.append_assoc]
    · have hout : ¬ ((π ++ Q).pos = i ∧ (P ++ D) <+: (π ++ Q).projs) := by
        rintro ⟨hi, hp⟩
        simp only [Path.append_pos, Path.append_projs] at hi hp
        rcases Nat.le_total (P ++ D).length π.projs.length with hle | hle
        · exact hin ⟨hi, List.prefix_of_prefix_length_le hp (List.prefix_append _ _) hle⟩
        · have hp' := List.prefix_of_prefix_length_le (List.prefix_append _ _) hp hle
          by_cases he : π.projs = P ++ D
          · exact hin ⟨hi, he ▸ List.prefix_refl _⟩
          · exact hna ⟨hi, hp', he⟩
      rw [hfout _ hout, hfout _ hin]
      rfl
  have hfwd : ∀ {π : Path} {w : Value}, EnvRead Ω π w → Env.NotAboveCut i (P ++ D) π →
      EnvRead (Env.consAnon y (Ω.update i out)) (f π) w := by
    intro π w hr hna
    obtain ⟨j, R⟩ := π
    cases hr with
    | @base r hlook hread =>
        by_cases hj : j = i
        · subst hj
          rw [hl] at hlook
          cases hlook
          by_cases hin : (P ++ D) <+: R
          · obtain ⟨Q, rfl⟩ := hin
            obtain ⟨m, hm, hmQ⟩ := hread.split
            have he := hm.det hmr.toRead
            subst he
            rw [hfin]
            exact consAnon_envRead_zero.mpr (hy.append hmQ)
          · rw [hfout ⟨j, R⟩ (fun h => hin h.2)]
            refine consAnon_envRead_succ.mpr (.base (Env.lookup_update_self hl) ?_)
            have hdisj : PathElems.Disjoint P R := by
              refine ⟨fun hPR => ?_, fun hRP => ?_⟩
              · obtain ⟨S, rfl⟩ := hPR
                obtain ⟨m, hm, hmS⟩ := hread.split
                have he := hm.det hcur
                subst he
                rcases hD S w hmS with hS | hS
                · have hp : P ++ S <+: P ++ D := (List.prefix_append_right_inj P).mpr hS
                  by_cases he : P ++ S = P ++ D
                  · exact hin (he ▸ List.prefix_refl _)
                  · exact hna ⟨rfl, hp, he⟩
                · exact hin ((List.prefix_append_right_inj P).mpr hS)
              · have hp : R <+: P ++ D := hRP.trans (List.prefix_append _ _)
                by_cases he : R = P ++ D
                · exact hin (he ▸ List.prefix_refl _)
                · exact hna ⟨rfl, hp, he⟩
            exact (hwrite.read_disjoint_value hdisj).mpr hread
        · rw [hfout ⟨j, R⟩ (fun h => hj h.1)]
          refine consAnon_envRead_succ.mpr (.base ?_ hread)
          rw [Env.lookup_update_ne (Ne.symm hj)]
          exact hlook
  have hback : ∀ {π : Path} {w : Value}, w.IsCyclic →
      EnvRead (Env.consAnon y (Ω.update i out)) π w → ∃ π₀, EnvRead Ω π₀ w ∧ f π₀ = π := by
    intro π w hw hr
    obtain ⟨j, R⟩ := π
    cases j with
    | zero =>
        have hR := consAnon_envRead_zero.mp hr
        obtain ⟨Q, rfl⟩ := hyc R w hR hw
        obtain ⟨m, hm, hmQ⟩ := hR.split
        have he := hm.det hy
        subst he
        exact ⟨⟨i, P ++ D ++ Q⟩, .base hl (hmr.toRead.append hmQ), hfin Q⟩
    | succ j =>
        have hR := consAnon_envRead_succ.mp hr
        cases hR with
        | @base r hlook hread =>
            by_cases hj : j = i
            · subst hj
              rw [Env.lookup_update_self hl] at hlook
              cases hlook
              rcases write_read_cases hwrite hread with ⟨hdisj, hold⟩ | ⟨S, rfl, hnew⟩ |
                ⟨S, hp, hS, mid, hold, hwm⟩
              · refine ⟨⟨j, R⟩, .base hl hold, hfout ⟨j, R⟩ ?_⟩
                rintro ⟨-, hin⟩
                exact hdisj.1 ((List.prefix_append _ _).trans hin)
              · exact (hx S w hnew hw).elim
              · subst hp
                have hm := MutRead.ancestor_head hmr hold
                  ((List.prefix_append _ _).trans (List.prefix_append _ _))
                  (fun he => hS (show S = [] ∧ D = [] by simpa [List.append_assoc] using he).1)
                have hcm : mid.IsCyclic :=
                  Value.IsCyclic.of_cycleHead ((hwm.cycleHead_eq hS).symm ▸ hw.cycleHead_ne)
                rw [hcm.spineHead] at hm
                cases hm
            · refine ⟨⟨j, R⟩, .base ?_ hread, hfout ⟨j, R⟩ (fun h => hj h.1)⟩
              rw [Env.lookup_update_ne (Ne.symm hj)] at hlook
              exact hlook
  exact CyclicSetsCovered.relocate_mut hsp f hf hfwd hback h

/-- `CyclicSetsCovered.moveOut` for an environment write. -/
theorem CyclicSetsCovered.moveOutEnv {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {D W' : PathElems}
    {root cur c x y : Value}
    (hl : Ω.lookup π.pos = some root) (hmr : MutRead root (π.projs ++ D) c)
    (hcur : Read root π.projs cur) (hw : EnvWrite Ω π x Ω')
    (hD : ∀ S w, Read cur S w → S <+: D ∨ D <+: S)
    (hy : Read y W' c) (hyc : ∀ S w, Read y S w → w.IsCyclic → W' <+: S)
    (hx : ∀ S w, Read x S w → ¬ w.IsCyclic)
    (h : CyclicSetsCovered Γ Ω) : CyclicSetsCovered Γ (Env.consAnon y Ω') := by
  cases hw with
  | base hl' hwr he =>
      cases Option.some.inj (hl'.symm.trans hl)
      subst he
      exact CyclicSetsCovered.moveOut hl hmr hcur hwr hD hy hyc hx h

/-- Borrowing the head anonymous value keeps every hidden constraint justified: a justifying
    shared loan or bottom read in the head is read one `deref` deeper, and its justifying read
    (inside it) is unchanged. -/
theorem HiddenConstraintsValid.consAnon_mutBorrow {Γ : LftCtx} {Ω : Env} {v : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
    (h : HiddenConstraintsValid Γ (Env.consAnon v Ω)) :
    HiddenConstraintsValid Γ (Env.consAnon (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) Ω) := by
  have hall : ∀ {π : Path} {w : Value}, EnvRead (Env.consAnon v Ω) π w →
      ∃ π', EnvRead (Env.consAnon (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) Ω) π' w := by
    intro π w hr
    obtain ⟨pos, Q⟩ := π
    cases pos with
    | zero =>
        exact ⟨⟨0, .deref :: Q⟩,
          consAnon_envRead_zero.mpr (Read.derefMutBorrow rfl rfl (consAnon_envRead_zero.mp hr))⟩
    | succ i => exact ⟨⟨i + 1, Q⟩, consAnon_envRead_succ.mpr (consAnon_envRead_succ.mp hr)⟩
  have hj : Env.JumpsIn (Env.consAnon v Ω) (Env.consAnon (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) Ω) :=
    ⟨fun hb => hall hb, fun hb => hall hb⟩
  intro c hc
  obtain ⟨v_l, w, hadt, hroot, hlog⟩ := h c hc
  refine ⟨v_l, w, hadt, ?_, hlog.of_jumpsIn hj⟩
  cases hroot with
  | sharedLoan hr hle =>
      obtain ⟨π', hr'⟩ := hall hr
      exact .sharedLoan hr' hle
  | bot hr =>
      obtain ⟨π', hr'⟩ := hall hr
      exact .bot hr'
  | anon hm =>
      rw [Env.bindings_consAnon] at hm
      rcases List.mem_cons.mp hm with he | hm
      · -- TODO(exadt-w3): a forgotten root (7e3b11d9) at the borrowed head temporary: below
        -- the new mutable borrow the path conditions need `λ ≤ α₀`, so the invariant must
        -- exclude a constraint whose only root is this temporary.
        exact sorry
      · exact .anon (by rw [Env.bindings_consAnon]; exact List.mem_cons_of_mem _ hm)

/-- **Swapping the head anonymous value into a mutable place keeps `cyclic_sets_covered`**
    (Eval-Assign): `w` is written at `π` in place of `old`, which is pushed. The pairs move with
    the values; the source walks are restarted below the strict ancestors of the place. -/
theorem CyclicSetsCovered.swap {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {root old w : Value}
    (hl : Ω.lookup π.pos = some root) (hmr : MutRead root π.projs old)
    (hw : EnvWrite Ω π w Ω') (h : CyclicSetsCovered Γ (Env.consAnon w Ω)) :
    CyclicSetsCovered Γ (Env.consAnon old Ω') := by
  classical
  obtain ⟨i, P⟩ := π
  cases hw with
  | @base o out hl' hwr he =>
      cases Option.some.inj (hl'.symm.trans hl)
      subst he
      simp only at hl hmr hwr
      have hsp : ∀ {ρ : Path} {v : Value}, EnvRead (Env.consAnon w Ω) ρ v →
          ¬ Env.NotAboveCut (i + 1) P ρ → v.mutableSpineHead = true := by
        intro ρ v hr hna
        obtain ⟨j, R⟩ := ρ
        obtain ⟨hj, hp, hne⟩ := Classical.not_not.mp hna
        simp only at hj hp hne
        subst hj
        exact Env.spineHead_of_above hl hmr (consAnon_envRead_succ.mp hr)
          (fun h' => h' ⟨rfl, hp, hne⟩)
      let f : Path → Path := fun ρ =>
        if ρ.pos = 0 then ⟨i + 1, P ++ ρ.projs⟩
        else if ρ.pos = i + 1 ∧ P <+: ρ.projs then ⟨0, ρ.projs.drop P.length⟩
        else ρ
      have hf0 : ∀ R, f ⟨0, R⟩ = ⟨i + 1, P ++ R⟩ := fun R => by simp [f]
      have hfin : ∀ Q, f ⟨i + 1, P ++ Q⟩ = ⟨0, Q⟩ := fun Q => by simp [f]
      have hfout : ∀ ρ : Path, ρ.pos ≠ 0 → ¬ (ρ.pos = i + 1 ∧ P <+: ρ.projs) → f ρ = ρ :=
        fun ρ h0 hn => by simp [f, h0, hn]
      have hf : ∀ (ρ : Path) (Q : PathElems), Env.NotAboveCut (i + 1) P ρ →
          f (ρ ++ Q) = f ρ ++ Q := by
        intro ρ Q hna
        obtain ⟨j, R⟩ := ρ
        by_cases h0 : j = 0
        · subst h0
          change f ⟨0, R ++ Q⟩ = f ⟨0, R⟩ ++ Q
          rw [hf0, hf0]
          change (⟨i + 1, P ++ (R ++ Q)⟩ : Path) = ⟨i + 1, P ++ R ++ Q⟩
          simp only [List.append_assoc]
        · by_cases hin : j = i + 1 ∧ P <+: R
          · obtain ⟨rfl, S, rfl⟩ := hin
            change f ⟨i + 1, P ++ S ++ Q⟩ = f ⟨i + 1, P ++ S⟩ ++ Q
            rw [List.append_assoc, hfin, hfin]
            rfl
          · have hout : ¬ (j = i + 1 ∧ P <+: R ++ Q) := by
              rintro ⟨hi, hp⟩
              rcases Nat.le_total P.length R.length with hle | hle
              · exact hin ⟨hi, List.prefix_of_prefix_length_le hp (List.prefix_append _ _) hle⟩
              · have hp' := List.prefix_of_prefix_length_le (List.prefix_append _ _) hp hle
                by_cases he : R = P
                · exact hin ⟨hi, he ▸ List.prefix_refl _⟩
                · exact hna ⟨hi, hp', he⟩
            change f ⟨j, R ++ Q⟩ = f ⟨j, R⟩ ++ Q
            rw [hfout ⟨j, R ++ Q⟩ h0 hout, hfout ⟨j, R⟩ h0 hin]
            rfl
      have hfwd : ∀ {ρ : Path} {v : Value}, EnvRead (Env.consAnon w Ω) ρ v →
          Env.NotAboveCut (i + 1) P ρ → EnvRead (Env.consAnon old (Ω.update i out)) (f ρ) v := by
        intro ρ v hr hna
        obtain ⟨j, R⟩ := ρ
        cases j with
        | zero =>
            rw [hf0]
            exact consAnon_envRead_succ.mpr (.base (Env.lookup_update_self hl)
              (hwr.readback.append (consAnon_envRead_zero.mp hr)))
        | succ j =>
            have hr' := consAnon_envRead_succ.mp hr
            cases hr' with
            | @base r hlook hread =>
                by_cases hj : j = i
                · subst hj
                  rw [hl] at hlook
                  cases hlook
                  by_cases hin : P <+: R
                  · obtain ⟨Q, rfl⟩ := hin
                    obtain ⟨m, hm, hmQ⟩ := hread.split
                    have he := hm.det hmr.toRead
                    subst he
                    rw [hfin]
                    exact consAnon_envRead_zero.mpr hmQ
                  · rw [hfout ⟨j + 1, R⟩ (by simp) (fun h' => hin h'.2)]
                    refine consAnon_envRead_succ.mpr (.base (Env.lookup_update_self hl) ?_)
                    refine (hwr.read_disjoint_value ⟨hin, fun hRP => ?_⟩).mpr hread
                    by_cases he : R = P
                    · exact hin (he ▸ List.prefix_refl _)
                    · exact hna ⟨rfl, hRP, he⟩
                · rw [hfout ⟨j + 1, R⟩ (by simp) (fun h' => hj (by simpa using h'.1))]
                  refine consAnon_envRead_succ.mpr (.base ?_ hread)
                  rw [Env.lookup_update_ne (Ne.symm hj)]
                  exact hlook
      have hback : ∀ {ρ : Path} {v : Value}, v.IsCyclic →
          EnvRead (Env.consAnon old (Ω.update i out)) ρ v →
          ∃ ρ₀, EnvRead (Env.consAnon w Ω) ρ₀ v ∧ f ρ₀ = ρ := by
        intro ρ v hv hr
        obtain ⟨j, R⟩ := ρ
        cases j with
        | zero =>
            exact ⟨⟨i + 1, P ++ R⟩, consAnon_envRead_succ.mpr
              (.base hl (hmr.toRead.append (consAnon_envRead_zero.mp hr))), hfin R⟩
        | succ j =>
            have hR := consAnon_envRead_succ.mp hr
            cases hR with
            | @base r hlook hread =>
                by_cases hj : j = i
                · subst hj
                  rw [Env.lookup_update_self hl] at hlook
                  cases hlook
                  rcases write_read_cases hwr hread with ⟨hdisj, hold⟩ | ⟨S, rfl, hnew⟩ |
                    ⟨S, hp, hS, mid, hold, hwm⟩
                  · exact ⟨⟨j + 1, R⟩, consAnon_envRead_succ.mpr (.base hl hold),
                      hfout ⟨j + 1, R⟩ (by simp) (fun h' => hdisj.1 h'.2)⟩
                  · exact ⟨⟨0, S⟩, consAnon_envRead_zero.mpr hnew, hf0 S⟩
                  · subst hp
                    have hm := MutRead.ancestor_head hmr hold (List.prefix_append _ _)
                      (fun he => hS (by simpa using he))
                    have hcm : mid.IsCyclic :=
                      Value.IsCyclic.of_cycleHead ((hwm.cycleHead_eq hS).symm ▸ hv.cycleHead_ne)
                    rw [hcm.spineHead] at hm
                    cases hm
                · refine ⟨⟨j + 1, R⟩, consAnon_envRead_succ.mpr (.base ?_ hread),
                    hfout ⟨j + 1, R⟩ (by simp) (fun h' => hj (by simpa using h'.1))⟩
                  rw [Env.lookup_update_ne (Ne.symm hj)] at hlook
                  exact hlook
      exact CyclicSetsCovered.relocate_mut hsp f hf hfwd hback h

end Restart

end BorrowCheck.LLBCA

end
