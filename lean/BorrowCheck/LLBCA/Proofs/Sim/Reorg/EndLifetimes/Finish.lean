import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule
import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC
import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeEndLifetimes
import BorrowCheck.LLBCA.Proofs.Typing.Shape

namespace BorrowCheck.LLBCA

theorem Value.EndLifetimes.read
    {Alpha : Finset Lifetime}
    {v v' r : Value} {P : BC.PathElems}
    (hend : v.EndLifetimes Alpha v')
    (hread : Read v P r) :
    ∃ r', Read v' P r' ∧ r.EndLifetimes Alpha r' := by
  induction hread generalizing v' with
  | base hP hr =>
      subst_vars
      exact ⟨v', Read.base rfl rfl, hend⟩
  | derefBox hv hP hread ih =>
      subst_vars
      simp only [Value.EndLifetimes] at hend
      obtain ⟨v'₀, rfl, hend₀⟩ := hend
      obtain ⟨r', hread', hr'⟩ := ih hend₀
      exact ⟨r', Read.derefBox rfl rfl hread', hr'⟩
  | derefMutBorrow hv hP hread ih =>
      subst_vars
      simp only [Value.EndLifetimes] at hend
      obtain ⟨τ'_p, v'_c, rfl, hp, hc⟩ := hend
      obtain ⟨r', hread', hr'⟩ := ih hc
      exact ⟨r', Read.derefMutBorrow rfl rfl hread', hr'⟩
  | deadMutBorrow hv hP hread ih =>
      subst_vars
      simp only [Value.EndLifetimes] at hend
      obtain ⟨τ'_p, τ'_c, v', rfl, hp, hc, hv⟩ := hend
      obtain ⟨r', hread', hr'⟩ := ih hv
      exact ⟨r', Read.deadMutBorrow rfl rfl hread', hr'⟩
  | deadShrBorrow hv hP hread ih =>
      subst_vars
      simp only [Value.EndLifetimes] at hend
      obtain ⟨τ', v', rfl, hτ, hv⟩ := hend
      obtain ⟨r', hread', hr'⟩ := ih hv
      exact ⟨r', Read.deadShrBorrow rfl rfl hread', hr'⟩
  | virtualMutLoan hv hP hread ih =>
      subst_vars
      simp only [Value.EndLifetimes] at hend
      obtain ⟨v'_c, τ'_f, τs', rfl, hc, hf, hs⟩ := hend
      obtain ⟨r', hread', hr'⟩ := ih hc
      exact ⟨r', Read.virtualMutLoan rfl rfl hread', hr'⟩
  | fakeMutLoan hv hP hread ih =>
      subst_vars
      simp only [Value.EndLifetimes] at hend
      obtain ⟨v'₀, rfl, hv'⟩ := hend
      obtain ⟨r', hread', hr'⟩ := ih hv'
      exact ⟨r', Read.fakeMutLoan rfl rfl hread', hr'⟩
  | bot hv hP hread ih =>
      subst_vars
      simp only [Value.EndLifetimes] at hend
      obtain ⟨v'₀, rfl, hv'⟩ := hend
      obtain ⟨r', hread', hr'⟩ := ih hv'
      exact ⟨r', Read.bot rfl rfl hread', hr'⟩
  | shrLoan hv hP hread ih =>
      subst_vars
      simp only [Value.EndLifetimes] at hend
      obtain ⟨v'₀, rfl, hv'⟩ := hend
      obtain ⟨r', hread', hr'⟩ := ih hv'
      exact ⟨r', Read.shrLoan rfl rfl hread', hr'⟩
  | fieldFst hv hP hread ih =>
      subst_vars
      simp only [Value.EndLifetimes] at hend
      obtain ⟨v'₀, v'₁, rfl, h₀, h₁⟩ := hend
      obtain ⟨r', hread', hr'⟩ := ih h₀
      exact ⟨r', Read.fieldFst rfl rfl hread', hr'⟩
  | fieldSnd hv hP hread ih =>
      subst_vars
      simp only [Value.EndLifetimes] at hend
      obtain ⟨v'₀, v'₁, rfl, h₀, h₁⟩ := hend
      obtain ⟨r', hread', hr'⟩ := ih h₁
      exact ⟨r', Read.fieldSnd rfl rfl hread', hr'⟩

private theorem List.Forall₂.getElem?_right
    {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys)
    {i : Nat} {x : α}
    (hx : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ R x y := by
  induction h generalizing i with
  | nil => simp at hx
  | cons hxy htail ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hx
          subst x
          exact ⟨_, by simp, hxy⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at hx
          obtain ⟨y, hy, hrel⟩ := ih hx
          exact ⟨y, by simpa using hy, hrel⟩

private theorem List.Forall₂.getElem?_left
    {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys)
    {i : Nat} {y : β}
    (hy : ys[i]? = some y) :
    ∃ x, xs[i]? = some x ∧ R x y := by
  induction h generalizing i with
  | nil => simp at hy
  | cons hxy htail ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hy
          subst y
          exact ⟨_, by simp, hxy⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at hy
          obtain ⟨x, hx, hrel⟩ := ih hy
          exact ⟨x, by simpa using hx, hrel⟩

theorem Env.EndLifetimes.read
    {Alpha : Finset Lifetime} {Ω Ω' : Env}
    (hend : Env.EndLifetimes Alpha Ω Ω')
    {π : BC.Path} {v : Value}
    (hread : EnvRead Ω π v) :
    ∃ v', EnvRead Ω' π v' ∧
      Value.EndLifetimes Alpha v v' := by
  cases Ω with
  | mk bindings =>
    cases Ω' with
    | mk bindings' =>
      cases hread with
      | base hlook hvalue =>
          obtain ⟨p, hp, hroot⟩ :=
            Option.map_eq_some_iff.mp hlook
          subst hroot
          obtain ⟨p', hp', hrel⟩ :=
            List.Forall₂.getElem?_right hend hp
          obtain ⟨root', hread', hv⟩ :=
            hrel.2.2.read hvalue
          refine ⟨root', .base ?_ hread', hv⟩
          apply Option.map_eq_some_iff.mpr
          exact ⟨p', hp', rfl⟩

private theorem Value.EndLifetimes.childAt_right
    {Alpha : Finset Lifetime} {v v' child' : Value}
    {e : BC.PathElem}
    (hend : v.EndLifetimes Alpha v')
    (hchild : v'.childAt e = some child') :
    ∃ child, v.childAt e = some child ∧
      child.EndLifetimes Alpha child' := by
  cases v with
  | lit l =>
      simp [Value.EndLifetimes] at hend
      subst v'
      simp [Value.childAt] at hchild
  | pair v₀ v₁ =>
      simp only [Value.EndLifetimes] at hend
      obtain ⟨v'₀, v'₁, rfl, h₀, h₁⟩ := hend
      cases e with
      | fst =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child'
          exact ⟨v₀, rfl, h₀⟩
      | snd =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child'
          exact ⟨v₁, rfl, h₁⟩
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
  | mutLoan ℓ α₀ α τ_f τs =>
      simp only [Value.EndLifetimes] at hend
      obtain ⟨τ'_f, τs', rfl, hf, hs⟩ := hend
      cases e with
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | fst => simp [Value.childAt] at hchild
      | snd => simp [Value.childAt] at hchild
  | mutBorrow ℓ α₀ α τ_p current =>
      simp only [Value.EndLifetimes] at hend
      obtain ⟨τ'_p, current', rfl, hp, hc⟩ := hend
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child'
          exact ⟨current, rfl, hc⟩
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | fst => simp [Value.childAt] at hchild
      | snd => simp [Value.childAt] at hchild
  | deadMutBorrow α τ_p τ_c inner =>
      cases inner with
      | none =>
          simp only [Value.EndLifetimes] at hend
          obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ := hend
          cases e with
          | deref => simp [Value.childAt] at hchild
          | loan => simp [Value.childAt] at hchild
          | bot => simp [Value.childAt] at hchild
          | fst => simp [Value.childAt] at hchild
          | snd => simp [Value.childAt] at hchild
      | some current =>
          simp only [Value.EndLifetimes] at hend
          obtain ⟨τ'_p, τ'_c, current', rfl,
              hp, hc, hcurrent⟩ := hend
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at hchild
              subst child'
              exact ⟨current, rfl, hcurrent⟩
          | deref => simp [Value.childAt] at hchild
          | loan => simp [Value.childAt] at hchild
          | fst => simp [Value.childAt] at hchild
          | snd => simp [Value.childAt] at hchild
  | virtualMutLoan α₀ α current τ_f τs =>
      simp only [Value.EndLifetimes] at hend
      obtain ⟨current', τ'_f, τs', rfl,
          hcurrent, hf, hs⟩ := hend
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child'
          exact ⟨current, rfl, hcurrent⟩
      | deref => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | fst => simp [Value.childAt] at hchild
      | snd => simp [Value.childAt] at hchild
  | fakeMutLoan α current =>
      simp only [Value.EndLifetimes] at hend
      obtain ⟨current', rfl, hcurrent⟩ := hend
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child'
          exact ⟨current, rfl, hcurrent⟩
      | deref => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | fst => simp [Value.childAt] at hchild
      | snd => simp [Value.childAt] at hchild
  | shrLoan ℓ α current =>
      simp only [Value.EndLifetimes] at hend
      obtain ⟨current', rfl, hcurrent⟩ := hend
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child'
          exact ⟨current, rfl, hcurrent⟩
      | deref => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | fst => simp [Value.childAt] at hchild
      | snd => simp [Value.childAt] at hchild
  | shrBorrow ℓ P α₀ τ₀ α τ =>
      simp only [Value.EndLifetimes] at hend
      obtain ⟨τ'₀, τ', rfl, h₀, hτ⟩ := hend
      cases e with
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | fst => simp [Value.childAt] at hchild
      | snd => simp [Value.childAt] at hchild
  | deadShrBorrow α τ inner =>
      cases inner with
      | none =>
          simp only [Value.EndLifetimes] at hend
          obtain ⟨τ', rfl, hτ⟩ := hend
          cases e with
          | deref => simp [Value.childAt] at hchild
          | loan => simp [Value.childAt] at hchild
          | bot => simp [Value.childAt] at hchild
          | fst => simp [Value.childAt] at hchild
          | snd => simp [Value.childAt] at hchild
      | some current =>
          simp only [Value.EndLifetimes] at hend
          obtain ⟨τ', current', rfl, hτ, hcurrent⟩ := hend
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at hchild
              subst child'
              exact ⟨current, rfl, hcurrent⟩
          | deref => simp [Value.childAt] at hchild
          | loan => simp [Value.childAt] at hchild
          | fst => simp [Value.childAt] at hchild
          | snd => simp [Value.childAt] at hchild
  | box current =>
      simp only [Value.EndLifetimes] at hend
      obtain ⟨current', rfl, hcurrent⟩ := hend
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child'
          exact ⟨current, rfl, hcurrent⟩
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | fst => simp [Value.childAt] at hchild
      | snd => simp [Value.childAt] at hchild
  | bot inner τ =>
      cases inner with
      | none =>
          simp only [Value.EndLifetimes] at hend
          subst v'
          cases e with
          | deref => simp [Value.childAt] at hchild
          | loan => simp [Value.childAt] at hchild
          | bot => simp [Value.childAt] at hchild
          | fst => simp [Value.childAt] at hchild
          | snd => simp [Value.childAt] at hchild
      | some current =>
          simp only [Value.EndLifetimes] at hend
          obtain ⟨current', rfl, hcurrent⟩ := hend
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at hchild
              subst child'
              exact ⟨current, rfl, hcurrent⟩
          | deref => simp [Value.childAt] at hchild
          | loan => simp [Value.childAt] at hchild
          | fst => simp [Value.childAt] at hchild
          | snd => simp [Value.childAt] at hchild

theorem Value.EndLifetimes.read_right
    {Alpha : Finset Lifetime} {v v' r' : Value}
    {P : BC.PathElems}
    (hend : v.EndLifetimes Alpha v')
    (hread : Read v' P r') :
    ∃ r, Read v P r ∧ r.EndLifetimes Alpha r' := by
  induction P generalizing v v' r' with
  | nil =>
      have heq := Read.det hread (Read.base rfl rfl)
      subst r'
      exact ⟨v, .base rfl rfl, hend⟩
  | cons e P ih =>
      rw [Read.cons_iff] at hread
      obtain ⟨child', hchild', hread'⟩ := hread
      obtain ⟨child, hchild, hendChild⟩ :=
        hend.childAt_right hchild'
      obtain ⟨r, hr, hendr⟩ :=
        ih hendChild hread'
      exact ⟨r, Read.cons_iff.mpr
        ⟨child, hchild, hr⟩, hendr⟩

theorem Env.EndLifetimes.read_right
    {Alpha : Finset Lifetime} {Ω Ω' : Env}
    (hend : Env.EndLifetimes Alpha Ω Ω')
    {π : BC.Path} {v' : Value}
    (hread : EnvRead Ω' π v') :
    ∃ v, EnvRead Ω π v ∧
      Value.EndLifetimes Alpha v v' := by
  cases Ω with
  | mk bindings =>
    cases Ω' with
    | mk bindings' =>
      cases hread with
      | base hlook hvalue =>
          obtain ⟨p', hp', hroot⟩ :=
            Option.map_eq_some_iff.mp hlook
          subst hroot
          obtain ⟨p, hp, hrel⟩ :=
            List.Forall₂.getElem?_left hend hp'
          obtain ⟨root, hread, hv⟩ :=
            hrel.2.2.read_right hvalue
          refine ⟨root, .base ?_ hread, hv⟩
          apply Option.map_eq_some_iff.mpr
          exact ⟨p, hp, rfl⟩

private theorem BC.LftLiveOpt.endLifetimes
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {α : Option Lifetime}
    (hlive : BC.LftLiveOpt Γ α) :
    BC.LftLiveOpt (Γ.endLifetimes Alpha)
      (BC.endLifetime Alpha α) := by
  cases α with
  | none =>
      trivial
  | some α =>
      by_cases hα : α ∈ Alpha
      · simp [BC.endLifetime, BC.LftMem, hα,
          BC.LftLiveOpt]
      · simp only [BC.endLifetime, BC.LftMem, hα,
          ↓reduceIte, BC.LftLiveOpt]
        simp only [BC.LftCtx.endLifetimes,
          BC.LftCtx.killSet, BC.LftLive,
          Set.mem_sdiff]
        exact ⟨hlive, hα⟩

theorem BC.Value.AllLive.endLifetimes
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} :
    ∀ {τ τ' : BC.Value},
      τ.AllLive Γ →
      τ.EndLifetimes Alpha τ' →
      τ'.AllLive (Γ.endLifetimes Alpha) := by
  intro τ τ' hall hend
  induction τ generalizing τ' with
  | lit =>
      simp [BC.Value.EndLifetimes] at hend
      subst τ'
      trivial
  | pair τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Value.EndLifetimes] at hend
      obtain ⟨τ'₀, τ'₁, rfl, h₀, h₁⟩ := hend
      exact ⟨ih₀ hall.1 h₀, ih₁ hall.2 h₁⟩
  | mutBorrow α τ_p τ_c ihp ihc =>
      obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ :=
        hend.mutBorrow_inv
      exact ⟨BC.LftLiveOpt.endLifetimes hall.1,
        ihp hall.2.1 hp, ihc hall.2.2 hc⟩
  | shrBorrow α τ ih =>
      obtain ⟨τ', rfl, hτ⟩ := hend.shrBorrow_inv
      exact ⟨BC.LftLiveOpt.endLifetimes hall.1,
        ih hall.2 hτ⟩
  | mutLoan α τ ih =>
      obtain ⟨τ', rfl, hτ⟩ := hend.mutLoan_inv
      exact ⟨BC.LftLiveOpt.endLifetimes hall.1,
        ih hall.2 hτ⟩
  | shrLoan α τ ih =>
      obtain ⟨τ', rfl, hτ⟩ := hend.shrLoan_inv
      exact ⟨BC.LftLiveOpt.endLifetimes hall.1,
        ih hall.2 hτ⟩
  | box τ ih =>
      simp only [BC.Value.EndLifetimes] at hend
      obtain ⟨τ', rfl, hτ⟩ := hend
      change BC.Value.AllLive (Γ.endLifetimes Alpha) τ'
      exact ih hall hτ
  | bot =>
      simp [BC.Value.EndLifetimes] at hend
      subst τ'
      trivial

private theorem List.Forall₂.allLive_endLifetimes
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {τs τs' : List BC.Value}
    (hall : ∀ τ ∈ τs, τ.AllLive Γ)
    (hend : List.Forall₂
      (BC.Value.EndLifetimes Alpha) τs τs') :
    ∀ τ' ∈ τs', τ'.AllLive (Γ.endLifetimes Alpha) := by
  induction hend with
  | nil =>
      intro τ' hτ'
      simp at hτ'
  | @cons τ τ' τs τs' hhead htail ih =>
      intro target htarget
      simp only [List.mem_cons] at htarget
      rcases htarget with rfl | htarget
      · exact BC.Value.AllLive.endLifetimes
          (hall τ (by simp)) hhead
      · exact ih
          (fun value hvalue => hall value (by simp [hvalue]))
          target htarget

theorem Value.AllValidLifetimes.endLifetimes
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} :
    ∀ {v v' : Value},
      v.AllValidLifetimes Γ →
      v.noLifetimeFor Alpha →
      v.EndLifetimes Alpha v' →
      v'.AllValidLifetimes (Γ.endLifetimes Alpha) := by
  intro v v' hall hnone hend
  induction hdepth : v.depth using Nat.strong_induction_on
      generalizing v v' with
  | h n ih =>
    cases v with
    | lit =>
        simp [Value.EndLifetimes] at hend
        subst v'
        trivial
    | pair v₀ v₁ =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨v'₀, v'₁, rfl, h₀, h₁⟩ := hend
        exact ⟨ih v₀.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hall.1 hnone.1 h₀ rfl,
          ih v₁.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hall.2 hnone.2 h₁ rfl⟩
    | mutLoan ℓ α₀ α τ_f τs =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨τ'_f, τs', rfl, hf, hs⟩ := hend
        have hα₀ :
            BC.LftLive (Γ.endLifetimes Alpha) α₀ := by
          change α₀ ∈ (Γ.killSet Alpha).live
          exact ⟨hall.1, hnone.1⟩
        have hα :
            BC.LftLive (Γ.endLifetimes Alpha) α := by
          change α ∈ (Γ.killSet Alpha).live
          exact ⟨hall.2.1, hnone.2⟩
        exact ⟨hα₀, hα,
          BC.Value.AllLive.endLifetimes hall.2.2.1 hf,
          List.Forall₂.allLive_endLifetimes
            hall.2.2.2 hs⟩
    | mutBorrow ℓ α₀ α τ_p current =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨τ'_p, current', rfl, hp, hc⟩ := hend
        have hα₀ :
            BC.LftLive (Γ.endLifetimes Alpha) α₀ := by
          change α₀ ∈ (Γ.killSet Alpha).live
          exact ⟨hall.1, hnone.1⟩
        have hα :
            BC.LftLiveOpt (Γ.endLifetimes Alpha) α := by
          cases α with
          | none => trivial
          | some α =>
              change BC.LftLive
                (Γ.endLifetimes Alpha) α
              change α ∈ (Γ.killSet Alpha).live
              exact ⟨hall.2.1, hnone.2.1⟩
        exact ⟨hα₀, hα,
          BC.Value.AllLive.endLifetimes hall.2.2.1 hp,
          ih current.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hall.2.2.2 hnone.2.2 hc rfl⟩
    | deadMutBorrow α τ_p τ_c inner =>
        cases inner with
        | none =>
            simp only [Value.EndLifetimes] at hend
            obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ := hend
            have hα :
                BC.LftLiveOpt (Γ.endLifetimes Alpha) α := by
              cases α with
              | none => trivial
              | some α =>
                  change α ∈ (Γ.killSet Alpha).live
                  exact ⟨hall.1, hnone⟩
            exact ⟨hα,
              BC.Value.AllLive.endLifetimes hall.2.1 hp,
              BC.Value.AllLive.endLifetimes hall.2.2 hc⟩
        | some current =>
            simp only [Value.EndLifetimes] at hend
            obtain ⟨τ'_p, τ'_c, current', rfl,
                hp, hc, hcurrent⟩ := hend
            have hα :
                BC.LftLiveOpt (Γ.endLifetimes Alpha) α := by
              cases α with
              | none => trivial
              | some α =>
                  change α ∈ (Γ.killSet Alpha).live
                  exact ⟨hall.1, hnone.1⟩
            exact ⟨hα,
              BC.Value.AllLive.endLifetimes hall.2.1 hp,
              BC.Value.AllLive.endLifetimes hall.2.2.1 hc,
              ih current.depth (by
                  simp [Value.depth] at hdepth ⊢
                  omega) hall.2.2.2 hnone.2
                hcurrent rfl⟩
    | virtualMutLoan α₀ α current τ_f τs =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨current', τ'_f, τs', rfl,
            hcurrent, hf, hs⟩ := hend
        have hα₀ :
            BC.LftLiveOpt (Γ.endLifetimes Alpha) α₀ := by
          change α₀ ∈ (Γ.killSet Alpha).live
          exact ⟨hall.1, by simpa [BC.LftMem] using hnone.1⟩
        have hα :
            BC.LftLiveOpt (Γ.endLifetimes Alpha) α := by
          change α ∈ (Γ.killSet Alpha).live
          exact ⟨hall.2.1,
            by simpa [BC.LftMem] using hnone.2.1⟩
        exact ⟨hα₀, hα,
          ih current.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hall.2.2.1 hnone.2.2
            hcurrent rfl,
          BC.Value.AllLive.endLifetimes
            hall.2.2.2.1 hf,
          List.Forall₂.allLive_endLifetimes
            hall.2.2.2.2 hs⟩
    | fakeMutLoan α current
    | shrLoan _ α current =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨current', rfl, hcurrent⟩ := hend
        have hα :
            BC.LftLiveOpt (Γ.endLifetimes Alpha) α := by
          cases α with
          | none => trivial
          | some α =>
              change α ∈ (Γ.killSet Alpha).live
              exact ⟨hall.1, hnone.1⟩
        exact ⟨hα, ih current.depth (by
            simp [Value.depth] at hdepth ⊢
            omega) hall.2 hnone.2 hcurrent rfl⟩
    | shrBorrow ℓ P α₀ τ₀ α τ =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨τ'₀, τ', rfl, h₀, hτ⟩ := hend
        have hα₀ :
            BC.LftLive (Γ.endLifetimes Alpha) α₀ := by
          change α₀ ∈ (Γ.killSet Alpha).live
          exact ⟨hall.1, hnone.1⟩
        have hα :
            BC.LftLiveOpt (Γ.endLifetimes Alpha) α := by
          cases α with
          | none => trivial
          | some α =>
              change α ∈ (Γ.killSet Alpha).live
              exact ⟨hall.2.2.1, hnone.2⟩
        exact ⟨hα₀,
          BC.Value.AllLive.endLifetimes hall.2.1 h₀,
          hα, BC.Value.AllLive.endLifetimes
            hall.2.2.2 hτ⟩
    | deadShrBorrow α τ inner =>
        cases inner with
        | none =>
            simp only [Value.EndLifetimes] at hend
            obtain ⟨τ', rfl, hτ⟩ := hend
            have hα :
                BC.LftLiveOpt (Γ.endLifetimes Alpha) α := by
              cases α with
              | none => trivial
              | some α =>
                  change α ∈ (Γ.killSet Alpha).live
                  exact ⟨hall.1, hnone⟩
            exact ⟨hα,
              BC.Value.AllLive.endLifetimes hall.2 hτ⟩
        | some current =>
            simp only [Value.EndLifetimes] at hend
            obtain ⟨τ', current', rfl, hτ, hcurrent⟩ := hend
            have hα :
                BC.LftLiveOpt (Γ.endLifetimes Alpha) α := by
              cases α with
              | none => trivial
              | some α =>
                  change α ∈ (Γ.killSet Alpha).live
                  exact ⟨hall.1, hnone.1⟩
            exact ⟨hα,
              BC.Value.AllLive.endLifetimes hall.2.1 hτ,
              ih current.depth (by
                  simp [Value.depth] at hdepth ⊢
                  omega) hall.2.2 hnone.2
                hcurrent rfl⟩
    | box current =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨current', rfl, hcurrent⟩ := hend
        change current'.AllValidLifetimes
          (Γ.endLifetimes Alpha)
        exact ih current.depth (by
          simp [Value.depth] at hdepth ⊢
          omega)
          (show current.AllValidLifetimes Γ from hall)
          (show current.noLifetimeFor Alpha from hnone)
          hcurrent rfl
    | bot inner τ =>
        cases inner with
        | none =>
            simp [Value.EndLifetimes] at hend
            subst v'
            trivial
        | some current =>
            simp only [Value.EndLifetimes] at hend
            obtain ⟨current', rfl, hcurrent⟩ := hend
            change current'.AllValidLifetimes
              (Γ.endLifetimes Alpha)
            exact ih current.depth (by
              simp [Value.depth] at hdepth ⊢
              omega)
              (show current.AllValidLifetimes Γ from hall)
              (show current.noLifetimeFor Alpha from hnone)
              hcurrent rfl

theorem Value.EndLifetimes.toBC
    {Alpha : Finset Lifetime} :
    ∀ {v v' : Value}, v.EndLifetimes Alpha v' →
      v.noLifetimeFor Alpha →
      BC.Value.EndLifetimes Alpha v.toBC v'.toBC := by
  intro v v' hend hnone
  induction hdepth : v.depth using Nat.strong_induction_on
      generalizing v v' with
  | h n ih =>
    cases v with
    | lit l =>
        simp only [Value.EndLifetimes] at hend
        subst v'
        rfl
    | pair v₀ v₁ =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨v'₀, v'₁, rfl, h₀, h₁⟩ := hend
        exact ⟨v'₀.toBC, v'₁.toBC, rfl,
          ih v₀.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) h₀ hnone.1 rfl,
          ih v₁.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) h₁ hnone.2 rfl⟩
    | mutLoan ℓ α₀ α τ_f τs =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨τ'_f, τs', rfl, hf, hs⟩ := hend
        have hlatest :=
          latestFuture.endLifetimes hf hs
        simpa [Value.toBC, BC.Value.EndLifetimes,
          BC.LftMem, hnone.2] using hlatest
    | mutBorrow ℓ α₀ α τ_p current =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨τ'_p, current', rfl, hp, hcurrent⟩ := hend
        have hc :=
          ih current.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hcurrent hnone.2.2 rfl
        simp [Value.toBC, BC.Value.EndLifetimes,
          hnone.2.1, hp, hc]
    | deadMutBorrow α τ_p τ_c inner =>
        cases inner with
        | none =>
            simp only [Value.EndLifetimes] at hend
            obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ := hend
            change ¬ BC.LftMem α Alpha at hnone
            simp [Value.toBC, BC.Value.EndLifetimes,
              hnone, hp, hc]
        | some current =>
            simp only [Value.EndLifetimes] at hend
            obtain ⟨τ'_p, τ'_c, current', rfl,
                hp, hc, hcurrent⟩ := hend
            simp [Value.toBC, BC.Value.EndLifetimes,
              hnone.1, hp, hc]
    | virtualMutLoan α₀ α current τ_f τs =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨current', τ'_f, τs', rfl,
            hcurrent, hf, hs⟩ := hend
        have hlatest :=
          latestFuture.endLifetimes hf hs
        have hα : α ∉ Alpha := by
          simpa [BC.LftMem] using hnone.2.1
        simpa [Value.toBC, BC.Value.EndLifetimes,
          BC.LftMem, hα] using hlatest
    | fakeMutLoan α current =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨current', rfl, hcurrent⟩ := hend
        have hc :=
          ih current.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hcurrent hnone.2 rfl
        simp [Value.toBC, BC.Value.EndLifetimes,
          hnone.1, hc]
    | shrLoan ℓ α current =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨current', rfl, hcurrent⟩ := hend
        have hc :=
          ih current.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hcurrent hnone.2 rfl
        simp [Value.toBC, BC.Value.EndLifetimes,
          hnone.1, hc]
    | shrBorrow ℓ P α₀ τ₀ α τ =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨τ'₀, τ', rfl, h₀, hτ⟩ := hend
        simpa [Value.toBC, BC.Value.EndLifetimes,
          hnone.2] using hτ
    | deadShrBorrow α τ inner =>
        cases inner with
        | none =>
            simp only [Value.EndLifetimes] at hend
            obtain ⟨τ', rfl, hτ⟩ := hend
            change ¬ BC.LftMem α Alpha at hnone
            simp [Value.toBC, BC.Value.EndLifetimes,
              hnone, hτ]
        | some current =>
            simp only [Value.EndLifetimes] at hend
            obtain ⟨τ', current', rfl, hτ, hcurrent⟩ := hend
            simp [Value.toBC, BC.Value.EndLifetimes,
              hnone.1, hτ]
    | box current =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨current', rfl, hcurrent⟩ := hend
        exact ⟨current'.toBC, rfl,
          ih current.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hcurrent
            (show current.noLifetimeFor Alpha from hnone) rfl⟩
    | bot inner τ =>
        cases inner with
        | none =>
            simp only [Value.EndLifetimes] at hend
            subst v'
            rfl
        | some current =>
            simp only [Value.EndLifetimes] at hend
            obtain ⟨current', rfl, hcurrent⟩ := hend
            rfl

theorem Env.AllValidLifetimes.endLifetimes
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env}
    (hall : Env.AllValidLifetimes Γ Ω)
    (hnone : Ω.noLifetimeFor Alpha)
    (hend : Env.EndLifetimes Alpha Ω Ω') :
    Env.AllValidLifetimes (Γ.endLifetimes Alpha) Ω' := by
  cases Ω with
  | mk bindings =>
    cases Ω' with
    | mk bindings' =>
      change ∀ p ∈ bindings,
        p.2.AllValidLifetimes Γ at hall
      change ∀ p ∈ bindings,
        p.2.noLifetimeFor Alpha at hnone
      change List.Forall₂
        (fun p p' =>
          p.1.binder = p'.1.binder ∧
          p.1.ty.EndLifetimes Alpha p'.1.ty ∧
          p.2.EndLifetimes Alpha p'.2)
        bindings bindings' at hend
      intro p' hp'
      induction hend with
      | nil =>
          simp at hp'
      | @cons p p' ps ps' hhead htail ih =>
          simp only [List.mem_cons] at hp'
          rcases hp' with rfl | hp'
          · exact Value.AllValidLifetimes.endLifetimes
              (hall p (by simp))
              (hnone p (by simp)) hhead.2.2
          · exact ih
              (fun q hq => hall q (by simp [hq]))
              (fun q hq => hnone q (by simp [hq]))
              hp'

theorem LftCtxWellFormed.endLifetimes
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hwf : LftCtxWellFormed Γ) :
    LftCtxWellFormed (Γ.endLifetimes Alpha) := by
  constructor
  · intro α hα
    exact ⟨hwf.1 hα.1, hα.2⟩
  · intro α β hα hle
    let Alive : Option Lifetime → Prop
      | none => False
      | some δ => BC.LftLive (Γ.endLifetimes Alpha) δ
    let PLe := fun a b
        (_ : BC.LftLe (Γ.endLifetimes Alpha) a b) =>
      Alive a → Alive b
    let PDead := fun a
        (_ : BC.LftDead (Γ.endLifetimes Alpha) a) =>
      ¬ Alive a
    have hmain : PLe (some α) (some β) hle :=
      BC.LftLe.rec
        (motive_1 := PLe) (motive_2 := PDead)
        (fun heq ha => by simpa [Alive, heq] using ha)
        (fun {a b} hmem ha => by
          simp only [Alive] at ha ⊢
          have hconstraint :
              (⟨a, b⟩ : BC.LftConstraint) ∈
                Γ.constraints := hmem.1
          have hb : BC.LftLive Γ b :=
            hwf.2 a b ha.1 (.assum hconstraint)
          have hbnot : b ∉ Alpha := by
            intro hbmem
            exact hmem.2 (by
              simp [BC.LftConstraint.mentions, hbmem])
          exact ⟨hb, hbnot⟩)
        (fun _ _ ih₀ ih₁ ha => ih₁ (ih₀ ha))
        (fun _ ihdead ha => (ihdead ha).elim)
        (fun hnot ha => hnot ha)
        (fun h => h)
        (fun _ _ ihdead ihle ha => ihdead (ihle ha))
        hle
    exact hmain hα

theorem HasType.endLifetimesCtx
    {Γ Δ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hctx : BC.EndCtx Γ Δ Alpha)
    {v v' : Value} {τ τ' : BC.Value}
    (hty : HasType Γ v τ)
    (hnone : v.noLifetimeFor Alpha)
    (hendv : v.EndLifetimes Alpha v')
    (hend : τ.EndLifetimes Alpha τ') :
    HasType Δ v' τ' := by
  obtain ⟨τ_v, hto, hsub⟩ := hty
  obtain ⟨τ'_v, hendτ_v⟩ :=
    BC.Value.existsEndLifetimes Alpha τ_v
  have hendSource : v.toBC.EndLifetimes Alpha τ'_v := by
    rw [hto.toBC_eq]
    exact hendτ_v
  have hendActual := hendv.toBC hnone
  have heq : v'.toBC = τ'_v :=
    BC.Value.EndLifetimes.unique hendActual hendSource
  have hto' : ToBC v' τ'_v := by
    rw [← heq]
    exact ToBC.total v'
  exact ⟨τ'_v, hto',
    hsub.endLifetimesCtx hctx hendτ_v hend⟩

private theorem subtypeSequence.endLifetimesCtx
    {Γ Δ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hctx : BC.EndCtx Γ Δ Alpha) :
    ∀ {τ_f τ'_f : BC.Value} {τs τs' : List BC.Value},
      subtypeSequence Γ τ_f τs →
      τ_f.EndLifetimes Alpha τ'_f →
      List.Forall₂ (BC.Value.EndLifetimes Alpha) τs τs' →
      subtypeSequence Δ τ'_f τs' := by
  intro τ_f τ'_f τs τs' hseq hf hs
  induction hs generalizing τ_f τ'_f with
  | nil =>
      trivial
  | @cons τ τ' τs τs' hτ htail ih =>
      exact ⟨hseq.1.endLifetimesCtx hctx hf hτ,
        ih hseq.2 hτ⟩

private theorem BC.endLifetime_eq_self
    {Alpha : Finset Lifetime} {α : Option Lifetime}
    (hα : ¬ BC.LftMem α Alpha) :
    BC.endLifetime Alpha α = α := by
  simp [BC.endLifetime, hα]

private theorem SharedEndCtx.terminal
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hctx : BC.EndCtx (Γ.killSet Alpha)
      (Γ.endLifetimes Alpha) Alpha) :
    SharedEndCtx (Γ.killSet Alpha)
      (Γ.endLifetimes Alpha) Alpha where
  endCtx := hctx
  endedDead := by
    intro α hα
    exact BC.LftDead.mem (by
      simp [BC.LftLive, BC.LftCtx.endLifetimes,
        BC.LftCtx.killSet, hα])

private theorem Forgettable.endLifetimesTerminal
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hΓ : LftCtxWellFormed Γ)
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    {track : Option Lifetime} {inside : Bool}
    {v v' : Value}
    (hvalid : v.AllValidLifetimes Γ)
    (hwf' : v'.WellFormed (Γ.endLifetimes Alpha))
    (hnone : v.noLifetimeFor Alpha)
    (htrack : ¬ BC.LftMem track Alpha)
    (hforget : Forgettable (Γ.killSet Alpha)
      track inside v)
    (hend : v.EndLifetimes Alpha v') :
    Forgettable (Γ.endLifetimes Alpha)
      track inside v' := by
  have hctx := hΓ.endLifetimesCtx hgroup
  have hbcEnd := hend.toBC hnone
  have hbcForget :=
    hforget.toBC.endLifetimesCtx hctx hbcEnd
  have hvalid' :=
    hvalid.endLifetimes hnone hend
  have hresult :=
    Forgettable.of_toBC
      hΓ.endLifetimes hvalid' hwf'
      (ToBC.total v') hbcForget
  simpa [BC.endLifetime, htrack] using hresult

theorem Value.WellFormed.endLifetimes
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hΓ : LftCtxWellFormed Γ)
    (hgroup : BC.IsEndableLftGroup Γ Alpha) :
    ∀ {v v' : Value},
      v.WellFormed (Γ.killSet Alpha) →
      v.AllValidLifetimes Γ →
      v.noLifetimeFor Alpha →
      v.EndLifetimes Alpha v' →
      v'.WellFormed (Γ.endLifetimes Alpha) := by
  intro v v' hwf hvalid hnone hend
  have hctx := hΓ.endLifetimesCtx hgroup
  induction hdepth : v.depth using Nat.strong_induction_on
      generalizing v v' with
  | h n ih =>
    cases v with
    | lit =>
        simp [Value.EndLifetimes] at hend
        subst v'
        trivial
    | pair v₀ v₁ =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨v'₀, v'₁, rfl, h₀, h₁⟩ := hend
        exact ⟨ih v₀.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hwf.1 hvalid.1 hnone.1 h₀ rfl,
          ih v₁.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hwf.2 hvalid.2 hnone.2 h₁ rfl⟩
    | mutLoan ℓ α₀ α τ_f τs =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨τ'_f, τs', rfl, hf, hs⟩ := hend
        have hle :=
          hctx.lftLe hwf.1
        have hle' :
            BC.LftLe (Γ.endLifetimes Alpha)
              (some α₀) (some α) := by
          simpa [BC.endLifetime, BC.LftMem,
            hnone.1, hnone.2] using hle
        exact ⟨hle',
          subtypeSequence.endLifetimesCtx
            hctx hwf.2 hf hs⟩
    | mutBorrow ℓ α₀ α τ_p current =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨τ'_p, current', rfl, hp, hcurrent⟩ := hend
        have hle :=
          hctx.lftLe hwf.1
        have hle' :
            BC.LftLe (Γ.endLifetimes Alpha)
              α (some α₀) := by
          have hα₀ : ¬ BC.LftMem (some α₀) Alpha := by
            simpa [BC.LftMem] using hnone.1
          rw [BC.endLifetime_eq_self hnone.2.1,
            BC.endLifetime_eq_self hα₀] at hle
          exact hle
        have hcurrentWf :=
          ih current.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hwf.2.2 hvalid.2.2.2
            hnone.2.2 hcurrent rfl
        exact ⟨hle',
          hwf.2.1.endLifetimes hcurrent hp,
          hcurrentWf⟩
    | deadMutBorrow α τ_p τ_c inner =>
        cases inner with
        | none =>
            simp only [Value.EndLifetimes] at hend
            obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ := hend
            have hdead :=
              hctx.lftDead hwf.2
            have hdead' :
                BC.LftDead (Γ.endLifetimes Alpha) α := by
              simpa [BC.endLifetime_eq_self hnone] using hdead
            exact ⟨hwf.1.endLifetimes hp hc, hdead'⟩
        | some current =>
            simp only [Value.EndLifetimes] at hend
            obtain ⟨τ'_p, τ'_c, current', rfl,
                hp, hc, hcurrent⟩ := hend
            have hdead :=
              hctx.lftDead hwf.2.1
            have hdead' :
                BC.LftDead (Γ.endLifetimes Alpha) α := by
              simpa [BC.endLifetime_eq_self hnone.1] using hdead
            have hcurrentWf :=
              ih current.depth (by
                  simp [Value.depth] at hdepth ⊢
                  omega) hwf.2.2.2.2 hvalid.2.2.2
                hnone.2 hcurrent rfl
            have hbc :
                BC.Value.EndLifetimes Alpha
                  (.mutBorrow α τ_p τ_c)
                  (.mutBorrow α τ'_p τ'_c) := by
              simp [BC.Value.EndLifetimes, hnone.1,
                hp, hc]
            have hcompat :=
              hwf.2.2.1.endLifetimes hcurrent hbc
            have hforget :=
              Forgettable.endLifetimesTerminal
                hΓ hgroup hvalid.2.2.2 hcurrentWf
                hnone.2 (by simp [BC.LftMem])
                hwf.2.2.2.1 hcurrent
            exact ⟨hwf.1.endLifetimes hp hc, hdead',
              hcompat, hforget, hcurrentWf⟩
    | virtualMutLoan α₀ α current τ_f τs =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨current', τ'_f, τs', rfl,
            hcurrent, hf, hs⟩ := hend
        have hcurrentWf :=
          ih current.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hwf.1 hvalid.2.2.1
            hnone.2.2 hcurrent rfl
        have hle :=
          hctx.lftLe hwf.2.1
        have hle' :
            BC.LftLe (Γ.endLifetimes Alpha)
              (some α₀) (some α) := by
          have hα₀ : α₀ ∉ Alpha := by
            simpa [BC.LftMem] using hnone.1
          have hα : α ∉ Alpha := by
            simpa [BC.LftMem] using hnone.2.1
          simpa [BC.endLifetime, BC.LftMem,
            hα₀, hα] using hle
        have htype :=
          hwf.2.2.1.endLifetimesCtx
            (hctx.kill (some α₀))
            hnone.2.2 hcurrent hf
        have htype' :
            HasType ((Γ.endLifetimes Alpha).kill (some α₀))
              current' τ'_f := by
          have hα₀ : α₀ ∉ Alpha := by
            simpa [BC.LftMem] using hnone.1
          simpa [BC.endLifetime, BC.LftMem, hα₀] using htype
        have hforget :=
          Forgettable.endLifetimesTerminal
            hΓ hgroup hvalid.2.2.1 hcurrentWf
            hnone.2.2 hnone.1 hwf.2.2.2.2 hcurrent
        exact ⟨hcurrentWf, hle', htype',
          subtypeSequence.endLifetimesCtx
            hctx hwf.2.2.2.1 hf hs,
          hforget⟩
    | fakeMutLoan α current =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨current', rfl, hcurrent⟩ := hend
        change current'.WellFormed
          (Γ.endLifetimes Alpha)
        exact ih current.depth (by
          simp [Value.depth] at hdepth ⊢
          omega)
          (show current.WellFormed (Γ.killSet Alpha) from hwf)
          hvalid.2 hnone.2 hcurrent rfl
    | shrLoan ℓ α current =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨current', rfl, hcurrent⟩ := hend
        change current'.WellFormed
          (Γ.endLifetimes Alpha)
        exact ih current.depth (by
          simp [Value.depth] at hdepth ⊢
          omega)
          (show current.WellFormed (Γ.killSet Alpha) from hwf)
          hvalid.2 hnone.2 hcurrent rfl
    | shrBorrow ℓ P α₀ τ₀ α τ =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨τ'₀, τ', rfl, h₀, hτ⟩ := hend
        have hle :=
          hctx.lftLe hwf.1
        have hle' :
            BC.LftLe (Γ.endLifetimes Alpha)
              α (some α₀) := by
          have hα₀ : ¬ BC.LftMem (some α₀) Alpha := by
            simpa [BC.LftMem] using hnone.1
          rw [BC.endLifetime_eq_self hnone.2,
            BC.endLifetime_eq_self hα₀] at hle
          exact hle
        exact ⟨hle',
          hwf.2.endLifetimes hctx h₀ hτ⟩
    | deadShrBorrow α τ inner =>
        cases inner with
        | none =>
            simp only [Value.EndLifetimes] at hend
            obtain ⟨τ', rfl, hτ⟩ := hend
            have hdead :=
              hctx.lftDead hwf
            change BC.LftDead
              (Γ.endLifetimes Alpha) α
            simpa [BC.endLifetime_eq_self hnone] using hdead
        | some current =>
            simp only [Value.EndLifetimes] at hend
            obtain ⟨τ', current', rfl, hτ, hcurrent⟩ := hend
            have hdead :=
              hctx.lftDead hwf.1
            have hdead' :
                BC.LftDead (Γ.endLifetimes Alpha) α := by
              simpa [BC.endLifetime_eq_self hnone.1] using hdead
            have hcurrentWf :=
              ih current.depth (by
                  simp [Value.depth] at hdepth ⊢
                  omega) hwf.2.2.2 hvalid.2.2
                hnone.2 hcurrent rfl
            have hbc :
                BC.Value.EndLifetimes Alpha
                  (.shrBorrow α τ)
                  (.shrBorrow α τ') := by
              simp [BC.Value.EndLifetimes, hnone.1, hτ]
            have hcompat :=
              hwf.2.1.endLifetimes hcurrent hbc
            have hforget :=
              Forgettable.endLifetimesTerminal
                hΓ hgroup hvalid.2.2 hcurrentWf
                hnone.2 (by simp [BC.LftMem])
                hwf.2.2.1 hcurrent
            exact ⟨hdead', hcompat, hforget, hcurrentWf⟩
    | box current =>
        simp only [Value.EndLifetimes] at hend
        obtain ⟨current', rfl, hcurrent⟩ := hend
        change current'.WellFormed
          (Γ.endLifetimes Alpha)
        exact ih current.depth (by
          simp [Value.depth] at hdepth ⊢
          omega)
          (show current.WellFormed (Γ.killSet Alpha) from hwf)
          (show current.AllValidLifetimes Γ from hvalid)
          (show current.noLifetimeFor Alpha from hnone)
          hcurrent rfl
    | bot inner τ =>
        cases inner with
        | none =>
            simp [Value.EndLifetimes] at hend
            subst v'
            trivial
        | some current =>
            simp only [Value.EndLifetimes] at hend
            obtain ⟨current', rfl, hcurrent⟩ := hend
            have hcurrentWf :=
              ih current.depth (by
                  simp [Value.depth] at hdepth ⊢
                  omega) hwf.2.2 hvalid hnone
                hcurrent rfl
            have hforget :=
              Forgettable.endLifetimesTerminal
                hΓ hgroup
                (show current.AllValidLifetimes Γ from hvalid)
                hcurrentWf
                (show current.noLifetimeFor Alpha from hnone)
                (track := none) (by simp [BC.LftMem])
                hwf.1 hcurrent
            have hshape :
                current'.toBC.shape = τ.shape := by
              have hsourceShape :=
                CompatType.toBC_shape hwf.2.1
              have hendBC := hcurrent.toBC hnone
              exact hendBC.shape.trans hsourceShape
            have hcompat : CompatType current' τ :=
              ⟨current'.toBC, ToBC.total current',
                BC.Compat.ofShape hshape⟩
            exact ⟨hforget, hcompat, hcurrentWf⟩

private theorem Value.EndLifetimes.mutLoan_right_inv
    {Alpha : Finset Lifetime} {v : Value}
    {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : v.EndLifetimes Alpha
      (.mutLoan ℓ α₀ α τ_f τs)) :
    ∃ σ_f σs,
      v = .mutLoan ℓ α₀ α σ_f σs ∧
      σ_f.EndLifetimes Alpha τ_f ∧
      List.Forall₂ (BC.Value.EndLifetimes Alpha)
        σs τs := by
  cases v with
  | lit => simp [Value.EndLifetimes] at h
  | pair => simp [Value.EndLifetimes] at h
  | mutLoan k β₀ β σ_f σs =>
      simp only [Value.EndLifetimes] at h
      obtain ⟨τ'_f, τs', heq, hf, hs⟩ := h
      injection heq
      subst_vars
      exact ⟨σ_f, σs, rfl, hf, hs⟩
  | mutBorrow => simp [Value.EndLifetimes] at h
  | deadMutBorrow α τ_p τ_c inner =>
      cases inner with
      | none => simp [Value.EndLifetimes] at h
      | some => simp [Value.EndLifetimes] at h
  | virtualMutLoan => simp [Value.EndLifetimes] at h
  | fakeMutLoan => simp [Value.EndLifetimes] at h
  | shrLoan => simp [Value.EndLifetimes] at h
  | shrBorrow => simp [Value.EndLifetimes] at h
  | deadShrBorrow α τ inner =>
      cases inner with
      | none => simp [Value.EndLifetimes] at h
      | some => simp [Value.EndLifetimes] at h
  | box => simp [Value.EndLifetimes] at h
  | bot inner τ =>
      cases inner with
      | none => simp [Value.EndLifetimes] at h
      | some => simp [Value.EndLifetimes] at h

private theorem Value.EndLifetimes.mutBorrow_right_inv
    {Alpha : Finset Lifetime} {v : Value}
    {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Value}
    {current : Value}
    (h : v.EndLifetimes Alpha
      (.mutBorrow ℓ α₀ α τ_p current)) :
    ∃ σ_p source,
      v = .mutBorrow ℓ α₀ α σ_p source ∧
      σ_p.EndLifetimes Alpha τ_p ∧
      source.EndLifetimes Alpha current := by
  cases v with
  | lit => simp [Value.EndLifetimes] at h
  | pair => simp [Value.EndLifetimes] at h
  | mutLoan => simp [Value.EndLifetimes] at h
  | mutBorrow k β₀ β σ_p source =>
      simp only [Value.EndLifetimes] at h
      obtain ⟨τ'_p, target, heq, hp, hc⟩ := h
      injection heq
      subst_vars
      exact ⟨σ_p, source, rfl, hp, hc⟩
  | deadMutBorrow α τ_p τ_c inner =>
      cases inner with
      | none => simp [Value.EndLifetimes] at h
      | some => simp [Value.EndLifetimes] at h
  | virtualMutLoan => simp [Value.EndLifetimes] at h
  | fakeMutLoan => simp [Value.EndLifetimes] at h
  | shrLoan => simp [Value.EndLifetimes] at h
  | shrBorrow => simp [Value.EndLifetimes] at h
  | deadShrBorrow α τ inner =>
      cases inner with
      | none => simp [Value.EndLifetimes] at h
      | some => simp [Value.EndLifetimes] at h
  | box => simp [Value.EndLifetimes] at h
  | bot inner τ =>
      cases inner with
      | none => simp [Value.EndLifetimes] at h
      | some => simp [Value.EndLifetimes] at h

private theorem Value.EndLifetimes.shrLoan_right_inv
    {Alpha : Finset Lifetime} {v : Value}
    {ℓ : LoanId} {α : Option Lifetime} {current : Value}
    (h : v.EndLifetimes Alpha (.shrLoan ℓ α current)) :
    ∃ source,
      v = .shrLoan ℓ α source ∧
      source.EndLifetimes Alpha current := by
  cases v with
  | lit => simp [Value.EndLifetimes] at h
  | pair => simp [Value.EndLifetimes] at h
  | mutLoan => simp [Value.EndLifetimes] at h
  | mutBorrow => simp [Value.EndLifetimes] at h
  | deadMutBorrow α τ_p τ_c inner =>
      cases inner with
      | none => simp [Value.EndLifetimes] at h
      | some => simp [Value.EndLifetimes] at h
  | virtualMutLoan => simp [Value.EndLifetimes] at h
  | fakeMutLoan => simp [Value.EndLifetimes] at h
  | shrLoan k β source =>
      simp only [Value.EndLifetimes] at h
      obtain ⟨target, heq, hsource⟩ := h
      injection heq
      subst_vars
      exact ⟨source, rfl, hsource⟩
  | shrBorrow => simp [Value.EndLifetimes] at h
  | deadShrBorrow α τ inner =>
      cases inner with
      | none => simp [Value.EndLifetimes] at h
      | some => simp [Value.EndLifetimes] at h
  | box => simp [Value.EndLifetimes] at h
  | bot inner τ =>
      cases inner with
      | none => simp [Value.EndLifetimes] at h
      | some => simp [Value.EndLifetimes] at h

private theorem Value.EndLifetimes.shrBorrow_right_inv
    {Alpha : Finset Lifetime} {v : Value}
    {ℓ : LoanId} {P : Projs} {α₀ : Lifetime}
    {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value}
    (h : v.EndLifetimes Alpha
      (.shrBorrow ℓ P α₀ τ₀ α τ)) :
    ∃ σ₀ σ,
      v = .shrBorrow ℓ P α₀ σ₀ α σ ∧
      σ₀.EndLifetimes Alpha τ₀ ∧
      σ.EndLifetimes Alpha τ := by
  cases v with
  | lit => simp [Value.EndLifetimes] at h
  | pair => simp [Value.EndLifetimes] at h
  | mutLoan => simp [Value.EndLifetimes] at h
  | mutBorrow => simp [Value.EndLifetimes] at h
  | deadMutBorrow α τ_p τ_c inner =>
      cases inner with
      | none => simp [Value.EndLifetimes] at h
      | some => simp [Value.EndLifetimes] at h
  | virtualMutLoan => simp [Value.EndLifetimes] at h
  | fakeMutLoan => simp [Value.EndLifetimes] at h
  | shrLoan => simp [Value.EndLifetimes] at h
  | shrBorrow k Q β₀ σ₀ β σ =>
      simp only [Value.EndLifetimes] at h
      obtain ⟨τ'₀, τ', heq, h₀, hτ⟩ := h
      injection heq
      subst_vars
      exact ⟨σ₀, σ, rfl, h₀, hτ⟩
  | deadShrBorrow α τ inner =>
      cases inner with
      | none => simp [Value.EndLifetimes] at h
      | some => simp [Value.EndLifetimes] at h
  | box => simp [Value.EndLifetimes] at h
  | bot inner τ =>
      cases inner with
      | none => simp [Value.EndLifetimes] at h
      | some => simp [Value.EndLifetimes] at h

theorem Value.noLifetimeFor_read
    {Alpha : Finset Lifetime} {v r : Value}
    {P : BC.PathElems}
    (hnone : v.noLifetimeFor Alpha)
    (hread : Read v P r) :
    r.noLifetimeFor Alpha := by
  induction hread with
  | base hP hv =>
      subst_vars
      exact hnone
  | derefBox hv hP hinner ih =>
      subst_vars
      exact ih hnone
  | derefMutBorrow hv hP hinner ih =>
      subst_vars
      exact ih hnone.2.2
  | deadMutBorrow hv hP hinner ih =>
      subst_vars
      exact ih hnone.2
  | deadShrBorrow hv hP hinner ih =>
      subst_vars
      exact ih hnone.2
  | virtualMutLoan hv hP hinner ih =>
      subst_vars
      exact ih hnone.2.2
  | fakeMutLoan hv hP hinner ih =>
      subst_vars
      exact ih hnone.2
  | bot hv hP hinner ih =>
      subst_vars
      exact ih hnone
  | shrLoan hv hP hinner ih =>
      subst_vars
      exact ih hnone.2
  | fieldFst hv hP hinner ih =>
      subst_vars
      exact ih hnone.1
  | fieldSnd hv hP hinner ih =>
      subst_vars
      exact ih hnone.2

theorem Env.noLifetimeFor_read
    {Alpha : Finset Lifetime} {Ω : Env}
    (hnone : Ω.noLifetimeFor Alpha)
    {π : BC.Path} {v : Value}
    (hread : EnvRead Ω π v) :
    v.noLifetimeFor Alpha := by
  cases hread with
  | base hlook hvalue =>
      obtain ⟨p, hp, hroot⟩ :=
        Option.map_eq_some_iff.mp hlook
      subst hroot
      exact Value.noLifetimeFor_read
        (hnone p (List.mem_of_getElem? hp)) hvalue

private theorem Env.EndLifetimes.bindingsWf
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hΓ : LftCtxWellFormed Γ)
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    {Ω Ω' : Env}
    (hwf : Env.WellFormed (Γ.killSet Alpha) Ω)
    (hvalid : Env.AllValidLifetimes Γ Ω)
    (hnone : Ω.noLifetimeFor Alpha)
    (hend : Env.EndLifetimes Alpha Ω Ω') :
    ∀ p ∈ Ω'.bindings,
      p.2.WellFormed (Γ.endLifetimes Alpha) := by
  have hwfb := hwf.bindingsWf
  cases Ω with
  | mk bindings =>
    cases Ω' with
    | mk bindings' =>
      change ∀ p ∈ bindings,
        p.2.WellFormed (Γ.killSet Alpha) at hwfb
      change ∀ p ∈ bindings,
        p.2.AllValidLifetimes Γ at hvalid
      change ∀ p ∈ bindings,
        p.2.noLifetimeFor Alpha at hnone
      change List.Forall₂
        (fun p p' =>
          p.1.binder = p'.1.binder ∧
          p.1.ty.EndLifetimes Alpha p'.1.ty ∧
          p.2.EndLifetimes Alpha p'.2)
        bindings bindings' at hend
      clear hwf
      intro p' hp'
      induction hend with
      | nil =>
          simp at hp'
      | @cons p p' ps ps' hhead htail ih =>
          simp only [List.mem_cons] at hp'
          rcases hp' with rfl | hp'
          · exact Value.WellFormed.endLifetimes
              hΓ hgroup (hwfb p (by simp))
              (hvalid p (by simp))
              (hnone p (by simp)) hhead.2.2
          · exact ih
              (fun q hq => hwfb q (by simp [hq]))
              (fun q hq => hvalid q (by simp [hq]))
              (fun q hq => hnone q (by simp [hq]))
              hp'

def Capa.NoLifetimeFor
    (Alpha : Finset Lifetime) : Capa → Prop
  | .deref α => α ∉ Alpha
  | _ => True

theorem PlaceEval.endLifetimes
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env}
    (hctx : BC.EndCtx (Γ.killSet Alpha)
      (Γ.endLifetimes Alpha) Alpha)
    (henv : Env.EndLifetimes Alpha Ω Ω')
    (hnoneEnv : Ω.noLifetimeFor Alpha)
    {π π' : BC.Path} {v v' out : Value}
    {P : Projs} {k : Capa}
    (hpe : PlaceEval (Γ.killSet Alpha) Ω
      π v P k out π')
    (hendv : v.EndLifetimes Alpha v')
    (hnone : v.noLifetimeFor Alpha)
    (hk : k.NoLifetimeFor Alpha) :
    ∃ out',
      PlaceEval (Γ.endLifetimes Alpha) Ω'
        π v' P k out' π' ∧
      out.EndLifetimes Alpha out' := by
  induction hpe generalizing v' with
  | base hP hout =>
      subst hP
      subst hout
      exact ⟨v', .base rfl rfl, hendv⟩
  | derefBox hv hP hinner ih =>
      subst hv
      simp only [Value.EndLifetimes] at hendv
      obtain ⟨inner', rfl, hendInner⟩ := hendv
      obtain ⟨out', hpe', hendOut⟩ :=
        ih hendInner hnone hk
      exact ⟨out', .derefBox rfl hP hpe', hendOut⟩
  | derefMutBorrow hv hP hallow hinner ih =>
      subst hv
      simp only [Value.EndLifetimes] at hendv
      obtain ⟨τ'_p, current', rfl, hp, hcurrent⟩ := hendv
      obtain ⟨out', hpe', hendOut⟩ :=
        ih hcurrent hnone.2.2 hk
      exact ⟨out',
        .derefMutBorrow rfl hP hallow hpe', hendOut⟩
  | derefMutBorrowDerefCapa hv hP hkEq hle hinner ih =>
      subst hv
      rename_i π₀ πout current out₀ ℓ α₀ γ α
        τ_p P₀ Q k₀
      simp only [Value.EndLifetimes] at hendv
      obtain ⟨τ'_p, current', rfl, hp, hcurrent⟩ := hendv
      have hle' :=
        hctx.lftLe hle
      have hγ : ¬ BC.LftMem (some γ) Alpha := by
        subst hkEq
        simpa [Capa.NoLifetimeFor, BC.LftMem] using hk
      have hα₀ : ¬ BC.LftMem (some α₀) Alpha := by
        simpa [BC.LftMem] using hnone.1
      rw [BC.endLifetime_eq_self hγ,
        BC.endLifetime_eq_self hα₀] at hle'
      obtain ⟨out', hpe', hendOut⟩ :=
        ih hcurrent hnone.2.2 hk
      exact ⟨out',
        .derefMutBorrowDerefCapa rfl hP hkEq hle' hpe',
        hendOut⟩
  | derefShrBorrow hv hloan hPk hallow hinner ih =>
      subst hv
      rename_i π₀ πloan πout vl out₀ ℓ P_b α₀
        τ₀ α β τ P' P_k k₀
      simp only [Value.EndLifetimes] at hendv
      obtain ⟨τ'₀, τ', rfl, h₀, hτ⟩ := hendv
      obtain ⟨loan', hloan', hendLoan⟩ :=
        henv.read hloan
      simp only [Value.EndLifetimes] at hendLoan
      obtain ⟨vl', heq, hvl⟩ := hendLoan
      subst loan'
      have hallow' :
          k₀ = .immut ∨
            ∃ γ, k₀ = .deref γ ∧
              BC.LftLe (Γ.endLifetimes Alpha) γ α₀ := by
        rcases hallow with himmut | ⟨γ, hkγ, hle⟩
        · exact Or.inl himmut
        · have hle' := hctx.lftLe hle
          have hγ : ¬ BC.LftMem (some γ) Alpha := by
            subst hkγ
            simpa [Capa.NoLifetimeFor, BC.LftMem] using hk
          have hα₀ : ¬ BC.LftMem (some α₀) Alpha := by
            simpa [BC.LftMem] using hnone.1
          rw [BC.endLifetime_eq_self hγ,
            BC.endLifetime_eq_self hα₀] at hle'
          exact Or.inr ⟨γ, hkγ, hle'⟩
      have hloanNone :=
        Env.noLifetimeFor_read hnoneEnv hloan
      obtain ⟨out', hpe', hendOut⟩ :=
        ih hvl hloanNone.2 hk
      exact ⟨out',
        .derefShrBorrow rfl hloan' hPk hallow' hpe',
        hendOut⟩
  | enterDeadMutBorrow hv hallow hinner ih =>
      subst hv
      simp only [Value.EndLifetimes] at hendv
      obtain ⟨τ'_p, τ'_c, inner', rfl,
          hp, hc, hendInner⟩ := hendv
      obtain ⟨out', hpe', hendOut⟩ :=
        ih hendInner hnone.2 hk
      exact ⟨out',
        .enterDeadMutBorrow rfl hallow hpe', hendOut⟩
  | enterDeadShrBorrow hv hallow hinner ih =>
      subst hv
      simp only [Value.EndLifetimes] at hendv
      obtain ⟨τ', inner', rfl, hτ, hendInner⟩ := hendv
      obtain ⟨out', hpe', hendOut⟩ :=
        ih hendInner hnone.2 hk
      exact ⟨out',
        .enterDeadShrBorrow rfl hallow hpe', hendOut⟩
  | enterSharedLoan hv hnotMut hinner ih =>
      subst hv
      simp only [Value.EndLifetimes] at hendv
      obtain ⟨inner', rfl, hendInner⟩ := hendv
      obtain ⟨out', hpe', hendOut⟩ :=
        ih hendInner hnone.2 hk
      exact ⟨out',
        .enterSharedLoan rfl hnotMut hpe', hendOut⟩
  | enterVirtualMutLoan hv hallow hinner ih =>
      subst hv
      simp only [Value.EndLifetimes] at hendv
      obtain ⟨inner', τ'_f, τs', rfl,
          hendInner, hf, hs⟩ := hendv
      obtain ⟨out', hpe', hendOut⟩ :=
        ih hendInner hnone.2.2 hk
      exact ⟨out',
        .enterVirtualMutLoan rfl hallow hpe', hendOut⟩
  | enterFakeMutLoan hv hinner ih =>
      subst hv
      simp only [Value.EndLifetimes] at hendv
      obtain ⟨inner', rfl, hendInner⟩ := hendv
      obtain ⟨out', hpe', hendOut⟩ :=
        ih hendInner hnone.2 hk
      exact ⟨out',
        .enterFakeMutLoan rfl hpe', hendOut⟩
  | enterVirtualBottom hv hinner ih =>
      subst hv
      simp only [Value.EndLifetimes] at hendv
      obtain ⟨inner', rfl, hendInner⟩ := hendv
      obtain ⟨out', hpe', hendOut⟩ :=
        ih hendInner hnone hk
      exact ⟨out',
        .enterVirtualBottom rfl hpe', hendOut⟩
  | fieldFst hv hP hinner ih =>
      subst hv
      simp only [Value.EndLifetimes] at hendv
      obtain ⟨v'₀, v'₁, rfl, h₀, h₁⟩ := hendv
      obtain ⟨out', hpe', hendOut⟩ :=
        ih h₀ hnone.1 hk
      exact ⟨out', .fieldFst rfl hP hpe', hendOut⟩
  | fieldSnd hv hP hinner ih =>
      subst hv
      simp only [Value.EndLifetimes] at hendv
      obtain ⟨v'₀, v'₁, rfl, h₀, h₁⟩ := hendv
      obtain ⟨out', hpe', hendOut⟩ :=
        ih h₁ hnone.2 hk
      exact ⟨out', .fieldSnd rfl hP hpe', hendOut⟩

theorem Env.WellFormed.endLifetimes
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hΓ : LftCtxWellFormed Γ)
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    {Ω Ω' : Env}
    (hwf : Env.WellFormed (Γ.killSet Alpha) Ω)
    (hvalid : Env.AllValidLifetimes Γ Ω)
    (hnone : Ω.noLifetimeFor Alpha)
    (hend : Env.EndLifetimes Alpha Ω Ω') :
    Env.WellFormed (Γ.endLifetimes Alpha) Ω' := by
  have hctx := hΓ.endLifetimesCtx hgroup
  have hshared := SharedEndCtx.terminal hctx
  refine {
    bindingsWf := hend.bindingsWf hΓ hgroup
      hwf hvalid hnone
    mlToMb := ?_
    mbToMl := ?_
    mlUnique := ?_
    mbUnique := ?_
    slUnique := ?_
    sbToSl := ?_
  }
  · intro π_l ℓ α₀ α τ_f τs hloan'
    obtain ⟨loan, hloan, hendLoan⟩ :=
      hend.read_right hloan'
    obtain ⟨σ_f, σs, rfl, hf, hs⟩ :=
      hendLoan.mutLoan_right_inv
    obtain ⟨π_b, β₀, β, σ_p, current,
        hborrow, hdisj, hrelated⟩ :=
      hwf.mlToMb hloan
    obtain ⟨borrow', hborrow', hendBorrow⟩ :=
      hend.read hborrow
    simp only [Value.EndLifetimes] at hendBorrow
    obtain ⟨τ'_p, current', rfl, hp, hcurrent⟩ :=
      hendBorrow
    exact ⟨π_b, β₀, β, τ'_p, current',
      hborrow', hdisj,
      ⟨hrelated.1,
        hrelated.2.endLifetimesCtx hctx hp hf⟩⟩
  · intro π_b ℓ α₀ α τ_p current hborrow'
    obtain ⟨borrow, hborrow, hendBorrow⟩ :=
      hend.read_right hborrow'
    obtain ⟨σ_p, source, rfl, hp, hcurrent⟩ :=
      hendBorrow.mutBorrow_right_inv
    obtain ⟨π_l, β₀, β, σ_f, σs,
        hloan, hdisj, hrelated⟩ :=
      hwf.mbToMl hborrow
    obtain ⟨loan', hloan', hendLoan⟩ :=
      hend.read hloan
    simp only [Value.EndLifetimes] at hendLoan
    obtain ⟨τ'_f, τs', rfl, hf, hs⟩ := hendLoan
    exact ⟨π_l, β₀, β, τ'_f, τs',
      hloan', hdisj,
      ⟨hrelated.1,
        hrelated.2.endLifetimesCtx hctx hp hf⟩⟩
  · intro π π' ℓ α₀ α α'₀ α' τ_f τ'_f τs τs'
      hloan hloan'
    obtain ⟨source, hsource, hendSource⟩ :=
      hend.read_right hloan
    obtain ⟨σ_f, σs, rfl, hf, hs⟩ :=
      hendSource.mutLoan_right_inv
    obtain ⟨source', hsource', hendSource'⟩ :=
      hend.read_right hloan'
    obtain ⟨σ'_f, σs', rfl, hf', hs'⟩ :=
      hendSource'.mutLoan_right_inv
    exact hwf.mlUnique hsource hsource'
  · intro π π' ℓ α₀ α'₀ α α' τ_p τ'_p
      current current' hborrow hborrow'
    obtain ⟨source, hsource, hendSource⟩ :=
      hend.read_right hborrow
    obtain ⟨σ_p, w, rfl, hp, hw⟩ :=
      hendSource.mutBorrow_right_inv
    obtain ⟨source', hsource', hendSource'⟩ :=
      hend.read_right hborrow'
    obtain ⟨σ'_p, w', rfl, hp', hw'⟩ :=
      hendSource'.mutBorrow_right_inv
    exact hwf.mbUnique hsource hsource'
  · intro π π' ℓ α α' current current'
      hloan hloan'
    obtain ⟨source, hsource, hendSource⟩ :=
      hend.read_right hloan
    obtain ⟨w, rfl, hw⟩ :=
      hendSource.shrLoan_right_inv
    obtain ⟨source', hsource', hendSource'⟩ :=
      hend.read_right hloan'
    obtain ⟨w', rfl, hw'⟩ :=
      hendSource'.shrLoan_right_inv
    exact hwf.slUnique hsource hsource'
  · intro π_b ℓ P α₀ τ₀ α τ hborrow'
    obtain ⟨borrow, hborrow, hendBorrow⟩ :=
      hend.read_right hborrow'
    obtain ⟨σ₀, σ, rfl, h₀, hτ⟩ :=
      hendBorrow.shrBorrow_right_inv
    obtain ⟨π_l, π_out, β, v_l, v_out,
        hloan, hle, hpe, hsub⟩ :=
      hwf.sbToSl hborrow
    obtain ⟨loan', hloan', hendLoan⟩ :=
      hend.read hloan
    simp only [Value.EndLifetimes] at hendLoan
    obtain ⟨v_l', rfl, hv_l⟩ := hendLoan
    have hborrowNone :=
      Env.noLifetimeFor_read hnone hborrow
    have hloanNone :=
      Env.noLifetimeFor_read hnone hloan
    have hle' := hctx.lftLe hle
    have hα₀ : ¬ BC.LftMem (some α₀) Alpha := by
      simpa [BC.LftMem] using hborrowNone.1
    rw [BC.endLifetime_eq_self hα₀,
      BC.endLifetime_eq_self hloanNone.1] at hle'
    have hk : (Capa.deref α₀).NoLifetimeFor Alpha := by
      simpa [Capa.NoLifetimeFor, BC.LftMem] using
        hborrowNone.1
    obtain ⟨v_out', hpe', hv_out⟩ :=
      hpe.endLifetimes hctx hend hnone hv_l
        hloanNone.2 hk
    have hsub' :=
      hsub.endLifetimesCtx hshared hv_out h₀
    exact ⟨π_l, π_out, β, v_l', v_out',
      hloan', hle', hpe', hsub'⟩

theorem Env.AnonDroppable.endLifetimes
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hΓ : LftCtxWellFormed Γ)
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    {Ω Ω' : Env}
    (hdrop : Env.AnonDroppable
      (Γ.killSet Alpha) Ω)
    (hvalid : Env.AllValidLifetimes Γ Ω)
    (hnone : Ω.noLifetimeFor Alpha)
    (hend : Env.EndLifetimes Alpha Ω Ω')
    (hwf' : Env.WellFormed
      (Γ.endLifetimes Alpha) Ω') :
    Env.AnonDroppable (Γ.endLifetimes Alpha) Ω' := by
  have hwfb' := hwf'.bindingsWf
  intro b' v' hmem hb'
  cases Ω with
  | mk bindings =>
    cases Ω' with
    | mk bindings' =>
      change List.Forall₂
        (fun p p' =>
          p.1.binder = p'.1.binder ∧
          p.1.ty.EndLifetimes Alpha p'.1.ty ∧
          p.2.EndLifetimes Alpha p'.2)
        bindings bindings' at hend
      change (b', v') ∈ bindings' at hmem
      change ∀ {b : TypedBinder} {v : Value},
        (b, v) ∈ bindings → b.binder = .anon →
          Forgettable (Γ.killSet Alpha) none false v at hdrop
      change ∀ p ∈ bindings,
        p.2.AllValidLifetimes Γ at hvalid
      change ∀ p ∈ bindings,
        p.2.noLifetimeFor Alpha at hnone
      change ∀ p ∈ bindings',
        p.2.WellFormed
          (Γ.endLifetimes Alpha) at hwfb'
      clear hwf'
      induction hend with
      | nil =>
          simp at hmem
      | @cons p p' ps ps' hhead htail ih =>
          obtain ⟨b, v⟩ := p
          obtain ⟨b_t, v_t⟩ := p'
          simp only [List.mem_cons] at hmem
          rcases hmem with hEq | hmem
          · cases hEq
            have hpAnon : b.binder = .anon := by
              rw [hhead.1]
              exact hb'
            have hsourceForget :=
              hdrop (b := b) (v := v) (by simp) hpAnon
            have hsourceValid :=
              hvalid (b, v) (by simp)
            have hsourceNone :=
              hnone (b, v) (by simp)
            have htargetWf :=
              hwfb' (b', v') (by simp)
            exact Forgettable.endLifetimesTerminal
              hΓ hgroup hsourceValid htargetWf
              hsourceNone (track := none)
              (by simp [BC.LftMem])
              hsourceForget hhead.2.2
          · exact ih hmem
              (fun {b} {v} hmem hb =>
                hdrop (b := b) (v := v)
                  (by simp [hmem]) hb)
              (fun q hq => hvalid q (by simp [hq]))
              (fun q hq => hnone q (by simp [hq]))
              (fun q hq => hwfb' q (by simp [hq]))

theorem Env.BorrowAcyclic.endLifetimes
    {Alpha : Finset Lifetime} {Ω Ω' : Env}
    (hacyc : Ω.BorrowAcyclic)
    (hend : Env.EndLifetimes Alpha Ω Ω') :
    Ω'.BorrowAcyclic := by
  apply hacyc.of_direct_origin
  intro ℓ ℓ' hdep
  cases hdep with
  | mutLoan hsource htarget hborrow hinner =>
      subst hsource
      subst htarget
      obtain ⟨borrow, hborrow₀, hendBorrow⟩ :=
        hend.read_right hborrow
      obtain ⟨σ_p, current, rfl, hp, hcurrent⟩ :=
        hendBorrow.mutBorrow_right_inv
      obtain ⟨inner, hinner₀, hendInner⟩ :=
        hcurrent.read_right hinner
      obtain ⟨σ_f, σs, rfl, hf, hs⟩ :=
        hendInner.mutLoan_right_inv
      exact BorrowDep.mutLoan hborrow₀ hinner₀
  | mutBorrow hsource htarget hborrow hinner =>
      subst hsource
      subst htarget
      obtain ⟨borrow, hborrow₀, hendBorrow⟩ :=
        hend.read_right hborrow
      obtain ⟨σ_p, current, rfl, hp, hcurrent⟩ :=
        hendBorrow.mutBorrow_right_inv
      obtain ⟨inner, hinner₀, hendInner⟩ :=
        hcurrent.read_right hinner
      obtain ⟨σ'_p, source, rfl, hp', hsource⟩ :=
        hendInner.mutBorrow_right_inv
      exact BorrowDep.mutBorrow hborrow₀ hinner₀

theorem Env.ReorgInvariant.finish
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant Γ Alpha Ω'_r Ω)
    (hnone : Ω.noLifetimeFor Alpha) :
    ∃ Ω',
      Env.EndLifetimes Alpha Ω Ω' ∧
      Env.SimInvariant (Γ.endLifetimes Alpha) [] Ω' ∧
      Ω'.toBC = Ω'_r := by
  obtain ⟨Ω_r, hto, hendBC⟩ :=
    hinv.2.2.2.2.1
  rw [← hto] at hendBC
  obtain ⟨Ω', hend, hto'⟩ :=
    Env.endLifetimes_lift hnone hendBC
  have hvalid' :=
    hinv.2.2.2.1.endLifetimes hnone hend
  have hwf' :=
    hinv.2.2.2.2.2.1.endLifetimes
      hinv.1 hinv.2.1 hinv.2.2.2.1 hnone hend
  have hdrop' :
      Env.AnonDroppable
        (Γ.endLifetimes Alpha) Ω' :=
    Env.AnonDroppable.endLifetimes
      (Ω := Ω) (Ω' := Ω')
      hinv.1 hinv.2.1
      hinv.2.2.2.2.2.2.1 hinv.2.2.2.1
      hnone hend hwf'
  have hacyc' :=
    hinv.2.2.2.2.2.2.2.endLifetimes hend
  have hwellFormedAndLive :
      Env.WellFormedAndLive
        (Γ.endLifetimes Alpha) Ω' := {
    toWellFormed := hwf'
    lftWf := hinv.1.endLifetimes
    allLive := hvalid'
  }
  exact ⟨Ω', hend, by
      refine ⟨⟨?_, hdrop'⟩, ?_⟩
      · simpa [Env.consAnonList] using hwellFormedAndLive
      · simpa [Env.consAnonList] using hacyc',
    hto'⟩

end BorrowCheck.LLBCA
