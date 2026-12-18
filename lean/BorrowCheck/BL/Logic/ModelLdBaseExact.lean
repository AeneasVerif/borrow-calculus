module

public import BorrowCheck.BL.Logic.ModelLdBaseStep

@[expose] public section

/-! EXACT islands over the state of `ModelI2`: every stored or read content is of its registered code
    (`Inv.exact` widened from shown islands to all); `StepXR`: `lend` and `put` at the content's own code. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.Islands2

open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (le ler settles settlesOn fits)

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C]

/-- The relaxed invariant: views up to `req` (`Inv`), exact contents. -/
structure InvXR (st : St W C) : Prop where
  inv : Inv st
  exactAll : st.ExactAll

/-- The steps of the exact model: `lend` and `put` register the content's own code. -/
inductive StepXR : St W C → St W C → Prop
  | lend {st} a c p f : st.LendPre a c c f → StepXR st (st.lend a c c p f)
  | take {st} s i P c₀ f : st.TakePre s i P c₀ f → StepXR st (st.take s i P c₀ f)
  | put {st} s i P c₀ f c' f' : st.PutPre s i P c₀ f c' c' f' → StepXR st (st.put s i P c' c' f')
  | retag {st} s i m : st.RetagPre s i m → StepXR st (st.retag s i m)
  | share {st} s i : st.SharePre s i → StepXR st (st.share s i)
  | drop {st} s i : st.DropPre s i → StepXR st (st.drop s i)
  | dropClaim {st} s p : st.DropClaimPre s p → StepXR st (st.dropClaim s p)
  | dropShow {st} s i : st.DropShowPre s i → StepXR st (st.dropShow s i)
  | addView {st} s c : st.AddViewPre s c → StepXR st (st.addView s c)
  | kill {st} A : st.KillPre A → StepXR st (st.kill A)
  | constrain {st} a b : st.ConstrainPre b → StepXR st (st.constrain a b)

/-- The steps of the exact model with the guards read through the log `L` (the X-forms). -/
inductive StepXL (L : Slot → C → Prop) : St W C → St W C → Prop
  | lend {st} a c p f : st.LendPre a c c f → StepXL L st (st.lend a c c p f)
  | take {st} s i P c₀ f : st.TakePre s i P c₀ f → StepXL L st (st.take s i P c₀ f)
  | put {st} s i P c₀ f c' f' : st.PutPreX L s i P c₀ f c' c' f' → StepXL L st (st.put s i P c' c' f')
  | retag {st} s i m : st.RetagPreX L s i m → StepXL L st (st.retag s i m)
  | share {st} s i : st.SharePre s i → StepXL L st (st.share s i)
  | drop {st} s i : st.DropPre s i → StepXL L st (st.drop s i)
  | dropClaim {st} s p : st.DropClaimPre s p → StepXL L st (st.dropClaim s p)
  | dropShow {st} s i : st.DropShowPreX L s i → StepXL L st (st.dropShow s i)
  | addView {st} s c : st.AddViewPre s c → StepXL L st (st.addView s c)
  | kill {st} A : st.KillPreX L A → StepXL L st (st.kill A)
  | constrain {st} a b : st.ConstrainPre b → StepXL L st (st.constrain a b)

/-- Setting one island keeps exactness if the new island is exact. -/
theorem exactAll_set {st : St W C} {s : Slot} {i' : Isl C} (hE : st.ExactAll)
    (h : ∀ c f, (i'.stage = .stored c f ∨ i'.stage = .reading c f) → c = i'.code) : (st.set s i').ExactAll := by
  intro t j c f hj hs
  rw [St.get_set] at hj
  by_cases ht : t = s
  · rw [ite_eq_left ht] at hj
    cases hg : st.get s with
    | none => rw [hg] at hj; cases hj
    | some k => rw [hg] at hj; cases hj; exact h c f hs
  · rw [ite_eq_right ht] at hj; exact hE t j c f hj hs

theorem stepXL_exactAll {L : Slot → C → Prop} {st st' : St W C} (hE : st.ExactAll) (h : StepXL L st st') :
    st'.ExactAll := by
  cases h with
  | lend a c p f hp =>
    intro t j c₂ f₂ hj hs
    simp only [St.get, St.lend, List.lookup] at hj
    split at hj
    · cases hj; rcases hs with hs | hs <;> cases hs; rfl
    · exact hE t j c₂ f₂ hj hs
  | take s i P c₀ f hp =>
    obtain ⟨-, hi, hst, -⟩ := hp
    have h0 : c₀ = i.code := hE s i c₀ f hi (.inl hst)
    refine exactAll_set (s := s) hE fun c f' hs => ?_
    cases P <;> simp [Port.after] at hs
    obtain ⟨rfl, -⟩ := hs; exact h0
  | put s i P c₀ f c' f' hp =>
    obtain ⟨hi, hP, -, -, hok⟩ := hp
    refine exactAll_set (s := s) hE fun c f₂ hs => ?_
    simp only [Stage.stored.injEq, or_false, reduceCtorEq] at hs
    obtain ⟨rfl, -⟩ := hs
    rcases hP with ⟨-, rfl⟩ | ⟨hrd, ⟨q, rfl⟩, -⟩
    · rfl
    · simp only [Port.okX] at hok
      exact hok.1.trans (hE s i c₀ f hi (.inr hrd))
  | retag s i m hp =>
    obtain ⟨hi, -⟩ := hp
    exact exactAll_set (s := s) hE fun c f hs => hE s i c f hi hs
  | share s i hp =>
    obtain ⟨hi, -⟩ := hp
    exact exactAll_set (s := s) hE fun c f hs => hE s i c f hi hs
  | drop s i hp =>
    obtain ⟨hi, -⟩ := hp
    exact exactAll_set (s := s) hE fun c f hs => hE s i c f hi hs
  | dropClaim s p hp => exact hE
  | dropShow s i hp =>
    obtain ⟨hi, -⟩ := hp
    exact exactAll_set (s := s) hE fun c f hs => hE s i c f hi hs
  | addView s c hp => exact hE
  | kill A hp => exact hE
  | constrain a b hp => exact hE

section Laws

variable [Laws W C]

theorem StepXR.toL {st st' : St W C} (h : StepXR st st') (L : Slot → C → Prop) : StepXL L st st' := by
  cases h with
  | lend a c p f hp => exact .lend a c p f hp
  | take s i P c₀ f hp => exact .take s i P c₀ f hp
  | put s i P c₀ f c' f' hp => exact .put s i P c₀ f c' f' (hp.toX L)
  | retag s i m hp => exact .retag s i m (hp.toX L)
  | share s i hp => exact .share s i hp
  | drop s i hp => exact .drop s i hp
  | dropClaim s p hp => exact .dropClaim s p hp
  | dropShow s i hp => exact .dropShow s i (hp.toX L)
  | addView s c hp => exact .addView s c hp
  | kill A hp => exact .kill A (hp.toX L)
  | constrain a b hp => exact .constrain a b hp

theorem stepXR_exactAll {st st' : St W C} (hE : st.ExactAll) (h : StepXR st st') : st'.ExactAll :=
  stepXL_exactAll hE (h.toL LTop)

/-- (M) on the table: the invariant over the log `L` is kept by every step guarded through `L`. -/
theorem stepXL_invLog {L : Slot → C → Prop} {st st' : St W C} (hI : InvLog st L) (hE : st.ExactAll)
    (h : StepXL L st st') : InvLog st' L := by
  cases h with
  | lend a c p f hp => exact lend_inv hI hp
  | take s i P c₀ f hp => exact take_inv hI hp
  | put s i P c₀ f c' f' hp => exact put_inv hI hp
  | retag s i m hp => exact retag_inv hI hp
  | share s i hp => exact share_inv hI hp
  | drop s i hp => exact drop_inv hI hp
  | dropShow s i hp => exact dropShow_inv hI hp
  | dropClaim s p hp => exact dropClaim_inv hI hp
  | addView s c hp => exact addView_inv hI hp
  | kill A hp => exact kill_inv hI hE hp
  | constrain a b hp => exact constrain_inv hI hp

/-- The relaxed invariant is kept by every step. -/
theorem stepXR_invXR {st st' : St W C} (hI : InvXR st) (h : StepXR st st') : InvXR st' :=
  ⟨stepXL_invLog hI.inv hI.exactAll (h.toL LTop), stepXR_exactAll hI.exactAll h⟩

theorem InvXR.lend {st : St W C} {a : Atom} {c p : C} {f : Finset (End C)} (hI : InvXR st)
    (hp : st.LendPre a c c f) : InvXR (st.lend a c c p f) := stepXR_invXR hI (.lend a c p f hp)

end Laws

end BorrowCheck.BL.Islands2
