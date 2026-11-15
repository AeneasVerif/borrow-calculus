import Mathlib.Data.Finset.Basic

/-!
# Scratch prototype for #19, option (i): a positional content–ghost relation (never imported)

A toy model of the CMB ghost problem, small enough to check every case.

* `Ty`: the BC ghost. `sfold` is the folded `S` of `struct S := ∃'x. S { f : &'x u32 }`, and
  `sunf b` is its unfolded form `S{&b u32}`. `loan` stands for every loan wrapper (mutable,
  shared, reserved).
* `Val`: the frozen LLBCα content. `node η` is a folded `S` with the hidden list `[η]`, and
  `unode x` an unfolded `S{&x u32}`.
* `Step c`: BC's ghost steps in the extended context `c = ⟨hide, reveal⟩`, with the sealing
  discipline of `BC/ExtSubtyping.lean`: Trans, MutableLoan-Same and MutableLoan seal their
  premises, while Box and MutableLoan-Dead-Left do not.
* `GR H v τ`: the positional relation, at the LLBCα hidden set `H`. Each content node is
  compared with the ghost node at the same position:
  - a folded content node relates to the folded ghost, or to an unfolded ghost at a non-hidden
    alias `b` (virtual renaming `η ↦ b`, realised by the entry merge);
  - an unfolded content node relates to the folded ghost at a hidden field lifetime, or to an
    unfolded ghost at the same or an aliased lifetime;
  - loan wrappers of the ghost are transparent (`loanR`).

The relation records no history, so the order of folds, unfolds and seals does not matter.
That is what defeats both the cut counterexample (`not_hideCut`) and the reveal → hide →
refold gap.
-/

namespace Selfref19GhostRel

inductive Ty where
  | u32 | ref (a : Nat) | box (t : Ty) | loan (t : Ty) | sfold | sunf (b : Nat)
  deriving DecidableEq

inductive Val where
  | u32 | ref (a : Nat) | box (v : Val) | node (η : Nat) | unode (x : Nat)

/-- The lifetimes of a ghost (outside binders). -/
def Ty.lfts : Ty → Finset Nat
  | .u32 | .sfold => ∅
  | .ref a | .sunf a => {a}
  | .box t | .loan t => t.lfts

structure Ctx where
  hide : Finset Nat
  reveal : Finset Nat

/-- The sealed context: no fold, no unfold. -/
def Ctx.seal (_ : Ctx) : Ctx := ⟨∅, ∅⟩

/-- BC's ghost steps (a fragment of `ExtSubtype`, with its seals). -/
inductive Step : Ctx → Ty → Ty → Prop where
  | refl {c t} : Step c t t
  | trans {c t u w} : Step c.seal t u → Step c.seal u w → Step c t w
  | box {c t u} : Step c t u → Step c (.box t) (.box u)
  | loanSame {c t u} : Step c.seal t u → Step c t (.loan u)
  | loan {c t u} : Step c.seal t u → Step c (.loan t) (.loan u)
  | deadLeft {c t u} : Step c t u → Step c (.loan t) u
  | fold {c b} : b ∈ c.hide → Step c (.sunf b) .sfold
  | unfold {c b} : b ∈ c.reveal → Step c .sfold (.sunf b)

/-- The positional content–ghost relation at the LLBCα hidden set `H`. -/
inductive GR (H : Finset Nat) : Val → Ty → Prop where
  | u32 : GR H .u32 .u32
  | ref {a} : GR H (.ref a) (.ref a)
  | box {v t} : GR H v t → GR H (.box v) (.box t)
  | loanR {v t} : GR H v t → GR H v (.loan t)
  | nodeFold {η} : GR H (.node η) .sfold
  | nodeUnf {η b} : b ∉ H → GR H (.node η) (.sunf b)
  | unodeFold {x} : x ∈ H → GR H (.unode x) .sfold
  | unodeUnf {x b} : (b = x ∨ x ∈ H) → b ∉ H → GR H (.unode x) (.sunf b)

/-- `GR` survives LLBCα's mirror of a BC hide of `A`, away from the ghost's lifetimes. -/
theorem GR.mono {H A : Finset Nat} {v : Val} {t : Ty} (h : GR H v t)
    (hA : ∀ a ∈ A, a ∉ t.lfts) : GR (H ∪ A) v t := by
  induction h with
  | u32 => exact .u32
  | ref => exact .ref
  | box _ ih => exact .box (ih hA)
  | loanR _ ih => exact .loanR (ih hA)
  | nodeFold => exact .nodeFold
  | nodeUnf hb =>
    refine .nodeUnf ?_
    rw [Finset.mem_union, not_or]
    exact ⟨hb, fun hbA => hA _ hbA (by simp [Ty.lfts])⟩
  | unodeFold hx => exact .unodeFold (Finset.mem_union_left _ hx)
  | unodeUnf hbx hb =>
    refine .unodeUnf ?_ ?_
    · rcases hbx with hbx | hbx
      · exact Or.inl hbx
      · exact Or.inr (Finset.mem_union_left _ hbx)
    · rw [Finset.mem_union, not_or]
      exact ⟨hb, fun hbA => hA _ hbA (by simp [Ty.lfts])⟩

/-- Plain (sealed) steps preserve `GR` (lemma P). -/
theorem GR.plain {H : Finset Nat} {c : Ctx} {t t' : Ty} (hs : Step c t t')
    (hc : c.hide = ∅ ∧ c.reveal = ∅) {v : Val} (h : GR H v t) : GR H v t' := by
  induction hs generalizing v with
  | refl => exact h
  | trans _ _ ih₀ ih₁ => exact ih₁ ⟨rfl, rfl⟩ (ih₀ ⟨rfl, rfl⟩ h)
  | box _ ih =>
    cases h with
    | box h => exact .box (ih hc h)
  | loanSame _ ih => exact .loanR (ih ⟨rfl, rfl⟩ h)
  | loan _ ih =>
    cases h with
    | loanR h => exact .loanR (ih ⟨rfl, rfl⟩ h)
  | deadLeft _ ih =>
    cases h with
    | loanR h => exact ih hc h
  | fold hb => simp [hc.1] at hb
  | unfold hb => simp [hc.2] at hb

/-- **Closure (lemma Clo).** A BC ghost step in `⟨A, B⟩` preserves `GR`, at the mirrored
    LLBCα hidden set `H ∪ A`. Requirements: the revealed `B` is fresh for `H`, and the hidden
    `A` no longer occurs in the ghost (BC's `all_valid` after the step). -/
theorem GR.step {H : Finset Nat} {c : Ctx} {t t' : Ty} (hs : Step c t t')
    (hB : ∀ b ∈ c.reveal, b ∉ H) (hA : ∀ a ∈ c.hide, a ∉ t'.lfts) (hAH : ∀ a ∈ c.hide, a ∉ H)
    {v : Val} (h : GR H v t) : GR (H ∪ c.hide) v t' := by
  induction hs generalizing v with
  | refl => exact h.mono hA
  | trans hs₀ hs₁ _ _ =>
    exact ((h.plain hs₀ ⟨rfl, rfl⟩).plain hs₁ ⟨rfl, rfl⟩).mono hA
  | box _ ih =>
    cases h with
    | box h => exact .box (ih hB (fun a ha => by simpa [Ty.lfts] using hA a ha) hAH h)
  | loanSame hs _ =>
    exact (GR.loanR (h.plain hs ⟨rfl, rfl⟩)).mono hA
  | loan hs _ =>
    cases h with
    | loanR h => exact (GR.loanR (h.plain hs ⟨rfl, rfl⟩)).mono hA
  | deadLeft _ ih =>
    cases h with
    | loanR h => exact ih hB hA hAH h
  | @fold c b hb =>
    cases h with
    | nodeUnf _ => exact .nodeFold
    | unodeUnf hbx hbH =>
      refine .unodeFold ?_
      rcases hbx with rfl | hx
      · exact Finset.mem_union_right _ hb
      · exact Finset.mem_union_left _ hx
  | @unfold c b hb =>
    have hbH : b ∉ H ∪ c.hide := by
      rw [Finset.mem_union, not_or]
      exact ⟨hB b hb, fun hbA => hA b hbA (by simp [Ty.lfts])⟩
    cases h with
    | nodeFold => exact .nodeUnf hbH
    | unodeFold hx => exact .unodeUnf (Or.inr (Finset.mem_union_left _ hx)) hbH

/-! ### The two failing shapes of the previous round -/

/-- The cut counterexample: BC folds the ghost at the visible `γ`, hiding it, and then
    anticipates a loan on the folded ghost. -/
example (γ : Nat) : GR (∅ ∪ {γ} ∪ ∅) (.unode γ) (.loan .sfold) := by
  have h₀ : GR ∅ (.unode γ) (.sunf γ) := .unodeUnf (Or.inl rfl) (by simp)
  have h₁ : GR (∅ ∪ {γ}) (.unode γ) .sfold :=
    h₀.step (c := ⟨{γ}, ∅⟩) (.fold (by simp)) (by simp) (by simp [Ty.lfts]) (by simp)
  exact h₁.step (c := ⟨∅, ∅⟩) (.loanSame .refl) (by simp) (by simp) (by simp)

/-- The reveal → hide → refold gap: BC reveals a fresh `b` over the folded content `[η]`, then
    hides `b` and refolds. -/
example (η b : Nat) (hη : η ≠ b) : GR ({η} ∪ ∅ ∪ {b}) (.node η) .sfold := by
  have h₀ : GR {η} (.node η) .sfold := .nodeFold
  have h₁ : GR ({η} ∪ ∅) (.node η) (.sunf b) :=
    h₀.step (c := ⟨∅, {b}⟩) (.unfold (by simp)) (by simpa using hη.symm) (by simp) (by simp)
  exact h₁.step (c := ⟨{b}, ∅⟩) (.fold (by simp)) (by simp) (by simp [Ty.lfts])
    (by simpa using hη.symm)

end Selfref19GhostRel
