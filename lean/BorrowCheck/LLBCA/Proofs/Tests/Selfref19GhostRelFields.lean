import Mathlib.Data.Finset.Basic

/-!
# Scratch prototype for #19, option (i), with an alias `σ` and fields (never imported)

This extends `Selfref19GhostRel.lean`.
* The struct is `S := ∃'x. S { f : &'x u32, g : G }`, where `G = box u32` is the declared type
  of `g`.
* The ghost `scons b g` is the unfolded `S{&b u32, g}`, and `sfold` is the folded `S`.
* The content `node η g` is folded at the hidden list `[η]` and keeps its field `g` (as LLBCα
  folded values do). `unode x g` is unfolded.
* `σ` is the global virtual alias. A folded content node relates to an unfolded ghost only at
  `σ η`. The closure lemma updates `σ` at the revealed list, and changes nothing outside the
  content's lists, which are distinct.
* BC's ghost steps include field steps under the folded and unfolded forms: `consCong`, and the
  field premise of `fold`, both unsealed.
-/

namespace Selfref19GhostRelFields

inductive Ty where
  | u32 | ref (a : Nat) | box (t : Ty) | loan (t : Ty) | sfold | scons (b : Nat) (g : Ty)
  deriving DecidableEq

/-- The declared type of the field `g`. -/
def G : Ty := .box .u32

inductive Val where
  | u32 | ref (a : Nat) | box (v : Val) | node (η : Nat) (g : Val) | unode (x : Nat) (g : Val)

def Ty.lfts : Ty → Finset Nat
  | .u32 | .sfold => ∅
  | .ref a => {a}
  | .box t | .loan t => t.lfts
  | .scons b g => insert b g.lfts

/-- The lifetimes of the content's nodes (hidden lists, and the field lifetimes of unfolded
    nodes). -/
def Val.lists : Val → List Nat
  | .u32 | .ref _ => []
  | .box v => v.lists
  | .node η g | .unode η g => η :: g.lists

structure Ctx where
  hide : Finset Nat
  reveal : Finset Nat

def Ctx.seal (_ : Ctx) : Ctx := ⟨∅, ∅⟩

inductive Step : Ctx → Ty → Ty → Prop where
  | refl {c t} : Step c t t
  | trans {c t u w} : Step c.seal t u → Step c.seal u w → Step c t w
  | box {c t u} : Step c t u → Step c (.box t) (.box u)
  | loanSame {c t u} : Step c.seal t u → Step c t (.loan u)
  | loan {c t u} : Step c.seal t u → Step c (.loan t) (.loan u)
  | deadLeft {c t u} : Step c t u → Step c (.loan t) u
  | consCong {c b g g'} : Step c g g' → Step c (.scons b g) (.scons b g')
  | fold {c b g} : b ∈ c.hide → Step c g G → Step c (.scons b g) .sfold
  | unfold {c b} : b ∈ c.reveal → Step c .sfold (.scons b G)

inductive GR (σ : Nat → Nat) (H : Finset Nat) : Val → Ty → Prop where
  | u32 : GR σ H .u32 .u32
  | ref {a} : GR σ H (.ref a) (.ref a)
  | box {v t} : GR σ H v t → GR σ H (.box v) (.box t)
  | loanR {v t} : GR σ H v t → GR σ H v (.loan t)
  | nodeFold {η g} : GR σ H g G → GR σ H (.node η g) .sfold
  | nodeUnf {η b g g'} : σ η = b → b ∉ H → GR σ H g g' → GR σ H (.node η g) (.scons b g')
  | unodeFold {x g} : x ∈ H → GR σ H g G → GR σ H (.unode x g) .sfold
  | unodeUnf {x b g g'} : (b = x ∨ (x ∈ H ∧ σ x = b)) → b ∉ H → GR σ H g g' →
      GR σ H (.unode x g) (.scons b g')

theorem not_mem_union {H A : Finset Nat} {b : Nat} (hb : b ∉ H) (hA : b ∉ A) : b ∉ H ∪ A := by
  rw [Finset.mem_union, not_or]
  exact ⟨hb, hA⟩

/-- Transport along LLBCα's mirror of a BC hide of `A`. -/
theorem GR.mono {σ : Nat → Nat} {H A : Finset Nat} {v : Val} {t : Ty} (h : GR σ H v t)
    (hA : ∀ a ∈ A, a ∉ t.lfts) : GR σ (H ∪ A) v t := by
  induction h with
  | u32 => exact .u32
  | ref => exact .ref
  | box _ ih => exact .box (ih hA)
  | loanR _ ih => exact .loanR (ih hA)
  | nodeFold _ ih => exact .nodeFold (ih (by simp [G, Ty.lfts]))
  | nodeUnf hσ hb _ ih =>
    exact .nodeUnf hσ (not_mem_union hb fun hbA => hA _ hbA (by simp [Ty.lfts]))
      (ih fun a ha => by simpa [Ty.lfts] using fun h => hA a ha (by simp [Ty.lfts, h]))
  | unodeFold hx _ ih => exact .unodeFold (Finset.mem_union_left _ hx) (ih (by simp [G, Ty.lfts]))
  | unodeUnf hbx hb _ ih =>
    refine .unodeUnf ?_ (not_mem_union hb fun hbA => hA _ hbA (by simp [Ty.lfts]))
      (ih fun a ha => by simpa [Ty.lfts] using fun h => hA a ha (by simp [Ty.lfts, h]))
    rcases hbx with hbx | ⟨hx, hσ⟩
    · exact Or.inl hbx
    · exact Or.inr ⟨Finset.mem_union_left _ hx, hσ⟩

/-- Changing the alias outside the content's lists does not matter. -/
theorem GR.agree {σ σ' : Nat → Nat} {H : Finset Nat} {v : Val} {t : Ty} (h : GR σ H v t)
    (hσ : ∀ η ∈ v.lists, σ' η = σ η) : GR σ' H v t := by
  induction h with
  | u32 => exact .u32
  | ref => exact .ref
  | box _ ih => exact .box (ih hσ)
  | loanR _ ih => exact .loanR (ih hσ)
  | nodeFold _ ih => exact .nodeFold (ih fun η hη => hσ η (by simp [Val.lists, hη]))
  | nodeUnf hη hb _ ih =>
    exact .nodeUnf ((hσ _ (by simp [Val.lists])).trans hη) hb
      (ih fun η hη => hσ η (by simp [Val.lists, hη]))
  | unodeFold hx _ ih => exact .unodeFold hx (ih fun η hη => hσ η (by simp [Val.lists, hη]))
  | unodeUnf hbx hb _ ih =>
    refine .unodeUnf ?_ hb (ih fun η hη => hσ η (by simp [Val.lists, hη]))
    rcases hbx with hbx | ⟨hx, hη⟩
    · exact Or.inl hbx
    · exact Or.inr ⟨hx, (hσ _ (by simp [Val.lists])).trans hη⟩

/-- Lemma P: sealed steps preserve `GR`, with the same alias. -/
theorem GR.plain {σ : Nat → Nat} {H : Finset Nat} {c : Ctx} {t t' : Ty} (hs : Step c t t')
    (hc : c.hide = ∅ ∧ c.reveal = ∅) {v : Val} (h : GR σ H v t) : GR σ H v t' := by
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
  | consCong _ ih =>
    cases h with
    | nodeUnf hσ hb h => exact .nodeUnf hσ hb (ih hc h)
    | unodeUnf hbx hb h => exact .unodeUnf hbx hb (ih hc h)
  | fold hb => simp [hc.1] at hb
  | unfold hb => simp [hc.2] at hb

/-- **Lemma Clo** with an alias and fields. One BC ghost step in `⟨A, B⟩` preserves `GR`, at
    the mirrored hidden set `H ∪ A` and an alias updated only at the content's lists. -/
theorem GR.step {H : Finset Nat} {c : Ctx} {t t' : Ty} (hs : Step c t t')
    (hB : ∀ b ∈ c.reveal, b ∉ H) (hA : ∀ a ∈ c.hide, a ∉ t'.lfts)
    {σ : Nat → Nat} {v : Val} (hnd : v.lists.Nodup) (h : GR σ H v t) :
    ∃ σ' : Nat → Nat, (∀ η, η ∉ v.lists → σ' η = σ η) ∧ GR σ' (H ∪ c.hide) v t' := by
  induction hs generalizing σ v with
  | refl => exact ⟨σ, fun _ _ => rfl, h.mono hA⟩
  | trans hs₀ hs₁ _ _ =>
    exact ⟨σ, fun _ _ => rfl, ((h.plain hs₀ ⟨rfl, rfl⟩).plain hs₁ ⟨rfl, rfl⟩).mono hA⟩
  | box _ ih =>
    cases h with
    | box h =>
      obtain ⟨σ', hσ', h'⟩ := ih hB (fun a ha => by simpa [Ty.lfts] using hA a ha)
        (by simpa [Val.lists] using hnd) h
      exact ⟨σ', fun η hη => hσ' η (by simpa [Val.lists] using hη), .box h'⟩
  | loanSame hs _ => exact ⟨σ, fun _ _ => rfl, (GR.loanR (h.plain hs ⟨rfl, rfl⟩)).mono hA⟩
  | loan hs _ =>
    cases h with
    | loanR h => exact ⟨σ, fun _ _ => rfl, (GR.loanR (h.plain hs ⟨rfl, rfl⟩)).mono hA⟩
  | deadLeft _ ih =>
    cases h with
    | loanR h => exact ih hB hA hnd h
  | @consCong c b g g' _ ih =>
    have hA' : ∀ a ∈ c.hide, a ∉ g'.lfts := fun a ha hag => hA a ha (by simp [Ty.lfts, hag])
    have hbA : b ∉ c.hide := fun hbA => hA b hbA (by simp [Ty.lfts])
    cases h with
    | @nodeUnf η _ gv _ hσ hbH h =>
      have hb := not_mem_union hbH hbA
      have hnd' := List.nodup_cons.mp (by simpa [Val.lists] using hnd)
      obtain ⟨σ', hσ', h'⟩ := ih hB hA' hnd'.2 h
      refine ⟨σ', fun ζ hζ => hσ' ζ (fun h => hζ (by simp [Val.lists, h])), ?_⟩
      exact .nodeUnf ((hσ' η hnd'.1).trans hσ) hb h'
    | @unodeUnf x _ gv _ hbx hbH h =>
      have hb := not_mem_union hbH hbA
      have hnd' := List.nodup_cons.mp (by simpa [Val.lists] using hnd)
      obtain ⟨σ', hσ', h'⟩ := ih hB hA' hnd'.2 h
      refine ⟨σ', fun ζ hζ => hσ' ζ (fun h => hζ (by simp [Val.lists, h])), ?_⟩
      refine .unodeUnf ?_ hb h'
      rcases hbx with hbx | ⟨hx, hσ⟩
      · exact Or.inl hbx
      · exact Or.inr ⟨Finset.mem_union_left _ hx, (hσ' x hnd'.1).trans hσ⟩
  | @fold c b g hbA _ ih =>
    have hG : ∀ a ∈ c.hide, a ∉ G.lfts := by simp [G, Ty.lfts]
    cases h with
    | @nodeUnf η _ gv _ _ _ h =>
      have hnd' := List.nodup_cons.mp (by simpa [Val.lists] using hnd)
      obtain ⟨σ', hσ', h'⟩ := ih hB hG hnd'.2 h
      exact ⟨σ', fun ζ hζ => hσ' ζ (fun h => hζ (by simp [Val.lists, h])), .nodeFold h'⟩
    | @unodeUnf x _ gv _ hbx _ h =>
      have hnd' := List.nodup_cons.mp (by simpa [Val.lists] using hnd)
      obtain ⟨σ', hσ', h'⟩ := ih hB hG hnd'.2 h
      refine ⟨σ', fun ζ hζ => hσ' ζ (fun h => hζ (by simp [Val.lists, h])), .unodeFold ?_ h'⟩
      rcases hbx with rfl | ⟨hx, _⟩
      · exact Finset.mem_union_right _ hbA
      · exact Finset.mem_union_left _ hx
  | @unfold c b hbR =>
    have hb : b ∉ H ∪ c.hide := not_mem_union (hB b hbR) fun hbA => hA b hbA (by simp [Ty.lfts])
    cases h with
    | @nodeFold η gv h =>
      have hnd' := List.nodup_cons.mp (by simpa [Val.lists] using hnd)
      refine ⟨Function.update σ η b, fun ζ hζ => ?_, ?_⟩
      · exact Function.update_of_ne (fun h => hζ (by simp [Val.lists, h])) _ _
      · refine .nodeUnf (by simp) hb ?_
        refine (h.agree fun ζ hζ => ?_).mono (by simp [G, Ty.lfts])
        exact Function.update_of_ne (fun h => hnd'.1 (by subst h; exact hζ)) _ _
    | @unodeFold x gv hx h =>
      have hnd' := List.nodup_cons.mp (by simpa [Val.lists] using hnd)
      refine ⟨Function.update σ x b, fun ζ hζ => ?_, ?_⟩
      · exact Function.update_of_ne (fun h => hζ (by simp [Val.lists, h])) _ _
      · refine .unodeUnf (Or.inr ⟨Finset.mem_union_left _ hx, by simp⟩) hb ?_
        refine (h.agree fun ζ hζ => ?_).mono (by simp [G, Ty.lfts])
        exact Function.update_of_ne (fun h => hnd'.1 (by subst h; exact hζ)) _ _

/-! ### Scenarios, with fields -/

/-- Reveal `b` over the folded content `[η]` (alias `η ↦ b`), take a field step, then hide `b`
    and refold: the alias is no longer needed. -/
example (η b : Nat) (hη : η ≠ b) (g : Val) (hg : GR id {η} g G) (hgl : g.lists = []) :
    ∃ σ, GR σ ({η} ∪ ∅ ∪ {b}) (.node η g) .sfold := by
  have hnd : (Val.node η g).lists.Nodup := by simp [Val.lists, hgl]
  obtain ⟨σ₁, -, h₁⟩ := GR.step (c := ⟨∅, {b}⟩) (.unfold (b := b) (by simp)) (by simpa using hη.symm)
    (by simp) hnd (GR.nodeFold (σ := id) hg)
  obtain ⟨σ₂, -, h₂⟩ := GR.step (c := ⟨{b}, ∅⟩) (.fold (b := b) (by simp) .refl) (by simp)
    (by simp [Ty.lfts]) hnd h₁
  exact ⟨σ₂, h₂⟩

/-- The cut counterexample with a field: fold at the visible `γ` (hidden by the mirror), then a
    loan anticipation. -/
example (γ : Nat) (g : Val) (hg : GR id ∅ g G) (hgl : g.lists = []) :
    ∃ σ, GR σ (∅ ∪ {γ} ∪ ∅) (.unode γ g) (.loan .sfold) := by
  have hnd : (Val.unode γ g).lists.Nodup := by simp [Val.lists, hgl]
  obtain ⟨σ₁, -, h₁⟩ := GR.step (c := ⟨{γ}, ∅⟩) (.fold (by simp) .refl) (by simp)
    (by simp [Ty.lfts]) hnd (GR.unodeUnf (σ := id) (Or.inl rfl) (by simp) hg)
  obtain ⟨σ₂, -, h₂⟩ := GR.step (c := ⟨∅, ∅⟩) (.loanSame .refl) (by simp) (by simp) hnd h₁
  exact ⟨σ₂, h₂⟩

end Selfref19GhostRelFields
