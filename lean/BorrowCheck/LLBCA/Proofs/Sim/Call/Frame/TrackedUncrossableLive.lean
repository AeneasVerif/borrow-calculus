module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableRename
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant

@[expose] public section

/-! # P3 for the live lifetimes of the current context (proof layer, round 24)

`reports/bc3-w1-r24.md`. The threaded P3 tracks the live lifetimes of the current context
(design v17 R23.2–R24): a borrow of the frames below the current one whose initial lifetime or
view is live and outside `Φ k` is not wrap-crossable. Births add a fresh lifetime, which no
borrow of the environment carries (`Env.TrackedUncrossable.insert_fresh`); renamings fixing the
frozen lifetimes keep it under P2, `Φ k ⊆ Γ.frozen` (`Env.TrackedUncrossable.substLifetimes_live`).

Prepared, unused: the round-24 threading attempt that used them was withdrawn (its obstacle,
P3 at an arbitrary caller of `statement_sim`, is an owner decision; `reports/bc3-w1-r24.md`). -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-- **A birth keeps P3**: a lifetime neither live nor hidden is carried by no borrow of the
    environment (`Env.AllValidLifetimes`). -/
theorem Env.TrackedUncrossable.insert_fresh {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Ω : Env} {L : Finset Lifetime} {γ : Lifetime} (hval : Env.AllValidLifetimes Γ Ω)
    (hγl : γ ∉ Γ.live) (hγh : γ ∉ Ω.hidden)
    (h : Env.TrackedUncrossable D (fun _ => L) Φ Ω) :
    Env.TrackedUncrossable D (fun _ => insert γ L) Φ Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings :=
    Call.Env.mem_bindings_of_mem_iterate_outFrames k (List.mem_of_getElem? hb)
  have hv := (hval _ hmem).read hr
  have hne : ∀ a, BC.LftLive (Env.hctx Γ Ω) a → a ≠ γ := fun a ha he => by
    subst he
    rcases (Env.hctx_live_mem_iff Γ Ω a).mp ha with h' | h'
    · exact hγl h'
    · exact hγh h'
  refine h k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr ?_
  rcases htr with ⟨hl, hn⟩ | ⟨a, ha, hl, hn⟩
  · rcases Finset.mem_insert.mp hl with he | hl
    · exact absurd he (hne α₀ hv.1)
    · exact .inl ⟨hl, hn⟩
  · subst ha
    rcases Finset.mem_insert.mp hl with he | hl
    · exact absurd he (hne a (BC.LftValid_some.mp hv.2.1))
    · exact .inr ⟨a, rfl, hl, hn⟩

/-- **P3 across an injective renaming fixing the frozen lifetimes** (Reorg-SubstLifetimes), for
    the live lifetimes, under P2 (`Φ k ⊆ Γ.frozen`). -/
theorem Env.TrackedUncrossable.substLifetimes_live {Γ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {Ω : Env} {σ : Lifetime → Lifetime}
    (hinj : Function.Injective σ) (hfix : ∀ a ∈ Γ.frozen, σ a = a)
    (hP2 : ∀ k, Φ k ⊆ Γ.frozen) (h : Env.TrackedUncrossable D (fun _ => Γ.live) Φ Ω) :
    Env.TrackedUncrossable D (fun _ => Γ.live.image σ) Φ (Ω.substLifetimes σ) := by
  have hback : ∀ k a, σ a ∈ Γ.live.image σ → σ a ∉ Φ k → a ∈ Γ.live ∧ a ∉ Φ k :=
    fun k a hl hn => by
      obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hl
      exact ⟨hinj he ▸ hb, fun hm => hn (by rw [hfix a (hP2 k hm)]; exact hm)⟩
  refine h.substLifetimes σ fun k _ _ _ _ α₀ α _ _ _ _ _ _ htr => ?_
  rcases htr with ⟨hl, hn⟩ | ⟨a, ha, hl, hn⟩
  · exact .inl (hback k α₀ hl hn)
  · cases α with
    | none => simp at ha
    | some b =>
        simp only [Option.map_some, Option.some.injEq] at ha
        subst ha
        exact .inr ⟨b, rfl, hback k b hl hn⟩

/-- **P3 across a collapse of lifetimes, in the live-family form** (round 26; the refuter's
    conjunct `TrackedUncrossable D (fun _ => Γ.live) (fun _ => Γ.frozen) Ω`,
    `reports/bc3-refute-p3inv.md`). Reorg-CollapseLifetimes maps `α` to `β` (`σ`, fixing every
    other lifetime) with `α` live and not frozen before. A borrow tracked after has `σ a` live
    after and not frozen after: if `a = α`, then `α` was tracked before (`hα`, `hαf`); otherwise
    `a = σ a` was live before (`hlive`) and is not frozen before (`hfrz`). Unlike
    `Env.TrackedUncrossable.collapse` (a fixed family), no fact on the borrows carrying `α`
    (`hnoα`, the round-21 obstacle) is needed: the live family already tracks them. -/
theorem Env.TrackedUncrossable.collapse_live {Γ Γ' : BC.LftCtx} {Ω : Env}
    {σ : Lifetime → Lifetime} {α : Lifetime} (hfix : ∀ a ≠ α, σ a = a)
    (hα : α ∈ Γ.live) (hαf : α ∉ Γ.frozen)
    (hlive : ∀ a, a ≠ α → a ∈ Γ'.live → a ∈ Γ.live)
    (hfrz : ∀ a ∈ Γ.frozen, a ∈ Γ'.frozen)
    (h : Env.TrackedUncrossable D (fun _ => Γ.live) (fun _ => Γ.frozen) Ω) :
    Env.TrackedUncrossable D (fun _ => Γ'.live) (fun _ => Γ'.frozen) (Ω.substLifetimes σ) := by
  have h' : Env.TrackedUncrossable D (fun _ => Γ'.live) (fun _ => Γ.frozen)
      (Ω.substLifetimes σ) := by
    refine h.substLifetimes σ fun k π x root ℓ α₀ α' τ_p_0 τ_p w _ _ _ htr => ?_
    rcases htr with ⟨hl, hn⟩ | ⟨a, ha, hl, hn⟩
    · by_cases hα₀ : α₀ = α
      · subst hα₀
        exact .inl ⟨hα, hαf⟩
      · rw [hfix α₀ hα₀] at hl hn
        exact .inl ⟨hlive α₀ hα₀ hl, hn⟩
    · cases α' with
      | none => simp at ha
      | some b =>
          simp only [Option.map_some, Option.some.injEq] at ha
          subst ha
          by_cases hb : b = α
          · subst hb
            exact .inr ⟨b, rfl, hα, hαf⟩
          · rw [hfix b hb] at hl hn
            exact .inr ⟨b, rfl, hlive b hb hl, hn⟩
  exact h'.tracked_mono fun _ a hl hn => ⟨hl, fun hf => hn (hfrz a hf)⟩

end BorrowCheck.LLBCA

end
