module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXEval
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableLive
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.StructAtDMaps
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution

/-!
# P3 at exposed borrows: lifetime substitutions and births (round m23, w1)

The X twins of `TrackedUncrossableRename.lean` and `TrackedUncrossableLive.lean`
(`reports/bc3-w3-m28.md` §3). A substitution is a node-wise map (`Value.nodeMap_substLifetimes_tuD`),
across which the exposure pulls back (`Value.ExposedMB.map_back_m23`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- The exposure pulls back across a lifetime substitution. -/
theorem Value.ExposedMB.of_substLifetimes_m23 (σ : Lifetime → Lifetime) {v : Value}
    {S : PathElems} (h : (v.substLifetimes σ).ExposedMB D S) : v.ExposedMB D S :=
  Value.ExposedMB.map_back_m23 (Value.nodeMap_substLifetimes_tuD σ)
    (Value.nodeHeads_substLifetimes_tuD σ) h

/-- **P3-X across a lifetime substitution** (twin of `Env.TrackedUncrossable.substLifetimes`).
    Round m95D: the tracking pull-back `hσ` is asked at exposed borrows only (P3-X reads no other),
    and receives the exposure of the borrow before the substitution
    (`Value.ExposedMB.of_substLifetimes_m23`). -/
theorem Env.TrackedUncrossableX.substLifetimes_m23 {L L' Φ : Nat → Finset Lifetime} {Ω : Env}
    (σ : Lifetime → Lifetime) (h : Env.TrackedUncrossableX D L Φ Ω)
    (hσ : ∀ (k : Nat) (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      (Env.outFrames^[k] Ω).OutsideCurFrame π →
      (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
      Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → root.ExposedMB D π.projs →
      ((σ α₀ ∈ L' k ∧ σ α₀ ∉ Φ k) ∨ ∃ a, α.map σ = some a ∧ a ∈ L' k ∧ a ∉ Φ k) →
      (α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ a, α = some a ∧ a ∈ L k ∧ a ∉ Φ k) :
    Env.TrackedUncrossableX D L' Φ (Ω.substLifetimes σ) := by
  intro d π x root' ℓ α₀' α' τ_p_0' τ_p' w' ho hb hr htr hx hcr
  rw [Call.Env.iterate_outFrames_substLifetimes] at ho hb
  have ho₀ : (Env.outFrames^[d] Ω).OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at ho ⊢
    rw [Env.curFrame_bindings_substLifetimes, List.length_map] at ho
    exact ho
  rw [Env.bindings_substLifetimes', List.getElem?_map] at hb
  obtain ⟨⟨b, v⟩, hv, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨w₀, hr₀, hw₀⟩ := Read.substLifetimes_inv σ π.projs hr
  cases w₀ with
  | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
      simp only [Value.substLifetimes, Value.mutBorrow.injEq] at hw₀
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hw₀
      have hx₀ := Value.ExposedMB.of_substLifetimes_m23 σ hx
      exact h d π x v ℓ α₀ α τ_p_0 τ_p w ho₀ hv hr₀
        (hσ d π x v ℓ α₀ α τ_p_0 τ_p w ho₀ hv hr₀ hx₀ htr) hx₀
        (Value.WrapCrossableAt.of_substLifetimes σ hcr)
  | bot o τ =>
      cases o with
      | none => simp [Value.substLifetimes] at hw₀
      | some u => simp [Value.substLifetimes] at hw₀
  | _ => simp [Value.substLifetimes] at hw₀

/-- P3-X across an injective substitution fixing the tracked lifetimes (twin of
    `Env.TrackedUncrossable.substLifetimes_fix`). -/
theorem Env.TrackedUncrossableX.substLifetimes_fix_m23 {L Φ : Nat → Finset Lifetime} {Ω : Env}
    {σ : Lifetime → Lifetime} (hinj : Function.Injective σ) (hfix : ∀ k, ∀ a ∈ L k, σ a = a)
    (h : Env.TrackedUncrossableX D L Φ Ω) :
    Env.TrackedUncrossableX D L Φ (Ω.substLifetimes σ) := by
  have hback : ∀ k a, σ a ∈ L k → σ a = a := fun k a ha => hinj (hfix k (σ a) ha)
  refine h.substLifetimes_m23 σ fun k _ _ _ _ α₀ α _ _ _ _ _ _ _ htr => ?_
  rcases htr with ⟨hl, hn⟩ | ⟨a, ha, hl, hn⟩
  · have he := hback k α₀ hl
    rw [he] at hl hn
    exact .inl ⟨hl, hn⟩
  · cases α with
    | none => simp at ha
    | some b =>
        simp only [Option.map_some, Option.some.injEq] at ha
        subst ha
        have he := hback k b hl
        rw [he] at hl hn
        exact .inr ⟨b, rfl, hl, hn⟩

/-- P3-X across a collapse of lifetimes given `hnoα` (twin of
    `Env.TrackedUncrossable.collapse`). -/
theorem Env.TrackedUncrossableX.collapse_m23 {L Φ : Nat → Finset Lifetime} {Ω : Env}
    {σ : Lifetime → Lifetime} {α _β : Lifetime} (hfix : ∀ a ≠ α, σ a = a)
    (hnoα : ∀ (k : Nat) (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
      (α' : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      (Env.outFrames^[k] Ω).OutsideCurFrame π →
      (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
      Read root π.projs (.mutBorrow ℓ α₀ α' τ_p_0 τ_p w) → α₀ ≠ α ∧ α' ≠ some α)
    (h : Env.TrackedUncrossableX D L Φ Ω) :
    Env.TrackedUncrossableX D L Φ (Ω.substLifetimes σ) := by
  refine h.substLifetimes_m23 σ fun k π x root ℓ α₀ α' τ_p_0 τ_p w ho hb hr _ htr => ?_
  obtain ⟨h₀, h₁⟩ := hnoα k π x root ℓ α₀ α' τ_p_0 τ_p w ho hb hr
  rcases htr with ⟨hl, hn⟩ | ⟨a, ha, hl, hn⟩
  · rw [hfix α₀ h₀] at hl hn
    exact .inl ⟨hl, hn⟩
  · cases α' with
    | none => simp at ha
    | some b =>
        simp only [Option.map_some, Option.some.injEq] at ha
        subst ha
        have hb' : b ≠ α := fun he => h₁ (by rw [he])
        rw [hfix b hb'] at hl hn
        exact .inr ⟨b, rfl, hl, hn⟩

/-- P3-X across a birth (twin of `Env.TrackedUncrossable.insert_fresh`). -/
theorem Env.TrackedUncrossableX.insert_fresh_m23 {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Ω : Env} {L : Finset Lifetime} {γ : Lifetime} (hval : Env.AllValidLifetimes Γ Ω)
    (hγl : γ ∉ Γ.live) (hγh : γ ∉ Ω.hidden)
    (h : Env.TrackedUncrossableX D (fun _ => L) Φ Ω) :
    Env.TrackedUncrossableX D (fun _ => insert γ L) Φ Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr hx
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings :=
    Call.Env.mem_bindings_of_mem_iterate_outFrames k (List.mem_of_getElem? hb)
  have hv := (hval _ hmem).read hr
  have hne : ∀ a, BC.LftLive (Env.hctx Γ Ω) a → a ≠ γ := fun a ha he => by
    subst he
    rcases (Env.hctx_live_mem_iff Γ Ω a).mp ha with h' | h'
    · exact hγl h'
    · exact hγh h'
  refine h k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr ?_ hx
  rcases htr with ⟨hl, hn⟩ | ⟨a, ha, hl, hn⟩
  · rcases Finset.mem_insert.mp hl with he | hl
    · exact absurd he (hne α₀ hv.1)
    · exact .inl ⟨hl, hn⟩
  · subst ha
    rcases Finset.mem_insert.mp hl with he | hl
    · exact absurd he (hne a (BC.LftValid_some.mp hv.2.1))
    · exact .inr ⟨a, rfl, hl, hn⟩

/-- P3-X across an injective renaming fixing the frozen lifetimes, for the live lifetimes (twin of
    `Env.TrackedUncrossable.substLifetimes_live`). -/
theorem Env.TrackedUncrossableX.substLifetimes_live_m23 {Γ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {Ω : Env} {σ : Lifetime → Lifetime}
    (hinj : Function.Injective σ) (hfix : ∀ a ∈ Γ.frozen, σ a = a)
    (hP2 : ∀ k, Φ k ⊆ Γ.frozen) (h : Env.TrackedUncrossableX D (fun _ => Γ.live) Φ Ω) :
    Env.TrackedUncrossableX D (fun _ => Γ.live.image σ) Φ (Ω.substLifetimes σ) := by
  have hback : ∀ k a, σ a ∈ Γ.live.image σ → σ a ∉ Φ k → a ∈ Γ.live ∧ a ∉ Φ k :=
    fun k a hl hn => by
      obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hl
      exact ⟨hinj he ▸ hb, fun hm => hn (by rw [hfix a (hP2 k hm)]; exact hm)⟩
  refine h.substLifetimes_m23 σ fun k _ _ _ _ α₀ α _ _ _ _ _ _ _ htr => ?_
  rcases htr with ⟨hl, hn⟩ | ⟨a, ha, hl, hn⟩
  · exact .inl (hback k α₀ hl hn)
  · cases α with
    | none => simp at ha
    | some b =>
        simp only [Option.map_some, Option.some.injEq] at ha
        subst ha
        exact .inr ⟨b, rfl, hback k b hl hn⟩

/-- P3-X across a collapse of lifetimes, in the live-family form (twin of
    `Env.TrackedUncrossable.collapse_live`). -/
theorem Env.TrackedUncrossableX.collapse_live_m23 {Γ Γ' : BC.LftCtx} {Ω : Env}
    {σ : Lifetime → Lifetime} {α : Lifetime} (hfix : ∀ a ≠ α, σ a = a)
    (hα : α ∈ Γ.live) (hαf : α ∉ Γ.frozen)
    (hlive : ∀ a, a ≠ α → a ∈ Γ'.live → a ∈ Γ.live)
    (hfrz : ∀ a ∈ Γ.frozen, a ∈ Γ'.frozen)
    (h : Env.TrackedUncrossableX D (fun _ => Γ.live) (fun _ => Γ.frozen) Ω) :
    Env.TrackedUncrossableX D (fun _ => Γ'.live) (fun _ => Γ'.frozen) (Ω.substLifetimes σ) := by
  have h' : Env.TrackedUncrossableX D (fun _ => Γ'.live) (fun _ => Γ.frozen)
      (Ω.substLifetimes σ) := by
    refine h.substLifetimes_m23 σ fun k π x root ℓ α₀ α' τ_p_0 τ_p w _ _ _ _ htr => ?_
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
  exact h'.tracked_mono_m23 fun _ a hl hn => ⟨hl, fun hf => hn (hfrz a hf)⟩

end BorrowCheck.LLBCA

end
