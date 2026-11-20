module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedNotExposed
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXRename
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerFresh
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution

/-!
# P3-N: the declarations that read the call-entry and renaming kits (round m252B)

Moved, unchanged (names and proofs), from `Call/Frame/TrackedNotExposed.lean` (round m159D), so
that the rest of the P3-N kit is below the End pipeline (`MetadataChoice.lean`):
`Env.TrackedUnexposed.depth0_avoids` (reads `Env.AvoidsViewB`), the substitution twins
(`substLifetimes`, `substLifetimes_fix`, `collapse`, `insert_fresh`, `substLifetimes_live`,
`collapse_live`, `collapse_ofLive`: read `Call.Env.iterate_outFrames_substLifetimes`) and the
unfold transport (`Env.TrackedUnexposed.reveal_m159D`; `Env.hidden_disjoint_m159D` stays in
`TrackedNotExposed.lean`).

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **P3-N at depth `0` of a call body's entry**: as in
    `Env.TrackedUncrossable.depth0_avoids_m39w3`, no borrow is tracked at all (port of m156C's
    `Env.TrackedUnexposed_m156C.depth0_avoids`). -/
theorem Env.TrackedUnexposed.depth0_avoids {L₀ : Finset Lifetime}
    {Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : ∀ a ∈ L₀, a ∉ Φ 0 → Ω.outFrames.AvoidsHard a ∧ Ω.outFrames.AvoidsViewB a) :
    Env.TrackedUnexposed D (fun k => if k = 0 then L₀ else ∅) Φ Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr
  cases k with
  | succ k =>
      simp only [Nat.add_one_ne_zero, if_false, Finset.notMem_empty, false_and, and_false,
        exists_false, or_false] at htr
  | zero =>
      simp only [if_true, Function.iterate_zero, id] at htr hout hb
      rw [Env.bindings_eq_curFrame_append, List.getElem?_append_right hout] at hb
      have hmem : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings := by
        rw [Env.outFrames_bindings]
        exact List.mem_of_getElem? hb
      rcases htr with ⟨hl, hn⟩ | ⟨a, rfl, hl, hn⟩
      · exact absurd rfl (((h α₀ hl hn).1 _ hmem π.projs _ hr).2 ℓ α τ_p_0 τ_p w)
      · exact absurd rfl ((h a hl hn).2 _ hmem π.projs _ hr ℓ α₀ τ_p_0 τ_p w)

/-! ### Substitution twins -/

/-- **P3-N across a lifetime substitution** (twin of `Env.TrackedUncrossableX.substLifetimes_m23`):
    the tracking pull-back `hσ` is asked at exposed borrows only, and receives the exposure of the
    borrow before the substitution (`Value.ExposedMB.of_substLifetimes_m23`). -/
theorem Env.TrackedUnexposed.substLifetimes {L L' Φ : Nat → Finset Lifetime} {Ω : Env}
    (σ : Lifetime → Lifetime) (h : Env.TrackedUnexposed D L Φ Ω)
    (hσ : ∀ (k : Nat) (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      (Env.outFrames^[k] Ω).OutsideCurFrame π →
      (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
      Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → root.ExposedMB D π.projs →
      ((σ α₀ ∈ L' k ∧ σ α₀ ∉ Φ k) ∨ ∃ a, α.map σ = some a ∧ a ∈ L' k ∧ a ∉ Φ k) →
      (α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ a, α = some a ∧ a ∈ L k ∧ a ∉ Φ k) :
    Env.TrackedUnexposed D L' Φ (Ω.substLifetimes σ) := by
  intro d π x root' ℓ α₀' α' τ_p_0' τ_p' w' ho hb hr htr hx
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
  | bot o τ =>
      cases o with
      | none => simp [Value.substLifetimes] at hw₀
      | some u => simp [Value.substLifetimes] at hw₀
  | _ => simp [Value.substLifetimes] at hw₀

/-- P3-N across an injective substitution fixing the tracked lifetimes. -/
theorem Env.TrackedUnexposed.substLifetimes_fix {L Φ : Nat → Finset Lifetime} {Ω : Env}
    {σ : Lifetime → Lifetime} (hinj : Function.Injective σ) (hfix : ∀ k, ∀ a ∈ L k, σ a = a)
    (h : Env.TrackedUnexposed D L Φ Ω) :
    Env.TrackedUnexposed D L Φ (Ω.substLifetimes σ) := by
  have hback : ∀ k a, σ a ∈ L k → σ a = a := fun k a ha => hinj (hfix k (σ a) ha)
  refine h.substLifetimes σ fun k _ _ _ _ α₀ α _ _ _ _ _ _ _ htr => ?_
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

/-- P3-N across a collapse of lifetimes given `hnoα`. -/
theorem Env.TrackedUnexposed.collapse {L Φ : Nat → Finset Lifetime} {Ω : Env}
    {σ : Lifetime → Lifetime} {α : Lifetime} (hfix : ∀ a ≠ α, σ a = a)
    (hnoα : ∀ (k : Nat) (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
      (α' : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      (Env.outFrames^[k] Ω).OutsideCurFrame π →
      (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
      Read root π.projs (.mutBorrow ℓ α₀ α' τ_p_0 τ_p w) → α₀ ≠ α ∧ α' ≠ some α)
    (h : Env.TrackedUnexposed D L Φ Ω) :
    Env.TrackedUnexposed D L Φ (Ω.substLifetimes σ) := by
  refine h.substLifetimes σ fun k π x root ℓ α₀ α' τ_p_0 τ_p w ho hb hr _ htr => ?_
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

/-- P3-N across a birth. -/
theorem Env.TrackedUnexposed.insert_fresh {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Ω : Env} {L : Finset Lifetime} {γ : Lifetime} (hval : Env.AllValidLifetimes Γ Ω)
    (hγl : γ ∉ Γ.live) (hγh : γ ∉ Ω.hidden)
    (h : Env.TrackedUnexposed D (fun _ => L) Φ Ω) :
    Env.TrackedUnexposed D (fun _ => insert γ L) Φ Ω := by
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

/-- P3-N across an injective renaming fixing the frozen lifetimes, for the live lifetimes. -/
theorem Env.TrackedUnexposed.substLifetimes_live {Γ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {Ω : Env} {σ : Lifetime → Lifetime}
    (hinj : Function.Injective σ) (hfix : ∀ a ∈ Γ.frozen, σ a = a)
    (hP2 : ∀ k, Φ k ⊆ Γ.frozen) (h : Env.TrackedUnexposed D (fun _ => Γ.live) Φ Ω) :
    Env.TrackedUnexposed D (fun _ => Γ.live.image σ) Φ (Ω.substLifetimes σ) := by
  have hback : ∀ k a, σ a ∈ Γ.live.image σ → σ a ∉ Φ k → a ∈ Γ.live ∧ a ∉ Φ k :=
    fun k a hl hn => by
      obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hl
      exact ⟨hinj he ▸ hb, fun hm => hn (by rw [hfix a (hP2 k hm)]; exact hm)⟩
  refine h.substLifetimes σ fun k _ _ _ _ α₀ α _ _ _ _ _ _ _ htr => ?_
  rcases htr with ⟨hl, hn⟩ | ⟨a, ha, hl, hn⟩
  · exact .inl (hback k α₀ hl hn)
  · cases α with
    | none => simp at ha
    | some b =>
        simp only [Option.map_some, Option.some.injEq] at ha
        subst ha
        exact .inr ⟨b, rfl, hback k b hl hn⟩

/-- P3-N across a collapse of lifetimes, in the live-family form. -/
theorem Env.TrackedUnexposed.collapse_live {Γ Γ' : BC.LftCtx} {Ω : Env}
    {σ : Lifetime → Lifetime} {α : Lifetime} (hfix : ∀ a ≠ α, σ a = a)
    (hα : α ∈ Γ.live) (hαf : α ∉ Γ.frozen)
    (hlive : ∀ a, a ≠ α → a ∈ Γ'.live → a ∈ Γ.live)
    (hfrz : ∀ a ∈ Γ.frozen, a ∈ Γ'.frozen)
    (h : Env.TrackedUnexposed D (fun _ => Γ.live) (fun _ => Γ.frozen) Ω) :
    Env.TrackedUnexposed D (fun _ => Γ'.live) (fun _ => Γ'.frozen) (Ω.substLifetimes σ) := by
  have h' : Env.TrackedUnexposed D (fun _ => Γ'.live) (fun _ => Γ.frozen)
      (Ω.substLifetimes σ) := by
    refine h.substLifetimes σ fun k π x root ℓ α₀ α' τ_p_0 τ_p w _ _ _ _ htr => ?_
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

/-- **The collapse at the live family, any `Φ` avoiding the collapsed lifetime** (twin of m156C's
    `Env.TrackedUncrossableX.collapse_ofLive_m156C`): the live family already tracks the
    collapsed `α`, so no row `p3CollapseTracked_m55A` is needed. -/
theorem Env.TrackedUnexposed.collapse_ofLive {Γ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {Ω : Env} {σ : Lifetime → Lifetime} {α : Lifetime}
    (h : Env.TrackedUnexposed D (fun _ => Γ.live) Φ Ω) (hα : α ∈ Γ.live)
    (hΦ : ∀ k, α ∉ Φ k) (hfix : ∀ a ≠ α, σ a = a) :
    Env.TrackedUnexposed D (fun _ => Γ.live) Φ (Ω.substLifetimes σ) := by
  refine Env.TrackedUnexposed.substLifetimes (L := fun _ => Γ.live) σ h
    fun k π x root ℓ α₀ α' τ_p_0 τ_p w _ _ _ _ htr => ?_
  by_cases h₀ : α₀ = α
  · exact .inl ⟨h₀ ▸ hα, h₀ ▸ hΦ k⟩
  · rcases htr with ⟨hl, hn⟩ | ⟨a, ha, hl, hn⟩
    · rw [hfix α₀ h₀] at hl hn
      exact .inl ⟨hl, hn⟩
    · cases α' with
      | none => simp at ha
      | some b =>
          simp only [Option.map_some, Option.some.injEq] at ha
          by_cases h₁ : b = α
          · exact .inr ⟨b, rfl, h₁ ▸ hα, h₁ ▸ hΦ k⟩
          · rw [hfix b h₁] at ha
            subst ha
            exact .inr ⟨b, rfl, hl, hn⟩

/-! ### The unfold transport -/

/-- **P3-N across a reveal** (round m159D; the unfold transport of plan round N1). The run of
    `Call.reveal_sim_framed`: the normalization `Ω ↦ Ω.substLifetimes ρ` (`ρ` injective, fixing
    `Γ.lifetimes`, `ηs.map ρ = γs`; `reveal_normalize`), then policy P and the plain unfold, which
    keep the outer frames (`hout₀`, `hout₁`). The opened fold `(ηs, none)` is read at a binding
    `i` of the current frame of `Ω`. A borrow of an outer frame tracked after the run for
    `(Γ.extend γs []).live` is tracked before for `Γ.live`, or has its initial lifetime or view in
    `ηs` — then it is not exposed by the reveal lemma (`Env.SimInvariant.revealed_notExposed_m159D`;
    its binding hides no lifetime of `ηs` by `hidden_wf`'s `Nodup`). -/
theorem Env.TrackedUnexposed.reveal_m159D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₀ Ω₁ : Env}
    {Φ : Nat → Finset Lifetime} {ρ : Lifetime → Lifetime} {ηs γs : List Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hinjρ : Function.Injective ρ)
    (hρΓ : ∀ a ∈ Γ.lifetimes, ρ a = a) (hmap : ηs.map ρ = γs)
    {i : Nat} {P : PathElems} {T : String} {n : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {φ : Bool} (hi : i < Ω.curFrame.bindings.length)
    (hrf : EnvRead Ω ⟨i, P⟩ (.adt T n false hdr τs vs ηs none φ))
    (hout₀ : Ω₀.outFrames = (Ω.substLifetimes ρ).outFrames)
    (hout₁ : Ω₁.outFrames = Ω₀.outFrames)
    (h : Env.TrackedUnexposed D (fun _ => Γ.live) Φ Ω) :
    Env.TrackedUnexposed D (fun _ => (Γ.extend γs []).live) Φ Ω₁ := by
  have hhw : Env.HiddenWf Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.hiddenWf
  obtain ⟨bf, vf, hbf, hηv⟩ : ∃ bf vf, Ω.bindings[i]? = some (bf, vf) ∧
      ∀ a ∈ ηs, a ∈ vf.hidden := by
    cases hrf with
    | base hl hrd =>
        obtain ⟨⟨bf, vf⟩, hget, hv⟩ := Option.map_eq_some_iff.mp hl
        change vf = _ at hv
        subst hv
        exact ⟨bf, _, hget, fun a ha => hrd.hidden_subset a (by simp [Value.hidden, ha])⟩
  have hf : (ηs, none) ∈ Ω.folds := by
    cases hrf with
    | base hl hrd =>
        obtain ⟨b'', hmem'⟩ := Env.mem_bindings_of_lookup hl
        exact List.mem_flatMap.mpr ⟨_, hmem', hrd.folds_subset _ (by simp [Value.folds])⟩
  /- `ρ` fixes the lifetimes of `Γ`, and maps only `ηs` into `γs` -/
  have hfixΓ : ∀ a, ρ a ∈ Γ.lifetimes → ρ a = a := fun a ha => hinjρ (hρΓ (ρ a) ha)
  have hγ : ∀ a, ρ a ∈ γs → a ∈ ηs := fun a ha => by
    rw [← hmap] at ha
    obtain ⟨a', ha', he⟩ := List.mem_map.mp ha
    rw [← hinjρ he]
    exact ha'
  have hlive : ∀ (k : Nat) (a : Lifetime), ρ a ∈ (Γ.extend γs []).live → ρ a ∉ Φ k →
      (a ∈ Γ.live ∧ a ∉ Φ k) ∨ a ∈ ηs := fun k a hl hn => by
    rcases (BC.LftCtx.extend_nil_live Γ γs (ρ a)).mp hl with hl | hl
    · have he := hfixΓ a (BC.LftCtx.live_sub_lifetimes _ _ hl)
      rw [he] at hl hn
      exact .inl ⟨hl, hn⟩
    · exact .inr (hγ a hl)
  have h₁ : Env.TrackedUnexposed D (fun _ => (Γ.extend γs []).live) Φ (Ω.substLifetimes ρ) := by
    refine h.substLifetimes ρ fun k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr hx htr => ?_
    /- the borrow's binding in `Ω`, outside the current frame -/
    have hbΩ : Ω.bindings[Call.Env.outOffset k Ω + π.pos]? = some (.named x, root) := by
      rw [← Env.iterate_outFrames_getElem?]
      exact hb
    have hpos : i ≠ Call.Env.outOffset k Ω + π.pos := by
      have h₁ := Env.outsideCurFrame_iterate_tuD ho
      have h₂ := Env.curFrame_length_le_outOffset_tuD Ω k
      omega
    have hroot : ∀ a ∈ ηs, a ∉ root.hidden := fun a ha =>
      Env.hidden_disjoint_m159D hhw.1 hpos hbf hbΩ (hηv a ha)
    have hnx : ¬ ((α₀ ∈ ηs) ∨ ∃ a, α = some a ∧ a ∈ ηs) := fun hη =>
      Env.SimInvariant.revealed_notExposed_m159D (π := ⟨Call.Env.outOffset k Ω + π.pos, π.projs⟩)
        hinv hf hbΩ hroot hr hη hx
    rcases htr with ⟨hl, hn⟩ | ⟨a, ha, hl, hn⟩
    · rcases hlive k α₀ hl hn with h' | h'
      · exact .inl h'
      · exact absurd (.inl h') hnx
    · cases α with
      | none => simp at ha
      | some b =>
          simp only [Option.map_some, Option.some.injEq] at ha
          subst ha
          rcases hlive k b hl hn with h' | h'
          · exact .inr ⟨b, rfl, h'⟩
          · exact absurd (.inr ⟨b, rfl, h'⟩) hnx
  exact (h₁.of_outFrames_eq hout₀).of_outFrames_eq hout₁

end BorrowCheck.LLBCA

end
