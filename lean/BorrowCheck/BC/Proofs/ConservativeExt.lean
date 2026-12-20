module

public import BorrowCheck.BC.Proofs.WeakenExceptLifetimes
public import BorrowCheck.BC.Proofs.EndContext
public import BorrowCheck.BC.Proofs.EndDeadSubtype
public import BorrowCheck.BC.Proofs.OpenClose
public import BorrowCheck.BC.Proofs.EndReopen
public import BorrowCheck.BC.Proofs.AnnotationEquivalence
public import BorrowCheck.BC.Proofs.LayoutEquivalent
public import BorrowCheck.LLBCA.EvalStatement

@[expose] public section

open scoped Classical

/-!
# Conservative extensions of BC lifetime contexts (`cons_ext`)

Proof-only (`doc/Proofs/llbca.typ`, § Simulation of BC). `LftCtx.ConservativeExt Γ_bc Γ_l`
relates BC's lifetime context `Γ_bc` to LLBCα's runtime lifetime context `Γ_l`, which retains
lifetimes eliminated by `Reorg-EliminateLifetime`. Also collects basic lemmas on `LftCtx.remove`
and `Env.lifetimes`, closure of `ConservativeExt` under BC context operations, and forward
transfer of BC judgements along `ConservativeExt`.
-/

namespace BorrowCheck.BC

/-! ### `LftCtx.remove` and `Env.lifetimes` -/

@[simp] theorem LftCtx.mem_remove_live {Γ : LftCtx} {α β : Lifetime} :
    β ∈ (Γ.remove α).live ↔ β ≠ α ∧ β ∈ Γ.live :=
  Finset.mem_erase

theorem LftCtx.remove_frozen_of_not_mem {Γ : LftCtx} {α : Lifetime} (hα : α ∉ Γ.frozen) :
    (Γ.remove α).frozen = Γ.frozen :=
  Finset.erase_eq_of_notMem hα

@[simp] theorem LftCtx.mem_remove_constraints {Γ : LftCtx} {α : Lifetime} {c : LftConstraint} :
    c ∈ (Γ.remove α).constraints ↔ c ∈ Γ.constraints ∧ c.shorter ≠ α ∧ c.longer ≠ α :=
  Finset.mem_filter

theorem LftLe.of_remove_live {Γ : LftCtx} {α : Lifetime} {a b : Option Lifetime}
    (h : LftLe (Γ.remove α) a b) :
    ∀ x, a = some x → x ∈ (Γ.remove α).live → LftLe Γ a b := by
  induction h with
  | refl he => exact fun _ _ _ => .reflOld he
  | assum hc =>
      intro _ _ _
      exact .assum (LftCtx.mem_remove_constraints.mp hc).1
  | trans h₁ _ ih₁ ih₂ =>
      intro x hx hl
      obtain ⟨y, hy, hyl⟩ := h₁.live_right x hx hl
      exact .trans (ih₁ x hx hl) (ih₂ y hy hyl)
  | deadLe hd =>
      intro x hx hl
      subst hx
      exact absurd hl (LftDead.not_live hd)

theorem Env.mem_lifetimes_foldl {acc : Finset Lifetime} {bs : List (String × Ty)} {α : Lifetime} :
    α ∈ bs.foldl (fun s (_, τ) => s ∪ τ.lifetimes) acc ↔
      α ∈ acc ∨ ∃ p ∈ bs, α ∈ p.2.lifetimes := by
  induction bs generalizing acc with
  | nil => simp
  | cons p bs ih =>
      simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨q, hq, hα⟩)
        · exact .inl h
        · exact .inr ⟨p, .inl rfl, h⟩
        · exact .inr ⟨q, .inr hq, hα⟩
      · rintro (h | ⟨q, rfl | hq, hα⟩)
        · exact .inl (.inl h)
        · exact .inl (.inr hα)
        · exact .inr ⟨q, hq, hα⟩

theorem Env.mem_lifetimes_iff {Ω : Env} {α : Lifetime} :
    α ∈ Ω.lifetimes ↔ ∃ p ∈ Ω.bindings, α ∈ p.2.lifetimes := by
  unfold Env.lifetimes
  simp [Env.mem_lifetimes_foldl]

theorem Env.ValidLifetimes.remove_of_not_mem {Γ : LftCtx} {Ω : Env} {α : Lifetime}
    (hv : Env.ValidLifetimes Γ Ω) (hα : α ∉ Ω.lifetimes) :
    Env.ValidLifetimes (Γ.remove α) Ω := by
  intro x τ hm
  rw [Ty.allValidLifetimes_iff_lifetimes]
  intro β hβ
  have hlive := (Ty.allValidLifetimes_iff_lifetimes.mp (hv x τ hm)) β hβ
  refine Finset.mem_erase.mpr ⟨?_, hlive⟩
  intro he
  subst he
  exact hα (Env.mem_lifetimes_iff.mpr ⟨(x, τ), hm, hβ⟩)

theorem Env.lifetimes_substSymbolicIds (σ : SymbolicId → SymbolicId) (Ω : Env) :
    (Ω.substSymbolicIds σ).lifetimes = Ω.lifetimes := by
  ext α
  simp only [Env.mem_lifetimes_iff, Env.substSymbolicIds, List.mem_map]
  constructor
  · rintro ⟨_, ⟨⟨x, τ⟩, hm, rfl⟩, hα⟩
    exact ⟨(x, τ), hm, by simpa [Ty.lifetimes_substSymbolicIds] using hα⟩
  · rintro ⟨⟨x, τ⟩, hm, hα⟩
    exact ⟨(x, τ.substSymbolicIds σ), ⟨(x, τ), hm, rfl⟩,
      by simpa [Ty.lifetimes_substSymbolicIds] using hα⟩

/-! ### `LftCtx.ConservativeExt` -/

/-- `cons_ext(Γ_bc, Γ_l)`: `Γ_l` conservatively extends `Γ_bc`
    (`doc/Proofs/llbca.typ`, § Simulation of BC). -/
structure LftCtx.ConservativeExt (Γ_bc Γ_l : LftCtx) : Prop where
  live_sub : Γ_bc.live ⊆ Γ_l.live
  frozen_eq : Γ_bc.frozen = Γ_l.frozen ∩ Γ_bc.live
  frozen_below : ∀ α ∈ Γ_l.frozen, ∀ β ∈ Γ_bc.live,
    LftLe Γ_l (some α) (some β) → ∃ δ ∈ Γ_bc.frozen, LftLe Γ_bc (some δ) (some β)
  le_iff : ∀ α β : Lifetime,
    α ∉ Γ_l.live \ Γ_bc.live → β ∉ Γ_l.live \ Γ_bc.live →
    (LftLe Γ_bc (some α) (some β) ↔ LftLe Γ_l (some α) (some β))

namespace LftCtx.ConservativeExt

theorem refl (Γ : LftCtx) : ConservativeExt Γ Γ where
  live_sub := Finset.Subset.refl _
  frozen_eq := (Finset.inter_eq_left.mpr Γ.frozenLive).symm
  frozen_below := fun α hα _ _ h => ⟨α, hα, h⟩
  le_iff := fun _ _ _ _ => Iff.rfl

theorem trans {Γ₁ Γ₂ Γ₃ : LftCtx} (h₁₂ : ConservativeExt Γ₁ Γ₂) (h₂₃ : ConservativeExt Γ₂ Γ₃) :
    ConservativeExt Γ₁ Γ₃ where
  live_sub := h₁₂.live_sub.trans h₂₃.live_sub
  frozen_eq := by
    rw [h₁₂.frozen_eq, h₂₃.frozen_eq, Finset.inter_assoc,
      Finset.inter_eq_right.mpr h₁₂.live_sub]
  frozen_below := by
    intro α hα β hβ hle
    obtain ⟨δ₂, hδ₂, hle₂⟩ := h₂₃.frozen_below α hα β (h₁₂.live_sub hβ) hle
    exact h₁₂.frozen_below δ₂ hδ₂ β hβ hle₂
  le_iff := by
    intro α β hα hβ
    have hα₁₂ : α ∉ Γ₂.live \ Γ₁.live := fun hm =>
      hα (Finset.mem_sdiff.mpr ⟨h₂₃.live_sub (Finset.mem_sdiff.mp hm).1, (Finset.mem_sdiff.mp hm).2⟩)
    have hβ₁₂ : β ∉ Γ₂.live \ Γ₁.live := fun hm =>
      hβ (Finset.mem_sdiff.mpr ⟨h₂₃.live_sub (Finset.mem_sdiff.mp hm).1, (Finset.mem_sdiff.mp hm).2⟩)
    have hα₂₃ : α ∉ Γ₃.live \ Γ₂.live := fun hm => by
      obtain ⟨h3, h2⟩ := Finset.mem_sdiff.mp hm
      exact hα (Finset.mem_sdiff.mpr ⟨h3, fun h1 => h2 (h₁₂.live_sub h1)⟩)
    have hβ₂₃ : β ∉ Γ₃.live \ Γ₂.live := fun hm => by
      obtain ⟨h3, h2⟩ := Finset.mem_sdiff.mp hm
      exact hβ (Finset.mem_sdiff.mpr ⟨h3, fun h1 => h2 (h₁₂.live_sub h1)⟩)
    exact (h₁₂.le_iff α β hα₁₂ hβ₁₂).trans (h₂₃.le_iff α β hα₂₃ hβ₂₃)

theorem frozen_sub {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l) :
    Γ_bc.frozen ⊆ Γ_l.frozen := by
  rw [h.frozen_eq]
  exact Finset.inter_subset_left

theorem not_mem_diff_of_live {Γ_bc Γ_l : LftCtx} {α : Lifetime} (hα : α ∈ Γ_bc.live) :
    α ∉ Γ_l.live \ Γ_bc.live :=
  fun hm => (Finset.mem_sdiff.mp hm).2 hα

theorem not_live_bc_of_mem_diff {Γ_bc Γ_l : LftCtx} {z : Lifetime}
    (hz : z ∈ Γ_l.live \ Γ_bc.live) : z ∉ Γ_bc.live :=
  (Finset.mem_sdiff.mp hz).2

theorem leExcept {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l) :
    Ctx.LeExcept (Γ_l.live \ Γ_bc.live) Γ_bc Γ_l := by
  refine ⟨fun c hc => ?_, fun x hx hnl => ?_⟩
  · exact (h.le_iff c.shorter c.longer
      (not_mem_diff_of_live (Γ_bc.liveValid c hc).1)
      (not_mem_diff_of_live (Γ_bc.liveValid c hc).2)).mp (.assum hc)
  · exact .dead rfl fun hl => hx (Finset.mem_sdiff.mpr ⟨hl, hnl⟩)

theorem lftLe_iff_of_live {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l)
    {α β : Lifetime} (hα : α ∈ Γ_bc.live) (hβ : β ∈ Γ_bc.live) :
    LftLe Γ_bc (some α) (some β) ↔ LftLe Γ_l (some α) (some β) :=
  h.le_iff α β (not_mem_diff_of_live hα) (not_mem_diff_of_live hβ)

theorem lftLe_of_live {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l)
    {α β : Lifetime} (hα : α ∈ Γ_bc.live) (hle : LftLe Γ_bc (some α) (some β)) :
    LftLe Γ_l (some α) (some β) :=
  (h.lftLe_iff_of_live hα (hle.live hα)).mp hle

theorem lftLe_opt_iff {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l)
    {a b : Option Lifetime} (ha : LftValid Γ_bc a) (hb : LftValid Γ_bc b) :
    LftLe Γ_bc a b ↔ LftLe Γ_l a b := by
  cases a with
  | none =>
      exact ⟨fun _ => .deadLe (.emptyDead rfl), fun _ => .deadLe (.emptyDead rfl)⟩
  | some α =>
      have hα : α ∈ Γ_bc.live := ha.resolve_left (by simp)
      cases b with
      | none =>
          exact ⟨fun hle => absurd hle (LftLe.not_le_none hα),
            fun hle => absurd hle (LftLe.not_le_none (h.live_sub hα))⟩
      | some β =>
          have hβ : β ∈ Γ_bc.live := hb.resolve_left (by simp)
          exact h.lftLe_iff_of_live hα hβ

theorem lftDead_iff_of_valid {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l)
    {a : Option Lifetime} (ha : LftValid Γ_bc a) :
    LftDead Γ_bc a ↔ LftDead Γ_l a := by
  cases a with
  | none => exact ⟨fun _ => .emptyDead rfl, fun _ => .emptyDead rfl⟩
  | some α =>
      have hα : α ∈ Γ_bc.live := ha.resolve_left (by simp)
      exact ⟨fun hd => absurd hα (LftDead.not_live hd),
        fun hd => absurd (h.live_sub hα) (LftDead.not_live hd)⟩

theorem remove {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l) {α : Lifetime}
    (hfr : α ∉ Γ_bc.frozen)
    (hcons : ∀ β γ : Lifetime, β ≠ α → γ ≠ α →
      LftLe Γ_bc (some β) (some γ) → LftLe (Γ_bc.remove α) (some β) (some γ)) :
    ConservativeExt (Γ_bc.remove α) Γ_l := by
  refine ⟨(Finset.erase_subset α Γ_bc.live).trans h.live_sub, ?_, ?_, ?_⟩
  · rw [LftCtx.remove_frozen_of_not_mem hfr, h.frozen_eq]
    ext x
    simp only [Finset.mem_inter, LftCtx.mem_remove_live]
    constructor
    · rintro ⟨hf, hl⟩
      refine ⟨hf, fun he => hfr ?_, hl⟩
      subst he
      rw [h.frozen_eq]
      exact Finset.mem_inter.mpr ⟨hf, hl⟩
    · rintro ⟨hf, -, hl⟩
      exact ⟨hf, hl⟩
  · intro x hx β hβ hle
    obtain ⟨hβα, hβl⟩ := LftCtx.mem_remove_live.mp hβ
    obtain ⟨δ, hδ, hleδ⟩ := h.frozen_below x hx β hβl hle
    have hδα : δ ≠ α := fun he => hfr (he ▸ hδ)
    refine ⟨δ, by rw [LftCtx.remove_frozen_of_not_mem hfr]; exact hδ, hcons δ β hδα hβα hleδ⟩
  · intro β γ hβ hγ
    by_cases hβl : β ∈ (Γ_bc.remove α).live
    · obtain ⟨hβα, hβbc⟩ := LftCtx.mem_remove_live.mp hβl
      constructor
      · intro hle
        exact h.lftLe_of_live hβbc (LftLe.of_remove_live hle β rfl hβl)
      · intro hle
        have hγl : γ ∈ Γ_l.live := hle.live (h.live_sub hβbc)
        have hγrem : γ ∈ (Γ_bc.remove α).live := by
          by_contra hn
          exact hγ (Finset.mem_sdiff.mpr ⟨hγl, hn⟩)
        obtain ⟨hγα, hγbc⟩ := LftCtx.mem_remove_live.mp hγrem
        exact hcons β γ hβα hγα ((h.lftLe_iff_of_live hβbc hγbc).mpr hle)
    · have hβl' : β ∉ Γ_l.live := fun hl => hβ (Finset.mem_sdiff.mpr ⟨hl, hβl⟩)
      exact ⟨fun _ => .deadLe (.dead rfl hβl'), fun _ => .deadLe (.dead rfl hβl)⟩

theorem noOutliveFrozen {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l)
    {Α : Finset Lifetime} (hno : NoOutliveFrozen Γ_bc Α) :
    NoOutliveFrozen Γ_l (Α.filter (· ∈ Γ_bc.live)) := by
  intro α hα
  refine Finset.mem_filter.mpr ⟨Γ_l.frozenLive hα, ?_⟩
  rintro ⟨γ, hγ, hle⟩
  obtain ⟨hγΑ, hγbc⟩ := Finset.mem_filter.mp hγ
  obtain ⟨δ, hδ, hleδ⟩ := h.frozen_below α hα γ hγbc hle
  have hδlive := hno δ hδ
  exact (Finset.mem_filter.mp hδlive).2 ⟨γ, hγΑ, hleδ⟩

theorem kill_eq_filter_live (Γ : LftCtx) (Α : Finset Lifetime) :
    Γ.kill Α = Γ.kill (Α.filter (· ∈ Γ.live)) := by
  have heq : ∀ x ∈ Γ.live, (∃ γ ∈ Α, LftLe Γ (some x) (some γ)) ↔
      (∃ γ ∈ Α.filter (· ∈ Γ.live), LftLe Γ (some x) (some γ)) := fun x hx => by
    constructor
    · rintro ⟨γ, hγ, hle⟩
      exact ⟨γ, Finset.mem_filter.mpr ⟨hγ, hle.live hx⟩, hle⟩
    · rintro ⟨γ, hγ, hle⟩
      exact ⟨γ, (Finset.mem_filter.mp hγ).1, hle⟩
  apply LftCtx.ext
  · ext x
    simp only [LftCtx.kill]
    rw [Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨hx, hn⟩; exact ⟨hx, fun h => hn ((heq x hx).mpr h)⟩
    · rintro ⟨hx, hn⟩; exact ⟨hx, fun h => hn ((heq x hx).mp h)⟩
  · ext x
    simp only [LftCtx.kill]
    rw [Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨hx, hn⟩; exact ⟨hx, fun h => hn ((heq x (Γ.frozenLive hx)).mpr h)⟩
    · rintro ⟨hx, hn⟩; exact ⟨hx, fun h => hn ((heq x (Γ.frozenLive hx)).mp h)⟩
  · ext c
    simp only [LftCtx.kill]
    rw [Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨hc, hn⟩
      refine ⟨hc, ?_⟩
      rintro ⟨γ, hγ, h | h⟩
      · exact hn ⟨γ, (Finset.mem_filter.mp hγ).1, .inl h⟩
      · exact hn ⟨γ, (Finset.mem_filter.mp hγ).1, .inr h⟩
    · rintro ⟨hc, hn⟩
      refine ⟨hc, ?_⟩
      rintro ⟨γ, hγ, h | h⟩
      · exact hn ⟨γ, Finset.mem_filter.mpr ⟨hγ, h.live (Γ.liveValid c hc).1⟩, .inl h⟩
      · exact hn ⟨γ, Finset.mem_filter.mpr ⟨hγ, h.live (Γ.liveValid c hc).2⟩, .inr h⟩

theorem kill {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l) {Α : Finset Lifetime}
    (hno : NoOutliveFrozen Γ_bc Α) :
    ConservativeExt (Γ_bc.kill Α) (Γ_l.kill (Α.filter (· ∈ Γ_bc.live))) := by
  let Α' := Α.filter (· ∈ Γ_bc.live)
  have hlive_iff : ∀ x ∈ Γ_bc.live, x ∈ (Γ_bc.kill Α).live ↔ x ∈ (Γ_l.kill Α').live := by
    intro x hx
    rw [kill_eq_filter_live Γ_bc Α]
    change x ∈ (Γ_bc.kill Α').live ↔ x ∈ (Γ_l.kill Α').live
    simp only [LftCtx.kill]
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [hx, h.live_sub hx, true_and]
    constructor
    · rintro hn ⟨γ, hγ, hle⟩
      exact hn ⟨γ, hγ, (h.lftLe_iff_of_live hx (Finset.mem_filter.mp hγ).2).mpr hle⟩
    · rintro hn ⟨γ, hγ, hle⟩
      exact hn ⟨γ, hγ, (h.lftLe_iff_of_live hx (Finset.mem_filter.mp hγ).2).mp hle⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (hlive_iff x (Finset.mem_filter.mp hx).1).mp hx
  · ext x
    simp only [Finset.mem_inter]
    constructor
    · intro hx
      have hxl : x ∈ (Γ_bc.kill Α).live := (Γ_bc.kill Α).frozenLive hx
      have hxbc : x ∈ Γ_bc.live := (Finset.mem_filter.mp hxl).1
      have hxf : x ∈ Γ_l.frozen := h.frozen_sub (Finset.mem_filter.mp hx).1
      have hxkl : x ∈ (Γ_l.kill Α').live := (hlive_iff x hxbc).mp hxl
      exact ⟨Finset.mem_filter.mpr ⟨hxf, (Finset.mem_filter.mp hxkl).2⟩, hxl⟩
    · rintro ⟨hxf, hxl⟩
      have hxbc : x ∈ Γ_bc.live := (Finset.mem_filter.mp hxl).1
      have hxf_bc : x ∈ Γ_bc.frozen := by
        rw [h.frozen_eq]
        exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hxf).1, hxbc⟩
      exact Finset.mem_filter.mpr ⟨hxf_bc, (Finset.mem_filter.mp hxl).2⟩
  · intro α hα β hβ hle
    have hαl : α ∈ Γ_l.frozen := (Finset.mem_filter.mp hα).1
    have hβbc : β ∈ Γ_bc.live := (Finset.mem_filter.mp hβ).1
    have hle_l : LftLe Γ_l (some α) (some β) :=
      LftLe.killSet_live_inv hle (Finset.mem_filter.mpr ⟨Γ_l.frozenLive hαl, (Finset.mem_filter.mp hα).2⟩)
    obtain ⟨δ, hδ, hleδ⟩ := h.frozen_below α hαl β hβbc hle_l
    have hδk : δ ∈ (Γ_bc.kill Α).frozen :=
      Finset.mem_filter.mpr ⟨hδ, (Finset.mem_filter.mp (hno δ hδ)).2⟩
    exact ⟨δ, hδk, hleδ.killSet_mono Α⟩
  · intro α β hα hβ
    by_cases hαk : α ∈ (Γ_bc.kill Α).live
    · have hαbc : α ∈ Γ_bc.live := (Finset.mem_filter.mp hαk).1
      have hαlk : α ∈ (Γ_l.kill Α').live := (hlive_iff α hαbc).mp hαk
      constructor
      · intro hle
        have hβk : β ∈ (Γ_bc.kill Α).live := hle.live hαk
        have hβbc : β ∈ Γ_bc.live := (Finset.mem_filter.mp hβk).1
        have hle_bc : LftLe Γ_bc (some α) (some β) := LftLe.killSet_live_inv hle hαk
        have hle_l : LftLe Γ_l (some α) (some β) := h.lftLe_of_live hαbc hle_bc
        exact hle_l.killSet_mono Α'
      · intro hle
        have hβlk : β ∈ (Γ_l.kill Α').live := hle.live hαlk
        have hβk : β ∈ (Γ_bc.kill Α).live := by
          by_contra hn
          exact hβ (Finset.mem_sdiff.mpr ⟨hβlk, hn⟩)
        have hβbc : β ∈ Γ_bc.live := (Finset.mem_filter.mp hβk).1
        have hle_l : LftLe Γ_l (some α) (some β) := LftLe.killSet_live_inv hle hαlk
        have hle_bc : LftLe Γ_bc (some α) (some β) := (h.lftLe_iff_of_live hαbc hβbc).mpr hle_l
        exact hle_bc.killSet_mono Α
    · have hαlk : α ∉ (Γ_l.kill Α').live := fun hl => hα (Finset.mem_sdiff.mpr ⟨hl, hαk⟩)
      exact ⟨fun _ => .deadLe (.dead rfl hαlk), fun _ => .deadLe (.dead rfl hαk)⟩

theorem le_live_eq {Γ Γ' : LftCtx} (h : Γ.Le Γ') : Γ.live = Γ'.live := by
  ext α
  refine ⟨h.1 α, fun hα => ?_⟩
  by_contra hn
  obtain ⟨β, hβ⟩ := Lifetime.exists_fresh Γ'.live
  exact hβ ((h.2.2 α β (.deadLe (.dead rfl hn))).live hα)

theorem equiv {Γ_bc Γ'_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l)
    (hle : Γ_bc.Le Γ'_bc) (hge : Γ'_bc.Le Γ_bc) : ConservativeExt Γ'_bc Γ_l := by
  have hlive : Γ'_bc.live = Γ_bc.live := (le_live_eq hle).symm
  have hfrz : Γ'_bc.frozen = Γ_bc.frozen := Finset.Subset.antisymm hge.2.1 hle.2.1
  refine ⟨hlive ▸ h.live_sub, ?_, ?_, ?_⟩
  · rw [hfrz, hlive, h.frozen_eq]
  · intro α hα β hβ hle_l
    obtain ⟨δ, hδ, hδβ⟩ := h.frozen_below α hα β (hlive ▸ hβ) hle_l
    exact ⟨δ, hfrz ▸ hδ, hle.2.2 δ β hδβ⟩
  · intro α β hα hβ
    rw [hlive] at hα hβ
    exact ⟨fun h' => (h.le_iff α β hα hβ).mp (hge.2.2 α β h'),
      fun h' => hle.2.2 α β ((h.le_iff α β hα hβ).mpr h')⟩

private theorem lftLe_addLive_of_live {Γ : LftCtx} {α : Lifetime} {a b : Option Lifetime}
    (h : LftLe Γ a b) : ∀ x, a = some x → x ∈ Γ.live → LftLe (Γ.addLive α) a b := by
  induction h with
  | refl he => exact fun _ _ _ => .reflOld he
  | assum hc => exact fun _ _ _ => .assum hc
  | trans h₁ _ ih₁ ih₂ =>
      intro x hx hl
      obtain ⟨y, hy, hyl⟩ := h₁.live_right x hx hl
      exact .trans (ih₁ x hx hl) (ih₂ y hy hyl)
  | deadLe hd =>
      intro x hx hl
      subst hx
      exact absurd hl (LftDead.not_live hd)

private theorem lftLe_addLive_inv {Γ : LftCtx} {α : Lifetime} (hα : α ∉ Γ.live)
    {a b : Option Lifetime} (h : LftLe (Γ.addLive α) a b) :
    ∀ x, a = some x → x ∈ (Γ.addLive α).live →
      (x = α ∧ b = some α) ∨ (x ∈ Γ.live ∧ LftLe Γ a b) := by
  induction h with
  | refl he =>
      intro x hx hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact .inl ⟨rfl, he ▸ hx⟩
      · exact .inr ⟨hl, .reflOld he⟩
  | assum hc =>
      intro x hx _
      cases hx
      exact .inr ⟨(Γ.liveValid _ hc).1, .assum hc⟩
  | trans h₁ _ ih₁ ih₂ =>
      intro x hx hl
      rcases ih₁ x hx hl with ⟨rfl, hm⟩ | ⟨hxΓ, h₁Γ⟩
      · rcases ih₂ x hm (Finset.mem_insert_self x Γ.live) with ⟨-, hb⟩ | ⟨hxΓ', -⟩
        · exact .inl ⟨rfl, hb⟩
        · exact absurd hxΓ' hα
      · obtain ⟨y, hy, hyl⟩ := h₁Γ.live_right x hx hxΓ
        rcases ih₂ y hy (Finset.mem_insert_of_mem hyl) with ⟨rfl, -⟩ | ⟨-, h₂Γ⟩
        · exact absurd hyl hα
        · exact .inr ⟨hxΓ, .trans h₁Γ h₂Γ⟩
  | deadLe hd =>
      intro x hx hl
      subst hx
      exact absurd hl (LftDead.not_live hd)

theorem addLive {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l) {α : Lifetime}
    (hα : α ∉ Γ_l.live) : ConservativeExt (Γ_bc.addLive α) (Γ_l.addLive α) := by
  have hα_bc : α ∉ Γ_bc.live := fun hm => hα (h.live_sub hm)
  refine ⟨Finset.insert_subset_insert α h.live_sub, ?_, ?_, ?_⟩
  · change Γ_bc.frozen = Γ_l.frozen ∩ insert α Γ_bc.live
    rw [h.frozen_eq]
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨hf, hl⟩; exact ⟨hf, .inr hl⟩
    · rintro ⟨hf, rfl | hl⟩
      · exact absurd (Γ_l.frozenLive hf) hα
      · exact ⟨hf, hl⟩
  · intro x hx β hβ hle
    rcases lftLe_addLive_inv hα hle x rfl (Finset.mem_insert_of_mem (Γ_l.frozenLive hx)) with
      ⟨rfl, -⟩ | ⟨-, hle_l⟩
    · exact absurd (Γ_l.frozenLive hx) hα
    · rcases Finset.mem_insert.mp hβ with rfl | hβbc
      · exact absurd (hle_l.live (Γ_l.frozenLive hx)) hα
      · obtain ⟨δ, hδ, hδβ⟩ := h.frozen_below x hx β hβbc hle_l
        exact ⟨δ, hδ, lftLe_addLive_of_live hδβ δ rfl (Γ_bc.frozenLive hδ)⟩
  · intro x y hx hy
    by_cases hxl : x ∈ (Γ_bc.addLive α).live
    · constructor
      · intro hle
        rcases lftLe_addLive_inv hα_bc hle x rfl hxl with ⟨rfl, he⟩ | ⟨hxbc, hle_bc⟩
        · cases he; exact .refl
        · exact lftLe_addLive_of_live (h.lftLe_of_live hxbc hle_bc) x rfl (h.live_sub hxbc)
      · intro hle
        have hxll : x ∈ (Γ_l.addLive α).live := Finset.insert_subset_insert α h.live_sub hxl
        rcases lftLe_addLive_inv hα hle x rfl hxll with ⟨rfl, he⟩ | ⟨hxlΓ, hle_l⟩
        · cases he; exact .refl
        · have hxbc : x ∈ Γ_bc.live := by
            rcases Finset.mem_insert.mp hxl with rfl | hxbc
            · exact absurd hxlΓ hα
            · exact hxbc
          have hylΓ : y ∈ Γ_l.live := hle_l.live hxlΓ
          have hyadd : y ∈ (Γ_bc.addLive α).live := by
            by_contra hn
            exact hy (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hylΓ, hn⟩)
          have hybc : y ∈ Γ_bc.live := by
            rcases Finset.mem_insert.mp hyadd with rfl | hybc
            · exact absurd hylΓ hα
            · exact hybc
          exact lftLe_addLive_of_live ((h.lftLe_iff_of_live hxbc hybc).mpr hle_l) x rfl hxbc
    · have hxll : x ∉ (Γ_l.addLive α).live := fun hl => hx (Finset.mem_sdiff.mpr ⟨hl, hxl⟩)
      exact ⟨fun _ => .deadLe (.dead rfl hxll), fun _ => .deadLe (.dead rfl hxl)⟩

theorem lftLe_freshBelow_of_live {Γ : LftCtx} {γ : Lifetime} {a b : Option Lifetime}
    (h : LftLe Γ a b) : ∀ x, a = some x → x ∈ Γ.live → LftLe (Γ.freshBelow γ) a b := by
  induction h with
  | refl he => exact fun _ _ _ => .reflOld he
  | assum hc => exact fun _ _ _ => .assum (Finset.mem_union_left _ hc)
  | trans h₁ _ ih₁ ih₂ =>
      intro x hx hl
      obtain ⟨y, hy, hyl⟩ := h₁.live_right x hx hl
      exact .trans (ih₁ x hx hl) (ih₂ y hy hyl)
  | deadLe hd =>
      intro x hx hl
      subst hx
      exact absurd hl (LftDead.not_live hd)

theorem lftLe_freshBelow_inv {Γ : LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live)
    {a b : Option Lifetime} (h : LftLe (Γ.freshBelow γ) a b) :
    ∀ x, a = some x → x ∈ Γ.live → LftLe Γ a b ∧ ∀ y, b = some y → y ∈ Γ.live := by
  induction h with
  | refl he =>
      intro x hx hl
      exact ⟨.reflOld he, fun y hy => by rw [hx, hy] at he; cases he; exact hl⟩
  | assum hc =>
      intro x hx hl
      cases hx
      rcases Finset.mem_union.mp hc with hcΓ | hcimg
      · exact ⟨.assum hcΓ, fun y hy => by cases hy; exact (Γ.liveValid _ hcΓ).2⟩
      · obtain ⟨l, -, he⟩ := Finset.mem_image.mp hcimg
        cases he
        exact absurd hl hγ
  | trans h₁ _ ih₁ ih₂ =>
      intro x hx hl
      obtain ⟨h₁Γ, h₁live⟩ := ih₁ x hx hl
      obtain ⟨y, hy, hyl⟩ := h₁Γ.live_right x hx hl
      obtain ⟨h₂Γ, h₂live⟩ := ih₂ y hy (h₁live y hy)
      exact ⟨.trans h₁Γ h₂Γ, h₂live⟩
  | deadLe hd =>
      intro x hx hl
      subst hx
      exact absurd (Finset.mem_insert_of_mem hl) (LftDead.not_live hd)

private theorem lftLe_freshBelow_from_fresh (Γ : LftCtx) (γ : Lifetime) {y : Lifetime}
    (hy : y ∈ (Γ.freshBelow γ).live) : LftLe (Γ.freshBelow γ) (some γ) (some y) := by
  rcases Finset.mem_insert.mp hy with rfl | hyΓ
  · exact .refl
  · exact .assum (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hyΓ))

theorem freshBelow {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l) {γ : Lifetime}
    (hγ : γ ∉ Γ_l.live) : ConservativeExt (Γ_bc.freshBelow γ) (Γ_l.freshBelow γ) := by
  have hγ_bc : γ ∉ Γ_bc.live := fun hm => hγ (h.live_sub hm)
  refine ⟨Finset.insert_subset_insert γ h.live_sub, ?_, ?_, ?_⟩
  · change Γ_bc.frozen = Γ_l.frozen ∩ insert γ Γ_bc.live
    rw [h.frozen_eq]
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨hf, hl⟩; exact ⟨hf, .inr hl⟩
    · rintro ⟨hf, rfl | hl⟩
      · exact absurd (Γ_l.frozenLive hf) hγ
      · exact ⟨hf, hl⟩
  · intro x hx β hβ hle
    obtain ⟨hle_l, hβlive⟩ := lftLe_freshBelow_inv hγ hle x rfl (Γ_l.frozenLive hx)
    rcases Finset.mem_insert.mp hβ with rfl | hβbc
    · exact absurd (hβlive β rfl) hγ
    · obtain ⟨δ, hδ, hδβ⟩ := h.frozen_below x hx β hβbc hle_l
      exact ⟨δ, hδ, lftLe_freshBelow_of_live hδβ δ rfl (Γ_bc.frozenLive hδ)⟩
  · intro x y hx hy
    by_cases hxl : x ∈ (Γ_bc.freshBelow γ).live
    · rcases Finset.mem_insert.mp hxl with hxγ | hxbc
      · subst hxγ
        constructor
        · intro hle
          exact lftLe_freshBelow_from_fresh Γ_l x (Finset.insert_subset_insert x h.live_sub (hle.live hxl))
        · intro hle
          have hyl : y ∈ (Γ_l.freshBelow x).live := hle.live (Finset.mem_insert_self x Γ_l.live)
          have hybc : y ∈ (Γ_bc.freshBelow x).live := by
            by_contra hn
            exact hy (Finset.mem_sdiff.mpr ⟨hyl, hn⟩)
          exact lftLe_freshBelow_from_fresh Γ_bc x hybc
      · constructor
        · intro hle
          obtain ⟨hle_bc, -⟩ := lftLe_freshBelow_inv hγ_bc hle x rfl hxbc
          exact lftLe_freshBelow_of_live (h.lftLe_of_live hxbc hle_bc) x rfl (h.live_sub hxbc)
        · intro hle
          obtain ⟨hle_l, hylive⟩ := lftLe_freshBelow_inv hγ hle x rfl (h.live_sub hxbc)
          have hyl : y ∈ Γ_l.live := hylive y rfl
          have hyfb : y ∈ (Γ_bc.freshBelow γ).live := by
            by_contra hn
            exact hy (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hyl, hn⟩)
          rcases Finset.mem_insert.mp hyfb with rfl | hybc
          · exact absurd hyl hγ
          · exact lftLe_freshBelow_of_live ((h.lftLe_iff_of_live hxbc hybc).mpr hle_l) x rfl hxbc
    · have hxll : x ∉ (Γ_l.freshBelow γ).live := fun hl => hx (Finset.mem_sdiff.mpr ⟨hl, hxl⟩)
      exact ⟨fun _ => .deadLe (.dead rfl hxll), fun _ => .deadLe (.dead rfl hxl)⟩

private theorem lftLe_addConstraint_inv {Γ : LftCtx} {u v : Lifetime}
    (hu : u ∈ Γ.live) (hv : v ∈ Γ.live) {a b : Option Lifetime}
    (h : LftLe (Γ.addConstraint ⟨u, v⟩ hu hv) a b) :
    ∀ x, a = some x → x ∈ Γ.live →
      LftLe Γ a b ∨ (LftLe Γ a (some u) ∧ LftLe Γ (some v) b) := by
  induction h with
  | refl he => exact fun _ _ _ => .inl (.reflOld he)
  | assum hc =>
      intro x hx _
      cases hx
      rcases Finset.mem_insert.mp hc with he | hc
      · cases he
        exact .inr ⟨.refl, .refl⟩
      · exact .inl (.assum hc)
  | trans h₁ _ ih₁ ih₂ =>
      intro x hx hl
      rcases ih₁ x hx hl with h₁Γ | ⟨h₁u, h₁v⟩
      · obtain ⟨y, hy, hyl⟩ := h₁Γ.live_right x hx hl
        rcases ih₂ y hy hyl with h₂Γ | ⟨h₂u, h₂v⟩
        · exact .inl (.trans h₁Γ h₂Γ)
        · exact .inr ⟨.trans h₁Γ h₂u, h₂v⟩
      · obtain ⟨y, hy, hyl⟩ := h₁v.live_right v rfl hv
        rcases ih₂ y hy hyl with h₂Γ | ⟨-, h₂v⟩
        · exact .inr ⟨h₁u, .trans h₁v h₂Γ⟩
        · exact .inr ⟨h₁u, h₂v⟩
  | deadLe hd =>
      intro x hx hl
      subst hx
      exact absurd hl (show x ∉ (Γ.addConstraint ⟨u, v⟩ hu hv).live from LftDead.not_live hd)

private theorem lftLe_addConstraint_of {Γ : LftCtx} {u v : Lifetime}
    (hu : u ∈ Γ.live) (hv : v ∈ Γ.live) {a b : Option Lifetime}
    (h : LftLe Γ a b) : LftLe (Γ.addConstraint ⟨u, v⟩ hu hv) a b := by
  induction h with
  | refl he => exact .reflOld he
  | assum hc => exact .assum (Finset.mem_insert_of_mem hc)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd =>
      refine .deadLe ?_
      cases hd with
      | emptyDead he => exact .emptyDead he
      | dead he hn => exact .dead he hn

theorem addConstraint {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l)
    {u v : Lifetime} (hu : u ∈ Γ_bc.live) (hv : v ∈ Γ_bc.live) :
    ConservativeExt (Γ_bc.addConstraint ⟨u, v⟩ hu hv)
      (Γ_l.addConstraint ⟨u, v⟩ (h.live_sub hu) (h.live_sub hv)) := by
  refine ⟨h.live_sub, h.frozen_eq, ?_, ?_⟩
  · intro x hx β hβ hle
    rcases lftLe_addConstraint_inv (h.live_sub hu) (h.live_sub hv) hle x rfl (Γ_l.frozenLive hx) with
      hle_l | ⟨hxu, hvy⟩
    · obtain ⟨δ, hδ, hδβ⟩ := h.frozen_below x hx β hβ hle_l
      exact ⟨δ, hδ, lftLe_addConstraint_of hu hv hδβ⟩
    · obtain ⟨δ, hδ, hδu⟩ := h.frozen_below x hx u hu hxu
      have hvβ : LftLe Γ_bc (some v) (some β) := (h.lftLe_iff_of_live hv hβ).mpr hvy
      exact ⟨δ, hδ, .trans (lftLe_addConstraint_of hu hv hδu)
        (.trans (.assum (Finset.mem_insert_self _ _)) (lftLe_addConstraint_of hu hv hvβ))⟩
  · intro α β hα hβ
    by_cases hαbc : α ∈ Γ_bc.live
    · constructor
      · intro hle
        rcases lftLe_addConstraint_inv hu hv hle α rfl hαbc with hle_bc | ⟨hαu, hvβ⟩
        · exact lftLe_addConstraint_of (h.live_sub hu) (h.live_sub hv) (h.lftLe_of_live hαbc hle_bc)
        · exact .trans (lftLe_addConstraint_of (h.live_sub hu) (h.live_sub hv) (h.lftLe_of_live hαbc hαu))
            (.trans (.assum (Finset.mem_insert_self _ _))
              (lftLe_addConstraint_of (h.live_sub hu) (h.live_sub hv) (h.lftLe_of_live hv hvβ)))
      · intro hle
        have hβl : β ∈ Γ_l.live := hle.live (h.live_sub hαbc)
        have hβbc : β ∈ Γ_bc.live := by
          by_contra hn
          exact hβ (Finset.mem_sdiff.mpr ⟨hβl, hn⟩)
        rcases lftLe_addConstraint_inv (h.live_sub hu) (h.live_sub hv) hle α rfl (h.live_sub hαbc) with
          hle_l | ⟨hαu, hvβ⟩
        · exact lftLe_addConstraint_of hu hv ((h.lftLe_iff_of_live hαbc hβbc).mpr hle_l)
        · exact .trans (lftLe_addConstraint_of hu hv ((h.lftLe_iff_of_live hαbc hu).mpr hαu))
            (.trans (.assum (Finset.mem_insert_self _ _))
              (lftLe_addConstraint_of hu hv ((h.lftLe_iff_of_live hv hβbc).mpr hvβ)))
    · have hαl : α ∉ Γ_l.live := fun hl => hα (Finset.mem_sdiff.mpr ⟨hl, hαbc⟩)
      exact ⟨fun _ => .deadLe (.dead rfl hαl), fun _ => .deadLe (.dead rfl hαbc)⟩

private theorem lftLe_substLifetimes_of_inj {Γ : LftCtx} {σ : Lifetime → Lifetime}
    (hinj : Function.Injective σ) {a b : Option Lifetime} (h : LftLe Γ a b) :
    LftLe (Γ.substLifetimes σ) (a.map σ) (b.map σ) := by
  induction h with
  | refl he => exact .reflOld (congrArg _ he)
  | assum hc => exact .assum (Finset.mem_image.mpr ⟨_, hc, rfl⟩)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd =>
      refine .deadLe ?_
      cases hd with
      | emptyDead he => subst he; exact .emptyDead rfl
      | dead he hn =>
          subst he
          refine .dead rfl fun hm => ?_
          obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hm
          exact hn (hinj heq ▸ hy)

private theorem lftLe_substLifetimes_inv_of_inj {Γ : LftCtx} {σ : Lifetime → Lifetime}
    (hinj : Function.Injective σ) {a b : Option Lifetime} (h : LftLe (Γ.substLifetimes σ) a b) :
    ∀ x y, a = some (σ x) → b = some (σ y) → LftLe Γ (some x) (some y) := by
  induction h with
  | refl he =>
      intro x y hx hy
      rw [hx, hy] at he
      exact .reflOld (congrArg some (hinj (Option.some.inj he)))
  | assum hc =>
      intro x y hx hy
      obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp hc
      rcases c with ⟨c₁, c₂⟩
      simp only [LftConstraint.substLifetimes, LftConstraint.mk.injEq] at hce
      have h1 : c₁ = x := hinj (hce.1.trans (Option.some.inj hx))
      have h2 : c₂ = y := hinj (hce.2.trans (Option.some.inj hy))
      subst h1 h2
      exact .assum hc
  | trans h₁ _ ih₁ ih₂ =>
      intro x y hx hy
      by_cases hxl : x ∈ Γ.live
      · have hx' : σ x ∈ (Γ.substLifetimes σ).live := Finset.mem_image_of_mem σ hxl
        obtain ⟨z', hz', hz'l⟩ := h₁.live_right (σ x) hx hx'
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz'l
        exact .trans (ih₁ x z hx hz') (ih₂ z y hz' hy)
      · exact .deadLe (.dead rfl hxl)
  | deadLe hd =>
      intro x _ hx _
      subst hx
      cases hd with
      | emptyDead he => cases he
      | dead he hn =>
          cases he
          exact .deadLe (.dead rfl fun hl => hn (Finset.mem_image_of_mem σ hl))

theorem substLifetimes_inj {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l)
    {σ : Lifetime → Lifetime} (hinj : Function.Injective σ) :
    ConservativeExt (Γ_bc.substLifetimes σ) (Γ_l.substLifetimes σ) := by
  refine ⟨Finset.image_subset_image h.live_sub, ?_, ?_, ?_⟩
  · change Γ_bc.frozen.image σ = Γ_l.frozen.image σ ∩ Γ_bc.live.image σ
    rw [← Finset.image_inter _ _ hinj, h.frozen_eq]
  · intro α' hα' β' hβ' hle
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hα'
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hβ'
    have hle_l : LftLe Γ_l (some α) (some β) := lftLe_substLifetimes_inv_of_inj hinj hle α β rfl rfl
    obtain ⟨δ, hδ, hδβ⟩ := h.frozen_below α hα β hβ hle_l
    exact ⟨σ δ, Finset.mem_image_of_mem σ hδ, lftLe_substLifetimes_of_inj hinj hδβ⟩
  · intro α' β' hα' hβ'
    by_cases hαbc : α' ∈ (Γ_bc.substLifetimes σ).live
    · obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hαbc
      constructor
      · intro hle
        have hβbc : β' ∈ (Γ_bc.substLifetimes σ).live := hle.live (Finset.mem_image_of_mem σ hα)
        obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hβbc
        have hle_bc := lftLe_substLifetimes_inv_of_inj hinj hle α β rfl rfl
        exact lftLe_substLifetimes_of_inj hinj (h.lftLe_of_live hα hle_bc)
      · intro hle
        have hβl : β' ∈ (Γ_l.substLifetimes σ).live :=
          hle.live (Finset.mem_image_of_mem σ (h.live_sub hα))
        have hβbc : β' ∈ (Γ_bc.substLifetimes σ).live := by
          by_contra hn
          exact hβ' (Finset.mem_sdiff.mpr ⟨hβl, hn⟩)
        obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hβbc
        have hle_l := lftLe_substLifetimes_inv_of_inj hinj hle α β rfl rfl
        exact lftLe_substLifetimes_of_inj hinj ((h.lftLe_iff_of_live hα hβ).mpr hle_l)
    · have hαl : α' ∉ (Γ_l.substLifetimes σ).live := fun hl => hα' (Finset.mem_sdiff.mpr ⟨hl, hαbc⟩)
      exact ⟨fun _ => .deadLe (.dead rfl hαl), fun _ => .deadLe (.dead rfl hαbc)⟩

private theorem lftLe_collapse_of_live {Γ : LftCtx} {σ : Lifetime → Lifetime}
    {a b : Option Lifetime} (h : LftLe Γ a b) :
    ∀ x, a = some x → x ∈ Γ.live → LftLe (Γ.substLifetimes σ) (a.map σ) (b.map σ) := by
  induction h with
  | refl he => exact fun _ _ _ => .reflOld (congrArg _ he)
  | assum hc => exact fun _ _ _ => .assum (Finset.mem_image.mpr ⟨_, hc, rfl⟩)
  | trans h₁ _ ih₁ ih₂ =>
      intro x hx hl
      obtain ⟨y, hy, hyl⟩ := h₁.live_right x hx hl
      exact .trans (ih₁ x hx hl) (ih₂ y hy hyl)
  | deadLe hd =>
      intro x hx hl
      subst hx
      exact absurd hl (LftDead.not_live hd)

private theorem lftLe_collapse_inv {Γ : LftCtx} {α β : Lifetime} {σ : Lifetime → Lifetime}
    (hmap : σ α = β) (hfix : ∀ x ≠ α, σ x = x) (heq : LftEq Γ (some α) (some β))
    {a b : Option Lifetime} (h : LftLe (Γ.substLifetimes σ) a b) :
    ∀ x y, a = some x → b = some y → x ∈ (Γ.substLifetimes σ).live →
      LftLe Γ (some x) (some y) := by
  have hσ_eq : ∀ z : Lifetime, LftEq Γ (some (σ z)) (some z) := fun z => by
    by_cases hz : z = α
    · subst hz; rw [hmap]; exact ⟨heq.2, heq.1⟩
    · rw [hfix z hz]; exact ⟨.refl, .refl⟩
  induction h with
  | refl he =>
      intro x y hx hy _
      rw [hx, hy] at he
      exact .reflOld he
  | assum hc =>
      intro x y hx hy _
      obtain ⟨c, hc₁, hce⟩ := Finset.mem_image.mp hc
      rcases c with ⟨c₁, c₂⟩
      simp only [LftConstraint.substLifetimes, LftConstraint.mk.injEq] at hce
      have hx' : x = σ c₁ := (Option.some.inj hx).symm.trans hce.1.symm
      have hy' : y = σ c₂ := (Option.some.inj hy).symm.trans hce.2.symm
      rw [hx', hy']
      exact .trans (hσ_eq c₁).1 (.trans (.assum hc₁) (hσ_eq c₂).2)
  | trans h₁ _ ih₁ ih₂ =>
      intro x y hx hy hxl
      obtain ⟨z, hz, hzl⟩ := h₁.live_right x hx hxl
      exact .trans (ih₁ x z hx hz hxl) (ih₂ z y hz hy hzl)
  | deadLe hd =>
      intro x _ hx _ hxl
      subst hx
      exact absurd hxl (LftDead.not_live hd)

theorem collapseLifetimes {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l)
    {α β : Lifetime} {σ : Lifetime → Lifetime}
    (hα : α ∈ Γ_bc.live) (hβ : β ∈ Γ_bc.live)
    (heq : LftEq Γ_bc (some α) (some β)) (hfr : α ∉ Γ_bc.frozen)
    (hmap : σ α = β) (hfix : ∀ x ≠ α, σ x = x) :
    ConservativeExt (Γ_bc.substLifetimes σ) (Γ_l.substLifetimes σ) := by
  have heq_l : LftEq Γ_l (some α) (some β) :=
    ⟨h.lftLe_of_live hα heq.1, h.lftLe_of_live hβ heq.2⟩
  have hfr_l : α ∉ Γ_l.frozen := fun hm => by
    apply hfr
    rw [h.frozen_eq]
    exact Finset.mem_inter.mpr ⟨hm, hα⟩
  by_cases hαβ : α = β
  · have hσid : σ = id := funext fun x => by
      by_cases hx : x = α
      · subst hx; exact hmap.trans hαβ.symm
      · exact hfix x hx
    have hs : ∀ K : LftCtx, K.substLifetimes σ = K := fun K => by
      apply LftCtx.ext
      · simp [LftCtx.substLifetimes, hσid]
      · simp [LftCtx.substLifetimes, hσid]
      · simp [LftCtx.substLifetimes, hσid, show LftConstraint.substLifetimes id = id from
          funext fun ⟨_, _⟩ => rfl]
    rw [hs, hs]
    exact h
  · have hlive_sub : ∀ {K : LftCtx}, β ∈ K.live → (K.substLifetimes σ).live = K.live.erase α := by
      intro K hβK
      ext x
      simp only [LftCtx.substLifetimes, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨y, hy, rfl⟩
        by_cases hyα : y = α
        · subst hyα; rw [hmap]; exact ⟨Ne.symm hαβ, hβK⟩
        · rw [hfix y hyα]; exact ⟨hyα, hy⟩
      · rintro ⟨hxα, hxK⟩
        exact ⟨x, hxK, hfix x hxα⟩
    have hfr_eq : ∀ {K : LftCtx}, α ∉ K.frozen → (K.substLifetimes σ).frozen = K.frozen := by
      intro K hαK
      ext x
      simp only [LftCtx.substLifetimes, Finset.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hyα : y ≠ α := fun he => hαK (he ▸ hy)
        rwa [hfix y hyα]
      · intro hx
        exact ⟨x, hx, hfix x fun he => hαK (he ▸ hx)⟩
    refine ⟨Finset.image_subset_image h.live_sub, ?_, ?_, ?_⟩
    · rw [hfr_eq hfr, hfr_eq hfr_l, hlive_sub hβ, h.frozen_eq]
      ext x
      simp only [Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro ⟨hf, hl⟩; exact ⟨hf, fun he => hfr_l (he ▸ hf), hl⟩
      · rintro ⟨hf, -, hl⟩; exact ⟨hf, hl⟩
    · intro x hx y hy hle
      rw [hfr_eq hfr_l] at hx
      rw [hlive_sub hβ] at hy
      have hx' : x ∈ (Γ_l.substLifetimes σ).live := by
        rw [hlive_sub (h.live_sub hβ)]
        exact Finset.mem_erase.mpr ⟨fun he => hfr_l (he ▸ hx), Γ_l.frozenLive hx⟩
      have hle_l : LftLe Γ_l (some x) (some y) := lftLe_collapse_inv hmap hfix heq_l hle x y rfl rfl hx'
      obtain ⟨δ, hδ, hδy⟩ := h.frozen_below x hx y (Finset.mem_erase.mp hy).2 hle_l
      have hδne : δ ≠ α := fun he => hfr (he ▸ hδ)
      have hyne : y ≠ α := (Finset.mem_erase.mp hy).1
      refine ⟨δ, by rw [hfr_eq hfr]; exact hδ, ?_⟩
      simpa [hfix δ hδne, hfix y hyne] using lftLe_collapse_of_live (σ := σ) hδy δ rfl (Γ_bc.frozenLive hδ)
    · intro x y hx hy
      by_cases hxbc : x ∈ (Γ_bc.substLifetimes σ).live
      · have hx_er := (hlive_sub hβ) ▸ hxbc
        obtain ⟨hxne, hxΓ⟩ := Finset.mem_erase.mp hx_er
        constructor
        · intro hle
          have hybc : y ∈ (Γ_bc.substLifetimes σ).live := hle.live hxbc
          obtain ⟨hyne, hyΓ⟩ := Finset.mem_erase.mp ((hlive_sub hβ) ▸ hybc)
          have hle_bc := lftLe_collapse_inv hmap hfix heq hle x y rfl rfl hxbc
          have hle_l := h.lftLe_of_live hxΓ hle_bc
          simpa [hfix x hxne, hfix y hyne] using
            lftLe_collapse_of_live (σ := σ) hle_l x rfl (h.live_sub hxΓ)
        · intro hle
          have hxl : x ∈ (Γ_l.substLifetimes σ).live := Finset.image_subset_image h.live_sub hxbc
          have hyl : y ∈ (Γ_l.substLifetimes σ).live := hle.live hxl
          have hybc : y ∈ (Γ_bc.substLifetimes σ).live := by
            by_contra hn
            exact hy (Finset.mem_sdiff.mpr ⟨hyl, hn⟩)
          obtain ⟨hyne, hyΓ⟩ := Finset.mem_erase.mp ((hlive_sub hβ) ▸ hybc)
          have hle_l := lftLe_collapse_inv hmap hfix heq_l hle x y rfl rfl hxl
          have hle_bc := (h.lftLe_iff_of_live hxΓ hyΓ).mpr hle_l
          simpa [hfix x hxne, hfix y hyne] using lftLe_collapse_of_live (σ := σ) hle_bc x rfl hxΓ
      · have hxl : x ∉ (Γ_l.substLifetimes σ).live := fun hl => hx (Finset.mem_sdiff.mpr ⟨hl, hxbc⟩)
        exact ⟨fun _ => .deadLe (.dead rfl hxl), fun _ => .deadLe (.dead rfl hxbc)⟩

theorem collapse_elim_left {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l)
    {e g : Lifetime} {σ : Lifetime → Lifetime}
    (he : e ∈ Γ_l.live \ Γ_bc.live) (hg : g ∈ Γ_bc.live)
    (heq : LftEq Γ_l (some e) (some g)) (hfr : e ∉ Γ_l.frozen)
    (hmap : σ e = g) (hfix : ∀ x ≠ e, σ x = x) :
    ConservativeExt Γ_bc (Γ_l.substLifetimes σ) := by
  have he_ne_g : e ≠ g := fun h' => (Finset.mem_sdiff.mp he).2 (h' ▸ hg)
  have hlive_l : (Γ_l.substLifetimes σ).live = Γ_l.live.erase e := by
    ext x
    simp only [LftCtx.substLifetimes, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨y, hy, rfl⟩
      by_cases hye : y = e
      · subst hye; rw [hmap]; exact ⟨Ne.symm he_ne_g, h.live_sub hg⟩
      · rw [hfix y hye]; exact ⟨hye, hy⟩
    · rintro ⟨hxe, hx⟩
      exact ⟨x, hx, hfix x hxe⟩
  have hfr_l : (Γ_l.substLifetimes σ).frozen = Γ_l.frozen := by
    ext x
    simp only [LftCtx.substLifetimes, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hye : y ≠ e := fun h' => hfr (h' ▸ hy)
      rwa [hfix y hye]
    · intro hx
      exact ⟨x, hx, hfix x fun h' => hfr (h' ▸ hx)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hlive_l]
    exact Finset.mem_erase.mpr ⟨fun h' => (Finset.mem_sdiff.mp he).2 (h' ▸ hx), h.live_sub hx⟩
  · rw [hfr_l, h.frozen_eq]
  · intro x hx y hy hle
    rw [hfr_l] at hx
    have hxl : x ∈ (Γ_l.substLifetimes σ).live := by
      rw [hlive_l]
      exact Finset.mem_erase.mpr ⟨fun h' => hfr (h' ▸ hx), Γ_l.frozenLive hx⟩
    have hle_l := lftLe_collapse_inv hmap hfix heq hle x y rfl rfl hxl
    exact h.frozen_below x hx y hy hle_l
  · intro x y hx hy
    by_cases hxbc : x ∈ Γ_bc.live
    · have hxne : x ≠ e := fun h' => (Finset.mem_sdiff.mp he).2 (h' ▸ hxbc)
      constructor
      · intro hle
        have hybc : y ∈ Γ_bc.live := hle.live hxbc
        have hyne : y ≠ e := fun h' => (Finset.mem_sdiff.mp he).2 (h' ▸ hybc)
        have hle_l := h.lftLe_of_live hxbc hle
        simpa [hfix x hxne, hfix y hyne] using
          lftLe_collapse_of_live (σ := σ) hle_l x rfl (h.live_sub hxbc)
      · intro hle
        have hxl : x ∈ (Γ_l.substLifetimes σ).live := by
          rw [hlive_l]; exact Finset.mem_erase.mpr ⟨hxne, h.live_sub hxbc⟩
        have hyl : y ∈ (Γ_l.substLifetimes σ).live := hle.live hxl
        have hybc : y ∈ Γ_bc.live := by
          by_contra hn
          exact hy (Finset.mem_sdiff.mpr ⟨hyl, hn⟩)
        have hle_l := lftLe_collapse_inv hmap hfix heq hle x y rfl rfl hxl
        exact (h.lftLe_iff_of_live hxbc hybc).mpr hle_l
    · have hxl : x ∉ (Γ_l.substLifetimes σ).live := fun hl => hx (Finset.mem_sdiff.mpr ⟨hl, hxbc⟩)
      exact ⟨fun _ => .deadLe (.dead rfl hxl), fun _ => .deadLe (.dead rfl hxbc)⟩

theorem kill_isolated {Γ_bc Γ_l : LftCtx}
    {Α : Finset Lifetime} {e : Lifetime} (he : e ∈ Γ_l.live)
    (hiso : ∀ y ∈ Γ_bc.live, ¬ LftLe Γ_l (some e) (some y)) :
    e ∈ (Γ_l.kill (Α.filter (· ∈ Γ_bc.live))).live ∧
    ∀ y ∈ (Γ_bc.kill Α).live,
      ¬ LftLe (Γ_l.kill (Α.filter (· ∈ Γ_bc.live))) (some e) (some y) := by
  have hlive : e ∈ (Γ_l.kill (Α.filter (· ∈ Γ_bc.live))).live := by
    refine Finset.mem_filter.mpr ⟨he, ?_⟩
    rintro ⟨γ, hγ, hle⟩
    exact hiso γ (Finset.mem_filter.mp hγ).2 hle
  refine ⟨hlive, fun y hy hle => ?_⟩
  exact hiso y (Finset.mem_filter.mp hy).1 (LftLe.killSet_live_inv hle hlive)

/-- Adding constraints whose targets are isolated from `Γ_bc.live` preserves `ConservativeExt`
    and preserves isolation. -/
theorem extendConstraints_isolated {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l)
    {C : Finset LftConstraint}
    (hC_live : ∀ c ∈ C, c.shorter ∈ Γ_l.live ∧ c.longer ∈ Γ_l.live)
    (hC_iso : ∀ c ∈ C, ∀ y ∈ Γ_bc.live, ¬ LftLe Γ_l (some c.longer) (some y)) :
    let Γ'_l := Γ_l.extendConstraints C
    Γ'_l.live = Γ_l.live ∧ Γ'_l.frozen = Γ_l.frozen ∧
    ConservativeExt Γ_bc Γ'_l ∧
    (∀ e ∈ Γ_l.live, (∀ y ∈ Γ_bc.live, ¬ LftLe Γ_l (some e) (some y)) →
      ∀ y ∈ Γ_bc.live, ¬ LftLe Γ'_l (some e) (some y)) := by
  intro Γ'_l
  have hΓ'_eq : Γ'_l = (LftCtx.extendPre Γ_l []
      (C.toList.map fun d => (⟨some d.shorter, some d.longer⟩ : LftOptConstraint))).kill
      (LftCtx.extendKilled Γ_l []
        (C.toList.map fun d => (⟨some d.shorter, some d.longer⟩ : LftOptConstraint))) :=
    LftCtx.extend_eq_killSet Γ_l [] _
  have hnone : ∀ o ∈ C.toList.map (fun d => (⟨some d.shorter, some d.longer⟩ : LftOptConstraint)),
      ¬ LftDead (LftCtx.extendPre Γ_l []
          (C.toList.map fun d => (⟨some d.shorter, some d.longer⟩ : LftOptConstraint))) o.longer := by
    intro o ho hd
    obtain ⟨d, hdC, rfl⟩ := List.mem_map.mp ho
    exact hd.not_live (Finset.mem_union_left _ (hC_live d (Finset.mem_toList.mp hdC)).2)
  have hΓ'_live : Γ'_l.live = Γ_l.live := by
    rw [hΓ'_eq]
    ext x
    change x ∈ (LftCtx.extendPre Γ_l [] _).live.filter _ ↔ x ∈ Γ_l.live
    rw [Finset.mem_filter]
    simp only [LftCtx.extendPre, Finset.mem_union, List.toFinset_nil, Finset.notMem_empty, or_false]
    constructor
    · exact And.left
    · intro hx
      refine ⟨hx, ?_⟩
      rintro ⟨γ, hγ, -⟩
      obtain ⟨-, o, ho, -, hd⟩ := Finset.mem_filter.mp hγ
      exact hnone o ho hd
  have hΓ'_frozen : Γ'_l.frozen = Γ_l.frozen := by
    rw [hΓ'_eq]
    ext x
    change x ∈ (LftCtx.extendPre Γ_l [] _).frozen.filter _ ↔ x ∈ Γ_l.frozen
    rw [Finset.mem_filter]
    simp only [LftCtx.extendPre]
    constructor
    · exact And.left
    · intro hx
      refine ⟨hx, ?_⟩
      rintro ⟨γ, hγ, -⟩
      obtain ⟨-, o, ho, -, hd⟩ := Finset.mem_filter.mp hγ
      exact hnone o ho hd
  have hΓ'_constr : ∀ c ∈ Γ'_l.constraints, c ∈ Γ_l.constraints ∨ c ∈ C := by
    intro c hc
    rw [hΓ'_eq] at hc
    have hc' : c ∈ (LftCtx.extendPre Γ_l []
        (C.toList.map fun d => (⟨some d.shorter, some d.longer⟩ : LftOptConstraint))).constraints :=
      (Finset.mem_filter.mp hc).1
    rcases Finset.mem_union.mp hc' with h1 | h2
    · exact .inl h1
    · have h2' := (Finset.mem_filter.mp h2).1
      rw [List.mem_toFinset, List.mem_filterMap] at h2'
      obtain ⟨o, ho, hsome⟩ := h2'
      obtain ⟨d, hdC, rfl⟩ := List.mem_map.mp ho
      cases hsome
      exact .inr (Finset.mem_toList.mp hdC)
  have hsub_c : Γ_l.constraints ⊆ Γ'_l.constraints := by
    intro c hc
    rw [hΓ'_eq]
    refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hc, ?_⟩
    rintro ⟨γ, hγ, -⟩
    obtain ⟨-, o, ho, -, hd⟩ := Finset.mem_filter.mp hγ
    exact hnone o ho hd
  have hle_fwd : ∀ {a b}, LftLe Γ_l a b → LftLe Γ'_l a b := by
    intro a b hle
    induction hle with
    | refl he => exact .reflOld he
    | assum hc => exact .assum (hsub_c hc)
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | deadLe hd =>
        refine .deadLe ?_
        cases hd with
        | emptyDead he => exact .emptyDead he
        | dead he hn => exact .dead he (hΓ'_live ▸ hn)
  have hle_inv : ∀ {a b}, LftLe Γ'_l a b → ∀ x, a = some x → x ∈ Γ_l.live →
      LftLe Γ_l (some x) b ∨
      ∃ c ∈ C, LftLe Γ_l (some x) (some c.shorter) ∧
        ∃ y, b = some y ∧ (LftLe Γ_l (some c.longer) (some y) ∨
          ∃ c' ∈ C, LftLe Γ_l (some c'.longer) (some y)) := by
    intro a b hle
    induction hle with
    | refl he => intro x hx _; subst hx; exact .inl (.reflOld he)
    | assum hc =>
        intro x hx _
        cases hx
        rcases hΓ'_constr _ hc with hc₁ | hc₂
        · exact .inl (.assum hc₁)
        · exact .inr ⟨_, hc₂, .refl, _, rfl, .inl .refl⟩
    | trans h₁ _ ih₁ ih₂ =>
        intro x hx hxl
        rcases ih₁ x hx hxl with h₁l | ⟨c, hcC, hxc, z, hm, htail⟩
        · obtain ⟨z, hm, hzl⟩ := h₁l.live_right x rfl hxl
          rcases ih₂ z hm hzl with h₂l | ⟨c, hcC, hzc, y, hb, htail⟩
          · rw [hm] at h₁l; exact .inl (.trans h₁l h₂l)
          · rw [hm] at h₁l; exact .inr ⟨c, hcC, .trans h₁l hzc, y, hb, htail⟩
        · have hzl : z ∈ Γ_l.live := by
            rcases htail with hcz | ⟨c', hc'C, hc'z⟩
            · exact hcz.live (hC_live c hcC).2
            · exact hc'z.live (hC_live c' hc'C).2
          rcases ih₂ z hm hzl with h₂l | ⟨c₂, hc₂C, -, y, hb, htail₂⟩
          · obtain ⟨y, hb, -⟩ := h₂l.live_right z rfl hzl
            rw [hb] at h₂l
            rcases htail with hcz | ⟨c', hc'C, hc'z⟩
            · exact .inr ⟨c, hcC, hxc, y, hb, .inl (.trans hcz h₂l)⟩
            · exact .inr ⟨c, hcC, hxc, y, hb, .inr ⟨c', hc'C, .trans hc'z h₂l⟩⟩
          · rcases htail₂ with hc₂y | ⟨c', hc'C, hc'y⟩
            · exact .inr ⟨c, hcC, hxc, y, hb, .inr ⟨c₂, hc₂C, hc₂y⟩⟩
            · exact .inr ⟨c, hcC, hxc, y, hb, .inr ⟨c', hc'C, hc'y⟩⟩
    | deadLe hd =>
        intro x hx hxl
        subst hx
        have hxl' : x ∈ Γ'_l.live := hΓ'_live.symm ▸ hxl
        exact absurd hxl' (LftDead.not_live hd)
  have hback_to_bc : ∀ x ∈ Γ_l.live, ∀ y ∈ Γ_bc.live,
      LftLe Γ'_l (some x) (some y) → LftLe Γ_l (some x) (some y) := by
    intro x hxl y hybc hle
    rcases hle_inv hle x rfl hxl with hok | ⟨c, hcC, -, y', hy', htail⟩
    · exact hok
    · cases hy'
      rcases htail with hcy | ⟨c', hc'C, hc'y⟩
      · exact absurd hcy (hC_iso c hcC y hybc)
      · exact absurd hc'y (hC_iso c' hc'C y hybc)
  refine ⟨hΓ'_live, hΓ'_frozen, ⟨hΓ'_live ▸ h.live_sub, hΓ'_frozen ▸ h.frozen_eq, ?_, ?_⟩, ?_⟩
  · intro x hx y hy hle
    have hxf : x ∈ Γ_l.frozen := hΓ'_frozen ▸ hx
    exact h.frozen_below x hxf y hy (hback_to_bc x (Γ_l.frozenLive hxf) y hy hle)
  · intro α β hα hβ
    rw [hΓ'_live] at hα hβ
    by_cases hαbc : α ∈ Γ_bc.live
    · constructor
      · intro hle
        exact hle_fwd (h.lftLe_of_live hαbc hle)
      · intro hle
        have hα' : α ∈ Γ'_l.live := hΓ'_live.symm ▸ h.live_sub hαbc
        have hβl : β ∈ Γ_l.live := hΓ'_live ▸ hle.live hα'
        have hβbc : β ∈ Γ_bc.live := by
          by_contra hn
          exact hβ (Finset.mem_sdiff.mpr ⟨hβl, hn⟩)
        exact (h.lftLe_iff_of_live hαbc hβbc).mpr (hback_to_bc α (h.live_sub hαbc) β hβbc hle)
    · have hαl : α ∉ Γ_l.live := fun hl => hα (Finset.mem_sdiff.mpr ⟨hl, hαbc⟩)
      exact ⟨fun _ => .deadLe (.dead rfl (hΓ'_live ▸ hαl)), fun _ => .deadLe (.dead rfl hαbc)⟩
  · intro e hel hiso y hybc hle
    exact hiso y hybc (hback_to_bc e hel y hybc hle)

/-- Pre-Fold Predecessor Elimination (`P(H)`): killing all eliminated lifetimes below `H`
    preserves `ConservativeExt`, kills no frozen lifetimes, removes every nontrivial incoming
    constraint to `H`, and ensures every remaining outgoing constraint from `H` lands in an
    isolated eliminated lifetime. -/
theorem preFold_kill {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l) {H : Finset Lifetime}
    (hH_live : H ⊆ Γ_bc.live) (hH_frz : H ∩ Γ_bc.frozen = ∅)
    (hH_unconstr : ∀ c ∈ Γ_bc.constraints, c.shorter ≠ c.longer → c.shorter ∉ H ∧ c.longer ∉ H)
    (hno_eq : ∀ e ∈ Γ_l.live \ Γ_bc.live, ∀ g ∈ H,
      LftLe Γ_l (some e) (some g) → ¬ LftLe Γ_l (some g) (some e)) :
    let P := (Γ_l.live \ Γ_bc.live).filter (fun e => ∃ g ∈ H, LftLe Γ_l (some e) (some g))
    NoOutliveFrozen Γ_l P ∧
    ConservativeExt Γ_bc (Γ_l.kill P) ∧
    (∀ c ∈ (Γ_l.kill P).constraints, c.shorter ≠ c.longer → c.longer ∉ H) ∧
    (∀ c ∈ (Γ_l.kill P).constraints, c.shorter ∈ H → c.longer ≠ c.shorter →
      c.longer ∈ (Γ_l.kill P).live \ Γ_bc.live ∧
      ∀ y ∈ Γ_bc.live, ¬ LftLe (Γ_l.kill P) (some c.longer) (some y)) ∧
    (∀ e ∈ Γ_l.live, (∀ y ∈ Γ_bc.live, ¬ LftLe Γ_l (some e) (some y)) →
      e ∈ (Γ_l.kill P).live ∧ ∀ y ∈ Γ_bc.live, ¬ LftLe (Γ_l.kill P) (some e) (some y)) := by
  intro P
  have hbc_eq_of_le_H : ∀ x ∈ Γ_bc.live, ∀ g ∈ H, LftLe Γ_bc (some x) (some g) → x = g := by
    intro x hx g hg hle
    have key : ∀ {a b}, LftLe Γ_bc a b → ∀ g ∈ H, b = some g →
        a = some g ∨ LftDead Γ_bc a := by
      intro a b hle'
      induction hle' with
      | refl he => intro g _ hb; exact .inl (he.trans hb)
      | @assum a₁ b₁ hc =>
          intro g hg hb
          cases hb
          by_cases hne : a₁ = b₁
          · exact .inl (congrArg some hne)
          · exact absurd hg (hH_unconstr ⟨a₁, b₁⟩ hc hne).2
      | trans h₁ _ ih₁ ih₂ =>
          intro g hg hb
          rcases ih₂ g hg hb with hm | hd
          · exact ih₁ g hg hm
          · exact .inr (hd.leDead h₁)
      | deadLe hd => intro _ _ _; exact .inr hd
    rcases key hle g hg rfl with he | hd
    · exact Option.some.inj he
    · exact absurd hx (LftDead.not_live hd)
  have hbc_eq_of_H_le : ∀ g ∈ H, ∀ y ∈ Γ_bc.live, LftLe Γ_bc (some g) (some y) → y = g := by
    intro g hg y hy hle
    have key : ∀ {a b}, LftLe Γ_bc a b → ∀ g ∈ H, a = some g → b = some g := by
      intro a b hle'
      induction hle' with
      | refl he => intro g _ ha; exact he.symm.trans ha
      | @assum a₁ b₁ hc =>
          intro g hg ha
          cases ha
          by_cases hne : a₁ = b₁
          · exact congrArg some hne.symm
          · exact absurd hg (hH_unconstr ⟨a₁, b₁⟩ hc hne).1
      | trans _ _ ih₁ ih₂ =>
          intro g hg ha
          exact ih₂ g hg (ih₁ g hg ha)
      | deadLe hd =>
          intro g hg ha
          subst ha
          exact absurd (hH_live hg) (LftDead.not_live hd)
    exact Option.some.inj (key hle g hg rfl)
  have hno_bc_killed : ∀ x ∈ Γ_bc.live, ¬ ∃ e ∈ P, LftLe Γ_l (some x) (some e) := by
    rintro x hx ⟨e, heP, hxe⟩
    obtain ⟨hediff, g, hgH, heg⟩ := Finset.mem_filter.mp heP
    have hxg_bc : LftLe Γ_bc (some x) (some g) :=
      (h.lftLe_iff_of_live hx (hH_live hgH)).mpr (.trans hxe heg)
    have hxg : x = g := hbc_eq_of_le_H x hx g hgH hxg_bc
    subst hxg
    exact hno_eq e hediff x hgH heg hxe
  have hno_frz : NoOutliveFrozen Γ_l P := by
    intro α hα
    refine Finset.mem_filter.mpr ⟨Γ_l.frozenLive hα, ?_⟩
    rintro ⟨e, heP, hαe⟩
    obtain ⟨-, g, hgH, heg⟩ := Finset.mem_filter.mp heP
    obtain ⟨δ, hδ, hδg⟩ := h.frozen_below α hα g (hH_live hgH) (.trans hαe heg)
    have hδg_eq := hbc_eq_of_le_H δ (Γ_bc.frozenLive hδ) g hgH hδg
    subst hδg_eq
    exact Finset.notMem_empty δ (hH_frz ▸ Finset.mem_inter.mpr ⟨hgH, hδ⟩)
  have hlive_sub : Γ_bc.live ⊆ (Γ_l.kill P).live := fun x hx =>
    Finset.mem_filter.mpr ⟨h.live_sub hx, hno_bc_killed x hx⟩
  have hcons_P : ConservativeExt Γ_bc (Γ_l.kill P) := by
    refine ⟨hlive_sub, ?_, ?_, ?_⟩
    · rw [hno_frz.killSet_frozen, h.frozen_eq]
    · intro α hα β hβ hle
      have hαf : α ∈ Γ_l.frozen := (Finset.mem_filter.mp hα).1
      have hle_l := LftLe.killSet_live_inv hle ((Γ_l.kill P).frozenLive hα)
      exact h.frozen_below α hαf β hβ hle_l
    · intro α β hα hβ
      by_cases hαbc : α ∈ Γ_bc.live
      · constructor
        · intro hle
          exact (h.lftLe_of_live hαbc hle).killSet_mono P
        · intro hle
          have hβP : β ∈ (Γ_l.kill P).live := hle.live (hlive_sub hαbc)
          have hβbc : β ∈ Γ_bc.live := by
            by_contra hn
            exact hβ (Finset.mem_sdiff.mpr ⟨hβP, hn⟩)
          have hle_l := LftLe.killSet_live_inv hle (hlive_sub hαbc)
          exact (h.lftLe_iff_of_live hαbc hβbc).mpr hle_l
      · have hαP : α ∉ (Γ_l.kill P).live := fun hl => hα (Finset.mem_sdiff.mpr ⟨hl, hαbc⟩)
        exact ⟨fun _ => .deadLe (.dead rfl hαP), fun _ => .deadLe (.dead rfl hαbc)⟩
  refine ⟨hno_frz, hcons_P, ?_, ?_, ?_⟩
  · intro c hc hne hgH
    obtain ⟨hcΓ, hnotk⟩ := Finset.mem_filter.mp hc
    by_cases hsh_bc : c.shorter ∈ Γ_bc.live
    · have hle_bc : LftLe Γ_bc (some c.shorter) (some c.longer) :=
        (h.lftLe_iff_of_live hsh_bc (hH_live hgH)).mpr (.assum hcΓ)
      exact hne (hbc_eq_of_le_H c.shorter hsh_bc c.longer hgH hle_bc)
    · have hshP : c.shorter ∈ P := Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨(Γ_l.liveValid c hcΓ).1, hsh_bc⟩, c.longer, hgH, .assum hcΓ⟩
      exact hnotk ⟨c.shorter, hshP, .inl .refl⟩
  · intro c hc hshH hne
    have hcl : c.longer ∈ (Γ_l.kill P).live := ((Γ_l.kill P).liveValid c hc).2
    have hcl_not_bc : c.longer ∉ Γ_bc.live := by
      intro hbc
      have hle_bc := (hcons_P.lftLe_iff_of_live (hH_live hshH) hbc).mpr (.assum hc)
      exact hne (hbc_eq_of_H_le c.shorter hshH c.longer hbc hle_bc)
    refine ⟨Finset.mem_sdiff.mpr ⟨hcl, hcl_not_bc⟩, fun y hy hle => ?_⟩
    have hsy_bc : LftLe Γ_bc (some c.shorter) (some y) :=
      (hcons_P.lftLe_iff_of_live (hH_live hshH) hy).mpr (.trans (.assum hc) hle)
    have hy_eq : y = c.shorter := hbc_eq_of_H_le c.shorter hshH y hy hsy_bc
    subst hy_eq
    have hle_l : LftLe Γ_l (some c.longer) (some c.shorter) := LftLe.killSet_live_inv hle hcl
    have hcP : c.longer ∈ P := Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hcl).1, hcl_not_bc⟩, c.shorter, hshH, hle_l⟩
    exact (Finset.mem_filter.mp hcl).2 ⟨c.longer, hcP, .refl⟩
  · intro e hel hiso
    have heP : e ∈ (Γ_l.kill P).live := by
      refine Finset.mem_filter.mpr ⟨hel, ?_⟩
      rintro ⟨p, hpP, hep⟩
      obtain ⟨-, g, hgH, hpg⟩ := Finset.mem_filter.mp hpP
      exact hiso g (hH_live hgH) (.trans hep hpg)
    exact ⟨heP, fun y hy hle => hiso y hy (LftLe.killSet_live_inv hle heP)⟩

/-! ### Forward transfer of BC judgements along `ConservativeExt` -/

theorem validLifetimes_ty {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l)
    {τ : Ty} (hv : τ.ValidLifetimes Γ_bc) : τ.ValidLifetimes Γ_l :=
  Ty.allValidLifetimes_iff_lifetimes.mpr fun α hα =>
    h.live_sub (Ty.allValidLifetimes_iff_lifetimes.mp hv α hα)

theorem validLifetimes_env {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l)
    {Ω : Env} (hv : Env.ValidLifetimes Γ_bc Ω) : Env.ValidLifetimes Γ_l Ω :=
  fun x τ hm => h.validLifetimes_ty (hv x τ hm)

theorem agreeOn_of_not_mem_diff {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l)
    {S : Finset Lifetime} (hS : ∀ x ∈ S, x ∉ Γ_l.live \ Γ_bc.live) :
    Γ_bc.AgreeOn Γ_l S := by
  intro x hx
  refine ⟨fun hl => h.live_sub hl, fun hl => ?_⟩
  by_contra hn
  exact hS x hx (Finset.mem_sdiff.mpr ⟨hl, hn⟩)

theorem subtype_forward {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l) {Α : LftSet} {v₀ v₁ : Ty}
    (hw₀ : v₀.WellFormedL D Δ) (hc₀ : v₀.Closed)
    (hw₁ : v₁.WellFormedL D Δ) (hc₁ : v₁.Closed)
    (hsub : Subtype D Δ Γ_bc Α v₀ v₁)
    (hv₀ : ∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ v₀.lifetimes)
    (hv₁ : ∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ v₁.lifetimes)
    (hvA : ∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ Α.lifetimes) :
    Subtype D Δ Γ_l Α v₀ v₁ :=
  subtype_leExcept_lifetimes hD hw₀ hc₀ hw₁ hc₁ hsub h.leExcept
    (fun _ hz => not_live_bc_of_mem_diff hz) hv₀ hv₁ hvA

theorem sharedSubtype_forward {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l) {v₀ v₁ : Ty}
    (hw₀ : v₀.WellFormedL D Δ) (hc₀ : v₀.Closed)
    (hw₁ : v₁.WellFormedL D Δ) (hc₁ : v₁.Closed)
    (hsub : SharedSubtype D Δ Γ_bc v₀ v₁)
    (hv₀ : ∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ v₀.lifetimes)
    (hv₁ : ∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ v₁.lifetimes) :
    SharedSubtype D Δ Γ_l v₀ v₁ := by
  let Z := Γ_l.live \ Γ_bc.live
  have he₀ := Ty.layoutEquivalent_eraseLfts hD hw₀ hc₀ hv₀
  have he₁ := Ty.layoutEquivalent_eraseLfts hD hw₁ hc₁ hv₁
  have hc₀' : (v₀.mapOptLifetimes (eraseLfts Z)).ClosedIn [] := Ty.LC_mapOptLifetimes _ v₀ hc₀
  have hc₁' : (v₁.mapOptLifetimes (eraseLfts Z)).ClosedIn [] := Ty.LC_mapOptLifetimes _ v₁ hc₁
  have hw₀' := (Ty.WellFormedL.mapOptLifetimes_iff hD v₀ (eraseLfts Z) hc₀).mpr hw₀
  have hw₁' := (Ty.WellFormedL.mapOptLifetimes_iff hD v₁ (eraseLfts Z) hc₁).mpr hw₁
  have hs₀ := fun Θ => he₀.subtypeRecCS hD .shared Δ Θ ∅ hc₀ hc₀' hw₀ hw₀'
  have hs₁ := fun Θ => he₁.subtypeRecCS hD .shared Δ Θ ∅ hc₁ hc₁' hw₁ hw₁'
  have hu : SharedSubtype D Δ Γ_bc (v₀.mapOptLifetimes (eraseLfts Z)) (v₁.mapOptLifetimes (eraseLfts Z)) :=
    SubtypeM.trans (hs₀ Γ_bc).2 (SubtypeM.trans hsub (hs₁ Γ_bc).1)
  have hu' := subtypeBlock_leExcept.1 hu Γ_l Z h.leExcept
    (fun _ hz => not_live_bc_of_mem_diff hz)
    (fun z hz => Ty.not_mem_fullLifetimes_eraseLfts hz v₀)
    (fun z hz => Ty.not_mem_fullLifetimes_eraseLfts hz v₁)
  exact SubtypeM.trans (hs₀ Γ_l).1 (SubtypeM.trans hu' (hs₁ Γ_l).2)

theorem forgettable_forward {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l) {Α : LftSet} {inside : Bool} {v : Ty}
    (hw : v.WellFormedL D Δ) (hc : v.Closed)
    (hf : Forgettable D Δ Γ_bc Α inside v)
    (hv : ∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ v.lifetimes)
    (hvA : ∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ Α.lifetimes) :
    Forgettable D Δ Γ_l Α inside v := by
  let Z := Γ_l.live \ Γ_bc.live
  have he := Ty.layoutEquivalent_eraseLfts hD hw hc hv
  have hc' : (v.mapOptLifetimes (eraseLfts Z)).ClosedIn [] := Ty.LC_mapOptLifetimes _ v hc
  have hw' := (Ty.WellFormedL.mapOptLifetimes_iff hD v (eraseLfts Z) hc).mpr hw
  have hs := fun Θ => he.subtypeRecCS hD .regular Δ Θ Α hc hc' hw hw'
  have hu : Forgettable D Δ Γ_bc Α inside (v.mapOptLifetimes (eraseLfts Z)) :=
    Forgettable.of_subtype (hs Γ_bc).2 hf
  have hu' := subtypeBlock_leExcept.2.2 hu Γ_l Z h.leExcept
    (fun _ hz => not_live_bc_of_mem_diff hz)
    (fun z hz => Ty.not_mem_fullLifetimes_eraseLfts hz v) hvA
  exact Forgettable.of_subtype (hs Γ_l).1 hu'

theorem endLifetimes_ty_forward {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l) {τ τ' : Ty}
    (hw : τ.WellFormedLayout D Δ) (hend : τ.EndLifetimes D Γ_bc τ')
    (hτ : ∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ τ.lifetimes) :
    τ.EndLifetimes D Γ_l τ' :=
  Ty.EndLifetimes.congr_agree hD τ hend hw
    (h.agreeOn_of_not_mem_diff fun x hx hdiff => hτ x hdiff hx)

theorem endLifetimes_env_forward {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l) {Ω Ω' : Env}
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedLayout D Δ)
    (hend : Env.EndLifetimes D Γ_bc Ω Ω')
    (hΩ : ∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ Ω.lifetimes) :
    Env.EndLifetimes D Γ_l Ω Ω' := by
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hend
  refine List.forall₂_iff_get.mpr ⟨hlen, fun i hi hi' => ?_⟩
  obtain ⟨hname, hty⟩ := hget i hi hi'
  exact ⟨hname, h.endLifetimes_ty_forward hD (hw _ (List.getElem_mem hi)) hty fun z hz hzm =>
    hΩ z hz (Env.mem_lifetimes_iff.mpr ⟨_, List.getElem_mem hi, hzm⟩)⟩

private theorem extend_nil_eq (K : LftCtx) (γs : List Lifetime) :
    K.extend γs [] =
      { live := K.live ∪ γs.toFinset
        frozen := K.frozen
        constraints := K.constraints
        frozenLive := fun _ hx => Finset.mem_union_left _ (K.frozenLive hx)
        liveValid := fun c hc => ⟨Finset.mem_union_left _ (K.liveValid c hc).1,
          Finset.mem_union_left _ (K.liveValid c hc).2⟩ } := by
  apply LftCtx.ext
  · ext x
    simp [LftCtx.extend, LftCtx.kill]
  · ext x
    simp [LftCtx.extend, LftCtx.kill]
  · ext c
    simp [LftCtx.extend, LftCtx.kill]

theorem addLives {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l)
    {γs : List Lifetime} (hγ : ∀ γ ∈ γs, γ ∉ Γ_l.live) :
    ConservativeExt (Γ_bc.extend γs []) (Γ_l.extend γs []) := by
  induction γs generalizing Γ_bc Γ_l with
  | nil =>
      have hn : ∀ K : LftCtx, K.extend [] [] = K := fun K => by
        rw [extend_nil_eq]
        apply LftCtx.ext <;> simp
      rw [hn, hn]
      exact h
  | cons γ γs ih =>
      have hγ_head : γ ∉ Γ_l.live := hγ γ (List.mem_cons_self ..)
      have h1 : ConservativeExt (Γ_bc.addLive γ) (Γ_l.addLive γ) := h.addLive hγ_head
      by_cases hγ_mem : γ ∈ γs
      · have hsame : ∀ K : LftCtx, K.extend (γ :: γs) [] = K.extend γs [] := fun K => by
          rw [extend_nil_eq, extend_nil_eq]
          apply LftCtx.ext
          · ext x
            simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons]
            constructor
            · rintro (hx | rfl | hx)
              · exact .inl hx
              · exact .inr hγ_mem
              · exact .inr hx
            · rintro (hx | hx)
              · exact .inl hx
              · exact .inr (.inr hx)
          · rfl
          · rfl
        rw [hsame, hsame]
        exact ih h (fun x hx => hγ x (List.mem_cons_of_mem _ hx))
      · have hstep : ∀ K : LftCtx, K.extend (γ :: γs) [] = (K.addLive γ).extend γs [] := fun K => by
          rw [extend_nil_eq, extend_nil_eq]
          apply LftCtx.ext
          · ext x
            simp only [LftCtx.addLive, Finset.mem_union, Finset.mem_insert, List.mem_toFinset,
              List.mem_cons]
            tauto
          · rfl
          · rfl
        rw [hstep, hstep]
        refine ih h1 (fun x hx hl => ?_)
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact hγ_mem hx
        · exact hγ x (List.mem_cons_of_mem _ hx) hl

theorem extend_up {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l)
    {γs : List Lifetime} (hγ : ∀ γ ∈ γs, γ ∉ Γ_l.live)
    {U : Finset LftConstraint}
    (hU_sh : ∀ c ∈ U, c.shorter ∈ γs)
    (hU_lg : ∀ c ∈ U, c.longer ∈ Γ_l.live ∧ ∀ y ∈ Γ_bc.live, ¬ LftLe Γ_l (some c.longer) (some y)) :
    let Γ'_l := Γ_l.extend γs (U.toList.map fun c => (⟨some c.shorter, some c.longer⟩ : LftOptConstraint))
    Γ'_l.live = Γ_l.live ∪ γs.toFinset ∧ Γ'_l.frozen = Γ_l.frozen ∧
    ConservativeExt (Γ_bc.extend γs []) Γ'_l ∧
    (∀ e ∈ Γ_l.live, (∀ y ∈ Γ_bc.live, ¬ LftLe Γ_l (some e) (some y)) →
      ∀ y ∈ (Γ_bc.extend γs []).live, ¬ LftLe Γ'_l (some e) (some y)) := by
  intro Γ'_l
  have h1 : ConservativeExt (Γ_bc.extend γs []) (Γ_l.extend γs []) := h.addLives hγ
  have hlive_ext : ∀ K : LftCtx, (K.extend γs []).live = K.live ∪ γs.toFinset := fun K => by
    rw [extend_nil_eq]
  have hfrz_ext : ∀ K : LftCtx, (K.extend γs []).frozen = K.frozen := fun K => by
    rw [extend_nil_eq]
  have hcon_ext : ∀ K : LftCtx, (K.extend γs []).constraints = K.constraints := fun K => by
    rw [extend_nil_eq]
  have hsplit : Γ'_l = (Γ_l.extend γs []).extendConstraints U := by
    have hpre : LftCtx.extendPre Γ_l γs
          (U.toList.map fun c => (⟨some c.shorter, some c.longer⟩ : LftOptConstraint)) =
        LftCtx.extendPre (Γ_l.extend γs []) []
          (U.toList.map fun c => (⟨some c.shorter, some c.longer⟩ : LftOptConstraint)) := by
      apply LftCtx.ext
      · simp only [LftCtx.extendPre, hlive_ext, List.toFinset_nil, Finset.union_empty]
      · simp only [LftCtx.extendPre, hfrz_ext]
      · simp only [LftCtx.extendPre, hcon_ext, hlive_ext, List.toFinset_nil, Finset.union_empty]
    change Γ_l.extend γs _ = (Γ_l.extend γs []).extend [] _
    rw [LftCtx.extend_eq_killSet, LftCtx.extend_eq_killSet]
    simp only [LftCtx.extendKilled, hpre]
  have hle_ext_inv : ∀ {a b}, LftLe (Γ_l.extend γs []) a b →
      ∀ x, a = some x → x ∈ Γ_l.live → LftLe Γ_l (some x) b ∧ ∀ y, b = some y → y ∈ Γ_l.live := by
    intro a b hle
    induction hle with
    | refl he =>
        intro x hx hxl
        subst hx
        exact ⟨.reflOld he, fun y hy => by rw [hy] at he; cases he; exact hxl⟩
    | assum hc =>
        intro x hx _
        cases hx
        rw [hcon_ext] at hc
        exact ⟨.assum hc, fun y hy => by cases hy; exact (Γ_l.liveValid _ hc).2⟩
    | trans h₁ _ ih₁ ih₂ =>
        intro x hx hxl
        obtain ⟨h₁l, -⟩ := ih₁ x hx hxl
        obtain ⟨z, hm, hzl⟩ := h₁l.live_right x rfl hxl
        obtain ⟨h₂l, h₂live⟩ := ih₂ z hm hzl
        rw [hm] at h₁l
        exact ⟨.trans h₁l h₂l, h₂live⟩
    | deadLe hd =>
        intro x hx hxl
        subst hx
        have hxl' : x ∈ (Γ_l.extend γs []).live := by
          rw [hlive_ext]; exact Finset.mem_union_left _ hxl
        exact absurd hxl' (LftDead.not_live hd)
  have hiso_ext : ∀ e ∈ Γ_l.live, (∀ y ∈ Γ_bc.live, ¬ LftLe Γ_l (some e) (some y)) →
      ∀ y ∈ (Γ_bc.extend γs []).live, ¬ LftLe (Γ_l.extend γs []) (some e) (some y) := by
    intro e hel hiso y hy hle
    obtain ⟨hlel, hyl⟩ := hle_ext_inv hle e rfl hel
    rw [hlive_ext, Finset.mem_union, List.mem_toFinset] at hy
    rcases hy with hybc | hyγ
    · exact hiso y hybc hlel
    · exact hγ y hyγ (hyl y rfl)
  have h2 := h1.extendConstraints_isolated (C := U)
    (fun c hc => ⟨by rw [hlive_ext]; exact Finset.mem_union_right _ (List.mem_toFinset.mpr (hU_sh c hc)),
      by rw [hlive_ext]; exact Finset.mem_union_left _ (hU_lg c hc).1⟩)
    (fun c hc => hiso_ext c.longer (hU_lg c hc).1 (hU_lg c hc).2)
  rw [← hsplit] at h2
  refine ⟨h2.1.trans (hlive_ext Γ_l), h2.2.1.trans (hfrz_ext Γ_l), h2.2.2.1, ?_⟩
  intro e hel hiso y hy
  exact h2.2.2.2 e (by rw [hlive_ext]; exact Finset.mem_union_left _ hel) (hiso_ext e hel hiso) y hy

private theorem mem_foldl_union {α : Type} {f : α → Finset Lifetime}
    {acc : Finset Lifetime} {xs : List α} {z : Lifetime} :
    z ∈ xs.foldl (fun s x => s ∪ f x) acc ↔ z ∈ acc ∨ ∃ x ∈ xs, z ∈ f x := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨y, hy, hz⟩)
        · exact .inl h
        · exact .inr ⟨x, .inl rfl, h⟩
        · exact .inr ⟨y, .inr hy, hz⟩
      · rintro (h | ⟨y, rfl | hy, hz⟩)
        · exact .inl (.inl h)
        · exact .inl (.inr hz)
        · exact .inr ⟨y, hy, hz⟩

theorem endable_ty_forward {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l) {τ : Ty}
    (hw : τ.WellFormedL D Δ) (hc : τ.Closed)
    (hend : τ.Endable D Δ Γ_bc)
    (hτ : ∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ τ.lifetimes) :
    τ.Endable D Δ Γ_l := by
  have hdead_iff : ∀ a : Option Lifetime, (∀ z ∈ Γ_l.live \ Γ_bc.live, a ≠ some z) →
      (LftDead Γ_bc a ↔ LftDead Γ_l a) := by
    intro a ha
    rcases a with _ | x
    · exact ⟨fun _ => .emptyDead rfl, fun _ => .emptyDead rfl⟩
    · constructor
      · intro hd
        refine .dead rfl fun hxl => ?_
        have hxbc : x ∉ Γ_bc.live := LftDead.not_live hd
        exact ha x (Finset.mem_sdiff.mpr ⟨hxl, hxbc⟩) rfl
      · intro hd
        exact .dead rfl fun hxbc => LftDead.not_live hd (h.live_sub hxbc)
  induction hend with
  | lit h0 => exact .lit h0
  | var h0 => exact .var h0
  | shrBorrow h0 => exact .shrBorrow h0
  | bot h0 => exact .bot h0
  | fnPtr h0 => exact .fnPtr h0
  | symbolic h0 => exact .symbolic h0
  | tuple h0 _ ih =>
      subst h0
      refine .tuple rfl fun i hi => ?_
      have hwi := (Ty.WellFormedL.tuple_iff.mp hw) _ (List.getElem_mem hi)
      have hci := Tys.LC_iff.mp hc _ (List.getElem_mem hi)
      exact ih i hi hwi hci fun z hz hm =>
        hτ z hz (by
          simp only [Ty.lifetimes, mem_foldl_union]
          exact .inr ⟨_, List.getElem_mem hi, hm⟩)
  | @mutBorrow _ α τ_p τ_c h0 hsub _ ih =>
      subst h0
      obtain ⟨hcompat, hwp, hwc⟩ := Ty.WellFormedL.mutBorrow_iff.mp hw
      obtain ⟨hcα, hcp, hcc⟩ := hc
      have hα : ∀ z ∈ Γ_l.live \ Γ_bc.live, α ≠ some z := fun z hz he =>
        hτ z hz (by simp [Ty.lifetimes, LftVar.freeLifetimes, LftVar.toFree?, he])
      have htp : ∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ τ_p.lifetimes := fun z hz hm =>
        hτ z hz (by simp [Ty.lifetimes, hm])
      have htc : ∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ τ_c.lifetimes := fun z hz hm =>
        hτ z hz (by simp [Ty.lifetimes, hm])
      exact .mutBorrow rfl
        (fun hd => h.subtype_forward hD hwc hcc hwp hcp (hsub ((hdead_iff α hα).mpr hd))
          htc htp (fun _ _ hm => by simp [LftSet.lifetimes] at hm))
        (ih hwc hcc htc)
  | @resBorrow _ α β τ_p τ_f h0 _ hsub ih =>
      subst h0
      obtain ⟨-, hwp, hwf⟩ := Ty.WellFormedL.resBorrow_iff.mp hw
      obtain ⟨-, hcp, -, hcf⟩ := hc
      have hβ : ∀ z ∈ Γ_l.live \ Γ_bc.live, β ≠ some z := fun z hz he =>
        hτ z hz (by simp [Ty.lifetimes, LftVar.freeLifetimes, LftVar.toFree?, he])
      have htp : ∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ τ_p.lifetimes := fun z hz hm =>
        hτ z hz (by simp [Ty.lifetimes, hm])
      have htf : ∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ τ_f.lifetimes := fun z hz hm =>
        hτ z hz (by simp [Ty.lifetimes, hm])
      exact .resBorrow rfl (ih hwp hcp htp)
        (fun hd => h.subtype_forward hD hwp hcp hwf hcf (hsub ((hdead_iff β hβ).mpr hd))
          htp htf (fun _ _ hm => by simp [LftSet.lifetimes] at hm))
  | mutLoan h0 _ ih =>
      subst h0
      exact .mutLoan rfl (ih (Ty.WellFormedL.mutLoan_iff.mp hw) hc.2
        fun z hz hm => hτ z hz (by simp [Ty.lifetimes, hm]))
  | shrLoan h0 _ ih =>
      subst h0
      exact .shrLoan rfl (ih (Ty.WellFormedL.shrLoan_iff.mp hw) hc.2
        fun z hz hm => hτ z hz (by simp [Ty.lifetimes, hm]))
  | @resLoan _ α β τ_p τ_c τ_f h0 _ _ hsub ihc ihf =>
      subst h0
      obtain ⟨hcompatpc, -, hwp, hwc, hwf⟩ := Ty.WellFormedL.resLoan_iff.mp hw
      obtain ⟨hcα, hcp, hcc, -, hcf⟩ := hc
      have hα : ∀ z ∈ Γ_l.live \ Γ_bc.live, α ≠ some z := fun z hz he =>
        hτ z hz (by simp [Ty.lifetimes, LftVar.freeLifetimes, LftVar.toFree?, he])
      have htp : ∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ τ_p.lifetimes := fun z hz hm =>
        hτ z hz (by simp [Ty.lifetimes, hm])
      have htc : ∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ τ_c.lifetimes := fun z hz hm =>
        hτ z hz (by simp [Ty.lifetimes, hm])
      have htf : ∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ τ_f.lifetimes := fun z hz hm =>
        hτ z hz (by simp [Ty.lifetimes, hm])
      refine .resLoan rfl (ihc hwc hcc htc) (ihf hwf hcf htf) fun hd => ?_
      let αv : Option LftVar := do let a ← α; pure (LftVar.free a)
      have hwm : (Ty.mutBorrow αv τ_p τ_c).WellFormedL D Δ :=
        Ty.WellFormedL.mutBorrow_iff.mpr ⟨hcompatpc, hwp, hwc⟩
      have hwb : (Ty.bot (Ty.mutBorrow αv τ_p τ_c)).WellFormedL D Δ :=
        Ty.WellFormedL.bot_iff.mpr hwm
      have hcm : (Ty.mutBorrow αv τ_p τ_c).Closed := ⟨hcα, hcp, hcc⟩
      have hcb : (Ty.bot (Ty.mutBorrow αv τ_p τ_c)).Closed := hcm
      refine h.subtype_forward hD hwm hcm hwb hcb (hsub ((hdead_iff α hα).mpr hd)) ?_ ?_
        (fun _ _ hm => by simp [LftSet.lifetimes] at hm)
      · intro z hz hm
        simp only [Ty.lifetimes, Finset.mem_union] at hm
        rcases hm with (h1 | h2) | h3
        · rcases α with _ | a
          · simp [LftVar.freeLifetimes, LftVar.toFree?] at h1
          · simp [LftVar.freeLifetimes, LftVar.toFree?] at h1
            exact hα z hz (congrArg some h1.symm)
        · exact htp z hz h2
        · exact htc z hz h3
      · intro z hz hm
        simp [Ty.lifetimes] at hm
  | box h0 _ ih =>
      subst h0
      exact .box rfl (ih (Ty.WellFormedL.box_iff.mp hw) hc
        fun z hz hm => hτ z hz (by simpa [Ty.lifetimes] using hm))
  | @adtPending _ T T_d αs τs h0 hd hpend hforg =>
      subst h0
      refine .adtPending rfl hd ?_ ?_
      · obtain ⟨i, hi, hdi⟩ := hpend
        refine ⟨i, hi, (hdead_iff _ ?_).mp hdi⟩
        intro z hz he
        apply hτ z hz
        simp only [Ty.lifetimes, Finset.mem_union]
        left
        rw [List.mem_toFinset, List.mem_flatMap]
        exact ⟨LftVar.ofOpt αs[i], List.mem_map.mpr ⟨αs[i], List.getElem_mem hi, rfl⟩, by
          simp [LftVar.ofOpt, LftVar.toFree?, he]⟩
      · exact h.forgettable_forward hD hw hc hforg hτ (fun _ _ hm => by simp [LftSet.lifetimes] at hm)
  | @adt _ T T_d αs τs h0 hd hnpend _ ih =>
      subst h0
      obtain ⟨-, hwτs⟩ := Ty.WellFormedL.adt_iff.mp hw
      refine .adt rfl hd ?_ fun j hj hfg => ?_
      · rintro ⟨i, hi, hdi⟩
        apply hnpend
        refine ⟨i, hi, (hdead_iff _ ?_).mpr hdi⟩
        intro z hz he
        apply hτ z hz
        simp only [Ty.lifetimes, Finset.mem_union]
        left
        rw [List.mem_toFinset, List.mem_flatMap]
        exact ⟨LftVar.ofOpt αs[i], List.mem_map.mpr ⟨αs[i], List.getElem_mem hi, rfl⟩, by
          simp [LftVar.ofOpt, LftVar.toFree?, he]⟩
      · exact ih j hj hfg (hwτs _ (List.getElem_mem hj)) (Tys.LC_iff.mp hc.2 _ (List.getElem_mem hj))
          fun z hz hm => hτ z hz (by
            simp only [Ty.lifetimes, Finset.mem_union]
            exact .inr (by rw [mem_foldl_union]; exact .inr ⟨_, List.getElem_mem hj, hm⟩))
  | cons h0 _ ih =>
      subst h0
      obtain ⟨-, -, hwυs⟩ := Ty.WellFormedL.cons_iff.mp hw
      refine .cons rfl fun k hk => ?_
      exact ih k hk (hwυs _ (List.getElem_mem hk)) (Tys.LC_iff.mp hc.2 _ (List.getElem_mem hk))
        fun z hz hm => hτ z hz (by
          simp only [Ty.lifetimes, mem_foldl_union]
          exact .inr ⟨_, List.getElem_mem hk, hm⟩)
  | ifThenElse h0 _ _ ih0 ih1 =>
      subst h0
      obtain ⟨-, hw0, hw1⟩ := Ty.WellFormedL.ifThenElse_iff.mp hw
      obtain ⟨hc0, hc1⟩ := hc
      exact .ifThenElse rfl
        (ih0 hw0 hc0 fun z hz hm => hτ z hz (by simp [Ty.lifetimes, hm]))
        (ih1 hw1 hc1 fun z hz hm => hτ z hz (by simp [Ty.lifetimes, hm]))
  | variants h0 _ ih =>
      subst h0
      obtain ⟨-, -, hwV⟩ := Ty.WellFormedL.variants_iff.mp hw
      refine .variants rfl fun n υs hl k hk => ?_
      have hmem := Variants.lookup_mem hl
      exact ih n υs hl k hk (hwV _ hmem _ (List.getElem_mem hk))
        (Variants.LC_iff.mp hc.2 _ hmem _ (List.getElem_mem hk))
        fun z hz hm => hτ z hz (by
          rw [Ty.lifetimes_variants]
          exact Variants.mem_unionMap.mpr ⟨υs, hmem, by
            rw [mem_foldl_union]
            exact .inr ⟨_, List.getElem_mem hk, hm⟩⟩)

theorem endable_env_forward {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l) {Ω : Env}
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedL D Δ ∧ p.2.Closed)
    (hend : Env.Endable D Δ Γ_bc Ω)
    (hΩ : ∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ Ω.lifetimes) :
    Env.Endable D Δ Γ_l Ω := by
  intro x τ hm
  exact h.endable_ty_forward hD (hw (x, τ) hm).1 (hw (x, τ) hm).2 (hend x τ hm)
    fun z hz hzm => hΩ z hz (Env.mem_lifetimes_iff.mpr ⟨(x, τ), hm, hzm⟩)

/-! ### `freeze`, `unfreezeTo`, and `loopWiden` -/

private theorem lftLe_of_live_constraints_eq {Γ₁ Γ₂ : LftCtx}
    (hl : Γ₁.live = Γ₂.live) (hc : Γ₁.constraints = Γ₂.constraints)
    {a b : Option Lifetime} (h : LftLe Γ₁ a b) : LftLe Γ₂ a b := by
  induction h with
  | refl he => exact .reflOld he
  | assum hm => exact .assum (hc ▸ hm)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd =>
      cases hd with
      | emptyDead he => exact .deadLe (.emptyDead he)
      | dead he hn => exact .deadLe (.dead he (hl ▸ hn))

private theorem lftLe_freeze_iff {Γ : LftCtx} {a b : Option Lifetime} :
    LftLe Γ.freeze a b ↔ LftLe Γ a b :=
  ⟨lftLe_of_live_constraints_eq (Γ₁ := Γ.freeze) (Γ₂ := Γ) rfl rfl,
   lftLe_of_live_constraints_eq (Γ₁ := Γ) (Γ₂ := Γ.freeze) rfl rfl⟩

private theorem lftLe_unfreezeTo_iff {Γ : LftCtx} {F : Finset Lifetime} {a b : Option Lifetime} :
    LftLe (Γ.unfreezeTo F) a b ↔ LftLe Γ a b :=
  ⟨lftLe_of_live_constraints_eq (Γ₁ := Γ.unfreezeTo F) (Γ₂ := Γ) rfl rfl,
   lftLe_of_live_constraints_eq (Γ₁ := Γ) (Γ₂ := Γ.unfreezeTo F) rfl rfl⟩

theorem freeze {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l) :
    ConservativeExt Γ_bc.freeze Γ_l.freeze where
  live_sub := h.live_sub
  frozen_eq := by
    change Γ_bc.live ∪ Γ_bc.frozen = (Γ_l.live ∪ Γ_l.frozen) ∩ Γ_bc.live
    rw [Finset.union_eq_left.mpr Γ_bc.frozenLive, Finset.union_eq_left.mpr Γ_l.frozenLive,
      Finset.inter_eq_right.mpr h.live_sub]
  frozen_below := fun _ _ β hβ _ => ⟨β, Finset.mem_union_left _ hβ, .refl⟩
  le_iff := fun α β hα hβ => by
    rw [lftLe_freeze_iff, lftLe_freeze_iff]
    exact h.le_iff α β hα hβ

/-- Runtime loop-widening context: adds `Γ_bc_f`'s frozen lifetimes and constraints to `Γ_l`. -/
def _root_.BorrowCheck.BC.LftCtx.loopWiden (Γ_l Γ_bc_f : LftCtx)
    (hlive : Γ_bc_f.live ⊆ Γ_l.live) : LftCtx where
  live := Γ_l.live
  frozen := Γ_l.frozen ∪ Γ_bc_f.frozen
  constraints := Γ_l.constraints ∪ Γ_bc_f.constraints
  frozenLive := fun _ hx =>
    (Finset.mem_union.mp hx).elim (fun h => Γ_l.frozenLive h) (fun h => hlive (Γ_bc_f.frozenLive h))
  liveValid := fun c hc =>
    (Finset.mem_union.mp hc).elim (Γ_l.liveValid c)
      (fun h => ⟨hlive (Γ_bc_f.liveValid c h).1, hlive (Γ_bc_f.liveValid c h).2⟩)

theorem _root_.BorrowCheck.BC.LftCtx.le_loopWiden {Γ_l Γ_bc_f : LftCtx}
    (hlive : Γ_bc_f.live ⊆ Γ_l.live) : Γ_l.Le (Γ_l.loopWiden Γ_bc_f hlive) := by
  refine ⟨fun _ hx => hx, fun _ hx => Finset.mem_union_left _ hx, fun α β hle => ?_⟩
  have key : ∀ {a b : Option Lifetime}, LftLe Γ_l a b →
      LftLe (Γ_l.loopWiden Γ_bc_f hlive) a b := by
    intro a b h'
    induction h' with
    | refl he => exact .reflOld he
    | assum hc => exact .assum (Finset.mem_union_left _ hc)
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | deadLe hd =>
        cases hd with
        | emptyDead he => exact .deadLe (.emptyDead he)
        | dead he hn => exact .deadLe (.dead he hn)
  exact key hle

theorem _root_.BorrowCheck.BC.LftCtx.loopWiden_frozen_eq_of_eq {Γ_bc Γ_l Γ_bc_f : LftCtx}
    (hfrz : Γ_l.frozen = Γ_bc.frozen) (hLe : Γ_bc.Le Γ_bc_f)
    (hlive : Γ_bc_f.live ⊆ Γ_l.live) :
    (Γ_l.loopWiden Γ_bc_f hlive).frozen = Γ_bc_f.frozen := by
  change Γ_l.frozen ∪ Γ_bc_f.frozen = Γ_bc_f.frozen
  rw [hfrz, Finset.union_eq_right.mpr hLe.2.1]

private theorem lftLe_loopWiden_cases {Γ_bc Γ_l Γ_bc_f : LftCtx}
    (h : ConservativeExt Γ_bc Γ_l) (hLe : Γ_bc.Le Γ_bc_f)
    (hlive : Γ_bc_f.live ⊆ Γ_l.live) {a b : Option Lifetime}
    (hle : LftLe (Γ_l.loopWiden Γ_bc_f hlive) a b) :
    ∀ x, a = some x → x ∈ Γ_l.live →
      LftLe Γ_l (some x) b ∨
      ∃ u ∈ Γ_bc.live, ∃ v ∈ Γ_bc.live,
        LftLe Γ_l (some x) (some u) ∧ LftLe Γ_bc_f (some u) (some v) ∧ LftLe Γ_l (some v) b := by
  have hlive_bc : Γ_bc.live = Γ_bc_f.live := le_live_eq hLe
  induction hle with
  | refl he =>
      intro x hx _
      subst hx
      exact .inl (.reflOld he)
  | @assum c₁ c₂ hc =>
      intro x hx _
      cases hx
      rcases Finset.mem_union.mp hc with hcl | hcf
      · exact .inl (.assum hcl)
      · have h1 : c₁ ∈ Γ_bc.live := hlive_bc ▸ (Γ_bc_f.liveValid ⟨c₁, c₂⟩ hcf).1
        have h2 : c₂ ∈ Γ_bc.live := hlive_bc ▸ (Γ_bc_f.liveValid ⟨c₁, c₂⟩ hcf).2
        exact .inr ⟨c₁, h1, c₂, h2, .refl, .assum hcf, .refl⟩
  | trans h₁ _ ih₁ ih₂ =>
      intro x hx hxl
      rcases ih₁ x hx hxl with h₁l | ⟨u₁, hu₁, v₁, hv₁, hxu₁, hu₁v₁, hv₁m⟩
      · obtain ⟨z, hz, hzl⟩ := h₁l.live_right x rfl hxl
        rcases ih₂ z hz hzl with h₂l | ⟨u₂, hu₂, v₂, hv₂, hzu₂, hu₂v₂, hv₂b⟩
        · rw [hz] at h₁l
          exact .inl (.trans h₁l h₂l)
        · rw [hz] at h₁l
          exact .inr ⟨u₂, hu₂, v₂, hv₂, .trans h₁l hzu₂, hu₂v₂, hv₂b⟩
      · obtain ⟨z, hz, hzl⟩ := hv₁m.live_right v₁ rfl (h.live_sub hv₁)
        rcases ih₂ z hz hzl with h₂l | ⟨u₂, hu₂, v₂, hv₂, hzu₂, hu₂v₂, hv₂b⟩
        · rw [hz] at hv₁m
          exact .inr ⟨u₁, hu₁, v₁, hv₁, hxu₁, hu₁v₁, .trans hv₁m h₂l⟩
        · rw [hz] at hv₁m
          have hv₁u₂_l : LftLe Γ_l (some v₁) (some u₂) := .trans hv₁m hzu₂
          have hv₁u₂_bc : LftLe Γ_bc (some v₁) (some u₂) :=
            (h.lftLe_iff_of_live hv₁ hu₂).mpr hv₁u₂_l
          have hv₁u₂_f : LftLe Γ_bc_f (some v₁) (some u₂) := hLe.2.2 v₁ u₂ hv₁u₂_bc
          exact .inr ⟨u₁, hu₁, v₂, hv₂, hxu₁, .trans hu₁v₁ (.trans hv₁u₂_f hu₂v₂), hv₂b⟩
  | deadLe hd =>
      intro x hx hxl
      subst hx
      exact absurd (show LftLive (Γ_l.loopWiden Γ_bc_f hlive) x from hxl) (LftDead.not_live hd)

theorem loop_widen {Γ_bc Γ_l Γ_bc_f : LftCtx} (h : ConservativeExt Γ_bc Γ_l)
    (hLe : Γ_bc.Le Γ_bc_f) :
    let hlive : Γ_bc_f.live ⊆ Γ_l.live := (le_live_eq hLe) ▸ h.live_sub
    let Γ_l_f := Γ_l.loopWiden Γ_bc_f hlive
    Γ_l.Le Γ_l_f ∧ ConservativeExt Γ_bc_f Γ_l_f ∧
    (∀ e ∈ Γ_l.live, (∀ y ∈ Γ_bc.live, ¬ LftLe Γ_l (some e) (some y)) →
      ∀ y ∈ Γ_bc_f.live, ¬ LftLe Γ_l_f (some e) (some y)) := by
  intro hlive Γ_l_f
  have hlive_bc : Γ_bc.live = Γ_bc_f.live := le_live_eq hLe
  have hfwd_f : ∀ {a b : Option Lifetime}, LftLe Γ_bc_f a b →
      ∀ x, a = some x → x ∈ Γ_bc_f.live → LftLe Γ_l_f a b := by
    intro a b hle
    induction hle with
    | refl he => exact fun _ _ _ => .reflOld he
    | assum hc => exact fun _ _ _ => .assum (Finset.mem_union_right _ hc)
    | trans h₁ _ ih₁ ih₂ =>
        intro x hx hxl
        obtain ⟨y, hy, hyl⟩ := h₁.live_right x hx hxl
        exact .trans (ih₁ x hx hxl) (ih₂ y hy hyl)
    | deadLe hd =>
        intro x hx hxl
        subst hx
        exact absurd hxl (LftDead.not_live hd)
  have hback_bc : ∀ α ∈ Γ_bc.live, ∀ β ∈ Γ_bc.live,
      LftLe Γ_l_f (some α) (some β) → LftLe Γ_bc_f (some α) (some β) := by
    intro α hα β hβ hle
    rcases lftLe_loopWiden_cases h hLe hlive hle α rfl (h.live_sub hα) with
      hle_l | ⟨u, hu, v, hv, hαu, huv, hvβ⟩
    · exact hLe.2.2 α β ((h.lftLe_iff_of_live hα hβ).mpr hle_l)
    · exact .trans (hLe.2.2 α u ((h.lftLe_iff_of_live hα hu).mpr hαu))
        (.trans huv (hLe.2.2 v β ((h.lftLe_iff_of_live hv hβ).mpr hvβ)))
  refine ⟨LftCtx.le_loopWiden hlive, ⟨hlive, ?_, ?_, ?_⟩, ?_⟩
  · change Γ_bc_f.frozen = (Γ_l.frozen ∪ Γ_bc_f.frozen) ∩ Γ_bc_f.live
    rw [Finset.union_inter_distrib_right, ← hlive_bc, ← h.frozen_eq,
      Finset.inter_eq_left.mpr (hlive_bc ▸ Γ_bc_f.frozenLive),
      Finset.union_eq_right.mpr hLe.2.1]
  · intro α hα β hβ hle
    have hβbc : β ∈ Γ_bc.live := hlive_bc.symm ▸ hβ
    rcases Finset.mem_union.mp hα with hαl | hαf
    · rcases lftLe_loopWiden_cases h hLe hlive hle α rfl (Γ_l.frozenLive hαl) with
        hle_l | ⟨u, hu, v, hv, hαu, huv, hvβ⟩
      · obtain ⟨δ, hδ, hδβ⟩ := h.frozen_below α hαl β hβbc hle_l
        exact ⟨δ, hLe.2.1 δ hδ, hLe.2.2 δ β hδβ⟩
      · obtain ⟨δ, hδ, hδu⟩ := h.frozen_below α hαl u hu hαu
        have hvβ_bc : LftLe Γ_bc (some v) (some β) := (h.lftLe_iff_of_live hv hβbc).mpr hvβ
        exact ⟨δ, hLe.2.1 δ hδ, .trans (hLe.2.2 δ u hδu) (.trans huv (hLe.2.2 v β hvβ_bc))⟩
    · exact ⟨α, hαf, hback_bc α (hlive_bc.symm ▸ Γ_bc_f.frozenLive hαf) β hβbc hle⟩
  · intro α β hα hβ
    by_cases hαf : α ∈ Γ_bc_f.live
    · constructor
      · intro hle
        exact hfwd_f hle α rfl hαf
      · intro hle
        have hβl : β ∈ Γ_l_f.live := hle.live (hlive hαf)
        have hβf : β ∈ Γ_bc_f.live := by
          by_contra hn
          exact hβ (Finset.mem_sdiff.mpr ⟨hβl, hn⟩)
        exact hback_bc α (hlive_bc.symm ▸ hαf) β (hlive_bc.symm ▸ hβf) hle
    · have hαl : α ∉ Γ_l_f.live := fun hl => hα (Finset.mem_sdiff.mpr ⟨hl, hαf⟩)
      exact ⟨fun _ => .deadLe (.dead rfl hαl), fun _ => .deadLe (.dead rfl hαf)⟩
  · intro e hel hiso y hy hle
    have hybc : y ∈ Γ_bc.live := hlive_bc.symm ▸ hy
    rcases lftLe_loopWiden_cases h hLe hlive hle e rfl hel with
      hle_l | ⟨u, hu, -, -, heu, -, -⟩
    · exact hiso y hybc hle_l
    · exact hiso u hu heu

/-! ### `LftCtx.FrozenElimPreserved` -/

/-- Preservation of frozen-eliminated lower bounds across a transition `(Γ_bc₀, Γ_l₀) ↦ (Γ_bc₁, Γ_l₁)`:
    used to re-establish `ConservativeExt.frozen_below` upon unfreezing at a callee return
    (`ConservativeExt.unfreezeTo`). -/
def _root_.BorrowCheck.BC.LftCtx.FrozenElimPreserved
    (Γ_bc₀ Γ_l₀ Γ_bc₁ Γ_l₁ : LftCtx) : Prop :=
  ∀ (F G : Finset Lifetime),
    F ⊆ Γ_l₀.frozen \ Γ_bc₀.live →
    G ⊆ Γ_bc₀.frozen →
    (∀ α ∈ F, ∀ β ∈ Γ_bc₀.live, LftLe Γ_l₀ (some α) (some β) →
      ∃ δ ∈ G, LftLe Γ_bc₀ (some δ) (some β)) →
    ∀ α ∈ F, ∀ β ∈ Γ_bc₁.live, LftLe Γ_l₁ (some α) (some β) →
      ∃ δ ∈ G, LftLe Γ_bc₁ (some δ) (some β)

theorem unfreezeTo {Γ_bc Γ_l Γ_bc_end Γ_l' : LftCtx}
    (hcall : ConservativeExt Γ_bc Γ_l)
    (hend : ConservativeExt Γ_bc_end Γ_l')
    (hbc_le : Γ_bc_end.Le Γ_bc.freeze)
    (hfep : LftCtx.FrozenElimPreserved Γ_bc.freeze Γ_l.freeze Γ_bc_end Γ_l')
    (hfrz_l : Γ_l.freeze.frozen ⊆ Γ_l'.frozen)
    (hmono_l : ∀ α β : Lifetime, LftLive Γ_l.freeze α → LftLive Γ_l.freeze β →
      LftLe Γ_l.freeze (some α) (some β) → LftLe Γ_l' (some α) (some β)) :
    ConservativeExt Γ_bc (Γ_l'.unfreezeTo Γ_l.frozen) := by
  have hlive_end : Γ_bc_end.live = Γ_bc.live := le_live_eq (Γ' := Γ_bc.freeze) hbc_le
  have hfrz_eq_l : (Γ_l'.unfreezeTo Γ_l.frozen).frozen = Γ_l.frozen := by
    change Γ_l'.frozen ∩ Γ_l.frozen = Γ_l.frozen
    exact Finset.inter_eq_right.mpr fun x hx => hfrz_l (Finset.mem_union_right _ hx)
  refine ⟨hlive_end ▸ hend.live_sub, ?_, ?_, ?_⟩
  · rw [hfrz_eq_l, hcall.frozen_eq]
  · intro α hα β hβ hle
    rw [hfrz_eq_l] at hα
    have hle' : LftLe Γ_l' (some α) (some β) := lftLe_unfreezeTo_iff.mp hle
    by_cases hαbc : α ∈ Γ_bc.live
    · have hαfr : α ∈ Γ_bc.frozen := by
        rw [hcall.frozen_eq]
        exact Finset.mem_inter.mpr ⟨hα, hαbc⟩
      have hle_end : LftLe Γ_bc_end (some α) (some β) :=
        (hend.lftLe_iff_of_live (hlive_end.symm ▸ hαbc) (hlive_end.symm ▸ hβ)).mpr hle'
      exact ⟨α, hαfr, lftLe_freeze_iff.mp (hbc_le.2.2 α β hle_end)⟩
    · have hFsub : Γ_l.frozen \ Γ_bc.live ⊆ Γ_l.freeze.frozen \ Γ_bc.freeze.live :=
        fun x hx => by
          obtain ⟨hxf, hxnl⟩ := Finset.mem_sdiff.mp hx
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hxf, hxnl⟩
      have hGsub : Γ_bc.frozen ⊆ Γ_bc.freeze.frozen :=
        fun x hx => Finset.mem_union_right _ hx
      have h0 : ∀ a ∈ Γ_l.frozen \ Γ_bc.live, ∀ b ∈ Γ_bc.freeze.live,
          LftLe Γ_l.freeze (some a) (some b) →
          ∃ δ ∈ Γ_bc.frozen, LftLe Γ_bc.freeze (some δ) (some b) := by
        intro a ha b hb hlab
        obtain ⟨δ, hδ, hδb⟩ := hcall.frozen_below a (Finset.mem_sdiff.mp ha).1 b hb
          (lftLe_freeze_iff.mp hlab)
        exact ⟨δ, hδ, lftLe_freeze_iff.mpr hδb⟩
      obtain ⟨δ, hδ, hδβ⟩ := hfep (Γ_l.frozen \ Γ_bc.live) Γ_bc.frozen hFsub hGsub h0
        α (Finset.mem_sdiff.mpr ⟨hα, hαbc⟩) β (hlive_end.symm ▸ hβ) hle'
      exact ⟨δ, hδ, lftLe_freeze_iff.mp (hbc_le.2.2 δ β hδβ)⟩
  · intro α β hα hβ
    by_cases hαbc : α ∈ Γ_bc.live
    · constructor
      · intro hle
        have hβbc : β ∈ Γ_bc.live := hle.live hαbc
        have hle_l : LftLe Γ_l.freeze (some α) (some β) :=
          lftLe_freeze_iff.mpr (hcall.lftLe_of_live hαbc hle)
        exact lftLe_unfreezeTo_iff.mpr
          (hmono_l α β (hcall.live_sub hαbc) (hcall.live_sub hβbc) hle_l)
      · intro hle
        have hle' : LftLe Γ_l' (some α) (some β) := lftLe_unfreezeTo_iff.mp hle
        have hβl' : β ∈ Γ_l'.live := hle'.live (hend.live_sub (hlive_end.symm ▸ hαbc))
        have hβbc : β ∈ Γ_bc.live := by
          by_contra hn
          exact hβ (Finset.mem_sdiff.mpr ⟨hβl', hn⟩)
        have hle_end : LftLe Γ_bc_end (some α) (some β) :=
          (hend.lftLe_iff_of_live (hlive_end.symm ▸ hαbc) (hlive_end.symm ▸ hβbc)).mpr hle'
        exact lftLe_freeze_iff.mp (hbc_le.2.2 α β hle_end)
    · have hαl' : α ∉ (Γ_l'.unfreezeTo Γ_l.frozen).live :=
        fun hl => hα (Finset.mem_sdiff.mpr ⟨hl, hαbc⟩)
      exact ⟨fun _ => .deadLe (.dead rfl hαl'), fun _ => .deadLe (.dead rfl hαbc)⟩

theorem unfreezeTo_frozenElimPreserved {Γ_bc Γ_l Γ_bc_end Γ_l' : LftCtx}
    (hbc_le : Γ_bc_end.Le Γ_bc.freeze)
    (hfep : LftCtx.FrozenElimPreserved Γ_bc.freeze Γ_l.freeze Γ_bc_end Γ_l') :
    LftCtx.FrozenElimPreserved Γ_bc Γ_l Γ_bc (Γ_l'.unfreezeTo Γ_l.frozen) := by
  have hlive_end : Γ_bc_end.live = Γ_bc.live := le_live_eq (Γ' := Γ_bc.freeze) hbc_le
  intro F G hF hG h0 α hα β hβ hle
  have hF' : F ⊆ Γ_l.freeze.frozen \ Γ_bc.freeze.live := fun x hx => by
    obtain ⟨hxf, hxnl⟩ := Finset.mem_sdiff.mp (hF hx)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hxf, hxnl⟩
  have hG' : G ⊆ Γ_bc.freeze.frozen := fun x hx => Finset.mem_union_right _ (hG hx)
  have h0' : ∀ a ∈ F, ∀ b ∈ Γ_bc.freeze.live, LftLe Γ_l.freeze (some a) (some b) →
      ∃ δ ∈ G, LftLe Γ_bc.freeze (some δ) (some b) := by
    intro a ha b hb hlab
    obtain ⟨δ, hδ, hδb⟩ := h0 a ha b hb (lftLe_freeze_iff.mp hlab)
    exact ⟨δ, hδ, lftLe_freeze_iff.mpr hδb⟩
  obtain ⟨δ, hδ, hδβ⟩ := hfep F G hF' hG' h0' α hα β (hlive_end.symm ▸ hβ)
    (lftLe_unfreezeTo_iff.mp hle)
  exact ⟨δ, hδ, lftLe_freeze_iff.mp (hbc_le.2.2 δ β hδβ)⟩

/-! ### Closure of `LftCtx.FrozenElimPreserved` -/

theorem frozenElimPreserved_refl (Γ_bc Γ_l : LftCtx) :
    LftCtx.FrozenElimPreserved Γ_bc Γ_l Γ_bc Γ_l :=
  fun _ _ _ _ h0 => h0

theorem frozenElimPreserved_trans {Γ_bc₀ Γ_l₀ Γ_bc₁ Γ_l₁ Γ_bc₂ Γ_l₂ : LftCtx}
    (h01 : LftCtx.FrozenElimPreserved Γ_bc₀ Γ_l₀ Γ_bc₁ Γ_l₁)
    (h12 : LftCtx.FrozenElimPreserved Γ_bc₁ Γ_l₁ Γ_bc₂ Γ_l₂)
    (hfrz : Γ_bc₀.frozen ⊆ Γ_bc₁.frozen)
    (hdiff : Γ_l₀.frozen \ Γ_bc₀.live ⊆ Γ_l₁.frozen \ Γ_bc₁.live) :
    LftCtx.FrozenElimPreserved Γ_bc₀ Γ_l₀ Γ_bc₂ Γ_l₂ :=
  fun F G hF hG h0 => h12 F G (hF.trans hdiff) (hG.trans hfrz) (h01 F G hF hG h0)

theorem frozenElimPreserved_remove {Γ_bc Γ_l : LftCtx} {α : Lifetime}
    (hfr : α ∉ Γ_bc.frozen)
    (hcons : ∀ β γ : Lifetime, β ≠ α → γ ≠ α →
      LftLe Γ_bc (some β) (some γ) → LftLe (Γ_bc.remove α) (some β) (some γ)) :
    LftCtx.FrozenElimPreserved Γ_bc Γ_l (Γ_bc.remove α) Γ_l := by
  intro F G _ hG h0 a ha β hβ hle
  obtain ⟨hβα, hβl⟩ := LftCtx.mem_remove_live.mp hβ
  obtain ⟨δ, hδ, hδβ⟩ := h0 a ha β hβl hle
  have hδα : δ ≠ α := fun he => hfr (he ▸ hG hδ)
  exact ⟨δ, hδ, hcons δ β hδα hβα hδβ⟩

theorem frozenElimPreserved_kill {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l)
    {Α : Finset Lifetime} (hno : NoOutliveFrozen Γ_bc Α) :
    LftCtx.FrozenElimPreserved Γ_bc Γ_l (Γ_bc.kill Α) (Γ_l.kill (Α.filter (· ∈ Γ_bc.live))) := by
  have hno_l := h.noOutliveFrozen hno
  intro F G hF _ h0 a ha β hβ hle
  have haf : a ∈ Γ_l.frozen := (Finset.mem_sdiff.mp (hF ha)).1
  have halive : a ∈ (Γ_l.kill (Α.filter (· ∈ Γ_bc.live))).live := hno_l a haf
  have hle_l : LftLe Γ_l (some a) (some β) := LftLe.killSet_live_inv hle halive
  obtain ⟨δ, hδ, hδβ⟩ := h0 a ha β (Finset.mem_filter.mp hβ).1 hle_l
  exact ⟨δ, hδ, hδβ.killSet_mono Α⟩

theorem frozenElimPreserved_equiv {Γ_bc Γ'_bc Γ_l Γ'_l : LftCtx}
    (hle_bc : Γ_bc.Le Γ'_bc) (hge_bc : Γ'_bc.Le Γ_bc)
    (hge_l : Γ'_l.Le Γ_l) :
    LftCtx.FrozenElimPreserved Γ_bc Γ_l Γ'_bc Γ'_l := by
  intro F G _ _ h0 a ha β hβ hle
  obtain ⟨δ, hδ, hδβ⟩ := h0 a ha β (hge_bc.1 β hβ) (hge_l.2.2 a β hle)
  exact ⟨δ, hδ, hle_bc.2.2 δ β hδβ⟩

theorem frozenElimPreserved_addLive {Γ_bc Γ_l : LftCtx} {γ : Lifetime}
    (hγ : γ ∉ Γ_l.live) :
    LftCtx.FrozenElimPreserved Γ_bc Γ_l (Γ_bc.addLive γ) (Γ_l.addLive γ) := by
  intro F G hF hG h0 a ha β hβ hle
  have hal : a ∈ Γ_l.live := Γ_l.frozenLive (Finset.mem_sdiff.mp (hF ha)).1
  rcases lftLe_addLive_inv hγ hle a rfl (Finset.mem_insert_of_mem hal) with
    ⟨rfl, -⟩ | ⟨-, hle_l⟩
  · exact absurd hal hγ
  · have hβl : β ∈ Γ_l.live := hle_l.live hal
    rcases Finset.mem_insert.mp hβ with rfl | hβbc
    · exact absurd hβl hγ
    · obtain ⟨δ, hδ, hδβ⟩ := h0 a ha β hβbc hle_l
      exact ⟨δ, hδ, lftLe_addLive_of_live hδβ δ rfl (Γ_bc.frozenLive (hG hδ))⟩

theorem frozenElimPreserved_freshBelow {Γ_bc Γ_l : LftCtx} {γ : Lifetime}
    (hγ : γ ∉ Γ_l.live) :
    LftCtx.FrozenElimPreserved Γ_bc Γ_l (Γ_bc.freshBelow γ) (Γ_l.freshBelow γ) := by
  intro F G hF hG h0 a ha β hβ hle
  have hal : a ∈ Γ_l.live := Γ_l.frozenLive (Finset.mem_sdiff.mp (hF ha)).1
  obtain ⟨hle_l, hβlive⟩ := lftLe_freshBelow_inv hγ hle a rfl hal
  rcases Finset.mem_insert.mp hβ with rfl | hβbc
  · exact absurd (hβlive β rfl) hγ
  · obtain ⟨δ, hδ, hδβ⟩ := h0 a ha β hβbc hle_l
    exact ⟨δ, hδ, lftLe_freshBelow_of_live hδβ δ rfl (Γ_bc.frozenLive (hG hδ))⟩

theorem frozenElimPreserved_addConstraint {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l)
    {u v : Lifetime} (hu : u ∈ Γ_bc.live) (hv : v ∈ Γ_bc.live) :
    LftCtx.FrozenElimPreserved Γ_bc Γ_l
      (Γ_bc.addConstraint ⟨u, v⟩ hu hv)
      (Γ_l.addConstraint ⟨u, v⟩ (h.live_sub hu) (h.live_sub hv)) := by
  intro F G hF _ h0 a ha β hβ hle
  have hal : a ∈ Γ_l.live := Γ_l.frozenLive (Finset.mem_sdiff.mp (hF ha)).1
  rcases lftLe_addConstraint_inv (h.live_sub hu) (h.live_sub hv) hle a rfl hal with
    hle_l | ⟨hau, hvβ⟩
  · obtain ⟨δ, hδ, hδβ⟩ := h0 a ha β hβ hle_l
    exact ⟨δ, hδ, lftLe_addConstraint_of hu hv hδβ⟩
  · obtain ⟨δ, hδ, hδu⟩ := h0 a ha u hu hau
    have hvβ_bc : LftLe Γ_bc (some v) (some β) := (h.lftLe_iff_of_live hv hβ).mpr hvβ
    exact ⟨δ, hδ, .trans (lftLe_addConstraint_of hu hv hδu)
      (.trans (.assum (Finset.mem_insert_self _ _)) (lftLe_addConstraint_of hu hv hvβ_bc))⟩

theorem frozenElimPreserved_collapseLifetimes {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l)
    {α β : Lifetime} {σ : Lifetime → Lifetime}
    (hα : α ∈ Γ_bc.live) (hβ : β ∈ Γ_bc.live)
    (heq : LftEq Γ_bc (some α) (some β)) (hfr : α ∉ Γ_bc.frozen)
    (hmap : σ α = β) (hfix : ∀ x ≠ α, σ x = x) :
    LftCtx.FrozenElimPreserved Γ_bc Γ_l (Γ_bc.substLifetimes σ) (Γ_l.substLifetimes σ) := by
  have heq_l : LftEq Γ_l (some α) (some β) :=
    ⟨h.lftLe_of_live hα heq.1, h.lftLe_of_live hβ heq.2⟩
  intro F G hF hG h0 a ha y hy hle
  have haf : a ∈ Γ_l.frozen := (Finset.mem_sdiff.mp (hF ha)).1
  have hane : a ≠ α := fun he => (Finset.mem_sdiff.mp (hF ha)).2 (he ▸ hα)
  have hal' : a ∈ (Γ_l.substLifetimes σ).live :=
    Finset.mem_image.mpr ⟨a, Γ_l.frozenLive haf, hfix a hane⟩
  have hle_l : LftLe Γ_l (some a) (some y) := lftLe_collapse_inv hmap hfix heq_l hle a y rfl rfl hal'
  obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
  have hy_bc : σ y₀ ∈ Γ_bc.live := by
    by_cases hye : y₀ = α
    · subst hye; rw [hmap]; exact hβ
    · rw [hfix y₀ hye]; exact hy₀
  obtain ⟨δ, hδ, hδy⟩ := h0 a ha (σ y₀) hy_bc hle_l
  have hδne : δ ≠ α := fun he => hfr (he ▸ hG hδ)
  have hσy : σ (σ y₀) = σ y₀ := by
    by_cases hαβ : α = β
    · by_cases hy1 : σ y₀ = α
      · rw [hy1, hmap, hαβ]
      · exact hfix _ hy1
    · have hne : σ y₀ ≠ α := by
        by_cases hy1 : y₀ = α
        · subst hy1; rw [hmap]; exact Ne.symm hαβ
        · rw [hfix y₀ hy1]; exact hy1
      exact hfix _ hne
  refine ⟨δ, hδ, ?_⟩
  simpa [hfix δ hδne, hσy] using
    lftLe_collapse_of_live (σ := σ) hδy δ rfl (Γ_bc.frozenLive (hG hδ))

theorem frozenElimPreserved_substLifetimes_inj {Γ_bc Γ_l : LftCtx} {σ : Lifetime → Lifetime}
    (hinj : Function.Injective σ)
    (hfix_bc : ∀ x ∈ Γ_bc.frozen, σ x = x)
    (hfix_l : ∀ x ∈ Γ_l.frozen, σ x = x) :
    LftCtx.FrozenElimPreserved Γ_bc Γ_l (Γ_bc.substLifetimes σ) (Γ_l.substLifetimes σ) := by
  intro F G hF hG h0 a ha y' hy' hle
  have haf : a ∈ Γ_l.frozen := (Finset.mem_sdiff.mp (hF ha)).1
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
  have hle_l : LftLe Γ_l (some a) (some y) :=
    lftLe_substLifetimes_inv_of_inj hinj hle a y (by rw [hfix_l a haf]) rfl
  obtain ⟨δ, hδ, hδy⟩ := h0 a ha y hy hle_l
  refine ⟨δ, hδ, ?_⟩
  have hstep := lftLe_substLifetimes_of_inj hinj hδy
  simpa [hfix_bc δ (hG hδ)] using hstep

theorem frozenElimPreserved_collapse_elim_left {Γ_bc Γ_l : LftCtx}
    {e g : Lifetime} {σ : Lifetime → Lifetime}
    (heq : LftEq Γ_l (some e) (some g)) (hfr : e ∉ Γ_l.frozen)
    (hmap : σ e = g) (hfix : ∀ x ≠ e, σ x = x) :
    LftCtx.FrozenElimPreserved Γ_bc Γ_l Γ_bc (Γ_l.substLifetimes σ) := by
  intro F G hF _ h0 a ha β hβ hle
  have haf : a ∈ Γ_l.frozen := (Finset.mem_sdiff.mp (hF ha)).1
  have hane : a ≠ e := fun he => hfr (he ▸ haf)
  have hal' : a ∈ (Γ_l.substLifetimes σ).live :=
    Finset.mem_image.mpr ⟨a, Γ_l.frozenLive haf, hfix a hane⟩
  have hle_l : LftLe Γ_l (some a) (some β) := lftLe_collapse_inv hmap hfix heq hle a β rfl rfl hal'
  exact h0 a ha β hβ hle_l

theorem frozenElimPreserved_preFold_kill {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l)
    {H : Finset Lifetime}
    (hH_live : H ⊆ Γ_bc.live) (hH_frz : H ∩ Γ_bc.frozen = ∅)
    (hH_unconstr : ∀ c ∈ Γ_bc.constraints, c.shorter ≠ c.longer → c.shorter ∉ H ∧ c.longer ∉ H)
    (hno_eq : ∀ e ∈ Γ_l.live \ Γ_bc.live, ∀ g ∈ H,
      LftLe Γ_l (some e) (some g) → ¬ LftLe Γ_l (some g) (some e)) :
    let P := (Γ_l.live \ Γ_bc.live).filter (fun e => ∃ g ∈ H, LftLe Γ_l (some e) (some g))
    LftCtx.FrozenElimPreserved Γ_bc Γ_l Γ_bc (Γ_l.kill P) := by
  intro P
  have hno_frz := (h.preFold_kill hH_live hH_frz hH_unconstr hno_eq).1
  intro F G hF _ h0 a ha β hβ hle
  have haf : a ∈ Γ_l.frozen := (Finset.mem_sdiff.mp (hF ha)).1
  have hle_l : LftLe Γ_l (some a) (some β) := LftLe.killSet_live_inv hle (hno_frz a haf)
  exact h0 a ha β hβ hle_l

private theorem extendConstraints_isolated_back {Γ_bc Γ_l : LftCtx}
    {C : Finset LftConstraint}
    (hC_live : ∀ c ∈ C, c.shorter ∈ Γ_l.live ∧ c.longer ∈ Γ_l.live)
    (hC_iso : ∀ c ∈ C, ∀ y ∈ Γ_bc.live, ¬ LftLe Γ_l (some c.longer) (some y)) :
    ∀ x ∈ Γ_l.live, ∀ y ∈ Γ_bc.live,
      LftLe (Γ_l.extendConstraints C) (some x) (some y) → LftLe Γ_l (some x) (some y) := by
  let Γ'_l := Γ_l.extendConstraints C
  have hΓ'_eq : Γ'_l = (LftCtx.extendPre Γ_l []
      (C.toList.map fun d => (⟨some d.shorter, some d.longer⟩ : LftOptConstraint))).kill
      (LftCtx.extendKilled Γ_l []
        (C.toList.map fun d => (⟨some d.shorter, some d.longer⟩ : LftOptConstraint))) :=
    LftCtx.extend_eq_killSet Γ_l [] _
  have hnone : ∀ o ∈ C.toList.map (fun d => (⟨some d.shorter, some d.longer⟩ : LftOptConstraint)),
      ¬ LftDead (LftCtx.extendPre Γ_l []
          (C.toList.map fun d => (⟨some d.shorter, some d.longer⟩ : LftOptConstraint))) o.longer := by
    intro o ho hd
    obtain ⟨d, hdC, rfl⟩ := List.mem_map.mp ho
    exact hd.not_live (Finset.mem_union_left _ (hC_live d (Finset.mem_toList.mp hdC)).2)
  have hΓ'_live : Γ'_l.live = Γ_l.live := by
    rw [hΓ'_eq]
    ext x
    change x ∈ (LftCtx.extendPre Γ_l [] _).live.filter _ ↔ x ∈ Γ_l.live
    rw [Finset.mem_filter]
    simp only [LftCtx.extendPre, Finset.mem_union, List.toFinset_nil, Finset.notMem_empty, or_false]
    constructor
    · exact And.left
    · intro hx
      refine ⟨hx, ?_⟩
      rintro ⟨γ, hγ, -⟩
      obtain ⟨-, o, ho, -, hd⟩ := Finset.mem_filter.mp hγ
      exact hnone o ho hd
  have hΓ'_constr : ∀ c ∈ Γ'_l.constraints, c ∈ Γ_l.constraints ∨ c ∈ C := by
    intro c hc
    rw [hΓ'_eq] at hc
    have hc' : c ∈ (LftCtx.extendPre Γ_l []
        (C.toList.map fun d => (⟨some d.shorter, some d.longer⟩ : LftOptConstraint))).constraints :=
      (Finset.mem_filter.mp hc).1
    rcases Finset.mem_union.mp hc' with h1 | h2
    · exact .inl h1
    · have h2' := (Finset.mem_filter.mp h2).1
      rw [List.mem_toFinset, List.mem_filterMap] at h2'
      obtain ⟨o, ho, hsome⟩ := h2'
      obtain ⟨d, hdC, rfl⟩ := List.mem_map.mp ho
      cases hsome
      exact .inr (Finset.mem_toList.mp hdC)
  have hle_inv : ∀ {a b}, LftLe Γ'_l a b → ∀ x, a = some x → x ∈ Γ_l.live →
      LftLe Γ_l (some x) b ∨
      ∃ c ∈ C, LftLe Γ_l (some x) (some c.shorter) ∧
        ∃ y, b = some y ∧ (LftLe Γ_l (some c.longer) (some y) ∨
          ∃ c' ∈ C, LftLe Γ_l (some c'.longer) (some y)) := by
    intro a b hle
    induction hle with
    | refl he => intro x hx _; subst hx; exact .inl (.reflOld he)
    | assum hc =>
        intro x hx _
        cases hx
        rcases hΓ'_constr _ hc with hc₁ | hc₂
        · exact .inl (.assum hc₁)
        · exact .inr ⟨_, hc₂, .refl, _, rfl, .inl .refl⟩
    | trans h₁ _ ih₁ ih₂ =>
        intro x hx hxl
        rcases ih₁ x hx hxl with h₁l | ⟨c, hcC, hxc, z, hm, htail⟩
        · obtain ⟨z, hm, hzl⟩ := h₁l.live_right x rfl hxl
          rcases ih₂ z hm hzl with h₂l | ⟨c, hcC, hzc, y, hb, htail⟩
          · rw [hm] at h₁l; exact .inl (.trans h₁l h₂l)
          · rw [hm] at h₁l; exact .inr ⟨c, hcC, .trans h₁l hzc, y, hb, htail⟩
        · have hzl : z ∈ Γ_l.live := by
            rcases htail with hcz | ⟨c', hc'C, hc'z⟩
            · exact hcz.live (hC_live c hcC).2
            · exact hc'z.live (hC_live c' hc'C).2
          rcases ih₂ z hm hzl with h₂l | ⟨c₂, hc₂C, -, y, hb, htail₂⟩
          · obtain ⟨y, hb, -⟩ := h₂l.live_right z rfl hzl
            rw [hb] at h₂l
            rcases htail with hcz | ⟨c', hc'C, hc'z⟩
            · exact .inr ⟨c, hcC, hxc, y, hb, .inl (.trans hcz h₂l)⟩
            · exact .inr ⟨c, hcC, hxc, y, hb, .inr ⟨c', hc'C, .trans hc'z h₂l⟩⟩
          · rcases htail₂ with hc₂y | ⟨c', hc'C, hc'y⟩
            · exact .inr ⟨c, hcC, hxc, y, hb, .inr ⟨c₂, hc₂C, hc₂y⟩⟩
            · exact .inr ⟨c, hcC, hxc, y, hb, .inr ⟨c', hc'C, hc'y⟩⟩
    | deadLe hd =>
        intro x hx hxl
        subst hx
        exact absurd (show x ∈ Γ'_l.live from hΓ'_live.symm ▸ hxl) (LftDead.not_live hd)
  intro x hxl y hybc hle
  rcases hle_inv hle x rfl hxl with hok | ⟨c, hcC, -, y', hy', htail⟩
  · exact hok
  · cases hy'
    rcases htail with hcy | ⟨c', hc'C, hc'y⟩
    · exact absurd hcy (hC_iso c hcC y hybc)
    · exact absurd hc'y (hC_iso c' hc'C y hybc)

theorem frozenElimPreserved_extendConstraints_isolated {Γ_bc Γ_l : LftCtx}
    {C : Finset LftConstraint}
    (hC_live : ∀ c ∈ C, c.shorter ∈ Γ_l.live ∧ c.longer ∈ Γ_l.live)
    (hC_iso : ∀ c ∈ C, ∀ y ∈ Γ_bc.live, ¬ LftLe Γ_l (some c.longer) (some y)) :
    LftCtx.FrozenElimPreserved Γ_bc Γ_l Γ_bc (Γ_l.extendConstraints C) := by
  intro F G hF _ h0 a ha β hβ hle
  have hal : a ∈ Γ_l.live := Γ_l.frozenLive (Finset.mem_sdiff.mp (hF ha)).1
  exact h0 a ha β hβ (extendConstraints_isolated_back hC_live hC_iso a hal β hβ hle)

theorem frozenElimPreserved_extend_up {Γ_bc Γ_l : LftCtx}
    {γs : List Lifetime} (hγ : ∀ γ ∈ γs, γ ∉ Γ_l.live)
    {U : Finset LftConstraint}
    (hU_sh : ∀ c ∈ U, c.shorter ∈ γs)
    (hU_lg : ∀ c ∈ U, c.longer ∈ Γ_l.live ∧ ∀ y ∈ Γ_bc.live, ¬ LftLe Γ_l (some c.longer) (some y)) :
    let Γ'_l := Γ_l.extend γs
      (U.toList.map fun c => (⟨some c.shorter, some c.longer⟩ : LftOptConstraint))
    LftCtx.FrozenElimPreserved Γ_bc Γ_l (Γ_bc.extend γs []) Γ'_l := by
  intro Γ'_l
  have hlive_ext : ∀ K : LftCtx, (K.extend γs []).live = K.live ∪ γs.toFinset := fun K => by
    rw [extend_nil_eq]
  have hfrz_ext : ∀ K : LftCtx, (K.extend γs []).frozen = K.frozen := fun K => by
    rw [extend_nil_eq]
  have hcon_ext : ∀ K : LftCtx, (K.extend γs []).constraints = K.constraints := fun K => by
    rw [extend_nil_eq]
  have hsplit : Γ'_l = (Γ_l.extend γs []).extendConstraints U := by
    have hpre : LftCtx.extendPre Γ_l γs
          (U.toList.map fun c => (⟨some c.shorter, some c.longer⟩ : LftOptConstraint)) =
        LftCtx.extendPre (Γ_l.extend γs []) []
          (U.toList.map fun c => (⟨some c.shorter, some c.longer⟩ : LftOptConstraint)) := by
      apply LftCtx.ext
      · simp only [LftCtx.extendPre, hlive_ext, List.toFinset_nil, Finset.union_empty]
      · simp only [LftCtx.extendPre, hfrz_ext]
      · simp only [LftCtx.extendPre, hcon_ext, hlive_ext, List.toFinset_nil, Finset.union_empty]
    change Γ_l.extend γs _ = (Γ_l.extend γs []).extend [] _
    rw [LftCtx.extend_eq_killSet, LftCtx.extend_eq_killSet]
    simp only [LftCtx.extendKilled, hpre]
  have hle_ext_inv : ∀ {a b}, LftLe (Γ_l.extend γs []) a b →
      ∀ x, a = some x → x ∈ Γ_l.live → LftLe Γ_l (some x) b ∧ ∀ y, b = some y → y ∈ Γ_l.live := by
    intro a b hle
    induction hle with
    | refl he =>
        intro x hx hxl
        subst hx
        exact ⟨.reflOld he, fun y hy => by rw [hy] at he; cases he; exact hxl⟩
    | assum hc =>
        intro x hx _
        cases hx
        rw [hcon_ext] at hc
        exact ⟨.assum hc, fun y hy => by cases hy; exact (Γ_l.liveValid _ hc).2⟩
    | trans h₁ _ ih₁ ih₂ =>
        intro x hx hxl
        obtain ⟨h₁l, -⟩ := ih₁ x hx hxl
        obtain ⟨z, hm, hzl⟩ := h₁l.live_right x rfl hxl
        obtain ⟨h₂l, h₂live⟩ := ih₂ z hm hzl
        rw [hm] at h₁l
        exact ⟨.trans h₁l h₂l, h₂live⟩
    | deadLe hd =>
        intro x hx hxl
        subst hx
        have hxl' : x ∈ (Γ_l.extend γs []).live := by
          rw [hlive_ext]; exact Finset.mem_union_left _ hxl
        exact absurd hxl' (LftDead.not_live hd)
  have hle_ext_of_live : ∀ {a b}, LftLe Γ_bc a b →
      ∀ x, a = some x → x ∈ Γ_bc.live → LftLe (Γ_bc.extend γs []) a b := by
    intro a b hle
    induction hle with
    | refl he => exact fun _ _ _ => .reflOld he
    | assum hc => exact fun _ _ _ => .assum (by rw [hcon_ext]; exact hc)
    | trans h₁ _ ih₁ ih₂ =>
        intro x hx hxl
        obtain ⟨y, hy, hyl⟩ := h₁.live_right x hx hxl
        exact .trans (ih₁ x hx hxl) (ih₂ y hy hyl)
    | deadLe hd =>
        intro x hx hxl
        subst hx
        exact absurd hxl (LftDead.not_live hd)
  have hU_live : ∀ c ∈ U, c.shorter ∈ (Γ_l.extend γs []).live ∧ c.longer ∈ (Γ_l.extend γs []).live :=
    fun c hc => ⟨by rw [hlive_ext]; exact Finset.mem_union_right _ (List.mem_toFinset.mpr (hU_sh c hc)),
      by rw [hlive_ext]; exact Finset.mem_union_left _ (hU_lg c hc).1⟩
  have hU_iso : ∀ c ∈ U, ∀ y ∈ (Γ_bc.extend γs []).live,
      ¬ LftLe (Γ_l.extend γs []) (some c.longer) (some y) := by
    intro c hc y hy hle
    obtain ⟨hlel, hyl⟩ := hle_ext_inv hle c.longer rfl (hU_lg c hc).1
    rw [hlive_ext, Finset.mem_union, List.mem_toFinset] at hy
    rcases hy with hybc | hyγ
    · exact (hU_lg c hc).2 y hybc hlel
    · exact hγ y hyγ (hyl y rfl)
  intro F G hF hG h0 a ha β hβ hle
  have hal : a ∈ Γ_l.live := Γ_l.frozenLive (Finset.mem_sdiff.mp (hF ha)).1
  have hle_mid : LftLe (Γ_l.extend γs []) (some a) (some β) :=
    extendConstraints_isolated_back hU_live hU_iso a
      (by rw [hlive_ext]; exact Finset.mem_union_left _ hal) β hβ (hsplit ▸ hle)
  obtain ⟨hle_l, hβl⟩ := hle_ext_inv hle_mid a rfl hal
  rw [hlive_ext, Finset.mem_union, List.mem_toFinset] at hβ
  rcases hβ with hβbc | hβγ
  · obtain ⟨δ, hδ, hδβ⟩ := h0 a ha β hβbc hle_l
    exact ⟨δ, hδ, hle_ext_of_live hδβ δ rfl (Γ_bc.frozenLive (hG hδ))⟩
  · exact absurd (hβl β rfl) (hγ β hβγ)

theorem frozenElimPreserved_freeze (Γ_bc Γ_l : LftCtx) :
    LftCtx.FrozenElimPreserved Γ_bc Γ_l Γ_bc.freeze Γ_l.freeze := by
  intro F G _ _ h0 a ha β hβ hle
  obtain ⟨δ, hδ, hδβ⟩ := h0 a ha β hβ (lftLe_freeze_iff.mp hle)
  exact ⟨δ, hδ, lftLe_freeze_iff.mpr hδβ⟩

theorem frozenElimPreserved_unfreezeTo (Γ_bc Γ_l : LftCtx) (F_bc F_l : Finset Lifetime) :
    LftCtx.FrozenElimPreserved Γ_bc Γ_l (Γ_bc.unfreezeTo F_bc) (Γ_l.unfreezeTo F_l) := by
  intro F G _ _ h0 a ha β hβ hle
  obtain ⟨δ, hδ, hδβ⟩ := h0 a ha β hβ (lftLe_unfreezeTo_iff.mp hle)
  exact ⟨δ, hδ, lftLe_unfreezeTo_iff.mpr hδβ⟩

theorem frozenElimPreserved_loop_widen {Γ_bc Γ_l Γ_bc_f : LftCtx}
    (h : ConservativeExt Γ_bc Γ_l) (hLe : Γ_bc.Le Γ_bc_f) :
    let hlive : Γ_bc_f.live ⊆ Γ_l.live := (le_live_eq hLe) ▸ h.live_sub
    LftCtx.FrozenElimPreserved Γ_bc Γ_l Γ_bc_f (Γ_l.loopWiden Γ_bc_f hlive) := by
  intro hlive
  have hlive_bc : Γ_bc.live = Γ_bc_f.live := le_live_eq hLe
  intro F G hF _ h0 a ha β hβ hle
  have hal : a ∈ Γ_l.live := Γ_l.frozenLive (Finset.mem_sdiff.mp (hF ha)).1
  have hβbc : β ∈ Γ_bc.live := hlive_bc.symm ▸ hβ
  rcases lftLe_loopWiden_cases h hLe hlive hle a rfl hal with
    hle_l | ⟨u, hu, v, hv, hau, huv, hvβ⟩
  · obtain ⟨δ, hδ, hδβ⟩ := h0 a ha β hβbc hle_l
    exact ⟨δ, hδ, hLe.2.2 δ β hδβ⟩
  · obtain ⟨δ, hδ, hδu⟩ := h0 a ha u hu hau
    have hvβ_bc : LftLe Γ_bc (some v) (some β) := (h.lftLe_iff_of_live hv hβbc).mpr hvβ
    exact ⟨δ, hδ, .trans (hLe.2.2 δ u hδu) (.trans huv (hLe.2.2 v β hvβ_bc))⟩

/-! ### Forward transfer of `PlaceProj`, `EvalOp`, and `EvalRv` -/

theorem placeProj_ty_forward {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l)
    {τ τ' : Ty} {P : List Proj} {k : Capa} {Pi : PathElems}
    (hp : Ty.PlaceProj Γ_bc τ P k τ' Pi)
    (hτ : ∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ τ.lifetimes)
    (hk : ∀ β, k = .deref β → β ∉ Γ_l.live \ Γ_bc.live) :
    Ty.PlaceProj Γ_l τ P k τ' Pi ∧ τ'.lifetimes ⊆ τ.lifetimes := by
  induction hp with
  | base hps hτeq hps' =>
      subst hτeq
      exact ⟨.baseOld hps rfl hps', Finset.Subset.refl _⟩
  | derefBox hv hps hps' _ ih =>
      subst hv
      obtain ⟨hp', hsub⟩ := ih (fun z hz hm => hτ z hz (by simpa [Ty.lifetimes] using hm)) hk
      exact ⟨.derefBox rfl hps hps' hp', by simpa [Ty.lifetimes] using hsub⟩
  | @derefMutBorrow _ τ_res α τ_p τ_c _ _ _ _ _ hv hps hps' hcap _ ih =>
      subst hv
      have hα : α ∉ Γ_l.live \ Γ_bc.live := fun hm =>
        hτ α hm (by simp [Ty.lifetimes, LftVar.freeLifetimes, LftVar.toFree?])
      have hsub_c : τ_c.lifetimes ⊆ (Ty.mutBorrow (some α) τ_p τ_c).lifetimes := fun x hx => by
        simp [Ty.lifetimes, hx]
      obtain ⟨hp', hsub⟩ := ih (fun z hz hm => hτ z hz (hsub_c hm)) hk
      refine ⟨.derefMutBorrowOld rfl hps hps' ?_ hp', hsub.trans hsub_c⟩
      rcases hcap with hc | hc | hc | ⟨β, rfl, hle⟩
      · exact .inl hc
      · exact .inr (.inl hc)
      · exact .inr (.inr (.inl hc))
      · exact .inr (.inr (.inr ⟨β, rfl, (h.le_iff β α (hk β rfl) hα).mp hle⟩))
  | @derefShrBorrow _ τ_res τ₀ α _ _ _ _ _ hv hps hps' hcap _ ih =>
      subst hv
      have hα : α ∉ Γ_l.live \ Γ_bc.live := fun hm =>
        hτ α hm (by simp [Ty.lifetimes, LftVar.freeLifetimes, LftVar.toFree?])
      have hsub_t : τ₀.lifetimes ⊆ (Ty.shrBorrow (some α) τ₀).lifetimes := fun x hx => by
        simp [Ty.lifetimes, hx]
      obtain ⟨hp', hsub⟩ := ih (fun z hz hm => hτ z hz (hsub_t hm)) hk
      refine ⟨.derefShrBorrowOld rfl hps hps' ?_ hp', hsub.trans hsub_t⟩
      rcases hcap with hc | ⟨β, rfl, hle⟩
      · exact .inl hc
      · exact .inr ⟨β, rfl, (h.le_iff β α (hk β rfl) hα).mp hle⟩
  | @enterMutLoan _ τ_res τ₀ α _ _ _ _ _ hv hd hps hps' _ ih =>
      subst hv
      have hsub_t : τ₀.lifetimes ⊆ (Ty.mutLoan α τ₀).lifetimes := fun x hx => by
        simp [Ty.lifetimes, hx]
      obtain ⟨hp', hsub⟩ := ih (fun z hz hm => hτ z hz (hsub_t hm)) hk
      have hd' : LftDead Γ_l α := by
        cases α with
        | none => exact .emptyDead rfl
        | some a =>
            refine .dead rfl fun hal => ?_
            have habc : a ∉ Γ_bc.live := LftDead.not_live hd
            exact hτ a (Finset.mem_sdiff.mpr ⟨hal, habc⟩)
              (by simp [Ty.lifetimes, LftVar.freeLifetimes, LftVar.toFree?])
      exact ⟨.enterMutLoanOld rfl hd' hps hps' hp', hsub.trans hsub_t⟩
  | @enterShrLoan _ τ_res τ₀ α _ _ _ _ _ hv hne hps hps' _ ih =>
      subst hv
      have hsub_t : τ₀.lifetimes ⊆ (Ty.shrLoan α τ₀).lifetimes := fun x hx => by
        simp [Ty.lifetimes, hx]
      obtain ⟨hp', hsub⟩ := ih (fun z hz hm => hτ z hz (hsub_t hm)) hk
      exact ⟨.enterShrLoanOld rfl hne hps hps' hp', hsub.trans hsub_t⟩
  | @enterResLoan _ τ_res τ_p τ_c τ_f α β _ _ _ _ _ hv hlive hcap hps hps' _ ih =>
      subst hv
      have hsub_c : τ_c.lifetimes ⊆ (Ty.resLoan α τ_p τ_c β τ_f).lifetimes := fun x hx => by
        simp [Ty.lifetimes, hx]
      obtain ⟨hp', hsub⟩ := ih (fun z hz hm => hτ z hz (hsub_c hm)) hk
      cases α with
      | none => exact hlive.elim
      | some a =>
          have ha_bc : a ∈ Γ_bc.live := hlive
          refine ⟨.enterResLoanOld rfl (h.live_sub ha_bc) ?_ hps hps' hp', hsub.trans hsub_c⟩
          rcases hcap with hc | hc | hc | ⟨γ, rfl, hle⟩
          · exact .inl hc
          · exact .inr (.inl hc)
          · exact .inr (.inr (.inl hc))
          · exact .inr (.inr (.inr ⟨γ, rfl, (h.le_iff γ a (hk γ rfl) (not_mem_diff_of_live ha_bc)).mp hle⟩))
  | @fieldTuple _ τ_i τ_res τs i _ _ _ _ _ hv hget hps hps' _ ih =>
      subst hv
      have hsub_i : τ_i.lifetimes ⊆ (Ty.tuple τs).lifetimes := fun x hx => by
        simp only [Ty.lifetimes, mem_foldl_union]
        exact .inr ⟨_, List.mem_of_getElem? hget, hx⟩
      obtain ⟨hp', hsub⟩ := ih (fun z hz hm => hτ z hz (hsub_i hm)) hk
      exact ⟨.fieldTupleOld rfl hget hps hps' hp', hsub.trans hsub_i⟩
  | @fieldCons _ τ_res υ_f T n τs υs f _ _ _ _ _ hv hget hps hps' _ ih =>
      subst hv
      have hsub_f : υ_f.lifetimes ⊆ (Ty.cons T n τs υs).lifetimes := fun x hx => by
        simp only [Ty.lifetimes, mem_foldl_union]
        exact .inr ⟨_, List.mem_of_getElem? hget, hx⟩
      obtain ⟨hp', hsub⟩ := ih (fun z hz hm => hτ z hz (hsub_f hm)) hk
      exact ⟨.fieldConsOld rfl hget hps hps' hp', hsub.trans hsub_f⟩

theorem placeProj_env_forward {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l)
    {Ω : Env} {p : Place} {k : Capa} {τ' : Ty} {π : Path}
    (hp : Env.PlaceProj Γ_bc Ω p k τ' π)
    (hΩ : ∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ Ω.lifetimes)
    (hk : ∀ β, k = .deref β → β ∉ Γ_l.live \ Γ_bc.live) :
    Env.PlaceProj Γ_l Ω p k τ' π ∧ τ'.lifetimes ⊆ Ω.lifetimes := by
  obtain ⟨hp', hπ, hpos, hlook, hty⟩ := hp
  obtain ⟨⟨x₀, τ₀⟩, hget, rfl⟩ := Option.map_eq_some_iff.mp hlook
  have hτ_sub : τ₀.lifetimes ⊆ Ω.lifetimes := fun a ha =>
    Env.mem_lifetimes_iff.mpr ⟨(x₀, τ₀), List.mem_of_getElem? hget, ha⟩
  obtain ⟨hty', hsub⟩ := h.placeProj_ty_forward hty (fun z hz hm => hΩ z hz (hτ_sub hm)) hk
  exact ⟨.base hp' hπ hpos (by simp [Env.lookup, hget]) hty', hsub.trans hτ_sub⟩

private theorem ty_write_lifetimes_subset {τ τ_n out : Ty} {Pi : PathElems}
    (hw : Ty.Write τ Pi τ_n out) : out.lifetimes ⊆ τ.lifetimes ∪ τ_n.lifetimes := by
  induction hw with
  | empty _ hout => subst hout; exact Finset.subset_union_right
  | derefBox hv _ hout _ ih =>
      subst hv hout
      simpa [Ty.lifetimes] using ih
  | mutBorrow hv _ hout _ ih =>
      subst hv hout
      intro x hx
      simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (h1 | h2) | h3
      · exact .inl (.inl (.inl h1))
      · exact .inl (.inl (.inr h2))
      · rcases Finset.mem_union.mp (ih h3) with h' | h'
        · exact .inl (.inr h')
        · exact .inr h'
  | shrBorrow hv _ hout _ ih =>
      subst hv hout
      intro x hx
      simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with h1 | h2
      · exact .inl (.inl h1)
      · rcases Finset.mem_union.mp (ih h2) with h' | h'
        · exact .inl (.inr h')
        · exact .inr h'
  | mutLoan hv _ hout _ ih =>
      subst hv hout
      intro x hx
      simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with h1 | h2
      · exact .inl (.inl h1)
      · rcases Finset.mem_union.mp (ih h2) with h' | h'
        · exact .inl (.inr h')
        · exact .inr h'
  | shrLoan hv _ hout _ ih =>
      subst hv hout
      intro x hx
      simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with h1 | h2
      · exact .inl (.inl h1)
      · rcases Finset.mem_union.mp (ih h2) with h' | h'
        · exact .inl (.inr h')
        · exact .inr h'
  | resLoan hv _ hout _ ih =>
      subst hv hout
      intro x hx
      simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (((h1 | h2) | h3) | h4) | h5
      · exact .inl (.inl (.inl (.inl (.inl h1))))
      · exact .inl (.inl (.inl (.inl (.inr h2))))
      · rcases Finset.mem_union.mp (ih h3) with h' | h'
        · exact .inl (.inl (.inl (.inr h')))
        · exact .inr h'
      · exact .inl (.inl (.inr h4))
      · exact .inl (.inr h5)
  | fieldTuple hv hget _ hout _ ih =>
      subst hv hout
      intro x hx
      simp only [Ty.lifetimes, mem_foldl_union, Finset.notMem_empty, false_or] at hx
      obtain ⟨τ', hτ', hx'⟩ := hx
      rcases List.mem_or_eq_of_mem_set hτ' with hmem | rfl
      · exact Finset.mem_union_left _ (by
          simp only [Ty.lifetimes, mem_foldl_union]; exact .inr ⟨τ', hmem, hx'⟩)
      · rcases Finset.mem_union.mp (ih hx') with h' | h'
        · exact Finset.mem_union_left _ (by
            simp only [Ty.lifetimes, mem_foldl_union]
            exact .inr ⟨_, List.mem_of_getElem? hget, h'⟩)
        · exact Finset.mem_union_right _ h'
  | fieldCons hv hget _ hout _ ih =>
      subst hv hout
      intro x hx
      simp only [Ty.lifetimes, mem_foldl_union, Finset.notMem_empty, false_or] at hx
      obtain ⟨τ', hτ', hx'⟩ := hx
      rcases List.mem_or_eq_of_mem_set hτ' with hmem | rfl
      · exact Finset.mem_union_left _ (by
          simp only [Ty.lifetimes, mem_foldl_union]; exact .inr ⟨τ', hmem, hx'⟩)
      · rcases Finset.mem_union.mp (ih hx') with h' | h'
        · exact Finset.mem_union_left _ (by
            simp only [Ty.lifetimes, mem_foldl_union]
            exact .inr ⟨_, List.mem_of_getElem? hget, h'⟩)
        · exact Finset.mem_union_right _ h'

private theorem env_write_lifetimes_subset {Ω Ω' : Env} {π : Path} {τ_n : Ty}
    (hw : Env.Write Ω π τ_n Ω') : Ω'.lifetimes ⊆ Ω.lifetimes ∪ τ_n.lifetimes := by
  obtain ⟨hπ, rfl, hlook, hty⟩ := hw
  subst hπ
  obtain ⟨⟨x₀, τ₀⟩, hget, rfl⟩ := Option.map_eq_some_iff.mp hlook
  intro a ha
  obtain ⟨p, hp, hap⟩ := Env.mem_lifetimes_iff.mp ha
  unfold Env.update at hp
  simp only [hget] at hp
  rcases List.mem_or_eq_of_mem_set hp with hmem | rfl
  · exact Finset.mem_union_left _ (Env.mem_lifetimes_iff.mpr ⟨p, hmem, hap⟩)
  · rcases Finset.mem_union.mp (ty_write_lifetimes_subset hty hap) with h' | h'
    · exact Finset.mem_union_left _
        (Env.mem_lifetimes_iff.mpr ⟨(x₀, τ₀), List.mem_of_getElem? hget, h'⟩)
    · exact Finset.mem_union_right _ h'

theorem evalOp_forward {D : DeclCtx} {Δ : TyVarCtx} {Γ_bc Γ_l : LftCtx}
    (h : ConservativeExt Γ_bc Γ_l) {Ω Ω' : Env} {op : Operand} {τ : Ty}
    (hop : EvalOp D Δ Γ_bc Ω op τ Ω')
    (hΩ : ∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ Ω.lifetimes) :
    EvalOp D Δ Γ_l Ω op τ Ω' ∧ Ω'.lifetimes ⊆ Ω.lifetimes := by
  induction hop with
  | move hop' hacc hmov hw =>
      obtain ⟨hacc', -⟩ := h.placeProj_env_forward hacc hΩ (fun _ hc => by cases hc)
      have hsub := env_write_lifetimes_subset hw
      simp only [Ty.lifetimes, Finset.union_empty] at hsub
      exact ⟨.move hop' hacc' hmov hw, hsub⟩
  | copy hop' hacc hcopy =>
      obtain ⟨hacc', -⟩ := h.placeProj_env_forward hacc hΩ (fun _ hc => by cases hc)
      exact ⟨.copy hop' hacc' hcopy, Finset.Subset.refl _⟩
  | literal hop' hτ => exact ⟨.literal hop' hτ, Finset.Subset.refl _⟩
  | literalValue hop' hτ => exact ⟨.literalValue hop' hτ, Finset.Subset.refl _⟩
  | @tuple Ω_t op_t τ_t Ω'_t n ops τs Ωs hop' hτ hops hτs hΩs h0 hlast _ ih =>
      have hsub_i : ∀ i (hi : i < Ωs.length), Ωs[i].lifetimes ⊆ Ω_t.lifetimes := by
        intro i
        induction i with
        | zero => intro _; rw [h0]
        | succ i ihi =>
            intro hi
            have hprev := ihi (by omega)
            have hstep := (ih i (by omega) (fun z hz hm => hΩ z hz (hprev hm))).2
            exact hstep.trans hprev
      refine ⟨.tuple hop' hτ hops hτs hΩs h0 hlast
        (fun i hi => (ih i hi (fun z hz hm => hΩ z hz (hsub_i i (by omega) hm))).1), ?_⟩
      rw [← hlast]
      exact hsub_i n (by omega)
  | @cons Ω_c op_c τ_c Ω'_c T n m τs ops υs Ωs T_d σ hop' hτ hdecl hn hlτ hwτ hm hops hυs hΩs
      h0 hlast _ hσ hcompat ih =>
      have hsub_i : ∀ i (hi : i < Ωs.length), Ωs[i].lifetimes ⊆ Ω_c.lifetimes := by
        intro i
        induction i with
        | zero => intro _; rw [h0]
        | succ i ihi =>
            intro hi
            have hprev := ihi (by omega)
            have hstep := (ih i (by omega) (fun z hz hm => hΩ z hz (hprev hm))).2
            exact hstep.trans hprev
      refine ⟨.cons hop' hτ hdecl hn hlτ hwτ hm hops hυs hΩs h0 hlast
        (fun i hi => (ih i hi (fun z hz hm => hΩ z hz (hsub_i i (by omega) hm))).1) hσ hcompat, ?_⟩
      rw [← hlast]
      exact hsub_i m (by omega)

theorem evalRv_forward_nonFnPtr {D : DeclCtx} {Δ : TyVarCtx} {Γ_bc Γ_l : LftCtx}
    (h : ConservativeExt Γ_bc Γ_l) {Ω Ω' : Env} {rv : Rvalue} {τ : Ty}
    (hrv : EvalRv D Δ Γ_bc Ω rv τ Ω')
    (hnon : ∀ f n αs τs, rv ≠ .fnPtr f n αs τs)
    (hΩ : ∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ Ω.lifetimes) :
    EvalRv D Δ Γ_l Ω rv τ Ω' := by
  cases hrv with
  | op hrv' hop => exact .op hrv' (h.evalOp_forward hop hΩ).1
  | mutBorrow hrv' hacc hcompat hvp hβ hge hw hτ =>
      obtain ⟨hacc', -⟩ := h.placeProj_env_forward hacc hΩ (fun _ hc => by cases hc)
      exact .mutBorrow hrv' hacc' hcompat (h.validLifetimes_ty hvp) (h.live_sub hβ)
        (h.lftLe_of_live hβ hge) hw hτ
  | shrBorrowFresh hrv' hacc hβ hge hv hw hτ =>
      obtain ⟨hacc', -⟩ := h.placeProj_env_forward hacc hΩ (fun _ hc => by cases hc)
      exact .shrBorrowFresh hrv' hacc' (h.live_sub hβ) (h.lftLe_of_live hβ hge)
        (h.validLifetimes_ty hv) hw hτ
  | @shrBorrowBorrow τ_rv p τ_l τ₀ π π' P α β hrv' hacc hβ hge hproj hv hτ =>
      obtain ⟨hacc', hsub⟩ := h.placeProj_env_forward hacc hΩ (fun _ hc => by cases hc)
      have hτl : ∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ τ_l.lifetimes := fun z hz hm =>
        hΩ z hz (hsub (by simp [Ty.lifetimes, hm]))
      obtain ⟨hproj', -⟩ := h.placeProj_ty_forward hproj hτl
        (fun γ hγ => by cases hγ; exact not_mem_diff_of_live hβ)
      exact .shrBorrowBorrow hrv' hacc' (h.live_sub hβ) (h.lftLe_of_live hβ hge)
        hproj' (h.validLifetimes_ty hv) hτ
  | @shrBorrowLoan τ_rv p τ_l τ₀ π π' P α β hrv' hacc hβ hge hproj hv hτ =>
      obtain ⟨hacc', hsub⟩ := h.placeProj_env_forward hacc hΩ (fun _ hc => by cases hc)
      have hτl : ∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ τ_l.lifetimes := fun z hz hm =>
        hΩ z hz (hsub (by simp [Ty.lifetimes, hm]))
      obtain ⟨hproj', -⟩ := h.placeProj_ty_forward hproj hτl
        (fun γ hγ => by cases hγ; exact not_mem_diff_of_live hβ)
      exact .shrBorrowLoan hrv' hacc' (h.live_sub hβ) (h.lftLe_of_live hβ hge)
        hproj' (h.validLifetimes_ty hv) hτ
  | resBorrow hrv' hacc hα hle hcp hcf hvp hvf hw hτ =>
      obtain ⟨hacc', -⟩ := h.placeProj_env_forward hacc hΩ (fun _ hc => by cases hc)
      exact .resBorrow hrv' hacc' (h.live_sub hα) (h.lftLe_of_live hα hle)
        hcp hcf (h.validLifetimes_ty hvp) (h.validLifetimes_ty hvf) hw hτ
  | fnPtr hrv' => exact absurd hrv' (hnon _ _ _ _)
  | boolNot hrv' hop hτ => exact .boolNot hrv' (h.evalOp_forward hop hΩ).1 hτ
  | binOpArith hrv' hop₁ hop₂ hτ =>
      obtain ⟨hop₁', hsub₁⟩ := h.evalOp_forward hop₁ hΩ
      exact .binOpArith hrv' hop₁' (h.evalOp_forward hop₂ fun z hz hm => hΩ z hz (hsub₁ hm)).1 hτ
  | binOpCmp hrv' hop₁ hop₂ hτ =>
      obtain ⟨hop₁', hsub₁⟩ := h.evalOp_forward hop₁ hΩ
      exact .binOpCmp hrv' hop₁' (h.evalOp_forward hop₂ fun z hz hm => hΩ z hz (hsub₁ hm)).1 hτ
  | binOpBoolCmp hrv' hop₁ hop₂ hτ =>
      obtain ⟨hop₁', hsub₁⟩ := h.evalOp_forward hop₁ hΩ
      exact .binOpBoolCmp hrv' hop₁' (h.evalOp_forward hop₂ fun z hz hm => hΩ z hz (hsub₁ hm)).1 hτ
  | intNot hrv' hop hτ => exact .intNot hrv' (h.evalOp_forward hop hΩ).1 hτ
  | intNeg hrv' hop hs hτ => exact .intNeg hrv' (h.evalOp_forward hop hΩ).1 hs hτ
  | binOpBit hrv' hop₁ hop₂ hτ =>
      obtain ⟨hop₁', hsub₁⟩ := h.evalOp_forward hop₁ hΩ
      exact .binOpBit hrv' hop₁' (h.evalOp_forward hop₂ fun z hz hm => hΩ z hz (hsub₁ hm)).1 hτ
  | binOpBoolBit hrv' hop₁ hop₂ hτ =>
      obtain ⟨hop₁', hsub₁⟩ := h.evalOp_forward hop₁ hΩ
      exact .binOpBoolBit hrv' hop₁' (h.evalOp_forward hop₂ fun z hz hm => hΩ z hz (hsub₁ hm)).1 hτ
  | binOpShift hrv' hop₁ hop₂ hτ =>
      obtain ⟨hop₁', hsub₁⟩ := h.evalOp_forward hop₁ hΩ
      exact .binOpShift hrv' hop₁' (h.evalOp_forward hop₂ fun z hz hm => hΩ z hz (hsub₁ hm)).1 hτ
  | intCast hrv' hop hτ => exact .intCast hrv' (h.evalOp_forward hop hΩ).1 hτ
  | boolCast hrv' hop hτ => exact .boolCast hrv' (h.evalOp_forward hop hΩ).1 hτ
  | new hrv' hop hτ => exact .new hrv' (h.evalOp_forward hop hΩ).1 hτ

private theorem extend_live_constraints {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l)
    {βs : List Lifetime} (hβ : ∀ β ∈ βs, β ∉ Γ_l.live)
    {C_o : List LftOptConstraint}
    (hC : ∀ c ∈ C_o, ∃ x y, c = ⟨some x, some y⟩ ∧
      x ∈ (Γ_bc.extend βs []).live ∧ y ∈ (Γ_bc.extend βs []).live) :
    ConservativeExt (Γ_bc.extend βs C_o) (Γ_l.extend βs C_o) := by
  have h1 : ConservativeExt (Γ_bc.extend βs []) (Γ_l.extend βs []) := h.addLives hβ
  have hlive_ext : ∀ K : LftCtx, (K.extend βs []).live = K.live ∪ βs.toFinset := fun K => by
    rw [extend_nil_eq]
  have hfrz_ext : ∀ K : LftCtx, (K.extend βs []).frozen = K.frozen := fun K => by
    rw [extend_nil_eq]
  have hcon_ext : ∀ K : LftCtx, (K.extend βs []).constraints = K.constraints := fun K => by
    rw [extend_nil_eq]
  have h_eq : ∀ K : LftCtx, (∀ c ∈ C_o, ∃ x y, c = ⟨some x, some y⟩ ∧
      x ∈ (K.extend βs []).live ∧ y ∈ (K.extend βs []).live) →
      K.extend βs C_o = C_o.foldl (fun Θ c =>
        match c with
        | ⟨some x, some y⟩ =>
            if hx : x ∈ Θ.live then
              if hy : y ∈ Θ.live then Θ.addConstraint ⟨x, y⟩ hx hy else Θ
            else Θ
        | _ => Θ) (K.extend βs []) := by
    intro K hCK
    have hfold_live : ∀ (L : List LftOptConstraint) (Θ : LftCtx),
        (L.foldl (fun Θ c =>
          match c with
          | ⟨some x, some y⟩ =>
              if hx : x ∈ Θ.live then
                if hy : y ∈ Θ.live then Θ.addConstraint ⟨x, y⟩ hx hy else Θ
              else Θ
          | _ => Θ) Θ).live = Θ.live := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons c L ih =>
          intro Θ
          simp only [List.foldl_cons, ih]
          rcases c with ⟨_ | x, _ | y⟩
          · rfl
          · rfl
          · rfl
          · by_cases hx : x ∈ Θ.live
            · by_cases hy : y ∈ Θ.live
              · simp [LftCtx.addConstraint, hx, hy]
              · simp [hx, hy]
            · simp [hx]
    have hfold_frz : ∀ (L : List LftOptConstraint) (Θ : LftCtx),
        (L.foldl (fun Θ c =>
          match c with
          | ⟨some x, some y⟩ =>
              if hx : x ∈ Θ.live then
                if hy : y ∈ Θ.live then Θ.addConstraint ⟨x, y⟩ hx hy else Θ
              else Θ
          | _ => Θ) Θ).frozen = Θ.frozen := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons c L ih =>
          intro Θ
          simp only [List.foldl_cons, ih]
          rcases c with ⟨_ | x, _ | y⟩
          · rfl
          · rfl
          · rfl
          · by_cases hx : x ∈ Θ.live
            · by_cases hy : y ∈ Θ.live
              · simp [LftCtx.addConstraint, hx, hy]
              · simp [hx, hy]
            · simp [hx]
    have hfold_con : ∀ (L : List LftOptConstraint) (Θ : LftCtx),
        (∀ c ∈ L, ∃ x y, c = ⟨some x, some y⟩ ∧ x ∈ Θ.live ∧ y ∈ Θ.live) →
        ∀ d, d ∈ (L.foldl (fun Θ c =>
          match c with
          | ⟨some x, some y⟩ =>
              if hx : x ∈ Θ.live then
                if hy : y ∈ Θ.live then Θ.addConstraint ⟨x, y⟩ hx hy else Θ
              else Θ
          | _ => Θ) Θ).constraints ↔
          d ∈ Θ.constraints ∨ (⟨some d.shorter, some d.longer⟩ : LftOptConstraint) ∈ L := by
      intro L
      induction L with
      | nil => intro _ _ _; simp
      | cons c L ih =>
          intro Θ hCL d
          obtain ⟨x, y, rfl, hx, hy⟩ := hCL c (List.mem_cons_self ..)
          simp only [List.foldl_cons, dif_pos hx, dif_pos hy]
          rw [ih (Θ.addConstraint ⟨x, y⟩ hx hy) (fun c' hc' => hCL c' (List.mem_cons_of_mem _ hc')) d]
          simp only [LftCtx.addConstraint, Finset.mem_insert, List.mem_cons]
          constructor
          · rintro ((rfl | hΘ) | hL)
            · exact .inr (.inl rfl)
            · exact .inl hΘ
            · exact .inr (.inr hL)
          · rintro (hΘ | hhead | hL)
            · exact .inl (.inr hΘ)
            · cases d
              simp only [LftOptConstraint.mk.injEq, Option.some.injEq] at hhead
              exact .inl (.inl (by rw [hhead.1, hhead.2]))
            · exact .inr hL
    have hk_empty : K.extendKilled βs C_o = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
      obtain ⟨-, c, hc, -, hd⟩ := Finset.mem_filter.mp ha
      obtain ⟨_, y, rfl, -, hy⟩ := hCK c hc
      rw [hlive_ext] at hy
      exact LftDead.not_live hd hy
    rw [LftCtx.extend_eq_killSet, hk_empty]
    apply LftCtx.ext
    · rw [hfold_live, hlive_ext]
      ext x
      simp [LftCtx.kill, LftCtx.extendPre]
    · rw [hfold_frz, hfrz_ext]
      ext x
      simp [LftCtx.kill, LftCtx.extendPre]
    · ext d
      rw [hfold_con C_o (K.extend βs []) hCK d, hcon_ext]
      simp only [LftCtx.kill, Finset.mem_filter, Finset.notMem_empty, false_and, exists_false,
        not_false_eq_true, and_true, LftCtx.extendPre, Finset.mem_union, List.mem_toFinset,
        List.mem_filterMap]
      constructor
      · rintro (hK | ⟨⟨c, hc, hsome⟩, -⟩)
        · exact .inl hK
        · obtain ⟨x, y, rfl, -, -⟩ := hCK c hc
          cases hsome
          exact .inr hc
      · rintro (hK | hC')
        · exact .inl hK
        · obtain ⟨x, y, hxy, hx, hy⟩ := hCK ⟨some d.shorter, some d.longer⟩ hC'
          simp only [LftOptConstraint.mk.injEq, Option.some.injEq] at hxy
          rw [hlive_ext, Finset.mem_union, List.mem_toFinset] at hx hy
          exact .inr ⟨⟨⟨some d.shorter, some d.longer⟩, hC', rfl⟩,
            by rw [hxy.1]; exact hx, by rw [hxy.2]; exact hy⟩
  have hC_l : ∀ c ∈ C_o, ∃ x y, c = ⟨some x, some y⟩ ∧
      x ∈ (Γ_l.extend βs []).live ∧ y ∈ (Γ_l.extend βs []).live := fun c hc => by
    obtain ⟨x, y, rfl, hx, hy⟩ := hC c hc
    exact ⟨x, y, rfl, h1.live_sub hx, h1.live_sub hy⟩
  rw [h_eq Γ_bc hC, h_eq Γ_l hC_l]
  suffices key : ∀ (L : List LftOptConstraint) (Θ_bc Θ_l : LftCtx),
      ConservativeExt Θ_bc Θ_l →
      (∀ c ∈ L, ∃ x y, c = ⟨some x, some y⟩ ∧ x ∈ Θ_bc.live ∧ y ∈ Θ_bc.live) →
      ConservativeExt
        (L.foldl (fun Θ c =>
          match c with
          | ⟨some x, some y⟩ =>
              if hx : x ∈ Θ.live then
                if hy : y ∈ Θ.live then Θ.addConstraint ⟨x, y⟩ hx hy else Θ
              else Θ
          | _ => Θ) Θ_bc)
        (L.foldl (fun Θ c =>
          match c with
          | ⟨some x, some y⟩ =>
              if hx : x ∈ Θ.live then
                if hy : y ∈ Θ.live then Θ.addConstraint ⟨x, y⟩ hx hy else Θ
              else Θ
          | _ => Θ) Θ_l) from
    key C_o (Γ_bc.extend βs []) (Γ_l.extend βs []) h1 hC
  intro L
  induction L with
  | nil => intro _ _ hΘ _; exact hΘ
  | cons c L ih =>
      intro Θ_bc Θ_l hΘ hCL
      obtain ⟨x, y, rfl, hx, hy⟩ := hCL c (List.mem_cons_self ..)
      simp only [List.foldl_cons, dif_pos hx, dif_pos hy, dif_pos (hΘ.live_sub hx),
        dif_pos (hΘ.live_sub hy)]
      exact ih (Θ_bc.addConstraint ⟨x, y⟩ hx hy)
        (Θ_l.addConstraint ⟨x, y⟩ (hΘ.live_sub hx) (hΘ.live_sub hy))
        (hΘ.addConstraint hx hy) (fun c' hc' => hCL c' (List.mem_cons_of_mem _ hc'))

theorem evalRv_forward {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ_bc Γ_l : LftCtx} (h : ConservativeExt Γ_bc Γ_l) {Ω Ω' : Env} {rv : Rvalue} {τ : Ty}
    (hrv : EvalRv D Δ Γ_bc Ω rv τ Ω')
    (hΩ : ∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ Ω.lifetimes) :
    ∃ τ', EvalRv D Δ Γ_l Ω rv τ' Ω' ∧ Ty.LayoutEquivalent D τ' τ ∧
      ((∀ f n αs τs, rv ≠ .fnPtr f n αs τs) → τ' = τ) := by
  by_cases hfn : ∃ f n αs τs, rv = .fnPtr f n αs τs
  · obtain ⟨f, n, αs, τs, rfl⟩ := hfn
    cases hrv with
    | fnPtr hrv' hf hlα hlτ hfresh hsig hshape hα_live hCopen hΓ' hτ_live hτ_wf hmove hcopy hforg
        hsym =>
        rename_i Γ' f₀ f_d n₀ αs₀ τs₀ βs C C_o τs' τ'
        injection hrv' with hf0 hn0 hα0 hτ0
        subst hf0 hn0 hα0 hτ0
        have hfdecl := hD.funDecl hf
        have hsigeq : τ = f_d.sig βs (LftVar.openFreeList (βs.map some) αs) τs :=
          hsig.trans (hf.fnSig_eq _ _ _)
        obtain ⟨βs₁, ρ, hfr₁, hmap, hfix, -, hfixOut⟩ :=
          Fresh.exists_swap (Y := Γ_l.lifetimes ∪ LftVar.lifetimesOf αs ∪ Tys.lifetimes τs ∪
            Tys.fullLifetimes τs ∪ τ.fullLifetimes ∪ βs.toFinset) hfresh
        have hfixΓ : ∀ x ∈ Γ_bc.lifetimes, ρ x = x := fun x hx =>
          hfix x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
        have hfixα : ∀ x ∈ LftVar.lifetimesOf αs, ρ x = x := fun x hx =>
          hfix x (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
        have hfixτs : ∀ x ∈ Tys.lifetimes τs, ρ x = x := fun x hx =>
          hfix x (Finset.mem_union_right _ hx)
        have hβ₁_l : ∀ x ∈ βs₁, x ∉ Γ_l.live := fun x hx hl =>
          hfr₁.not_mem hx (by simp [LftCtx.lifetimes, hl])
        have hβ₁βs : ∀ x ∈ βs₁, x ∉ βs := fun x hx hm => hfr₁.not_mem hx (by simp [hm])
        have hβ₁τs : ∀ x ∈ βs₁, x ∉ Tys.fullLifetimes τs := fun x hx hm =>
          hfr₁.not_mem hx (by simp [hm])
        have hβ₁fn : ∀ x ∈ βs₁, x ∉ τ.fullLifetimes := fun x hx hm =>
          hfr₁.not_mem hx (by simp [hm])
        have hβsig : ∀ x ∈ βs, x ∉ τ.fullLifetimes := fun x hx => by
          rw [hsigeq]
          exact FunDecl.not_mem_fullLifetimes_sig f_d βs _ τs (.inl hx)
        have hfixFn : ∀ x ∈ τ.fullLifetimes, ρ x = x := fun x hx =>
          hfixOut x (fun hm => hβsig x hm hx) (fun hm => hβ₁fn x hm hx)
        have hopen_elem : ∀ α ∈ αs, (LftVar.openFree (βs.map some) α).map ρ =
            LftVar.openFree (βs₁.map some) α := by
          intro α hαm
          cases α with
          | free a =>
              have ha : a ∈ LftVar.lifetimesOf αs := by
                simp only [LftVar.lifetimesOf, List.mem_toFinset, List.mem_filterMap]
                exact ⟨.free a, hαm, rfl⟩
              simp [LftVar.openFree, LftVar.open, LftVar.toFree?, hfixα a ha]
          | bound d =>
              cases d with
              | mk depth idx =>
                  simp only [LftVar.openFree, LftVar.open, ← hmap]
                  split
                  · simp only [List.getElem?_map]
                    cases hget : βs[idx]? with
                    | none => rfl
                    | some b => rfl
                  · rfl
        have hlist : (LftVar.openFreeList (βs.map some) αs).map (Option.map ρ) =
            LftVar.openFreeList (βs₁.map some) αs := by
          simp only [LftVar.openFreeList, List.map_map]
          exact List.map_congr_left fun α hαm => hopen_elem α hαm
        have hα_live_bc₁ : ∀ i (hi : i < αs.length),
            LftLiveOpt (Γ_bc.addLives βs₁) (LftVar.openFree (βs₁.map some) αs[i]) := by
          intro i hi
          have hl := hα_live i hi
          rw [← hopen_elem αs[i] (List.getElem_mem hi)]
          cases ho : LftVar.openFree (βs.map some) αs[i] with
          | none => rw [ho] at hl; exact hl.elim
          | some y =>
              rw [ho] at hl
              simp only [Option.map_some]
              rcases LftLive.addLives_iff.mp hl with hy | hy
              · rw [hfixΓ y (Finset.mem_union_left _ hy)]
                exact LftLive.addLives_iff.mpr (.inl hy)
              · exact LftLive.addLives_iff.mpr (.inr (hmap ▸ List.mem_map_of_mem hy))
        have hα_live_l₁ : ∀ i (hi : i < αs.length),
            LftLiveOpt (Γ_l.addLives βs₁) (LftVar.openFree (βs₁.map some) αs[i]) := by
          intro i hi
          have hl := hα_live_bc₁ i hi
          cases ho : LftVar.openFree (βs₁.map some) αs[i] with
          | none => rw [ho] at hl; exact hl.elim
          | some y =>
              rw [ho] at hl
              exact LftLive.addLives_iff.mpr
                ((LftLive.addLives_iff.mp hl).imp (fun hy => h.live_sub hy) id)
        have hκnot : ∀ x ∈ βs₁, some x ∉ LftVar.openFreeList (βs.map some) αs := by
          intro x hx hm
          obtain ⟨α, hαm, hαeq⟩ := List.mem_map.mp hm
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hαm
          have hl := hα_live i hi
          rw [hαeq] at hl
          rcases LftLive.addLives_iff.mp hl with hy | hy
          · exact hβ₁_l x hx (h.live_sub hy)
          · exact hβ₁βs x hx hy
        have hLE : Ty.LayoutEquivalent D τ
            (f_d.sig βs₁ (LftVar.openFreeList (βs₁.map some) αs) τs) := by
          rw [hsigeq, ← hlist]
          exact FunDecl.sig_layoutEquivalent_rename hD hf ρ hmap hfixOut hκnot
            (fun x hx v hv hm => hβ₁τs x hx (Tys.mem_foldl_fullLifetimes hv hm))
            (fun x hx v hv hm => hfresh.not_mem hx
              (Finset.mem_union_right _ (Tys.mem_foldl_lifetimes hv hm)))
            hlτ (fun τ₀ hτm => by
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτm
              exact (hτ_wf j hj).toLayout)
        have hshape₁ : ∃ τs₁' τ₁',
            f_d.sig βs₁ (LftVar.openFreeList (βs₁.map some) αs) τs = .fnPtr n C τs₁' τ₁' := by
          have hLE' := hLE
          rw [hsig.trans hshape, FunDecl.sig_eq] at hLE'
          rw [FunDecl.sig_eq]
          cases hLE' with
          | refl he =>
              injection he with hn' hC'
              subst hn' hC'
              exact ⟨_, _, rfl⟩
          | fnPtr he₀ he₁ =>
              injection he₀ with hn' hC'
              injection he₁ with hn'' hC''
              subst hn' hC'
              rw [← hn'', ← hC'']
              exact ⟨_, _, rfl⟩
          | tuple he₀ | mutBorrow he₀ | shrBorrow he₀ | mutLoan he₀ | shrLoan he₀ | resBorrow he₀
          | resLoan he₀ | box he₀ | adt he₀ | cons he₀ | bot he₀ | ifThenElse he₀ | variants he₀ =>
              cases he₀
        obtain ⟨τs₁', τ₁', hshape₁⟩ := hshape₁
        have hC_o_eq : C_o = LftVarConstraint.openFree (βs.map some) C := by
          have hmap_open := congrArg (List.map LftVarConstraint.toFree) hCopen
          have h2 : (C_o.map LftOptConstraint.toVar).map LftVarConstraint.toFree = C_o := by
            rw [List.map_map]
            have hid : (LftVarConstraint.toFree ∘ LftOptConstraint.toVar) = id := by
              funext ⟨a, b⟩
              cases a <;> cases b <;> rfl
            simpa only [hid] using List.map_id C_o
          exact h2.symm.trans hmap_open.symm
        let C_o₁ : List LftOptConstraint := LftVarConstraint.openFree (βs₁.map some) C
        have hCopen₁ : LftVarConstraint.open (βs₁.map some) 0 C =
            C_o₁.map LftOptConstraint.toVar := by
          have hsh : f_d.sig βs₁ (LftVar.openFreeList (βs₁.map some) αs) τs =
              .fnPtr n C τs₁' τ₁' := hshape₁
          rw [FunDecl.sig_eq] at hsh
          injection hsh with _ hCeq
          subst hCeq
          dsimp only [C_o₁]
          rw [LftOptConstraint.openFree_closeBody]
          exact LftVarConstraint.openBody_closeBody βs₁ (LftVarConstraint.closed_map_toVar _)
        have hC₁_live : ∀ c ∈ C_o₁, ∃ x y, c = ⟨some x, some y⟩ ∧
            x ∈ (Γ_bc.extend βs₁ []).live ∧ y ∈ (Γ_bc.extend βs₁ []).live := by
          have hsh : f_d.sig βs₁ (LftVar.openFreeList (βs₁.map some) αs) τs =
              .fnPtr n C τs₁' τ₁' := hshape₁
          rw [FunDecl.sig_eq] at hsh
          injection hsh with _ hCeq
          intro c hc
          have hc' : c ∈ f_d.instConstraintsOld (LftVar.openFreeList (βs₁.map some) αs) := by
            dsimp only [C_o₁] at hc
            rw [← hCeq, LftOptConstraint.openFree_closeBody] at hc
            exact hc
          obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc'
          have hmem_arg : ∀ a ∈ f_d.lifetimes,
              ∃ x, f_d.binders.lftArg (LftVar.openFreeList (βs₁.map some) αs) a = some x ∧
                x ∈ (Γ_bc.extend βs₁ []).live := by
            intro a ha
            have hmem := TypeDecl.lftArg_mem (T_d := f_d.binders)
              (αs := LftVar.openFreeList (βs₁.map some) αs)
              (by simpa [TypeDecl.boundLifetimes, FunDecl.binders] using ha)
              (by simp [FunDecl.binders, LftVar.openFreeList, hlα])
            obtain ⟨α, hαm, hαeq⟩ := List.mem_map.mp hmem
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hαm
            have hli := hα_live_bc₁ i hi
            cases ho : LftVar.openFree (βs₁.map some) αs[i] with
            | none => rw [ho] at hli; exact hli.elim
            | some x =>
                rw [ho] at hli
                refine ⟨x, by rw [← hαeq, ho], ?_⟩
                rw [extend_nil_eq, Finset.mem_union, List.mem_toFinset]
                exact LftLive.addLives_iff.mp hli
          obtain ⟨x, hx, hxl⟩ := hmem_arg c₀.shorter (hfdecl.validLftCtx c₀ hc₀).1
          obtain ⟨y, hy, hyl⟩ := hmem_arg c₀.longer (hfdecl.validLftCtx c₀ hc₀).2
          exact ⟨x, y, by rw [hx, hy], hxl, hyl⟩
        have hcons_ext : ConservativeExt (Γ_bc.extend βs₁ C_o₁) (Γ_l.extend βs₁ C_o₁) :=
          extend_live_constraints h hβ₁_l hC₁_live
        obtain ⟨hCv, -, -⟩ := Ty.fullLifetimes_fnPtr_components (n := n) (C := C) (τs := τs')
          (τ := τ')
        rw [← hsig.trans hshape] at hCv
        have hE : LftCtx.substLifetimes ρ (Γ_bc.extend βs C_o) = Γ_bc.extend βs₁ C_o₁ := by
          rw [hC_o_eq, LftCtx.extend_substLifetimesR, LftVarConstraint.substLifetimes_openFree, hmap,
            LftVarConstraint.substLifetimes_eq_self (fun x hx => hfixFn x (hCv x hx)),
            LftCtx.substLifetimes_eq_self ρ hfixΓ]
        refine ⟨f_d.sig βs₁ (LftVar.openFreeList (βs₁.map some) αs) τs,
          .fnPtr rfl hf hlα hlτ (hfr₁.mono fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)
            (hf.fnSig_eq _ _ _).symm ((hf.fnSig_eq _ _ _).trans hshape₁) hα_live_l₁ hCopen₁ rfl
            (fun j hj => Ty.allLifetimes_mono (fun α hα => by
              cases α with
              | none => exact hα
              | some v =>
                  cases v with
                  | free a => exact h.live_sub hα
                  | bound _ => exact hα) τs[j] (hτ_live j hj)) hτ_wf hmove hcopy ?_ hsym,
          Ty.LayoutEquivalent.symm hLE, fun hnon => absurd rfl (hnon f n αs τs)⟩
        intro j hj hfg
        have hF₀ := Forgettable.substLifetimesR ρ (hΓ' ▸ hforg j hj hfg)
        rw [hE, Finset.image_empty] at hF₀
        have hLE_j : Ty.LayoutEquivalent D τs[j] (τs[j].substLifetimes ρ) := by
          have hle := Ty.layoutEquivalent_mapOptLifetimes hD (k := Option.map ρ) rfl τs[j]
            (hτ_wf j hj).toL (hτ_wf j hj).closed (fun x hx => by
              simp [hfixτs x (Tys.mem_foldl_lifetimes (List.getElem_mem hj) hx)])
          rwa [← Ty.substLifetimes_eq_mapOpt] at hle
        have hcl_j : (τs[j].substLifetimes ρ).Closed := by
          rw [Ty.substLifetimes_eq_mapOpt]
          exact Ty.LC_mapOptLifetimes (Option.map ρ) τs[j] (hτ_wf j hj).closed
        have hwf_j : (τs[j].substLifetimes ρ).WellFormedL D Δ := by
          rw [Ty.substLifetimes_eq_mapOpt]
          exact (Ty.WellFormedL.mapOptLifetimes_iff hD τs[j] (Option.map ρ) (hτ_wf j hj).closed).mpr
            (hτ_wf j hj).toL
        have hF₁ : Forgettable D Δ (Γ_bc.extend βs₁ C_o₁) ∅ false τs[j] :=
          Forgettable.of_subtype
            ((hLE_j.subtypeRecCS hD .regular Δ (Γ_bc.extend βs₁ C_o₁) ∅ (hτ_wf j hj).closed
              hcl_j (hτ_wf j hj).toL hwf_j).1) hF₀
        have hτj_live : ∀ a ∈ τs[j].lifetimes, a ∈ (Γ_bc.extend βs₁ C_o₁).live := by
          intro a ha
          have ha_bc : a ∈ Γ_bc.live := Ty.lifetimes_allLive (hτ_live j hj).allValid a ha
          rw [LftCtx.extend_eq_killSet]
          refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ ha_bc, ?_⟩
          rintro ⟨γ, hγ, -⟩
          obtain ⟨-, c, hc, -, hd⟩ := Finset.mem_filter.mp hγ
          obtain ⟨_, y, rfl, -, hy⟩ := hC₁_live c hc
          rw [extend_nil_eq] at hy
          exact LftDead.not_live hd hy
        exact hcons_ext.forgettable_forward hD (hτ_wf j hj).toL (hτ_wf j hj).closed hF₁
          (fun z hz hm => (Finset.mem_sdiff.mp hz).2 (hτj_live z hm))
          (fun _ _ hm => by simp [LftSet.lifetimes] at hm)
    | op hrv' | mutBorrow hrv' | shrBorrowFresh hrv' | shrBorrowBorrow hrv' | shrBorrowLoan hrv'
    | resBorrow hrv' | boolNot hrv' | binOpArith hrv' | binOpCmp hrv' | binOpBoolCmp hrv'
    | intNot hrv' | intNeg hrv' | binOpBit hrv' | binOpBoolBit hrv' | binOpShift hrv'
    | intCast hrv' | boolCast hrv' | new hrv' => cases hrv'
  · push Not at hfn
    exact ⟨τ, h.evalRv_forward_nonFnPtr hrv hfn hΩ, .refl rfl, fun _ => rfl⟩

end LftCtx.ConservativeExt

end BorrowCheck.BC
