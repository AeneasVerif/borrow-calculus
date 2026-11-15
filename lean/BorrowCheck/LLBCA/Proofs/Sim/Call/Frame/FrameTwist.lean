/-
  Twisted frame certificates (`reports/callee-o9-design.md` §4, `reports/report-reveal.md`
  Checkpoint 38). Inside a callee, the outer frames are a frame transport of the saved caller
  frames up to an admissible permutation of their lifetimes (`SavedFrame`). A callee step moves
  the outer frames by a frame transport up to a permutation (`FrameStep`); the permutations
  accumulate, and the callee's exit undoes them (`SavedTwist.exists_undo`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameEquivariance
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem Env.mem_lifetimeSet {Ω : Env} {x : Lifetime} :
    x ∈ Ω.lifetimeSet ↔ ∃ bv ∈ Ω.bindings, x ∈ bv.2.allLifetimes := by
  unfold Env.lifetimeSet
  rw [mem_foldl_union (fun bv : Binder × Value => bv.2.allLifetimes) Ω.bindings ∅ x]
  simp only [Finset.notMem_empty, false_or]

/-- Two renamings agreeing on the lifetimes of an environment rename it alike. -/
theorem Env.substLifetimes_eq_of_eqOn {f g : Lifetime → Lifetime} {Ω : Env}
    (h : ∀ x ∈ Ω.lifetimeSet, f x = g x) : Ω.substLifetimes f = Ω.substLifetimes g := by
  cases Ω with
  | mk es =>
      simp only [Env.substLifetimes, Env.mk.injEq]
      refine List.map_congr_left fun e he => ?_
      cases e with
      | frame => rfl
      | binding b v =>
          have hm : (b, v) ∈ (Env.mk es).bindings := by
            simp only [Env.bindings, List.mem_filterMap]
            exact ⟨.binding b v, he, rfl⟩
          simp only [Value.substLifetimes_eq_of_eqOn (f := f) (g := g) v
            (fun x hx => h x (Env.mem_lifetimeSet.mpr ⟨(b, v), hm, hx⟩))]

theorem Env.substLifetimes_id (Ω : Env) : Ω.substLifetimes id = Ω := by
  cases Ω with
  | mk es =>
      simp only [Env.substLifetimes, Env.mk.injEq]
      conv_rhs => rw [← List.map_id es]
      refine List.map_congr_left fun e _ => ?_
      cases e with
      | frame => rfl
      | binding b v => simp only [Value.substLifetimes_id, id_eq]

/-- A renaming fixing the lifetimes of an environment fixes it. -/
theorem Env.substLifetimes_eq_self_of_fixed {ρ : Lifetime → Lifetime} {Ω : Env}
    (h : ∀ x ∈ Ω.lifetimeSet, ρ x = x) : Ω.substLifetimes ρ = Ω := by
  rw [Env.substLifetimes_eq_of_eqOn (g := id) h, Env.substLifetimes_id]

theorem Env.substLifetimes_comp (f g : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimes g).substLifetimes f = Ω.substLifetimes (f ∘ g) := by
  cases Ω with
  | mk es =>
      simp only [Env.substLifetimes, List.map_map, Env.mk.injEq]
      refine List.map_congr_left fun e _ => ?_
      cases e with
      | frame => rfl
      | binding b v => simp only [Function.comp_apply, Value.substLifetimes_comp]

/-- **An admissible twist of the saved caller frames** (proof-only). The permutation `ρ` moves a
    lifetime `x` of `saved` only when `x ∈ K` (a hidden lifetime of the caller, or in the pool),
    `x` is not visible in the caller (`B`), and `ρ x` is neither visible in the caller nor a
    lifetime of `saved`. -/
def SavedTwist (B : Finset Lifetime) (K : Set Lifetime) (saved : Env)
    (ρ : Equiv.Perm Lifetime) : Prop :=
  ∀ x ∈ saved.lifetimeSet, ρ x ≠ x → x ∈ K ∧ x ∉ B ∧ ρ x ∉ B ∧ ρ x ∉ saved.lifetimeSet

/-- The outer frames `Ω` are a frame transport of an admissible twist of the saved caller
    frames. -/
def SavedFrame (B : Finset Lifetime) (K : Set Lifetime) (saved Ω : Env) : Prop :=
  ∃ ρ : Equiv.Perm Lifetime, SavedTwist B K saved ρ ∧ FrameTransport (saved.substLifetimes ρ) Ω

/-- A step of the outer frames of `Ω` to those of `Ω'`: a frame transport after a permutation
    fixing `F`. -/
def FrameStep (F : Finset Lifetime) (Ω Ω' : Env) : Prop :=
  ∃ τ : Equiv.Perm Lifetime, (∀ a ∈ F, τ a = a) ∧
    FrameTransport (Ω.substLifetimes τ).outFrames Ω'.outFrames

theorem SavedTwist.refl {B : Finset Lifetime} {K : Set Lifetime} {saved : Env} :
    SavedTwist B K saved (Equiv.refl Lifetime) :=
  fun _ _ h => absurd rfl h

theorem SavedTwist.mono {B : Finset Lifetime} {K K' : Set Lifetime} {saved : Env}
    {ρ : Equiv.Perm Lifetime} (h : SavedTwist B K saved ρ) (hK : K ⊆ K') :
    SavedTwist B K' saved ρ := by
  intro x hx hne
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h x hx hne
  exact ⟨hK h₁, h₂, h₃, h₄⟩

/-- Composing an admissible twist with a permutation `τ` fixing `B`, sending the twisted
    lifetimes it moves outside `saved`, and moving an unmoved lifetime of `saved` only in `K`. -/
theorem SavedTwist.comp {B : Finset Lifetime} {K : Set Lifetime} {saved : Env}
    {ρ τ : Equiv.Perm Lifetime} (h : SavedTwist B K saved ρ) (hB : ∀ a ∈ B, τ a = a)
    (hS : ∀ x ∈ saved.lifetimeSet, τ (ρ x) ≠ ρ x → τ (ρ x) ∉ saved.lifetimeSet)
    (hK : ∀ x ∈ saved.lifetimeSet, τ x ≠ x → ρ x = x → x ∈ K) :
    SavedTwist B K saved (ρ.trans τ) := by
  have hτB : ∀ y, y ∉ B → τ y ∉ B := by
    intro y hy hm
    exact hy (τ.injective (hB _ hm) ▸ hm)
  intro x hx hne
  simp only [Equiv.trans_apply] at hne ⊢
  by_cases hρ : ρ x = x
  · rw [hρ] at hne ⊢
    have hxB : x ∉ B := fun hm => hne (hB x hm)
    refine ⟨hK x hx hne hρ, hxB, hτB x hxB, ?_⟩
    have h' := hS x hx (by rw [hρ]; exact hne)
    rwa [hρ] at h'
  · obtain ⟨hk, hxB, hρB, hρS⟩ := h x hx hρ
    refine ⟨hk, hxB, hτB _ hρB, ?_⟩
    by_cases hτ : τ (ρ x) = ρ x
    · rw [hτ]
      exact hρS
    · exact hS x hx hτ

/-- Composing an admissible twist with a permutation fixing `B` and the lifetimes of
    `saved`. -/
theorem SavedTwist.comp_fix {B : Finset Lifetime} {K : Set Lifetime} {saved : Env}
    {ρ τ : Equiv.Perm Lifetime} (h : SavedTwist B K saved ρ) (hF : ∀ a ∈ B ∪ saved.lifetimeSet, τ a = a) :
    SavedTwist B K saved (ρ.trans τ) := by
  refine h.comp (fun a ha => hF a (Finset.mem_union_left _ ha))
    (fun x _ hne hm => hne (τ.injective (hF _ (Finset.mem_union_right _ hm))))
    (fun x hx hne _ => absurd (hF x (Finset.mem_union_right _ hx)) hne)

theorem SavedFrame.of_transport {B : Finset Lifetime} {K : Set Lifetime} {saved Ω : Env}
    (h : FrameTransport saved Ω) : SavedFrame B K saved Ω := by
  refine ⟨Equiv.refl Lifetime, SavedTwist.refl, ?_⟩
  rwa [Equiv.coe_refl, Env.substLifetimes_id]

theorem SavedFrame.trans {B : Finset Lifetime} {K : Set Lifetime} {saved Ω Ω' : Env}
    (h : SavedFrame B K saved Ω) (h' : FrameTransport Ω Ω') : SavedFrame B K saved Ω' := by
  obtain ⟨ρ, hρ, ht⟩ := h
  exact ⟨ρ, hρ, ht.trans h'⟩

theorem SavedFrame.mono {B : Finset Lifetime} {K K' : Set Lifetime} {saved Ω : Env}
    (h : SavedFrame B K saved Ω) (hK : K ⊆ K') : SavedFrame B K' saved Ω := by
  obtain ⟨ρ, hρ, ht⟩ := h
  exact ⟨ρ, hρ.mono hK, ht⟩

/-- Renaming the outer frames by a permutation composing with the twist. -/
theorem SavedFrame.rename {B : Finset Lifetime} {K : Set Lifetime} {saved Ω : Env}
    (h : SavedFrame B K saved Ω) (τ : Equiv.Perm Lifetime)
    (hτ : ∀ ρ : Equiv.Perm Lifetime, SavedTwist B K saved ρ →
      SavedTwist B K saved (ρ.trans τ)) :
    SavedFrame B K saved (Ω.substLifetimes τ) := by
  obtain ⟨ρ, hρ, ht⟩ := h
  refine ⟨ρ.trans τ, hτ ρ hρ, ?_⟩
  have h' := FrameTransport.substLifetimes τ ht
  rwa [Env.substLifetimes_comp, ← Equiv.coe_trans] at h'

theorem FrameStep.of_transport {F : Finset Lifetime} {Ω Ω' : Env}
    (h : FrameTransport Ω.outFrames Ω'.outFrames) : FrameStep F Ω Ω' := by
  refine ⟨Equiv.refl Lifetime, fun _ _ => rfl, ?_⟩
  rwa [Equiv.coe_refl, Env.substLifetimes_id]

theorem FrameStep.refl {F : Finset Lifetime} (Ω : Env) : FrameStep F Ω Ω :=
  .of_transport (.refl _)

theorem FrameStep.trans {F : Finset Lifetime} {Ω Ω₁ Ω₂ : Env}
    (h₁ : FrameStep F Ω Ω₁) (h₂ : FrameStep F Ω₁ Ω₂) : FrameStep F Ω Ω₂ := by
  obtain ⟨τ₁, hf₁, ht₁⟩ := h₁
  obtain ⟨τ₂, hf₂, ht₂⟩ := h₂
  refine ⟨τ₁.trans τ₂, fun a ha => by simp only [Equiv.trans_apply, hf₁ a ha, hf₂ a ha], ?_⟩
  have h' := FrameTransport.substLifetimes τ₂ ht₁
  rw [← rename_outFrames, ← rename_outFrames, Env.substLifetimes_comp,
    ← Equiv.coe_trans] at h'
  exact h'.trans ht₂

/-- A renaming of the whole environment by a permutation fixing `F` is a frame step. -/
theorem FrameStep.rename {F : Finset Lifetime} {Ω : Env} (τ : Equiv.Perm Lifetime)
    (hτ : ∀ a ∈ F, τ a = a) : FrameStep F Ω (Ω.substLifetimes τ) :=
  ⟨τ, hτ, .refl _⟩

theorem FrameStep.mono {F F' : Finset Lifetime} {Ω Ω' : Env} (h : FrameStep F Ω Ω')
    (hF : F' ⊆ F) : FrameStep F' Ω Ω' := by
  obtain ⟨τ, hτ, ht⟩ := h
  exact ⟨τ, fun a ha => hτ a (hF ha), ht⟩

/-- A renaming of the whole environment by an injective map fixing `F` is a frame step: on the
    finitely many lifetimes of the environment it agrees with a permutation fixing `F`. -/
theorem FrameStep.of_injective {F : Finset Lifetime} {Ω : Env} {ρ : Lifetime → Lifetime}
    (hinj : Function.Injective ρ) (hF : ∀ a ∈ F, ρ a = a) :
    FrameStep F Ω (Ω.substLifetimes ρ) := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : Finset Lifetime, M = Ω.lifetimeSet.filter (fun y => ρ y ≠ y) :=
    ⟨_, rfl⟩
  have hMm : ∀ x, x ∈ M ↔ x ∈ Ω.lifetimeSet ∧ ρ x ≠ x := by
    intro x
    rw [hM]
    exact Finset.mem_filter
  obtain ⟨X, hX⟩ : ∃ X : Finset Lifetime, X = F ∪ (Ω.lifetimeSet \ M) := ⟨_, rfl⟩
  have hfixed : ∀ x ∈ X, ρ x = x := by
    intro x hx
    rw [hX] at hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hF x hx
    · obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hx
      by_contra hne
      exact h₂ ((hMm x).mpr ⟨h₁, hne⟩)
  have hfr₁ : BC.Fresh M.toList.length M.toList X := by
    refine ⟨rfl, Finset.nodup_toList M, Finset.eq_empty_of_forall_notMem fun x hx => ?_⟩
    obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hx
    exact ((hMm x).mp (Finset.mem_toList.mp (List.mem_toFinset.mp h₁))).2 (hfixed x h₂)
  have hfr₂ : BC.Fresh M.toList.length (M.toList.map ρ) X := by
    refine ⟨List.length_map _, (Finset.nodup_toList M).map hinj,
      Finset.eq_empty_of_forall_notMem fun z hz => ?_⟩
    obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h₁)
    exact ((hMm x).mp (Finset.mem_toList.mp hx)).2 (hinj (hfixed _ h₂))
  obtain ⟨τ, hmap, hfix⟩ := hfr₁.exists_perm hfr₂
  have hagree : ∀ x ∈ Ω.lifetimeSet, τ x = ρ x := by
    intro x hx
    by_cases hne : ρ x = x
    · rw [hne]
      have hxX : x ∈ X := by
        rw [hX]
        exact Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨hx, fun hm => ((hMm x).mp hm).2 hne⟩)
      exact hfix x hxX
    · have hm : x ∈ M.toList := Finset.mem_toList.mpr ((hMm x).mpr ⟨hx, hne⟩)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      have hi' : i < (M.toList.map τ).length := by rw [List.length_map]; exact hi
      have h' := List.getElem_of_eq hmap hi'
      simpa only [List.getElem_map] using h'
  refine ⟨τ, fun a ha => hfix a (by rw [hX]; exact Finset.mem_union_left _ ha), ?_⟩
  rw [Env.substLifetimes_eq_of_eqOn hagree]
  exact .refl _

/-- A frame step fixing the caller's visible lifetimes and the lifetimes of `saved` keeps a
    twisted certificate. -/
theorem SavedFrame.step {B : Finset Lifetime} {K : Set Lifetime} {saved Ω Ω' : Env}
    (h : SavedFrame B K saved Ω.outFrames) (hs : FrameStep (B ∪ saved.lifetimeSet) Ω Ω') :
    SavedFrame B K saved Ω'.outFrames := by
  obtain ⟨τ, hτ, ht⟩ := hs
  have h' := h.rename τ (fun ρ hρ => hρ.comp_fix hτ)
  rw [← rename_outFrames] at h'
  exact h'.trans ht

theorem SavedFrame.permuted {B : Finset Lifetime} {K : Set Lifetime} {saved Ω : Env}
    (h : SavedFrame B K saved Ω) :
    ∃ ρ : Equiv.Perm Lifetime, FrameTransport (saved.substLifetimes ρ) Ω := by
  obtain ⟨ρ, -, ht⟩ := h
  exact ⟨ρ, ht⟩

/-- A frame step keeps the outer frames a frame transport of a permutation of `saved`. -/
theorem FrameStep.permuted {F : Finset Lifetime} {saved Ω Ω' : Env}
    (h : ∃ ρ : Equiv.Perm Lifetime, FrameTransport (saved.substLifetimes ρ) Ω.outFrames)
    (hs : FrameStep F Ω Ω') :
    ∃ ρ : Equiv.Perm Lifetime, FrameTransport (saved.substLifetimes ρ) Ω'.outFrames := by
  obtain ⟨ρ, ht⟩ := h
  obtain ⟨τ, -, hτ⟩ := hs
  refine ⟨ρ.trans τ, ?_⟩
  have h' := FrameTransport.substLifetimes τ ht
  rw [Env.substLifetimes_comp, ← Equiv.coe_trans, ← rename_outFrames] at h'
  exact h'.trans hτ

/-- **The undo of a twist.** A permutation `π` maps every twisted lifetime `ρ x` of `saved` back
    to `x`, fixes `B`, and sends every lifetime of `A` it moves into `K`, given an infinite pool
    `P ⊆ K` of names. -/
theorem SavedTwist.exists_undo {B : Finset Lifetime} {K : Set Lifetime} {saved : Env}
    {ρ : Equiv.Perm Lifetime} (h : SavedTwist B K saved ρ) (A : Finset Lifetime)
    (P : Set Lifetime) (hP : P.Infinite) (hPK : P ⊆ K) :
    ∃ π : Equiv.Perm Lifetime, (∀ x ∈ saved.lifetimeSet, π (ρ x) = x) ∧ (∀ a ∈ B, π a = a) ∧
      ∀ a ∈ A, π a ≠ a → π a ∈ K := by
  classical
  obtain ⟨S, hSdef⟩ : ∃ S, S = saved.lifetimeSet := ⟨_, rfl⟩
  rw [← hSdef]
  obtain ⟨M, hM⟩ : ∃ M : Finset Lifetime, M = S.filter (fun y => ρ y ≠ y) := ⟨_, rfl⟩
  obtain ⟨ms, hms⟩ : ∃ ms : List Lifetime, ms = M.toList := ⟨_, rfl⟩
  have hmsnd : ms.Nodup := hms ▸ Finset.nodup_toList M
  have hmsS : ∀ x ∈ ms, x ∈ S ∧ ρ x ≠ x := by
    intro x hx
    rw [hms, Finset.mem_toList, hM] at hx
    have h' := Finset.mem_filter.mp hx
    exact h'
  have hmsM : ∀ x ∈ S, ρ x ≠ x → x ∈ ms := by
    intro x hx hne
    rw [hms, Finset.mem_toList, hM]
    exact Finset.mem_filter.mpr ⟨hx, hne⟩
  subst hSdef
  obtain ⟨Y, hYP, hYc⟩ := (hP.sdiff (B ∪ A ∪ saved.lifetimeSet ∪ M.image ρ).finite_toSet).exists_subset_card_eq
    ms.length
  obtain ⟨ys, hys⟩ : ∃ ys : List Lifetime, ys = Y.toList := ⟨_, rfl⟩
  have hysnd : ys.Nodup := hys ▸ Finset.nodup_toList Y
  have hyslen : ys.length = ms.length := by rw [hys, Finset.length_toList, hYc]
  have hysP : ∀ y ∈ ys, y ∈ P ∧ y ∉ B ∪ A ∪ saved.lifetimeSet ∪ M.image ρ := by
    intro y hy
    rw [hys] at hy
    have hm := hYP (Finset.mem_coe.mpr (Finset.mem_toList.mp hy))
    exact ⟨hm.1, fun h' => hm.2 (Finset.mem_coe.mpr h')⟩
  have hρms : ∀ x ∈ ms, ρ x ∉ saved.lifetimeSet := fun x hx =>
    (h x (hmsS x hx).1 (hmsS x hx).2).2.2.2
  obtain ⟨l₁, hl₁⟩ : ∃ l : List Lifetime, l = ms.map ρ ++ ms := ⟨_, rfl⟩
  obtain ⟨l₂, hl₂⟩ : ∃ l : List Lifetime, l = ms ++ ys := ⟨_, rfl⟩
  have hl₁nd : l₁.Nodup := by
    rw [hl₁]
    refine List.nodup_append.mpr ⟨hmsnd.map ρ.injective, hmsnd, ?_⟩
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact hρms x hx (hab ▸ (hmsS b hb).1)
  have hl₂nd : l₂.Nodup := by
    rw [hl₂]
    refine List.nodup_append.mpr ⟨hmsnd, hysnd, ?_⟩
    intro a ha b hb hab
    subst hab
    exact (hysP a hb).2 (Finset.mem_union_left _ (Finset.mem_union_right _ (hmsS a ha).1))
  obtain ⟨X, hX⟩ : ∃ X : Finset Lifetime,
      X = (B ∪ A ∪ saved.lifetimeSet) \ (l₁.toFinset ∪ l₂.toFinset) := ⟨_, rfl⟩
  have hdisj : ∀ l : List Lifetime, (∀ a ∈ l, a ∈ l₁ ∨ a ∈ l₂) → l.toFinset ∩ X = ∅ := by
    intro l hl
    refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_inter.mp ha
    rw [hX] at ha₂
    have hn := (Finset.mem_sdiff.mp ha₂).2
    rcases hl a (List.mem_toFinset.mp ha₁) with h' | h'
    · exact hn (Finset.mem_union_left _ (List.mem_toFinset.mpr h'))
    · exact hn (Finset.mem_union_right _ (List.mem_toFinset.mpr h'))
  have hlen : l₁.length = l₂.length := by
    simp only [hl₁, hl₂, List.length_append, List.length_map, hyslen]
  obtain ⟨π, hmap, hfix⟩ := BC.Fresh.exists_perm (n := l₁.length) (X := X)
    ⟨rfl, hl₁nd, hdisj l₁ fun a ha => .inl ha⟩
    ⟨hlen.symm, hl₂nd, hdisj l₂ fun a ha => .inr ha⟩
  rw [hl₁, hl₂, List.map_append] at hmap
  obtain ⟨hmap₁, hmap₂⟩ := List.append_inj hmap (by simp only [List.length_map])
  rw [List.map_map] at hmap₁
  have hback : ∀ x ∈ ms, π (ρ x) = x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi' : i < (ms.map (π ∘ ρ)).length := by rw [List.length_map]; exact hi
    have h' := List.getElem_of_eq hmap₁ hi'
    simpa only [List.getElem_map, Function.comp_apply] using h'
  have hfixX : ∀ a ∈ B ∪ A ∪ saved.lifetimeSet, a ∉ l₁ → a ∉ l₂ → π a = a := by
    intro a ha h₁ h₂
    refine hfix a (hX ▸ Finset.mem_sdiff.mpr ⟨ha, fun hm => ?_⟩)
    rcases Finset.mem_union.mp hm with hm | hm
    · exact h₁ (List.mem_toFinset.mp hm)
    · exact h₂ (List.mem_toFinset.mp hm)
  subst hl₁ hl₂
  refine ⟨π, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hρx : ρ x = x
    · rw [hρx]
      refine hfixX x (Finset.mem_union_right _ hx) ?_ ?_
      · intro hm
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
          exact hρms y hy (he ▸ hx)
        · exact (hmsS x hm).2 hρx
      · intro hm
        rcases List.mem_append.mp hm with hm | hm
        · exact (hmsS x hm).2 hρx
        · exact (hysP x hm).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    · exact hback x (hmsM x hx hρx)
  · intro a ha
    have haB : a ∈ B ∪ A ∪ saved.lifetimeSet := Finset.mem_union_left _ (Finset.mem_union_left _ ha)
    refine hfixX a haB ?_ ?_
    · intro hm
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
        exact (h y (hmsS y hy).1 (hmsS y hy).2).2.2.1 ha
      · exact (h a (hmsS a hm).1 (hmsS a hm).2).2.1 ha
    · intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact (h a (hmsS a hm).1 (hmsS a hm).2).2.1 ha
      · exact (hysP a hm).2 (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ ha)))
  · intro a ha hne
    have haA : a ∈ B ∪ A ∪ saved.lifetimeSet := Finset.mem_union_left _ (Finset.mem_union_right _ ha)
    by_cases h₁ : a ∈ ms.map ρ ++ ms
    · rcases List.mem_append.mp h₁ with hm | hm
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
        rw [hback y hy]
        exact (h y (hmsS y hy).1 (hmsS y hy).2).1
      · have hπa : π a ∈ ys := by
          rw [← hmap₂]
          exact List.mem_map_of_mem hm
        exact hPK (hysP _ hπa).1
    · by_cases h₂ : a ∈ ms ++ ys
      · rcases List.mem_append.mp h₂ with hm | hm
        · exact absurd (List.mem_append_right _ hm) h₁
        · exact absurd (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ ha))) (hysP a hm).2
      · exact absurd (hfixX a haA h₁ h₂) hne

end BorrowCheck.LLBCA.Call

end
