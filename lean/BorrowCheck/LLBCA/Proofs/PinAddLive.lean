module

public import BorrowCheck.LLBCA.Proofs.PinFacts
public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedPolarity
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstFnPtr

@[expose] public section

/-!
# A pin survives `Reorg-FreshLifetime` (spec § 6 PS-8)

`doc/Proofs/llbca.typ`, Definition (pin of a function pointer).
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (Lifetime)

/-- **A pin survives `Reorg-FreshLifetime`**, when the fresh lifetime `α` occurs nowhere in the
    type arguments and the pinned type, bottom annotations included. The pin's own choices (its
    opening names `β⃗`, lifetime arguments `κ⃗`) may mention `α`: they are renamed by the swap of
    `α` with a lifetime `α′` fresh for everything, dead in `Γ ∪ {α}`, and the `+` derivation is
    renamed along (`SharedSubtypeMixed.substLifetimes_pol`), then moved to `Γ ∪ {α}`
    (`SharedSubtypeMixed.addLive_pol`). -/
theorem PinProt.addLive_of_allLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_b : LftCtx}
    {f : String} {τs : List BC.Value} {τ : BC.Value} {allowDead : Bool} {α : BC.Lifetime}
    (hfresh : Γ.toLftCtx.fresh α) (hfreshb : Γ_b.toLftCtx.fresh α)
    (hατs : ∀ τ_j ∈ τs, α ∉ τ_j.allLifetimes) (hατ : α ∉ τ.allLifetimes)
    (h : PinProt D Δ Γ Γ_b f τs τ allowDead) :
    PinProt D Δ (Γ.addLive α) (Γ_b.addLive α) f τs τ allowDead := by
  obtain ⟨f_d, n, C, τs_k, τ_o, βs, κs, τs', hf, hτ, hfr, hlenκ, hlen, hre, hsub, hcall⟩ := h
  set κs₂ := if allowDead then κs.map Γ.endLft else κs with hκs₂
  set τs₂ := if allowDead then τs'.map (BC.Value.endDeadLifetimes Γ) else τs' with hτs₂
  have hαΓ : α ∉ Γ.toLftCtx.lifetimes := fun hm =>
    hfresh.1 ((BC.LftCtx.mem_lifetimes_iff_live _).mp hm)
  have hαb : α ∉ Γ_b.toLftCtx.lifetimes := fun hm =>
    hfreshb.1 ((BC.LftCtx.mem_lifetimes_iff_live _).mp hm)
  have hαG : α ∉ Γ.ghosts := fun hm => hfresh.1 (Γ.ghostsLive hm)
  have hαGb : α ∉ Γ_b.ghosts := fun hm => hfreshb.1 (Γ_b.ghostsLive hm)
  -- the re-instantiated type arguments avoid `α` (only ghosts of `Γ_b` are introduced)
  have hτs'α : ∀ v ∈ τs', α ∉ v.allLifetimes := by
    intro v hv hx
    obtain ⟨τ₀, hτ₀, hr⟩ := ReinstDead.mem hlen hre hv
    rcases BC.Value.LftRel.allLifetimes (P := fun a => a ∈ Γ_b.ghosts) (fun y y' a hy hy' => by
        rcases hy with rfl | ⟨-, hy⟩
        · exact Or.inl hy'
        · subst hy'
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, reduceCtorEq,
            Option.some.injEq, false_or] at hy
          obtain ⟨g, hg, rfl⟩ := hy
          exact Or.inr hg) hr hx with hx | hx
    · exact hατs τ₀ hτ₀ hx
    · exact hαGb hx
  let X : Finset Lifetime := Γ.toLftCtx.lifetimes ∪ Γ_b.toLftCtx.lifetimes ∪
    BC.Values.allLifetimes τs ∪ τ.allLifetimes ∪ (f_d.sig βs κs τs').allLifetimes ∪
    (f_d.sig βs κs₂ τs₂).allLifetimes ∪ βs.toFinset ∪ (κs.filterMap id).toFinset ∪
    BC.Values.allLifetimes τs' ∪ {α}
  obtain ⟨αs', hlen', -, hfr'⟩ := BC.Lifetime.exists_fresh_list X 1
  obtain ⟨α', rfl⟩ : ∃ α', αs' = [α'] := by
    match αs', hlen' with
    | [a], _ => exact ⟨a, rfl⟩
  have hα'X : α' ∉ X := hfr' α' (List.mem_singleton_self _)
  simp only [X, Finset.mem_union, Finset.mem_singleton, not_or] at hα'X
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hα'Γ, hα'b⟩, hα'τs⟩, hα'τ⟩, hα'S⟩, hα'S₂⟩, hα'β⟩, hα'κ⟩, hα'τs'⟩, hα'α⟩ := hα'X
  let σ := Equiv.swap α α'
  have hσ : ∀ x, x ≠ α → x ≠ α' → σ x = x := fun x h₁ h₂ => Equiv.swap_apply_of_ne_of_ne h₁ h₂
  have hσα : σ α = α' := Equiv.swap_apply_left α α'
  have hα'G : α' ∉ Γ.ghosts := fun hm =>
    hα'Γ ((BC.LftCtx.mem_lifetimes_iff_live _).mpr (Γ.ghostsLive hm))
  have hα'v : ∀ v ∈ τs', α' ∉ v.allLifetimes := fun v hv hx =>
    hα'τs' (by unfold BC.Values.allLifetimes; exact BC.Values.mem_foldl_allLifetimes hv hx)
  have hτs'σ : ∀ v ∈ τs', v.substLifetimes σ = v := fun v hv =>
    BC.Value.substLifetimes_eq_self fun x hx =>
      hσ x (fun h => hτs'α v hv (h ▸ hx)) (fun h => hα'v v hv (h ▸ hx))
  have hτσ : τ.substLifetimes σ = τ := BC.Value.substLifetimes_eq_self fun x hx =>
    hσ x (fun h => hατ (h ▸ hx)) (fun h => hα'τ (h ▸ hx))
  -- the instantiated signatures are renamed by renaming the pin's choices
  have hsigσ : ∀ κs₀ τs₀, (∀ v ∈ τs₀, v.substLifetimes σ = v) →
      (f_d.sig βs κs₀ τs₀).substLifetimes σ =
        f_d.sig (βs.map σ) (κs₀.map (Option.map σ)) τs₀ := by
    intro κs₀ τs₀ hτ₀
    rw [BC.FunDecl.sig_substLifetimes_of (BC.List.idxOf?_map_of_injective σ.injective βs),
      List.map_congr_left hτ₀, List.map_id']
  -- deadness in `Γ ∪ {α}` and in `Γ` agree outside `α`
  have hdeadA : ∀ a, a ≠ α →
      (BC.LftDead (Γ.addLive α).toLftCtx (some a) ↔ BC.LftDead Γ.toLftCtx (some a)) := by
    intro a ha
    rw [BC.LftDead.some_iff, BC.LftDead.some_iff]
    show ¬ a ∈ insert α Γ.toLftCtx.live ↔ ¬ a ∈ Γ.toLftCtx.live
    simp [ha]
  have hlA : ∀ (Γ₀ : LftCtx) x, x ∈ (Γ₀.addLive α).toLftCtx.lifetimes →
      x = α ∨ x ∈ Γ₀.toLftCtx.lifetimes := fun Γ₀ x hx => by
    have hl : x ∈ insert α Γ₀.toLftCtx.live := (BC.LftCtx.mem_lifetimes_iff_live _).mp hx
    rcases Finset.mem_insert.mp hl with h | h
    · exact Or.inl h
    · exact Or.inr ((BC.LftCtx.mem_lifetimes_iff_live _).mpr h)
  have hZ : ∀ z ∈ ({α} : Finset BC.Lifetime), z ∉ Γ.toLftCtx.live := fun z hz hl => hαΓ (by
    rw [Finset.mem_singleton.mp hz] at hl
    exact BC.LftCtx.live_sub_lifetimes _ _ hl)
  have hZb : ∀ z ∈ ({α} : Finset BC.Lifetime), z ∉ Γ_b.toLftCtx.live := fun z hz hl => hαb (by
    rw [Finset.mem_singleton.mp hz] at hl
    exact BC.LftCtx.live_sub_lifetimes _ _ hl)
  -- the `+` derivation: rename by `σ`, then add `α` live
  have hσΓ : Γ.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx :=
    (BC.LftCtx.substLifetimes_eq_self (ρ := σ) fun x hx => swap_fix hαΓ hα'Γ hx).symm
  have hσb : Γ_b.toLftCtx = BC.LftCtx.substLifetimes σ Γ_b.toLftCtx :=
    (BC.LftCtx.substLifetimes_eq_self (ρ := σ) fun x hx => swap_fix hαb hα'b hx).symm
  have h₁ := SharedSubtypeMixed.substLifetimes_pol hsub σ (Γ' := Γ) (ε' := .pos Γ_b) hσΓ
    ⟨Γ_b, rfl, hσb, fun r hr ha => by
      rwa [swap_fix hαb hα'b (by unfold BC.LftCtx.lifetimes; simp [hr])]⟩
  rw [finset_image_fix (fun x hx => swap_fix hαG hα'G hx)] at h₁
  have hX : AddLiveInv {α} Γ (Γ.addLive α) Γ.ghosts Γ.ghosts (.pos Γ_b) (.pos (Γ_b.addLive α)) :=
    ⟨AddCtx.addLive Γ.toLftCtx α, rfl, fun z hz => Finset.mem_singleton.mp hz ▸ hαG,
      Γ_b.addLive α, rfl, AddCtx.addLive Γ_b.toLftCtx α, hZb, AnchorT.refl _⟩
  have h₂ := h₁.addLive_pol hX hZ
    (fun z hz => Finset.mem_singleton.mp hz ▸ not_mem_allLifetimes_swap hα'S)
    (fun z hz => Finset.mem_singleton.mp hz ▸ not_mem_allLifetimes_swap hα'τ)
  rw [hsigσ κs τs' hτs'σ, hτσ] at h₂
  refine ⟨f_d, n, C, τs_k, τ_o, βs.map σ, κs.map (Option.map σ), τs', hf, hτ, ?_,
    by simp [hlenκ], hlen, fun j hj => ?_, h₂, ?_⟩
  · -- the renamed opening names are fresh for the larger contexts
    refine ⟨by simp [hfr.1], hfr.2.1.map σ.injective, ?_⟩
    refine Finset.eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨hy₁, hy₂⟩ := Finset.mem_inter.mp hy
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy₁)
    have hbX := hfr.not_mem hb
    simp only [Finset.mem_union, not_or] at hbX hy₂
    by_cases hbα : b = α
    · subst hbα
      rw [hσα] at hy₂
      rcases hy₂ with (h | h) | h
      · rcases hlA Γ _ h with h | h
        · exact hα'α h
        · exact hα'Γ h
      · rcases hlA Γ_b _ h with h | h
        · exact hα'α h
        · exact hα'b h
      · exact hα'τs h
    · have hbα' : b ≠ α' := fun h => hα'β (h ▸ List.mem_toFinset.mpr hb)
      rw [hσ b hbα hbα'] at hy₂
      rcases hy₂ with (h | h) | h
      · rcases hlA Γ _ h with h | h
        · exact hbα h
        · exact hbX.1.1 h
      · rcases hlA Γ_b _ h with h | h
        · exact hbα h
        · exact hbX.1.2 h
      · exact hbX.2 h
  · -- `α` is dead in `Γ_b` and absent from `τ_j`: the re-instantiation is kept in `Γ_b ∪ {α}`
    let ρ : Lifetime → Lifetime := fun x => if x = α then α' else x
    have hfix : ∀ v : BC.Value, α ∉ v.allLifetimes → v.mapOptLifetimes (Option.map ρ) = v :=
      fun v hv => by
        rw [← BC.Value.substLifetimes_eq_mapOpt]
        exact BC.Value.substLifetimes_eq_self fun x hx => if_neg (fun h : x = α => hv (h ▸ hx))
    have hK := (AddCtx.addLive Γ_b.toLftCtx α).killSet hZb Γ_b.ghosts
      (fun z hz => Finset.mem_singleton.mp hz ▸ hαGb)
    have hr := BC.Value.LftRel.mapOpt (Option.map ρ) (R' := fun x x' => x' = x ∨
        (¬ BC.LftLiveNonempty ((Γ_b.addLive α).toLftCtx.killSet (Γ_b.addLive α).ghosts) x ∧
          x' ∈ ({none} : Finset (Option BC.Lifetime)) ∪ (Γ_b.addLive α).ghosts.image some))
      (fun x x' hx => ?_) (hre j hj)
    · rwa [hfix _ (hατs _ (List.getElem_mem _)), hfix _ (hτs'α _ (List.getElem_mem _))] at hr
    rcases hx with rfl | ⟨hx, hx'⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨fun hl => ?_, ?_⟩
      · rcases x with _ | a
        · exact hl
        · have hl' : ρ a ∈ ((Γ_b.toLftCtx.addLive α).killSet Γ_b.ghosts).live := hl
          rw [hK.1, Finset.mem_union, Finset.mem_singleton] at hl'
          by_cases ha : a = α
          · simp only [ρ, if_pos ha] at hl'
            rcases hl' with h | h
            · exact hα'b (BC.LftCtx.live_sub_lifetimes _ _ (BC.LftLive.of_killSet h))
            · exact hα'α h
          · simp only [ρ, if_neg ha] at hl'
            rcases hl' with h | h
            · exact hx h
            · exact ha h
      · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hx' ⊢
        rcases hx' with rfl | ⟨g, hg, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨g, hg, by simp [ρ]; exact fun h => absurd (h ▸ hg) hαGb⟩
  · -- the callability, renamed along `σ` into `Γ ∪ {α}`
    have hτs₂σ : ∀ v ∈ τs₂, v.substLifetimes σ = v := by
      intro v hv
      by_cases had : allowDead = true
      · rw [hτs₂, if_pos had] at hv
        obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv
        exact BC.Value.substLifetimes_eq_self fun x hx =>
          hσ x (fun h => not_mem_allLifetimes_endDead (hτs'α v₀ hv₀) (h ▸ hx))
            (fun h => not_mem_allLifetimes_endDead (hα'v v₀ hv₀) (h ▸ hx))
      · rw [hτs₂, if_neg had] at hv
        exact hτs'σ v hv
    have hliveOpt : ∀ a : Option Lifetime, BC.LftLiveOpt Γ.toLftCtx a →
        BC.LftLiveOpt (Γ.addLive α).toLftCtx (a.map σ) := by
      rintro (_ | a) ha
      · trivial
      · have ha' : a ∈ Γ.toLftCtx.live := ha
        have ham := BC.LftCtx.live_sub_lifetimes _ _ ha'
        have hσa : σ a = a := hσ a (fun h => hαΓ (h ▸ ham)) (fun h => hα'Γ (h ▸ ham))
        show σ a ∈ insert α Γ.toLftCtx.live
        rw [hσa]
        exact Finset.mem_insert_of_mem ha'
    have hc' := BC.Value.CallableAt.mapOpt hcall (Γ' := (Γ.addLive α).toLftCtx)
      (g := Option.map σ) hliveOpt
    rw [← BC.Value.substLifetimes_eq_mapOpt, hsigσ κs₂ τs₂ hτs₂σ] at hc'
    have hκeq : (if allowDead then (κs.map (Option.map σ)).map (Γ.addLive α).endLft
        else κs.map (Option.map σ)) = κs₂.map (Option.map σ) := by
      by_cases had : allowDead = true
      · rw [hκs₂, if_pos had, if_pos had, List.map_map, List.map_map]
        refine List.map_congr_left fun κ hκ => ?_
        simp only [Function.comp_apply]
        rcases κ with _ | a
        · simp [BC.LftCtx.endLft, BC.LftDead.empty]
        · have haα' : a ≠ α' := fun h => hα'κ (List.mem_toFinset.mpr
            (List.mem_filterMap.mpr ⟨some a, hκ, by rw [h]; rfl⟩))
          by_cases ha : a = α
          · subst ha
            have hd : BC.LftDead (Γ.addLive a).toLftCtx (some α') :=
              (hdeadA α' hα'α).mpr (BC.LftDead.some_iff.mpr fun hl =>
                hα'Γ (BC.LftCtx.live_sub_lifetimes _ _ hl))
            have hd' : BC.LftDead Γ.toLftCtx (some a) := BC.LftDead.some_iff.mpr fun hl =>
              hαΓ (BC.LftCtx.live_sub_lifetimes _ _ hl)
            simp only [Option.map_some, hσα, BC.LftCtx.endLft, if_pos hd, if_pos hd',
              Option.map_none]
          · rw [Option.map_some, hσ a ha haα']
            simp only [BC.LftCtx.endLft, hdeadA a ha]
            split_ifs
            · rfl
            · simp [hσ a ha haα']
      · rw [hκs₂, if_neg had, if_neg had]
    have hτeq : (if allowDead then τs'.map (BC.Value.endDeadLifetimes (Γ.addLive α))
        else τs') = τs₂ := by
      by_cases had : allowDead = true
      · rw [hτs₂, if_pos had, if_pos had]
        refine List.map_congr_left fun v hv => ?_
        unfold BC.Value.endDeadLifetimes
        refine BC.Value.mapOptLifetimesNoLayout_congr (by simp [BC.LftDead.empty]) v
          fun x hx => ?_
        simp only [hdeadA x fun h => hτs'α v hv (h ▸ hx)]
      · rw [hτs₂, if_neg had, if_neg had]
    rw [hκeq, hτeq]
    exact hc'

/-- **A pin survives `Reorg-FreshLifetime`** (spec § 6 PS-8): adding a fresh live lifetime,
    which occurs neither in the type arguments nor in the pinned type, keeps the pin. -/
theorem PinProt.addLive {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_b : LftCtx} {f : String}
    {τs : List BC.Value} {τ : BC.Value} {allowDead : Bool} {α : BC.Lifetime}
    (hfresh : Γ.toLftCtx.fresh α) (hfreshb : Γ_b.toLftCtx.fresh α) (hατs : ∀ τ_j ∈ τs, α ∉ τ_j.lifetimes)
    (hατ : α ∉ τ.lifetimes)
    (h : PinProt D Δ Γ Γ_b f τs τ allowDead) :
    PinProt D Δ (Γ.addLive α) (Γ_b.addLive α) f τs τ allowDead := by
  by_cases hall : (∀ τ_j ∈ τs, α ∉ τ_j.allLifetimes) ∧ α ∉ τ.allLifetimes
  · exact PinProt.addLive_of_allLifetimes hfresh hfreshb hall.1 hall.2 h
  · -- PN-TODO(Pin.addLive): spec § 6 PS-8, narrowed (WP-C (28)) to a fresh `α` occurring in a
    -- bottom annotation of `τ` or of some `τ_j` (and in no other position, by `hατs`, `hατ`);
    -- the case where `α` occurs nowhere is `PinProt.addLive_of_allLifetimes`. Missing: in
    -- `Γ_b ∪ {α}` the re-instantiation `reinst` must keep `α` at those annotation positions
    -- (`α` is live there), where the original pin may have put `∅` or a ghost; the new
    -- re-instantiated signature then differs from the old one by bottom annotations only, so
    -- a layout-insensitivity of `⊢^{+Γ_b} ≤&` (or a layout equivalence of the two signatures,
    -- with their well-formedness) is needed to rebuild the `+` derivation.
    sorry

theorem Pin.addLive {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {f : String}
    {τs : List BC.Value} {τ : BC.Value} {allowDead : Bool} {α : BC.Lifetime}
    (hfresh : Γ.toLftCtx.fresh α) (hατs : ∀ τ_j ∈ τs, α ∉ τ_j.lifetimes)
    (hατ : α ∉ τ.lifetimes)
    (h : Pin D Δ Γ f τs τ allowDead) : Pin D Δ (Γ.addLive α) f τs τ allowDead :=
  PinProt.addLive hfresh hfresh hατs hατ h

end BorrowCheck.LLBCA

end
