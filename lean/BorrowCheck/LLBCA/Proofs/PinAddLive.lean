module

public import BorrowCheck.LLBCA.Proofs.PinFacts
public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedPolarity
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstFnPtr
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedMonoPos
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedEndPol
public import BorrowCheck.BC.Proofs.OffLayoutEq
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.FnPtrEnd

@[expose] public section

/-!
# A pin survives `Reorg-FreshLifetime` (spec § 6 PS-8)

`doc/Proofs/llbca.typ`, Definition (pin of a function pointer).
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (Lifetime)

/-- **The forget clause of a pin after swapping two dead lifetimes in its signature**
    (RC-21): the constraints of the new signature are those of the old one renamed by the swap
    `σ` of `α` and `α'`, both dead in `Γ` and `α'` not occurring in the old signature; opened,
    they extend `Γ` as the old ones (`BC.LftCtx.extend_congr_dead`). -/
theorem PinForgetCl.swapDead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {f_d : BC.FunDecl} {n : Nat} {S S' : BC.Value} {us : List BC.Value} {α α' : BC.Lifetime}
    (hα : α ∉ Γ.live) (hα' : α' ∉ Γ.live) (hα'S : α' ∉ S.allLifetimes)
    (hS' : ∀ C₀ τs_s τ_s, S = .fnPtr n C₀ τs_s τ_s → ∃ τs_s' τ_s',
      S' = .fnPtr n (BC.LftVarConstraint.substLifetimes (Equiv.swap α α') C₀) τs_s' τ_s')
    (h : PinForgetCl D Δ Γ f_d n S us) : PinForgetCl D Δ Γ f_d n S' us := by
  refine h.changeSig (fun C₀ τs_s τ_s hsig => ?_)
  obtain ⟨τs_s', τ_s', hsig'⟩ := hS' _ _ _ hsig
  set σ := Equiv.swap α α' with hσdef
  obtain ⟨hCv, -, -⟩ := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C₀)
    (τs := τs_s) (τ := τ_s)
  rw [← hsig] at hCv
  obtain ⟨hCv', -, -⟩ := BC.Value.allLifetimes_fnPtr_components (n := n)
    (C := BC.LftVarConstraint.substLifetimes σ C₀) (τs := τs_s') (τ := τ_s')
  rw [← hsig'] at hCv'
  refine ⟨_, τs_s', τ_s', hsig', fun βs hβ => ?_⟩
  have hα'C : α' ∉ BC.LftVarConstraint.lifetimes C₀ := fun hm => hα'S (hCv _ hm)
  by_cases hαC : α ∈ BC.LftVarConstraint.lifetimes C₀
  · have hαβ : α ∉ βs := fun hb => (hβ α hb).1 (hCv _ hαC)
    have hα'σ : α' ∈ BC.LftVarConstraint.lifetimes (BC.LftVarConstraint.substLifetimes σ C₀) := by
      rw [BC.LftVarConstraint.lifetimes_substLifetimes]
      exact Finset.mem_image.mpr ⟨α, hαC, Equiv.swap_apply_left α α'⟩
    have hα'β : α' ∉ βs := fun hb => (hβ α' hb).2 (hCv' _ hα'σ)
    have hfixβ : βs.map σ = βs := List.map_congr_left (fun b hb =>
        Equiv.swap_apply_of_ne_of_ne (fun he : b = α => hαβ (he ▸ hb))
          (fun he : b = α' => hα'β (he ▸ hb)))
      |>.trans (List.map_id' βs)
    have hopen : BC.LftVarConstraint.openFree (βs.map some)
        (BC.LftVarConstraint.substLifetimes σ C₀) =
        BC.LftOptConstraint.substLifetimes σ (BC.LftVarConstraint.openFree (βs.map some) C₀) := by
      rw [BC.LftVarConstraint.substLifetimes_openFree, hfixβ]
    rw [hopen]
    refine BC.LftCtx.extend_congr_dead ⟨by simp [BC.LftOptConstraint.substLifetimes],
      fun i hi => ?_⟩
    have hend : ∀ x : Option BC.Lifetime,
        (∀ y, x = some y → y ∈ BC.LftVarConstraint.lifetimes C₀ ∨ y ∈ βs) →
        EndpointAgree Γ βs x (x.map σ) := by
      rintro (_ | y) hy
      · exact Or.inl rfl
      · by_cases hyα : y = α
        · subst hyα
          refine Or.inr ⟨fun a ha => ?_, fun a ha => ?_⟩
          · cases ha; exact ⟨hα, hαβ⟩
          · simp only [Option.map_some, Option.some.injEq] at ha
            rw [← ha, Equiv.swap_apply_left]
            exact ⟨hα', hα'β⟩
        · have hyα' : y ≠ α' := fun he => by
            subst he
            rcases hy _ rfl with h' | h'
            · exact hα'C h'
            · exact hα'β h'
          left
          show some y = some (σ y)
          rw [Equiv.swap_apply_of_ne_of_ne hyα hyα']
    have hmem := List.getElem_mem hi
    simp only [BC.LftOptConstraint.substLifetimes, List.getElem_map]
    exact ⟨hend _ fun y hy => BC.LftVarConstraint.mem_openFree hmem (Or.inl hy),
      hend _ fun y hy => BC.LftVarConstraint.mem_openFree hmem (Or.inr hy)⟩
  · rw [BC.LftVarConstraint.substLifetimes_eq_self (fun x hx =>
      Equiv.swap_apply_of_ne_of_ne (fun he : x = α => hαC (he ▸ hx))
        (fun he : x = α' => hα'C (he ▸ hx)))]

/-- **The forget clause of a pin under `Reorg-FreshLifetime`** (RC-21): the pin's choices are
    renamed by the swap `σ` of `α` (fresh) with `α'` (fresh for everything); the type arguments
    of the signature may change arbitrarily, its constraints only depending on the lifetime
    arguments (`PinForgetCl.swapDead`), then `α` is added live (`PinForgetCl.addSink`). -/
theorem PinForgetCl.addLive_swap {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {α α' : BC.Lifetime} {f_d : BC.FunDecl} {n : Nat} {βs : List BC.Lifetime}
    {κs : List (Option BC.Lifetime)} {τs' τs₂ us : List BC.Value}
    (hn : βs.length = n) (hαΓ : α ∉ Γ.toLftCtx.live) (hα'Γ : α' ∉ Γ.toLftCtx.live)
    (hα'S : α' ∉ (f_d.sig βs κs τs').allLifetimes) (hus : ∀ u ∈ us, α ∉ u.lifetimes)
    (h : PinForgetCl D Δ Γ.toLftCtx f_d n (f_d.sig βs κs τs') us) :
    PinForgetCl D Δ (Γ.addLive α).toLftCtx f_d n
      (f_d.sig (βs.map (Equiv.swap α α')) (κs.map (Option.map (Equiv.swap α α'))) τs₂) us := by
  set σ := Equiv.swap α α' with hσdef
  have hsh : ∀ C₀ ts t, f_d.sig βs κs τs' = .fnPtr n C₀ ts t → ∃ ts' t',
      f_d.sig (βs.map σ) (κs.map (Option.map σ)) τs₂ =
        .fnPtr n (BC.LftVarConstraint.substLifetimes σ C₀) ts' t' := by
    intro C₀ ts t hsig
    have e := BC.FunDecl.sig_substLifetimes σ.injective f_d βs κs τs'
    rw [hsig, BC.Value.substLifetimes_fnPtr] at e
    simp only [BC.FunDecl.sig] at e ⊢
    injection e with hn' hC
    exact ⟨_, _, by rw [hn', hC]⟩
  have e : f_d.sig βs κs τs' = .fnPtr n
      (BC.LftOptConstraint.closeBody βs (f_d.instConstraints κs))
      (f_d.inputs.map (fun p =>
        (p.2.substDecl f_d.binders (κs.map BC.LftVar.ofOpt) τs').closeBody βs))
      ((f_d.output.substDecl f_d.binders (κs.map BC.LftVar.ofOpt) τs').closeBody βs) := by
    rw [← hn]; rfl
  obtain ⟨hCv, -, -⟩ := BC.Value.allLifetimes_fnPtr_components (n := n)
    (C := BC.LftOptConstraint.closeBody βs (f_d.instConstraints κs))
    (τs := f_d.inputs.map (fun p =>
        (p.2.substDecl f_d.binders (κs.map BC.LftVar.ofOpt) τs').closeBody βs))
    (τ := (f_d.output.substDecl f_d.binders (κs.map BC.LftVar.ofOpt) τs').closeBody βs)
  rw [← e] at hCv
  refine (h.swapDead hαΓ hα'Γ hα'S hsh).addSink hD (fun x => Finset.mem_insert) (fun c hc => hc)
    (fun c hc => Or.inl hc) hαΓ hus ?_
  intro C₁ ts t h1
  obtain ⟨ts', t', h2⟩ := hsh _ _ _ e
  rw [h1] at h2
  injection h2 with _ hC
  rw [hC, BC.LftVarConstraint.lifetimes_substLifetimes]
  intro hm
  obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hm
  have hx' : x = α' := by
    have := congrArg σ hxe
    rwa [hσdef, Equiv.swap_apply_self, Equiv.swap_apply_left] at this
  exact hα'S (hx' ▸ hCv x hx)

/-- **A pin survives `Reorg-FreshLifetime`**, when the fresh lifetime `α` occurs nowhere in the
    type arguments and the pinned type, bottom annotations included. The pin's own choices (its
    opening names `β⃗`, lifetime arguments `κ⃗`) may mention `α`: they are renamed by the swap of
    `α` with a lifetime `α′` fresh for everything, dead in `Γ ∪ {α}`, and the `±` derivation is
    renamed along (`SharedSubtypeMixed.substLifetimes_pol`), then moved to `Γ ∪ {α}`
    (`SharedSubtypeMixed.addLive_pol`). -/
theorem PinProt.addLive_of_allLifetimes {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ_b : LftCtx}
    {f : String} {τs : List BC.Value} {τ : BC.Value} {allowDead : Bool} {α : BC.Lifetime}
    (hfresh : Γ.toLftCtx.fresh α) (hfreshb : Γ_b.toLftCtx.fresh α)
    (hατs : ∀ τ_j ∈ τs, α ∉ τ_j.allLifetimes) (hατ : α ∉ τ.allLifetimes)
    (h : PinProt D Δ Γ Γ_b f τs τ allowDead) :
    PinProt D Δ (Γ.addLive α) (Γ_b.addLive α) f τs τ allowDead := by
  obtain ⟨f_d, n, C, τs_k, τ_o, βs, κs, τs', hf, hτ, hfr, hlenκ, hlen, hre, hsub, hcall,
    hcl⟩ := h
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
  -- the `±` derivation: rename by `σ`, then add `α` live
  have hσΓ : Γ.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx :=
    (BC.LftCtx.substLifetimes_eq_self (ρ := σ) fun x hx => swap_fix hαΓ hα'Γ hx).symm
  have hσb : Γ_b.toLftCtx = BC.LftCtx.substLifetimes σ Γ_b.toLftCtx :=
    (BC.LftCtx.substLifetimes_eq_self (ρ := σ) fun x hx => swap_fix hαb hα'b hx).symm
  have h₁ := SharedSubtypeMixed.substLifetimes_pol hsub σ (Γ' := Γ) (ε' := .pm Γ_b) hσΓ
    ⟨Γ_b, rfl, hσb, fun r hr ha => by
      rwa [swap_fix hαb hα'b (by unfold BC.LftCtx.lifetimes; simp [hr])]⟩
  rw [finset_image_fix (fun x hx => swap_fix hαG hα'G hx)] at h₁
  have hX : AddLiveInv {α} Γ (Γ.addLive α) Γ.ghosts Γ.ghosts (.pm Γ_b) (.pm (Γ_b.addLive α)) :=
    ⟨AddCtx.addLive Γ.toLftCtx α, rfl, fun z hz => Finset.mem_singleton.mp hz ▸ hαG,
      Γ_b.addLive α, rfl, AddCtx.addLive Γ_b.toLftCtx α, hZb, AnchorT.refl _⟩
  have h₂ := h₁.addLive_pol hX hZ
    (fun z hz => Finset.mem_singleton.mp hz ▸ not_mem_allLifetimes_swap hα'S)
    (fun z hz => Finset.mem_singleton.mp hz ▸ not_mem_allLifetimes_swap hα'τ)
  rw [hsigσ κs τs' hτs'σ, hτσ] at h₂
  refine ⟨f_d, n, C, τs_k, τ_o, βs.map σ, κs.map (Option.map σ), τs', hf, hτ, ?_,
    by simp [hlenκ], hlen, fun j hj => ?_, h₂, ?_,
    PinForgetCl.addLive_swap hD hfr.1 hfresh.1
      (fun hl => hα'Γ (BC.LftCtx.live_sub_lifetimes _ _ hl)) hα'S
      (fun u hu hm => hατs u hu (BC.Value.lifetimes_subset_allLifetimes u hm)) hcl⟩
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

/-- Layout-equivalent closed, well-formed types are mixed shared subtypes of each other, at
    every polarity, in every context (`Value.LayoutEquivalent.subtypeRecV`, P-mono). -/
theorem SharedSubtypeMixed.of_layoutEquivalent {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {x y : BC.Value}
    (h : BC.Value.LayoutEquivalent D x y) (hx : x.WellFormedL D Δ.toBC)
    (hy : y.WellFormedL D Δ.toBC) (hcx : x.Closed) (hcy : y.Closed) :
    SharedSubtypeMixed D Δ Γ G ε x y :=
  SharedSubtypeMixed.of_bc_le_any
    ((h.subtypeRecV hD Δ.toBC Γ.toLftCtx ∅ hcx hcy hx hy).1.toSharedRec hD hx hcx)
    (BC.Ctx.Le.refl _)

/-- **A pin keeping the fresh lifetime at its layout occurrences survives
    `Reorg-FreshLifetime`.** The re-instantiation `τ⃗'_j` of the pin keeps every occurrence of
    `α` in `τ⃗_j` (which occurs there only inside layout annotations): it stays a
    re-instantiation in `Γ_b ∪ {α}`. The pin's own choices are renamed by the swap `σ` of `α`
    with a lifetime `α′` fresh for everything; the renamed `±` derivation is moved to
    `Γ ∪ {α}` (`SharedSubtypeMixed.addLive_pol`), and its endpoints, which differ from the
    wanted ones by the layout occurrences of `α` and `α′` only, are adjusted by layout
    equivalences (`layout_swap`). -/
theorem PinProt.addLive_keep {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_b : LftCtx}
    {f : String} {τs : List BC.Value} {τ : BC.Value} {allowDead : Bool} {α : BC.Lifetime}
    (hD : D.WellFormed) (hfresh : Γ.toLftCtx.fresh α) (hfreshb : Γ_b.toLftCtx.fresh α)
    (hατs : ∀ τ_j ∈ τs, α ∉ τ_j.lifetimes) (hατ : α ∉ τ.lifetimes)
    {f_d : BC.FunDecl} {n : Nat} {C : List BC.LftVarConstraint} {τs_k : List BC.Value}
    {τ_o : BC.Value} {βs : List BC.Lifetime} {κs : List (Option BC.Lifetime)}
    {τs' : List BC.Value}
    (hf : D.HasFunDecl f f_d) (hlτ : τs.length = f_d.typeVars.length)
    (hwτs : ∀ τ_j ∈ τs, BC.Value.WellFormed D Δ.toBC τ_j)
    (hτ : τ = .fnPtr n C τs_k τ_o)
    (hfr : BC.Fresh n βs (Γ.lifetimes ∪ Γ_b.lifetimes ∪ BC.Values.allLifetimes τs))
    (hlenκ : κs.length = f_d.lifetimes.length) (hlen : τs'.length = τs.length)
    (hre : ∀ j (hj : j < τs.length), BC.Value.LftRel (fun x y => y = x ∨
      ((y = x ∨ (¬ BC.LftLiveNonempty (Γ_b.toLftCtx.killSet Γ_b.ghosts) x ∧
        y ∈ ({none} : Finset (Option BC.Lifetime)) ∪ Γ_b.ghosts.image some)) ∧ x ≠ some α))
      τs[j] (τs'[j]'(hlen ▸ hj)))
    (hsub : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) (f_d.sig βs κs τs') τ)
    (hcall : (f_d.sig βs (if allowDead then κs.map Γ.endLft else κs)
      (if allowDead then τs'.map (BC.Value.endDeadLifetimes Γ) else τs')).CallableAt
        (live := BC.LftLiveOpt) D Δ.toBC Γ)
    (hcl : PinForgetCl D Δ Γ.toLftCtx f_d n (f_d.sig βs κs τs') τs) :
    PinProt D Δ (Γ.addLive α) (Γ_b.addLive α) f τs τ allowDead := by
  set κs₂ := if allowDead then κs.map Γ.endLft else κs with hκs₂
  have hαΓ : α ∉ Γ.toLftCtx.lifetimes := fun hm =>
    hfresh.1 ((BC.LftCtx.mem_lifetimes_iff_live _).mp hm)
  have hαb : α ∉ Γ_b.toLftCtx.lifetimes := fun hm =>
    hfreshb.1 ((BC.LftCtx.mem_lifetimes_iff_live _).mp hm)
  have hαG : α ∉ Γ.ghosts := fun hm => hfresh.1 (Γ.ghostsLive hm)
  have hαGb : α ∉ Γ_b.ghosts := fun hm => hfreshb.1 (Γ_b.ghostsLive hm)
  have hlτ' : τs'.length = f_d.typeVars.length := hlen.trans hlτ
  have hwτs' : ∀ v ∈ τs', BC.Value.WellFormed D Δ.toBC v := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact BC.Value.LftRel.wellFormed hD (hre j (hlen ▸ hj)) (hwτs _ (List.getElem_mem _))
  -- outside the layout annotations, the re-instantiated type arguments avoid `α`
  have hτs'α : ∀ v ∈ τs', α ∉ v.lifetimes := by
    intro v hv hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    rcases BC.Value.LftRel.lifetimes (P := fun a => a ∈ Γ_b.ghosts) (fun y y' a hy hy' => by
        rcases hy with rfl | ⟨rfl | ⟨-, hy⟩, -⟩
        · exact Or.inl hy'
        · exact Or.inl hy'
        · subst hy'
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, reduceCtorEq,
            Option.some.injEq, false_or] at hy
          obtain ⟨g, hg, rfl⟩ := hy
          exact Or.inr hg) (hre j (hlen ▸ hj)) hx with hx | hx
    · exact hατs _ (List.getElem_mem _) hx
    · exact hαGb hx
  -- the pinned type is well formed and closed, as the signature
  have hwS := BC.FunDecl.sig_wellFormed hD hf βs κs hlτ' hwτs'
  have hwτL : τ.WellFormedL D Δ.toBC := (hsub.wellFormedL_iff_pol hD hwS.closed).mp hwS.toL
  have hcτ : τ.Closed := (hsub.closed_iff_pol hD).mp hwS.closed
  let X : Finset Lifetime := Γ.toLftCtx.lifetimes ∪ Γ_b.toLftCtx.lifetimes ∪
    BC.Values.allLifetimes τs ∪ τ.allLifetimes ∪ (f_d.sig βs κs τs').allLifetimes ∪
    βs.toFinset ∪ (κs.filterMap id).toFinset ∪ BC.Values.allLifetimes τs' ∪ {α}
  obtain ⟨αs', hlen', -, hfr'⟩ := BC.Lifetime.exists_fresh_list X 1
  obtain ⟨α', rfl⟩ : ∃ α', αs' = [α'] := by
    match αs', hlen' with
    | [a], _ => exact ⟨a, rfl⟩
  have hα'X : α' ∉ X := hfr' α' (List.mem_singleton_self _)
  simp only [X, Finset.mem_union, Finset.mem_singleton, not_or] at hα'X
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hα'Γ, hα'b⟩, hα'τs⟩, hα'τ⟩, hα'S⟩, hα'β⟩, hα'κ⟩, hα'τs'⟩, hα'α⟩ := hα'X
  let σ := Equiv.swap α α'
  have hσ : ∀ x, x ≠ α → x ≠ α' → σ x = x := fun x h₁ h₂ => Equiv.swap_apply_of_ne_of_ne h₁ h₂
  have hσα : σ α = α' := Equiv.swap_apply_left α α'
  have hσα' : σ α' = α := Equiv.swap_apply_right α α'
  have hα'G : α' ∉ Γ.ghosts := fun hm =>
    hα'Γ ((BC.LftCtx.mem_lifetimes_iff_live _).mpr (Γ.ghostsLive hm))
  have hα'v : ∀ v ∈ τs', α' ∉ v.allLifetimes := fun v hv hx =>
    hα'τs' (by unfold BC.Values.allLifetimes; exact BC.Values.mem_foldl_allLifetimes hv hx)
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
  -- the renamed type arguments, and their layout equivalence with the original ones
  have hwσ : ∀ v : BC.Value, BC.Value.WellFormed D Δ.toBC v →
      BC.Value.WellFormed D Δ.toBC (v.substLifetimes σ) := fun v hv => by
    refine hv.of_eraseFree hD ?_
    rw [BC.Value.substLifetimes_eq_mapOpt]
    simp only [BC.Value.eraseFree, BC.Value.eraseFree_mapOptLifetimes]
  have hwτs'σ : ∀ v ∈ τs'.map (BC.Value.substLifetimes σ), BC.Value.WellFormed D Δ.toBC v := by
    intro v hv
    obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv
    exact hwσ v₀ (hwτs' v₀ hv₀)
  have hnd : (βs.map σ).Nodup := hfr.2.1.map σ.injective
  -- the `±` derivation: rename by `σ`, then add `α` live
  have hσΓ : Γ.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx :=
    (BC.LftCtx.substLifetimes_eq_self (ρ := σ) fun x hx => swap_fix hαΓ hα'Γ hx).symm
  have hσb : Γ_b.toLftCtx = BC.LftCtx.substLifetimes σ Γ_b.toLftCtx :=
    (BC.LftCtx.substLifetimes_eq_self (ρ := σ) fun x hx => swap_fix hαb hα'b hx).symm
  have h₁ := SharedSubtypeMixed.substLifetimes_pol hsub σ (Γ' := Γ) (ε' := .pm Γ_b) hσΓ
    ⟨Γ_b, rfl, hσb, fun r hr ha => by
      rwa [swap_fix hαb hα'b (by unfold BC.LftCtx.lifetimes; simp [hr])]⟩
  rw [finset_image_fix (fun x hx => swap_fix hαG hα'G hx)] at h₁
  have hX : AddLiveInv {α} Γ (Γ.addLive α) Γ.ghosts Γ.ghosts (.pm Γ_b) (.pm (Γ_b.addLive α)) :=
    ⟨AddCtx.addLive Γ.toLftCtx α, rfl, fun z hz => Finset.mem_singleton.mp hz ▸ hαG,
      Γ_b.addLive α, rfl, AddCtx.addLive Γ_b.toLftCtx α, hZb, AnchorT.refl _⟩
  have h₂ := h₁.addLive_pol hX hZ
    (fun z hz => Finset.mem_singleton.mp hz ▸ not_mem_allLifetimes_swap hα'S)
    (fun z hz => Finset.mem_singleton.mp hz ▸ not_mem_allLifetimes_swap hα'τ)
  rw [BC.FunDecl.sig_substLifetimes σ.injective] at h₂
  have hleS : BC.Value.LayoutEquivalent D (f_d.sig (βs.map σ) (κs.map (Option.map σ)) τs')
      (f_d.sig (βs.map σ) (κs.map (Option.map σ)) (τs'.map (BC.Value.substLifetimes σ))) := by
    refine BC.FunDecl.sig_layoutEquivalent (Δ := Δ.toBC) hD hf hnd _ hlτ' (by simp) hwτs' hwτs'σ
      fun i hi => ?_
    simp only [List.getElem_map]
    have hm := List.getElem_mem hi
    exact layout_swap hD (hwτs' _ hm).toL (hwτs' _ hm).closed (hτs'α _ hm) (hα'v _ hm)
  have hwS₁ := BC.FunDecl.sig_wellFormed hD hf (βs.map σ) (κs.map (Option.map σ)) hlτ' hwτs'
  have hwS₂ := BC.FunDecl.sig_wellFormed hD hf (βs.map σ) (κs.map (Option.map σ))
    (by simp [hlτ']) hwτs'σ
  have hleτ : BC.Value.LayoutEquivalent D τ (τ.substLifetimes σ) :=
    layout_swap hD hwτL hcτ hατ hα'τ
  have hwτσL : (τ.substLifetimes σ).WellFormedL D Δ.toBC := by
    rw [BC.Value.substLifetimes_eq_mapOpt]
    exact (BC.Value.WellFormedL.mapOptLifetimes_iff hD τ _ hcτ).mpr hwτL
  have hcτσ : (τ.substLifetimes σ).Closed := (hleτ.closed_iff hD).mp hcτ
  have hsubNew : SharedSubtypeGhostPol D Δ (Γ.addLive α) (.pm (Γ_b.addLive α))
      (f_d.sig (βs.map σ) (κs.map (Option.map σ)) τs') τ :=
    .transRule (SharedSubtypeMixed.of_layoutEquivalent hD hleS hwS₁.toL hwS₂.toL hwS₁.closed
        hwS₂.closed)
      (.transRule h₂ (SharedSubtypeMixed.of_layoutEquivalent hD hleτ.symm hwτσL hwτL hcτσ hcτ))
  refine ⟨f_d, n, C, τs_k, τ_o, βs.map σ, κs.map (Option.map σ), τs', hf, hτ, ?_,
    by simp [hlenκ], hlen, fun j hj => ?_, hsubNew, ?_,
    PinForgetCl.addLive_swap hD hfr.1 hfresh.1
      (fun hl => hα'Γ (BC.LftCtx.live_sub_lifetimes _ _ hl)) hα'S hατs hcl⟩
  · -- the renamed opening names are fresh for the larger contexts
    refine ⟨by simp [hfr.1], hnd, ?_⟩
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
  · -- the re-instantiation keeps `α`, live in `Γ_b ∪ {α}`: it is one in `Γ_b ∪ {α}`
    have hK := (AddCtx.addLive Γ_b.toLftCtx α).killSet hZb Γ_b.ghosts
      (fun z hz => Finset.mem_singleton.mp hz ▸ hαGb)
    refine BC.Value.LftRel.mono (fun x x' hx => ?_) (hre j hj)
    rcases hx with rfl | ⟨rfl | ⟨hx, hx'⟩, hxα⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
    · refine Or.inr ⟨fun hl => ?_, ?_⟩
      · rcases x with _ | a
        · exact hl
        · have hl' : a ∈ ((Γ_b.toLftCtx.addLive α).killSet Γ_b.ghosts).live := hl
          rw [hK.1, Finset.mem_union, Finset.mem_singleton] at hl'
          rcases hl' with h | h
          · exact hx h
          · exact hxα (by rw [h])
      · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hx' ⊢
        rcases hx' with rfl | ⟨g, hg, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨g, hg, rfl⟩
  · -- the callability, renamed along `σ` into `Γ ∪ {α}`, then adjusted on the layout
    -- occurrences of `α` and `α′` of the type arguments
    have hl : ∀ (ρ : Equiv.Perm Lifetime) Γ₀ a, BC.LftLiveOpt Γ₀ a →
        BC.LftLiveOpt (Γ₀.substLifetimes ρ) (a.map ρ) :=
      fun ρ _ _ h => (BC.LftLiveOpt.substLifetimes_iff ρ).mpr h
    let gD : Option Lifetime → Option Lifetime :=
      if allowDead then (fun a => if BC.LftDead Γ.toLftCtx a then none else a) else id
    have hτsE : (if allowDead then τs'.map (BC.Value.endDeadLifetimes Γ) else τs') =
        τs'.map (BC.Value.mapOptLifetimesNoLayout gD) := by
      by_cases had : allowDead = true
      · simp only [if_pos had, gD]
        rfl
      · simp only [if_neg had, gD]
        exact ((List.map_congr_left fun v _ => BC.Value.mapOptLifetimesNoLayout_id v).trans
          (List.map_id' τs')).symm
    have hτsE' : (if allowDead then τs'.map (BC.Value.endDeadLifetimes (Γ.addLive α)) else τs') =
        τs'.map (BC.Value.mapOptLifetimesNoLayout gD) := by
      rw [← hτsE]
      by_cases had : allowDead = true
      · simp only [if_pos had]
        refine List.map_congr_left fun v hv => endDead_congr_lifetimes fun x hx => ?_
        exact hdeadA x fun h => hτs'α v hv (h ▸ hx)
      · simp only [if_neg had]
    have hgD : ∀ a : Option Lifetime, gD (a.map σ) = (gD a).map σ := by
      intro a
      by_cases had : allowDead = true
      · simp only [gD, if_pos had]
        rcases a with _ | a
        · simp [BC.LftDead.empty]
        · by_cases ha : a = α
          · subst ha
            have hd : BC.LftDead Γ.toLftCtx (some α') := BC.LftDead.some_iff.mpr fun hl =>
              hα'Γ (BC.LftCtx.live_sub_lifetimes _ _ hl)
            have hd' : BC.LftDead Γ.toLftCtx (some a) := BC.LftDead.some_iff.mpr fun hl =>
              hαΓ (BC.LftCtx.live_sub_lifetimes _ _ hl)
            simp [hσα, hd, hd']
          · by_cases ha' : a = α'
            · subst ha'
              have hd : BC.LftDead Γ.toLftCtx (some α) := BC.LftDead.some_iff.mpr fun hl =>
                hαΓ (BC.LftCtx.live_sub_lifetimes _ _ hl)
              have hd' : BC.LftDead Γ.toLftCtx (some a) := BC.LftDead.some_iff.mpr fun hl =>
                hα'Γ (BC.LftCtx.live_sub_lifetimes _ _ hl)
              simp [hσα', hd, hd']
            · simp only [Option.map_some, hσ a ha ha']
              split_ifs
              · rfl
              · simp [hσ a ha ha']
      · simp only [gD, if_neg had, id]
    have hliveOpt : ∀ a : Option Lifetime, BC.LftLiveOpt Γ.toLftCtx a →
        BC.LftLiveOpt (Γ.addLive α).toLftCtx (a.map σ) := by
      intro a ha
      rcases a with _ | a
      · trivial
      · have ha' : a ∈ Γ.toLftCtx.live := ha
        have ham := BC.LftCtx.live_sub_lifetimes _ _ ha'
        have hσa : σ a = a := hσ a (fun h => hαΓ (h ▸ ham)) (fun h => hα'Γ (h ▸ ham))
        show σ a ∈ insert α Γ.toLftCtx.live
        rw [hσa]
        exact Finset.mem_insert_of_mem ha'
    have hc' := BC.Value.CallableAt.mapOpt hcall (Γ' := (Γ.addLive α).toLftCtx)
      (g := Option.map σ) hliveOpt
    rw [← BC.Value.substLifetimes_eq_mapOpt, BC.FunDecl.sig_substLifetimes σ.injective,
      hτsE] at hc'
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
    rw [hκeq, hτsE']
    -- the type arguments are layout equivalent to their renamings
    have hwE : ∀ v : BC.Value, BC.Value.WellFormed D Δ.toBC v →
        BC.Value.WellFormed D Δ.toBC (v.mapOptLifetimesNoLayout gD) :=
      fun v hv => BC.Value.wellFormed_mapOptLifetimesNoLayout hD gD hv
    refine BC.Value.LayoutEquivalent.callableAt_left ?_ hl hc'
    refine BC.FunDecl.sig_layoutEquivalent (Δ := Δ.toBC) hD hf hnd _ (by simp [hlτ']) (by simp)
      (fun v hv => ?_) (fun v hv => ?_) fun i hi => ?_
    · obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv
      exact hwE v₀ (hwτs' v₀ hv₀)
    · obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv
      obtain ⟨v₁, hv₁, rfl⟩ := List.mem_map.mp hv₀
      exact hwσ _ (hwE v₁ (hwτs' v₁ hv₁))
    · simp only [List.getElem_map]
      have hm := List.getElem_mem (by simpa using hi : i < τs'.length)
      set v := τs'[i]'(by simpa using hi) with hvdef
      have hcomm : (v.mapOptLifetimesNoLayout gD).substLifetimes σ =
          (v.substLifetimes σ).mapOptLifetimesNoLayout gD := by
        rw [BC.Value.substLifetimes_eq_mapOpt, BC.Value.substLifetimes_eq_mapOpt]
        exact (BC.Value.mapOptLifetimesNoLayout_mapOpt (fun a => hgD a) v).symm
      rw [hcomm]
      have hoff : BC.Value.OffLayoutEq (v.substLifetimes σ) v := by
        rw [BC.Value.substLifetimes_eq_mapOpt]
        refine BC.Value.OffLayoutEq.of_mapOpt rfl v fun x hx => ?_
        simp only [Option.map_some, Option.some.injEq]
        exact hσ x (fun h => hτs'α v hm (h ▸ hx))
          (fun h => hα'v v hm (h ▸ BC.Value.lifetimes_subset_allLifetimes v hx))
      have hwv := hwE v (hwτs' v hm)
      have hwv' := hwE _ (hwσ v (hwτs' v hm))
      exact ((hoff.mapNoLayout gD).layoutEquivalent hD _ _ hwv'.toL hwv.toL hwv'.closed
        hwv.closed).symm

/-- **A pin survives `Reorg-FreshLifetime`** (spec § 6 PS-8), for well-formed type arguments of
    the declared arity: adding a fresh live lifetime `α`, which occurs in the type arguments and
    in the pinned type at most inside layout annotations, keeps the pin. The re-instantiation
    of the pin is first made to keep `α` at its layout occurrences in the type arguments
    (`Values.LftRel.keepLayout`; the new instantiated signature is layout equivalent to the old
    one), then `PinProt.addLive_keep` applies. -/
theorem PinProt.addLive_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_b : LftCtx} {f : String}
    {τs : List BC.Value} {τ : BC.Value} {allowDead : Bool} {α : BC.Lifetime}
    (hD : D.WellFormed) (hlτ : ∃ f_d, D.HasFunDecl f f_d ∧ τs.length = f_d.typeVars.length)
    (hwτs : ∀ τ_j ∈ τs, BC.Value.WellFormed D Δ.toBC τ_j)
    (hfresh : Γ.toLftCtx.fresh α) (hfreshb : Γ_b.toLftCtx.fresh α)
    (hατs : ∀ τ_j ∈ τs, α ∉ τ_j.lifetimes) (hατ : α ∉ τ.lifetimes)
    (h : PinProt D Δ Γ Γ_b f τs τ allowDead) :
    PinProt D Δ (Γ.addLive α) (Γ_b.addLive α) f τs τ allowDead := by
  obtain ⟨f_d, n, C, τs_k, τ_o, βs, κs, τs', hf, hτ, hfr, hlenκ, hlen, hre, hsub, hcall,
    hcl⟩ := h
  have hlτ' : τs.length = f_d.typeVars.length := by
    obtain ⟨f_d₀, hf₀, hl₀⟩ := hlτ
    rwa [Option.some.inj (hf.symm.trans hf₀)]
  obtain ⟨τs₂, hlen₂, hre₂, hoff⟩ := BC.Values.LftRel.keepLayout (a := α) hlen hre hατs
  have hwτs' : ∀ v ∈ τs', BC.Value.WellFormed D Δ.toBC v :=
    ReinstDead.wellFormed_list hD hlen hre hwτs
  have hwτs₂ : ∀ v ∈ τs₂, BC.Value.WellFormed D Δ.toBC v := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact BC.Value.LftRel.wellFormed hD (hre₂ j (hlen₂ ▸ hj)) (hwτs _ (List.getElem_mem _))
  -- the instantiated signatures at `τ⃗₂` and at `τ⃗'`, both mapped outside the layout
  -- annotations, are layout equivalent
  have hE : ∀ (g : Option Lifetime → Option Lifetime) (κs₀ : List (Option Lifetime)),
      BC.Value.LayoutEquivalent D (f_d.sig βs κs₀ (τs₂.map (BC.Value.mapOptLifetimesNoLayout g)))
        (f_d.sig βs κs₀ (τs'.map (BC.Value.mapOptLifetimesNoLayout g))) := by
    intro g κs₀
    refine BC.FunDecl.sig_layoutEquivalent (Δ := Δ.toBC) hD hf hfr.2.1 κs₀ (by simp [hlen₂, hlτ'])
      (by simp [hlen₂, hlen]) (fun v hv => ?_) (fun v hv => ?_) fun j hj => ?_
    · obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv
      exact BC.Value.wellFormed_mapOptLifetimesNoLayout hD g (hwτs₂ v₀ hv₀)
    · obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv
      exact BC.Value.wellFormed_mapOptLifetimesNoLayout hD g (hwτs' v₀ hv₀)
    · simp only [List.getElem_map]
      have hj' : j < τs.length := by simpa [hlen₂] using hj
      have hw₂ := BC.Value.wellFormed_mapOptLifetimesNoLayout hD g
        (hwτs₂ _ (List.getElem_mem (hlen₂ ▸ hj')))
      have hw' := BC.Value.wellFormed_mapOptLifetimesNoLayout hD g
        (hwτs' _ (List.getElem_mem (hlen ▸ hj')))
      exact (((hoff j hj').mapNoLayout g).layoutEquivalent hD _ _ hw'.toL hw₂.toL hw'.closed
        hw₂.closed).symm
  have hmapId : ∀ vs : List BC.Value, vs.map (BC.Value.mapOptLifetimesNoLayout id) = vs :=
    fun vs => (List.map_congr_left fun v _ => BC.Value.mapOptLifetimesNoLayout_id v).trans
      (List.map_id' vs)
  -- the `±` derivation at `τ⃗₂`
  have hsub₂ : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) (f_d.sig βs κs τs₂) τ := by
    have hle := hE id κs
    rw [hmapId, hmapId] at hle
    have hwS₂ := BC.FunDecl.sig_wellFormed hD hf βs κs (hlen₂.trans hlτ') hwτs₂
    have hwS' := BC.FunDecl.sig_wellFormed hD hf βs κs (hlen.trans hlτ') hwτs'
    exact .transRule (SharedSubtypeMixed.of_layoutEquivalent hD hle hwS₂.toL hwS'.toL
      hwS₂.closed hwS'.closed) hsub
  -- the callability at `τ⃗₂`
  have hcall₂ : (f_d.sig βs (if allowDead then κs.map Γ.endLft else κs)
      (if allowDead then τs₂.map (BC.Value.endDeadLifetimes Γ) else τs₂)).CallableAt
        (live := BC.LftLiveOpt) D Δ.toBC Γ := by
    have hl : ∀ (ρ : Equiv.Perm Lifetime) Γ₀ a, BC.LftLiveOpt Γ₀ a →
        BC.LftLiveOpt (Γ₀.substLifetimes ρ) (a.map ρ) :=
      fun ρ _ _ h => (BC.LftLiveOpt.substLifetimes_iff ρ).mpr h
    by_cases had : allowDead = true
    · simp only [if_pos had] at hcall ⊢
      exact (hE _ _).callableAt_left hl hcall
    · simp only [if_neg had] at hcall ⊢
      have hle := hE id κs
      rw [hmapId, hmapId] at hle
      exact hle.callableAt_left hl hcall
  -- the forget clause at `τ⃗₂`: the constraints of the signature do not depend on the type
  -- arguments
  have hcl₂ : PinForgetCl D Δ Γ.toLftCtx f_d n (f_d.sig βs κs τs₂) τs :=
    PinForgetCl.changeSig (K := Γ.toLftCtx) (n := n) (fun C₀ ts t hsig => by
      simp only [BC.FunDecl.sig] at hsig
      injection hsig with hn hC
      exact ⟨C₀, _, _, by simp only [BC.FunDecl.sig]; rw [← hn, ← hC], fun _ _ => rfl⟩) hcl
  exact PinProt.addLive_keep hD hfresh hfreshb hατs hατ hf hlτ' hwτs hτ hfr hlenκ hlen₂ hre₂
    hsub₂ hcall₂ hcl₂

/-- A pin survives `Reorg-FreshLifetime` (`PinProt.addLive_wf` at `Γ_b = Γ`). -/
theorem Pin.addLive_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {f : String}
    {τs : List BC.Value} {τ : BC.Value} {allowDead : Bool} {α : BC.Lifetime}
    (hD : D.WellFormed) (hlτ : ∃ f_d, D.HasFunDecl f f_d ∧ τs.length = f_d.typeVars.length)
    (hwτs : ∀ τ_j ∈ τs, BC.Value.WellFormed D Δ.toBC τ_j)
    (hfresh : Γ.toLftCtx.fresh α) (hατs : ∀ τ_j ∈ τs, α ∉ τ_j.lifetimes)
    (hατ : α ∉ τ.lifetimes)
    (h : Pin D Δ Γ f τs τ allowDead) : Pin D Δ (Γ.addLive α) f τs τ allowDead :=
  PinProt.addLive_wf hD hlτ hwτs hfresh hfresh hατs hατ h

end BorrowCheck.LLBCA

end
