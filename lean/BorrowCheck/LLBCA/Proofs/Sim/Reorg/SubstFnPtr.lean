module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstExtend
public import BorrowCheck.BC.Proofs.SigWellFormed
public import BorrowCheck.BC.Proofs.SigRename
public import BorrowCheck.BC.Proofs.Callable
public import BorrowCheck.LLBCA.Proofs.EmptyInst

@[expose] public section

/-!
# Renaming the components of a function pointer

Tools for `Value.WellFormed.fnPtr_substLifetimes` (`Reorg/Substitution.lean`): a
renaming compatible with the context transports the function-pointer clause.

* Closing a binder commutes with any renaming, provided the image of the closed
  lifetimes is fresh for the renamed result (`BC.Value.substLifetimes_closeBody_fresh`);
  hence an instantiated signature renames to an instantiated signature
  (`BC.FunDecl.sig_substLifetimes_fresh`).
* Callability is transported along any lifetime map preserving validity
  (`BC.Value.CallableAt.mapOpt`).
* A compatible renaming extends to a compatible renaming of the context with a fresh
  lifetime placed below the live ones, sending it to a given fresh lifetime
  (`LftSubstCompat.freshBelow_renaming`).
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)
open scoped Classical

/-! ### Closing a binder under a renaming -/

/-- Closing at `γ⃗` then renaming is closing the renamed body at the image `γ⃗'` of
    `γ⃗`, when `γ⃗'` is fresh for the renamed result. -/
theorem BC.Value.substLifetimes_closeBody_fresh {B : BC.Value} (hB : B.Closed)
    (f : Lifetime → Lifetime) {γs γs' : List Lifetime} (hmap : γs.map f = γs')
    (hnd : γs'.Nodup)
    (hfr : ∀ x ∈ γs', x ∉ ((B.closeBody γs).substLifetimes f).allLifetimes) :
    (B.closeBody γs).substLifetimes f = (B.substLifetimes f).closeBody γs' := by
  have h₁ : ((B.closeBody γs).substLifetimes f).openBody (γs'.map some) =
      B.substLifetimes f := by
    rw [← hmap, ← BC.Value.substLifetimes_openBody, BC.Value.openBody_closeBody γs hB]
  calc (B.closeBody γs).substLifetimes f
      = (((B.closeBody γs).substLifetimes f).openBody (γs'.map some)).closeBody γs' :=
        (BC.Value.closeBody_openBody hnd hfr).symm
    _ = (B.substLifetimes f).closeBody γs' := by rw [h₁]

/-- `BC.Value.substLifetimes_closeBody_fresh` for constraints. -/
theorem BC.LftVarConstraint.substLifetimes_closeBody_fresh {C : List BC.LftVarConstraint}
    (hC : BC.LftVarConstraint.Closed C) (f : Lifetime → Lifetime) {γs γs' : List Lifetime}
    (hmap : γs.map f = γs') (hnd : γs'.Nodup)
    (hfr : ∀ x ∈ γs', x ∉ BC.LftVarConstraint.lifetimes
      (BC.LftVarConstraint.substLifetimes f (BC.LftVarConstraint.closeBody γs C))) :
    BC.LftVarConstraint.substLifetimes f (BC.LftVarConstraint.closeBody γs C) =
      BC.LftVarConstraint.closeBody γs' (BC.LftVarConstraint.substLifetimes f C) := by
  have h₁ : BC.LftVarConstraint.openBody (γs'.map some)
      (BC.LftVarConstraint.substLifetimes f (BC.LftVarConstraint.closeBody γs C)) =
      BC.LftVarConstraint.substLifetimes f C := by
    rw [← hmap, ← BC.LftVarConstraint.substLifetimes_openBody,
      BC.LftVarConstraint.openBody_closeBody γs hC]
  calc BC.LftVarConstraint.substLifetimes f (BC.LftVarConstraint.closeBody γs C)
      = BC.LftVarConstraint.closeBody γs' (BC.LftVarConstraint.openBody (γs'.map some)
          (BC.LftVarConstraint.substLifetimes f (BC.LftVarConstraint.closeBody γs C))) :=
        (BC.LftVarConstraint.closeBody_openBody hnd hfr).symm
    _ = BC.LftVarConstraint.closeBody γs' (BC.LftVarConstraint.substLifetimes f C) := by
        rw [h₁]

private theorem ofOpt_map_rename' (σ : Lifetime → Lifetime) (αs : List (Option Lifetime)) :
    (αs.map BC.LftVar.ofOpt).map (Option.map (BC.LftVar.rename σ)) =
      (αs.map (Option.map σ)).map BC.LftVar.ofOpt := by
  simp only [List.map_map]
  refine List.map_congr_left (fun a _ => ?_)
  rcases a with _ | a <;> rfl

/-- **An instantiated signature renames to an instantiated signature**, the bound
    lifetimes `γ⃗` becoming their images `γ⃗'`, provided `γ⃗'` is fresh for the renamed
    signature. -/
theorem BC.FunDecl.sig_substLifetimes_fresh {D : BC.DeclCtx} (hD : D.WellFormed) {f : String}
    {f_d : BC.FunDecl} (hf : D.HasFunDecl f f_d) {γs γs' : List Lifetime}
    {αs : List (Option Lifetime)} {τs : List BC.Value} (hτs : ∀ τ ∈ τs, τ.Closed)
    (g : Lifetime → Lifetime) (hmap : γs.map g = γs') (hnd : γs'.Nodup)
    (hfr : ∀ x ∈ γs', x ∉ ((f_d.sig γs αs τs).substLifetimes g).allLifetimes) :
    (f_d.sig γs αs τs).substLifetimes g =
      f_d.sig γs' (αs.map (Option.map g)) (τs.map (BC.Value.substLifetimes g)) := by
  have hwf := hD.2 f f_d hf
  have hdecl : ∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output],
      τ.WellFormed D f_d.binders.boundTyVarCtx := by
    intro τ hτ
    have hτwf : τ.WellFormed D f_d.tyVarCtx := hwf.2.2.2.2.2.2.2.2.2.2.1 τ (by
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hτ ⊢
      rcases hτ with ⟨p, hp, rfl⟩ | rfl
      · exact Or.inl ⟨p, Or.inl hp, rfl⟩
      · exact Or.inr rfl)
    exact (BC.Value.WellFormed.names_congr (BC.FunDecl.binders_boundTyVarCtx_names f_d) τ).mpr
      hτwf
  have hclosed : ∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output],
      (τ.substDecl f_d.binders (αs.map BC.LftVar.ofOpt) τs).Closed := fun τ hτ =>
    BC.Value.LC_substDecl τ [] _ τs (hdecl τ hτ).closed
      (fun _ hα => BC.LftVar.closed_of_mem_map_ofOpt hα) (BC.Values.LC_iff.mpr hτs)
  have hlen : γs.length = γs'.length := by rw [← hmap, List.length_map]
  simp only [BC.FunDecl.sig, BC.Value.substLifetimes_fnPtr] at hfr ⊢
  obtain ⟨hC, hτs', hτ'⟩ := BC.Value.allLifetimes_fnPtr_components (n := γs.length)
    (C := BC.LftVarConstraint.substLifetimes g
      (BC.LftOptConstraint.closeBody γs (f_d.instConstraints αs)))
    (τs := (f_d.inputs.map fun p =>
      (p.2.substDecl f_d.binders (αs.map BC.LftVar.ofOpt) τs).closeBody γs).map
        (BC.Value.substLifetimes g))
    (τ := ((f_d.output.substDecl f_d.binders (αs.map BC.LftVar.ofOpt) τs).closeBody γs).substLifetimes g)
  rw [hlen]
  congr 1
  · simp only [BC.LftOptConstraint.closeBody]
    rw [BC.LftVarConstraint.substLifetimes_closeBody_fresh
        (BC.LftVarConstraint.closed_map_toVar _) g hmap hnd
        (fun x hx hm => hfr x hx (hC x hm)),
      BC.LftOptConstraint.toVar_substLifetimes, BC.FunDecl.instConstraints_substLifetimes]
  · simp only [List.map_map, Function.comp_def]
    refine List.map_congr_left fun p hp => ?_
    rw [BC.Value.substLifetimes_closeBody_fresh
        (hclosed p.2 (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.snd) hp))) g hmap hnd
        (fun x hx hm => hfr x hx (hτs' _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩,
          rfl⟩) x hm)),
      BC.Value.substDecl_substLifetimes, ofOpt_map_rename', List.map_map]
    rfl
  · rw [BC.Value.substLifetimes_closeBody_fresh (hclosed f_d.output (by simp)) g hmap hnd
        (fun x hx hm => hfr x hx (hτ' x hm)),
      BC.Value.substDecl_substLifetimes, ofOpt_map_rename', List.map_map]

/-! ### Callability along lifetime maps -/

/-- **Callability is transported along any lifetime map preserving validity.** The
    binder of a function pointer is reopened at lifetimes fresh for the image, the
    map sending the original opening lifetimes to them. -/
theorem BC.Value.CallableAt.mapOpt {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx}
    {τ : BC.Value} (h : τ.CallableAt (live := BC.LftLiveOpt) D Δ Γ) :
    ∀ {Γ' : LftCtx} {g : Option Lifetime → Option Lifetime},
      (∀ a, BC.LftLiveOpt Γ a → BC.LftLiveOpt Γ' (g a)) →
      (τ.mapOptLifetimes g).CallableAt (live := BC.LftLiveOpt) D Δ Γ' := by
  induction h with
  | lit he =>
      intro Γ' g _
      subst he
      simp only [BC.Value.mapOptLifetimes]
      exact .lit rfl
  | var he hv =>
      intro Γ' g _
      subst he
      simp only [BC.Value.mapOptLifetimes]
      exact .var rfl hv
  | tuple he _ ih =>
      intro Γ' g hg
      subst he
      simp only [BC.Value.mapOptLifetimes]
      exact .tuple rfl fun i hi => by
        simpa only [List.getElem_map] using ih i (by simpa using hi) hg
  | @mutBorrow Γ v α τ_p τ_c he hα _ _ ihp ihc =>
      intro Γ' g hg
      subst he
      refine .mutBorrow (α := g α) ?_ (hg _ hα) (ihp hg) (ihc hg)
      simp only [BC.Value.mapOptLifetimes, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.mapFree_ofOpt]
  | @shrBorrow Γ v α τ he hα _ ih =>
      intro Γ' g hg
      subst he
      refine .shrBorrow (α := g α) ?_ (hg _ hα) (ih hg)
      simp only [BC.Value.mapOptLifetimes, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.mapFree_ofOpt]
  | box he _ ih =>
      intro Γ' g hg
      subst he
      simp only [BC.Value.mapOptLifetimes]
      exact .box rfl (ih hg)
  | @adt Γ v T T_d αs τs he hd hc hαs _ ih =>
      intro Γ' g hg
      subst he
      simp only [BC.Value.mapOptLifetimes]
      have hαs' : (αs.map BC.LftVar.ofOpt).map (BC.LftVar.mapFree g) =
          (αs.map g).map BC.LftVar.ofOpt := by
        simp only [List.map_map, Function.comp_def, BC.LftVar.mapFree_ofOpt]
      rw [hαs']
      exact .adt rfl hd hc (fun i hi => by
          have := hg _ (hαs i (by simpa using hi))
          simp only [List.getElem_map]
          exact this)
        (fun j hj => by simpa only [List.getElem_map] using ih j (by simpa using hj) hg)
  | cons he _ ih =>
      intro Γ' g hg
      subst he
      simp only [BC.Value.mapOptLifetimes]
      exact .cons rfl fun k hk => by
        simpa only [List.getElem_map] using ih k (by simpa using hk) hg
  | @fnPtr Γ v n C τs τ βs he hfr _ _ ihs ih =>
      intro Γ' g hg
      subst he
      obtain ⟨βs', hfr'⟩ := BC.Fresh.exists
        (Γ'.lifetimes ∪ ((BC.Value.fnPtr n C τs τ).mapOptLifetimes g).allLifetimes) n
      have hlen : βs.length = βs'.length := by rw [hfr.1, hfr'.1]
      let g' : Option Lifetime → Option Lifetime := fun o => match o with
        | some a => if hm : a ∈ βs then
            some (βs'[βs.idxOf a]'(by rw [← hlen]; exact List.idxOf_lt_length_iff.mpr hm))
          else g (some a)
        | none => g none
      have hmap : (βs.map some).map g' = βs'.map some := by
        apply List.ext_getElem (by simp [hlen])
        intro i h₁ h₂
        simp only [List.getElem_map, g', dif_pos (List.getElem_mem _)]
        congr 1
        congr 1
        exact hfr.2.1.idxOf_getElem i _
      have hout : ∀ x, x ∉ βs → g' (some x) = g (some x) := fun x hx => by
        simp only [g', dif_neg hx]
      have hg' : ∀ a, BC.LftLiveOpt (Γ.addLives βs) a → BC.LftLiveOpt (Γ'.addLives βs') (g' a) := by
        intro a ha
        rcases a with _ | a
        · exact BC.LftLiveOpt.addLives (hg none trivial)
        · by_cases hm : a ∈ βs
          · simp only [g', dif_pos hm]
            exact BC.LftLive.addLives_iff.mpr (Or.inr (List.getElem_mem _))
          · rw [hout a hm]
            refine BC.LftLiveOpt.addLives (hg _ ?_)
            exact (BC.LftLive.addLives_iff.mp ha).resolve_right hm
      obtain ⟨-, hlτs, hlτ⟩ := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C)
        (τs := τs) (τ := τ)
      have hopen : ∀ x : BC.Value, (∀ y ∈ x.allLifetimes, y ∈ (BC.Value.fnPtr n C τs τ).allLifetimes) →
          (x.openBody (βs.map some)).mapOptLifetimes g' =
            (x.mapOptLifetimes g).openBody (βs'.map some) := by
        intro x hx
        rw [BC.Value.openBody, BC.Value.mapOptLifetimes_openLft, hmap,
          BC.Value.mapOptLifetimes_congr (f := g') (g := g) rfl x fun y hy =>
            hout y fun hm => hfr.not_mem hm (Finset.mem_union_right _ (hx y hy))]
        rfl
      simp only [BC.Value.mapOptLifetimes]
      refine .fnPtr rfl (by simpa only [BC.Value.mapOptLifetimes] using hfr') (fun k hk => ?_) ?_
      · have hk' : k < τs.length := by simpa using hk
        have := ihs k hk' hg'
        rw [hopen _ (hlτs _ (List.getElem_mem hk'))] at this
        simpa only [List.getElem_map] using this
      · have := ih hg'
        rw [hopen _ hlτ] at this
        exact this

/-! ### Lifetimes of types -/

/-- A property of the inspected lifetimes of a type holds at every lifetime position
    (`Value.LftsSat`). -/
theorem BC.Value.lftsSat_of_lifetimes {Q : Lifetime → Prop} :
    ∀ τ : BC.Value, (∀ a ∈ τ.lifetimes, Q a) →
      τ.LftsSat (fun α => ∀ a, α = some (.free a) → Q a) := by
  have hv : ∀ x : Option BC.LftVar, (∀ a ∈ BC.LftVar.freeLifetimes x, Q a) →
      ∀ a, x = some (.free a) → Q a := by
    rintro x h a rfl
    exact h a (by simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
  have hl : ∀ τs : List BC.Value, (∀ τ ∈ τs, (∀ a ∈ τ.lifetimes, Q a) →
        τ.LftsSat (fun α => ∀ a, α = some (.free a) → Q a)) →
      (∀ a ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅, Q a) →
      BC.Values.LftsSat (fun α => ∀ a, α = some (.free a) → Q a) τs := by
    intro τs ih h
    rw [BC.Values.lftsSat_iff]
    exact fun τ hτ => ih τ hτ fun a ha =>
      h a (BC.Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨τ, hτ, ha⟩))
  intro τ
  induction τ using BC.Value.induct with
  | lit l => intro _; trivial
  | var x => intro _; trivial
  | symbolic s l => intro _; trivial
  | bot τ _ => intro _; trivial
  | tuple τs ih =>
      intro h
      simp only [BC.Value.lifetimes] at h
      exact hl τs ih h
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      simp only [BC.Value.lifetimes, Finset.mem_union] at h
      exact ⟨hv α fun a ha => h a (Or.inl (Or.inl ha)),
        ihp fun a ha => h a (Or.inl (Or.inr ha)), ihc fun a ha => h a (Or.inr ha)⟩
  | shrBorrow α τ ih =>
      intro h
      simp only [BC.Value.lifetimes, Finset.mem_union] at h
      exact ⟨hv α fun a ha => h a (Or.inl ha), ih fun a ha => h a (Or.inr ha)⟩
  | mutLoan α τ ih =>
      intro h
      simp only [BC.Value.lifetimes, Finset.mem_union] at h
      exact ⟨hv α fun a ha => h a (Or.inl ha), ih fun a ha => h a (Or.inr ha)⟩
  | shrLoan α τ ih =>
      intro h
      simp only [BC.Value.lifetimes, Finset.mem_union] at h
      exact ⟨hv α fun a ha => h a (Or.inl ha), ih fun a ha => h a (Or.inr ha)⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro h
      simp only [BC.Value.lifetimes, Finset.mem_union] at h
      exact ⟨hv α fun a ha => h a (Or.inl (Or.inl (Or.inl ha))),
        hv β fun a ha => h a (Or.inl (Or.inr ha)),
        ihp fun a ha => h a (Or.inl (Or.inl (Or.inr ha))), ihf fun a ha => h a (Or.inr ha)⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro h
      simp only [BC.Value.lifetimes, Finset.mem_union] at h
      exact ⟨hv α fun a ha => h a (Or.inl (Or.inl (Or.inl (Or.inl ha)))),
        hv β fun a ha => h a (Or.inl (Or.inr ha)),
        ihp fun a ha => h a (Or.inl (Or.inl (Or.inl (Or.inr ha)))),
        ihc fun a ha => h a (Or.inl (Or.inl (Or.inr ha))), ihf fun a ha => h a (Or.inr ha)⟩
  | box τ ih =>
      intro h
      simp only [BC.Value.lifetimes] at h
      exact ih h
  | adt T αs τs ih =>
      intro h
      simp only [BC.Value.lifetimes, Finset.mem_union] at h
      refine ⟨fun α hα => hv α fun a ha => h a (Or.inl ?_),
        hl τs ih fun a ha => h a (Or.inr ha)⟩
      simp only [List.mem_toFinset, List.mem_flatMap]
      exact ⟨α, hα, by simpa [BC.LftVar.freeLifetimes] using ha⟩
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [BC.Value.lifetimes] at h
      exact hl υs ihυ h
  | fnPtr n C τs τ ih ihτ =>
      intro h
      simp only [BC.Value.lifetimes, Finset.mem_union] at h
      refine ⟨fun a ha a' he => ?_, hl τs ih fun a ha => h a (Or.inl (Or.inr ha)),
        ihτ fun a ha => h a (Or.inr ha)⟩
      injection he with he
      injection he with he
      exact he ▸ h a (Or.inl (Or.inl ha))
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [BC.Value.lifetimes, Finset.mem_union] at h
      exact ⟨ih₀ fun a ha => h a (Or.inl ha), ih₁ fun a ha => h a (Or.inr ha)⟩

/-! ### A fresh lifetime below the live ones -/

/-- **Renaming a context with a fresh lifetime below the live ones.** A renaming `σ`
    compatible with `Γ` extends to a renaming compatible with `Γ.freshBelow γ₀`,
    sending `γ₀` to a lifetime `γ` fresh for the image, agreeing with `σ` outside `γ₀`
    and the `σ`-preimages of `γ` (which are dead and sent to a fresh dead lifetime),
    whose image is `σ(Γ).freshBelow γ`. -/
theorem LftSubstCompat.freshBelow_renaming {σ : Lifetime → Lifetime} {Γ : LftCtx}
    (hc : LftSubstCompat σ Γ) {γ₀ γ : Lifetime} (hγ₀ : γ₀ ∉ Γ.live)
    (hγ : γ ∉ Γ.live.image σ) :
    ∃ σγ : Lifetime → Lifetime, σγ γ₀ = γ ∧
      (∀ x, x ≠ γ₀ → σ x ≠ γ → σγ x = σ x) ∧
      LftSubstCompat σγ (Γ.freshBelow γ₀) ∧
      (Γ.freshBelow γ₀).substLifetimes σγ = (Γ.substLifetimes σ).freshBelow γ := by
  obtain ⟨ωs, hωs⟩ := BC.Fresh.exists (Γ.live.image σ ∪ {γ}) 1
  obtain ⟨ω, rfl⟩ := List.length_eq_one_iff.mp hωs.1
  have hω := hωs.not_mem (List.mem_singleton_self ω)
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hω
  obtain ⟨hωΓ, hωγ⟩ := hω
  let σγ : Lifetime → Lifetime := fun x => if x = γ₀ then γ else if σ x = γ then ω else σ x
  have hσγ₀ : σγ γ₀ = γ := by simp [σγ]
  have hagree : ∀ x, x ≠ γ₀ → σ x ≠ γ → σγ x = σ x := fun x h₁ h₂ => by
    simp [σγ, h₁, h₂]
  have hσΓ : ∀ x ∈ Γ.live, σ x ≠ γ := fun x hx he => hγ (he ▸ Finset.mem_image_of_mem σ hx)
  have hlive : ∀ x ∈ Γ.live, x ≠ γ₀ := fun x hx he => hγ₀ (he ▸ hx)
  have hΓσγ : ∀ x ∈ Γ.live, σγ x = σ x := fun x hx => hagree x (hlive x hx) (hσΓ x hx)
  -- `γ₀` is the only preimage of `γ`
  have hpreγ : ∀ x, σγ x = γ → x = γ₀ := by
    intro x hx
    by_contra hne
    simp only [σγ, if_neg hne] at hx
    split at hx
    · exact hωγ hx
    · contradiction
  -- the preimages of `ω` are dead
  have hpreω : ∀ x, x ≠ γ₀ → σγ x = ω → x ∉ Γ.live := by
    intro x hne hx hl
    simp only [σγ, if_neg hne] at hx
    split at hx
    · exact hσΓ x hl (by assumption)
    · exact hωΓ (hx ▸ Finset.mem_image_of_mem σ hl)
  have hfbLive : ∀ x, x ∈ (Γ.freshBelow γ₀).live ↔ x = γ₀ ∨ x ∈ Γ.live := fun x => by
    change x ∈ insert γ₀ Γ.live ↔ _
    rw [Finset.mem_insert]
  have hdeadFb : ∀ x, x ≠ γ₀ → x ∉ Γ.live → BC.LftDead (Γ.freshBelow γ₀) (some x) :=
    fun x h₁ h₂ => .mem fun hm => ((hfbLive x).mp hm).elim h₁ h₂
  have hcompat : LftSubstCompat σγ (Γ.freshBelow γ₀) := by
    refine ⟨fun a b hσ hb => ?_, fun a b hσ => ?_⟩
    · rw [BC.LftLive, hfbLive] at hb ⊢
      rcases hb with rfl | hb
      · exact Or.inl (hpreγ a (hσ.trans hσγ₀))
      · right
        have hb' : σγ b = σ b := hΓσγ b hb
        by_cases ha₀ : a = γ₀
        · exact (hσΓ b hb (by rw [← hb', ← hσ, ha₀, hσγ₀])).elim
        · by_cases haγ : σ a = γ
          · have : σγ a = ω := by simp [σγ, ha₀, haγ]
            exact (hωΓ (by rw [← this, hσ, hb']; exact Finset.mem_image_of_mem σ hb)).elim
          · rw [hagree a ha₀ haγ, hb'] at hσ
            exact hc.live a b hσ hb
    · by_cases ha₀ : a = γ₀
      · subst ha₀
        exact .refl (congrArg some (hpreγ b (hσ.symm.trans hσγ₀)).symm)
      · by_cases hb₀ : b = γ₀
        · subst hb₀
          exact .refl (congrArg some (hpreγ a (hσ.trans hσγ₀)))
        · by_cases haω : σγ a = ω
          · exact .deadLe (hdeadFb a ha₀ (hpreω a ha₀ haω))
          · have haγ : σ a ≠ γ := fun h => haω (by simp [σγ, ha₀, h])
            have hbω : σγ b ≠ ω := fun h => haω (hσ.trans h)
            have hbγ : σ b ≠ γ := fun h => hbω (by simp [σγ, hb₀, h])
            rw [hagree a ha₀ haγ, hagree b hb₀ hbγ] at hσ
            rcases BC.LftLe.dead_or_of_constraints_subset (Γ' := Γ.freshBelow γ₀)
                (fun _ h => Finset.mem_union_left _ h) (hc.lftLe a b hσ) with hd | hle
            · exact .deadLe (hdeadFb a ha₀ (BC.LftDead.not_live hd))
            · exact hle
  refine ⟨σγ, hσγ₀, hagree, hcompat, BC.LftCtx.ext ?_ ?_ ?_⟩
  · change (insert γ₀ Γ.live).image σγ = insert γ (Γ.live.image σ)
    rw [Finset.image_insert, hσγ₀, Finset.image_congr fun x hx => hΓσγ x hx]
  · change Γ.frozen.image σγ = Γ.frozen.image σ
    exact Finset.image_congr fun x hx => hΓσγ x (Γ.frozenLive hx)
  · change (Γ.constraints ∪ Γ.live.image (fun l => (⟨γ₀, l⟩ : BC.LftConstraint))).image
        (BC.LftConstraint.substLifetimes σγ) =
      Γ.constraints.image (BC.LftConstraint.substLifetimes σ) ∪
        (Γ.live.image σ).image (fun l => (⟨γ, l⟩ : BC.LftConstraint))
    rw [Finset.image_union, Finset.image_image, Finset.image_image]
    congr 1
    · refine Finset.image_congr fun c hc' => ?_
      have := Γ.liveValid c hc'
      simp only [BC.LftConstraint.substLifetimes, hΓσγ _ this.1, hΓσγ _ this.2]
    · refine Finset.image_congr fun l hl => ?_
      simp only [Function.comp, BC.LftConstraint.substLifetimes, hσγ₀, hΓσγ l hl]

end BorrowCheck.LLBCA

end
