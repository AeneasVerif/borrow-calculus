module

public import BorrowCheck.BL.Spec.FromBC
public import BorrowCheck.BL.Spec.FnGamma
public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.HR.CallPtrInst
public import BorrowCheck.BC.Proofs.FnPtrSame
public import BorrowCheck.BC.Proofs.SigRename

@[expose] public section

set_option linter.unusedSectionVars false

/-! Function pointers: the servers of a pointer type. A declared function `g` serves a pointer type `τ`
    read through `ρ` at `w` when BC itself derives a signature of `g` below `τ` in a context that `w`
    models through `ρ`. -/

namespace BorrowCheck.BL.FromBC

open BorrowCheck.BC

/-- The binder names of a signature can be chosen fresh for any finite set. -/
theorem IsSig.rechoose {D : DeclCtx} {g : String} {τs : List Ty} {σ : Ty} (h : IsSig D g τs σ)
    (Y : Finset Lifetime) :
    ∃ f_d βs κs, D.HasFunDecl g f_d ∧ τs.length = f_d.typeVars.length ∧ κs.length = f_d.lifetimes.length ∧
      σ = f_d.sig βs κs τs ∧ Fresh βs.length βs (Y ∪ Tys.fullLifetimes τs) := by
  obtain ⟨f_d, βs, κs, hf, htv, hnd, hdj, hκ, rfl⟩ := h
  obtain ⟨βs', hlen, hnd', hfr⟩ :=
    Lifetime.exists_fresh_list (Y ∪ Tys.fullLifetimes τs ∪ βs.toFinset ∪ (κs.filterMap id).toFinset) βs.length
  have hdisj : ∀ β ∈ βs, β ∉ βs' := fun β hβ hβ' => hfr β hβ' (by simp [hβ])
  have hα : ∀ x ∈ βs', some x ∉ κs := fun x hx hk =>
    hfr x hx (Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨some x, hk, rfl⟩)))
  have hτ : ∀ x ∈ βs', ∀ v ∈ τs, x ∉ v.fullLifetimes := fun x hx v hv hxv =>
    hfr x hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (by unfold Tys.fullLifetimes; exact Tys.mem_foldl_union_iff.2 (.inr ⟨v, hv, hxv⟩)))))
  have e := FunDecl.sig_rename_fresh f_d (τs := τs) (Lifetime.swapList βs βs')
    (Lifetime.swapList_map hnd hnd' hdisj hlen.symm) (fun _ h₁ h₂ => Lifetime.swapList_fix h₁ h₂) hα hτ hdj
  refine ⟨f_d, βs', κs.map (Option.map (Lifetime.swapList βs βs')), hf, htv, by simpa using hκ, e.symm,
    ⟨rfl, hnd', ?_⟩⟩
  ext x
  simp only [Finset.mem_inter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and]
  exact fun hx hY => hfr x hx (by simp at hY ⊢; tauto)

theorem SigArgs.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {g : String} {τs : List Ty} {σ : Ty}
    (hle : Ctx.Le Γ Γ') (h : SigArgs D Δ Γ g τs σ) : SigArgs D Δ Γ' g τs σ := fun f_d hf j hj =>
  let ⟨h₁, h₂, h₃, h₄, h₅⟩ := h f_d hf j hj
  ⟨h₁, h₂, h₃, h₄, fun hfo n C ts t e => (h₅ hfo n C ts t e).mono hle⟩

section Serves
variable {W : Type*} {A : Type} [Worlds W A]

/-- The live lifetimes of `Γ₁` or `Γ₂` whose atom is alive at `w`, with the constraints of both between
    them. -/
noncomputable def LftCtx.mergeAt (w : W) (ρ : Option Lifetime → A) (Γ₁ Γ₂ : LftCtx) : LftCtx where
  live := (Γ₁.live ∪ Γ₂.live).filter fun x => Worlds.dead w (ρ (some x)) = false
  frozen := ∅
  constraints := (Γ₁.constraints ∪ Γ₂.constraints).filter fun c =>
    c.shorter ∈ (Γ₁.live ∪ Γ₂.live).filter (fun x => Worlds.dead w (ρ (some x)) = false) ∧
      c.longer ∈ (Γ₁.live ∪ Γ₂.live).filter (fun x => Worlds.dead w (ρ (some x)) = false)
  frozenLive := Finset.empty_subset _
  liveValid := fun _ hc => (Finset.mem_filter.1 hc).2

theorem LftCtx.mem_mergeAt_live {w : W} {ρ : Option Lifetime → A} {Γ₁ Γ₂ : LftCtx} {x : Lifetime} :
    x ∈ (LftCtx.mergeAt w ρ Γ₁ Γ₂).live ↔
      (x ∈ Γ₁.live ∨ x ∈ Γ₂.live) ∧ Worlds.dead w (ρ (some x)) = false := by
  simp [LftCtx.mergeAt]

theorem dead_mergeAt {w : W} {ρ : Option Lifetime → A} {Γ₁ Γ₂ : LftCtx} (h₁ : Models ρ Γ₁ w)
    {α : Option Lifetime} (hα : LftDead (LftCtx.mergeAt w ρ Γ₁ Γ₂) α) : Worlds.dead w (ρ α) = true := by
  cases hα with
  | @dead x e hx =>
    subst e
    rw [LftCtx.mem_mergeAt_live] at hx
    by_cases hd : Worlds.dead w (ρ (some x)) = true
    · exact hd
    · have hl : ¬ (x ∈ Γ₁.live ∨ x ∈ Γ₂.live) := fun h => hx ⟨h, by simpa using hd⟩
      exact h₁.dead (.dead rfl fun h => hl (.inl h))
  | emptyDead e => exact h₁.dead (.emptyDead e)

theorem le_mergeAt {w : W} {ρ : Option Lifetime → A} {Γ₁ Γ₂ : LftCtx}
    (h₁ : Models ρ Γ₁ w) (h₂ : Models ρ Γ₂ w) : ∀ {α β : Option Lifetime},
    LftLe (LftCtx.mergeAt w ρ Γ₁ Γ₂) α β →
      ∀ v, w ≤ v → Worlds.dead v (ρ β) = true → Worlds.dead v (ρ α) = true
  | _, _, .refl => fun _ _ h => h
  | _, _, .assum hc => by
    rcases Finset.mem_union.1 (Finset.mem_filter.1 hc).1 with hc | hc
    · exact h₁.le (.assum hc)
    · exact h₂.le (.assum hc)
  | _, _, .trans k₁ k₂ => fun u hu h => le_mergeAt h₁ h₂ k₁ u hu (le_mergeAt h₁ h₂ k₂ u hu h)
  | _, _, .deadLe hd => fun _ hu _ => Worlds.dead_mono hu (dead_mergeAt h₁ hd)

theorem models_mergeAt {w : W} {ρ : Option Lifetime → A} {Γ₁ Γ₂ : LftCtx}
    (h₁ : Models ρ Γ₁ w) (h₂ : Models ρ Γ₂ w) : Models ρ (LftCtx.mergeAt w ρ Γ₁ Γ₂) w :=
  ⟨le_mergeAt h₁ h₂, dead_mergeAt h₁⟩

theorem Ctx.Le.mergeAt_left {w : W} {ρ : Option Lifetime → A} {Γ₁ Γ₂ : LftCtx}
    (h₁ : Models ρ Γ₁ w) : Ctx.Le Γ₁ (LftCtx.mergeAt w ρ Γ₁ Γ₂) := by
  refine ⟨fun c hc => ?_, fun x hx => .dead rfl fun hm => ?_⟩
  · have hv := Γ₁.liveValid c hc
    by_cases hs : c.shorter ∈ (LftCtx.mergeAt w ρ Γ₁ Γ₂).live
    · by_cases hl : c.longer ∈ (LftCtx.mergeAt w ρ Γ₁ Γ₂).live
      · exact .assum (Finset.mem_filter.2 ⟨Finset.mem_union_left _ hc, hs, hl⟩)
      · exfalso
        have hld : Worlds.dead w (ρ (some c.longer)) = true := by
          by_contra hn
          exact hl (LftCtx.mem_mergeAt_live.2 ⟨.inl hv.2, by simpa using hn⟩)
        have := h₁.le (.assum hc) w le_rfl hld
        rw [LftCtx.mem_mergeAt_live] at hs
        simp [hs.2] at this
    · exact .deadLe (.dead rfl hs)
  · rw [LftCtx.mem_mergeAt_live] at hm
    have := h₁.dead (.dead rfl hx)
    simp [hm.2] at this

theorem Ctx.Le.mergeAt_right {w : W} {ρ : Option Lifetime → A} {Γ₁ Γ₂ : LftCtx}
    (h₂ : Models ρ Γ₂ w) : Ctx.Le Γ₂ (LftCtx.mergeAt w ρ Γ₁ Γ₂) := by
  have e : LftCtx.mergeAt w ρ Γ₁ Γ₂ = LftCtx.mergeAt w ρ Γ₂ Γ₁ := by
    simp only [LftCtx.mergeAt, Finset.union_comm]
  rw [e]
  exact Ctx.Le.mergeAt_left h₂

/-- `Subtype-FnPtr` for the servers: a server of `τ` serves every BC supertype of `τ` in a context modelled
    by the same world. -/
theorem Serves.trans {D : DeclCtx} {Δ : TyVarCtx} {w : W} {g : String} {τs : List Ty} {ρ : Option Lifetime → A}
    {Γ : LftCtx} {τ τ' : Ty} (h : Serves D Δ w g τs ρ τ) (hm : Models ρ Γ w)
    (hd : SubtypeM D Δ Γ ∅ .fnptr τ τ') : Serves D Δ w g τs ρ τ' :=
  let ⟨σ, Γ₁, hs, hm₁, ha, hd₁⟩ := h
  ⟨σ, LftCtx.mergeAt w ρ Γ₁ Γ, hs, models_mergeAt hm₁ hm, ha.mono (Ctx.Le.mergeAt_left hm₁),
    .trans (hd₁.mono (Ctx.Le.mergeAt_left hm₁)) (hd.mono (Ctx.Le.mergeAt_right hm))⟩

/-- At a call: the server's derivation, in a context `Γm` that weakens the caller's `Γ`, keeps its
    lifetimes with live atoms, is modelled by the same world, and below which a fresh `γ` is placed;
    the binder names of the signature fresh, as `FunDecl.callPtr_collapse` asks. -/
theorem Serves.pin {D : DeclCtx} {Δ : TyVarCtx} {x : W} {g : String} {τs : List Ty} {ρ : Option Lifetime → A}
    {Γ : LftCtx} {τ : Ty} (h : Serves D Δ x g τs ρ τ) (hm : Models ρ Γ x) :
    ∃ Γm γ f_d βs κs, Models ρ Γm x ∧ Ctx.Le Γ Γm ∧
      (∀ α ∈ Γ.live, Worlds.dead x (ρ (some α)) = false → α ∈ Γm.live) ∧
      (∀ α ∈ Γm.live, Worlds.dead x (ρ (some α)) = false) ∧ γ ∉ Γm.live ∧
      γ ∉ (f_d.sig βs κs τs).fullLifetimes ∧ γ ∉ τ.fullLifetimes ∧ γ ∉ Tys.fullLifetimes τs ∧
      D.HasFunDecl g f_d ∧ τs.length = f_d.typeVars.length ∧ κs.length = f_d.lifetimes.length ∧
      Fresh βs.length βs ((Γm.freshBelow γ).lifetimes ∪ Tys.fullLifetimes τs) ∧
      SigArgs D Δ Γm g τs (f_d.sig βs κs τs) ∧
      SharedSubtype D Δ (Γm.freshBelow γ) (f_d.sig βs κs τs) τ := by
  obtain ⟨σ, Γ₁, hs, hm₁, ha, hd⟩ := h
  set Γm := LftCtx.mergeAt x ρ Γ₁ Γ
  obtain ⟨γ, hγ⟩ := Lifetime.exists_fresh (Γm.live ∪ σ.fullLifetimes ∪ τ.fullLifetimes ∪ Tys.fullLifetimes τs)
  simp only [Finset.mem_union, not_or] at hγ
  obtain ⟨f_d, βs, κs, hf, htv, hκ, rfl, hfr⟩ := hs.rechoose (Γm.freshBelow γ).lifetimes
  refine ⟨Γm, γ, f_d, βs, κs, models_mergeAt hm₁ hm, Ctx.Le.mergeAt_right hm,
    fun α hα hl => LftCtx.mem_mergeAt_live.2 ⟨.inr hα, hl⟩, fun α hα => (LftCtx.mem_mergeAt_live.1 hα).2,
    hγ.1.1.1, hγ.1.1.2, hγ.1.2, hγ.2, hf, htv, hκ, hfr, ha.mono (Ctx.Le.mergeAt_left hm₁), ?_⟩
  exact SubtypeM.fnptr_toShared ((hd.mono (Ctx.Le.mergeAt_left hm₁)).weaken_freshBelow hγ.1.1.1 hγ.1.1.2 hγ.1.2)

theorem dead_freshBelow_update {w : W} {ρ : Option Lifetime → A} {Γ : LftCtx} {γ : Lifetime} {a : A}
    (hm : Models ρ Γ w) {α : Option Lifetime} (hα : LftDead (Γ.freshBelow γ) α) :
    Worlds.dead w (Function.update ρ (some γ) a α) = true := by
  cases hα with
  | @dead x e hx =>
    subst e
    have hxγ : x ≠ γ := fun h => hx (h ▸ Finset.mem_insert_self _ _)
    rw [Function.update_of_ne (fun h => hxγ (Option.some.inj h))]
    exact hm.dead (.dead rfl fun h => hx (Finset.mem_insert_of_mem h))
  | emptyDead e =>
    subst e
    rw [Function.update_of_ne (by simp)]
    exact hm.dead (.emptyDead rfl)

theorem le_freshBelow_update {w : W} {ρ : Option Lifetime → A} {Γ : LftCtx} {γ : Lifetime} {a : A}
    (hm : Models ρ Γ w) (hγ : γ ∉ Γ.live)
    (ha : ∀ y ∈ Γ.live, ∀ v, w ≤ v → Worlds.dead v (ρ (some y)) = true → Worlds.dead v a = true) :
    ∀ {α β : Option Lifetime}, LftLe (Γ.freshBelow γ) α β → ∀ v, w ≤ v →
      Worlds.dead v (Function.update ρ (some γ) a β) = true →
        Worlds.dead v (Function.update ρ (some γ) a α) = true
  | _, _, .refl => fun _ _ h => h
  | _, _, .assum hc => by
    have hne : ∀ {y}, y ∈ Γ.live → (some y : Option Lifetime) ≠ some γ := fun hy e =>
      hγ (Option.some.inj e ▸ hy)
    rcases Finset.mem_union.1 hc with hc | hc
    · have hv := Γ.liveValid _ hc
      rw [Function.update_of_ne (hne hv.1), Function.update_of_ne (hne hv.2)]
      exact hm.le (.assum hc)
    · obtain ⟨l, hl, e⟩ := Finset.mem_image.1 hc
      simp only [LftConstraint.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [Function.update_self, Function.update_of_ne (hne hl)]
      exact ha _ hl
  | _, _, .trans k₁ k₂ => fun u hu h =>
    le_freshBelow_update hm hγ ha k₁ u hu (le_freshBelow_update hm hγ ha k₂ u hu h)
  | _, _, .deadLe hd => fun _ hu _ => Worlds.dead_mono hu (dead_freshBelow_update hm hd)

/-- A fresh `γ` read as an atom `a` that dies no later than every live lifetime of `Γ`. -/
theorem models_freshBelow {w : W} {ρ : Option Lifetime → A} {Γ : LftCtx} {γ : Lifetime} {a : A}
    (hm : Models ρ Γ w) (hγ : γ ∉ Γ.live)
    (ha : ∀ y ∈ Γ.live, ∀ v, w ≤ v → Worlds.dead v (ρ (some y)) = true → Worlds.dead v a = true) :
    Models (Function.update ρ (some γ) a) (Γ.freshBelow γ) w :=
  ⟨le_freshBelow_update hm hγ ha, dead_freshBelow_update hm⟩

/-- BC's facts on the type arguments of a callee entered through a pointer, in the context `Ξ` of the call. -/
def CallArgs (D : DeclCtx) (Δ : TyVarCtx) (f_d : FunDecl) (Ξ : LftCtx) (τs : List Ty) : Prop :=
  τs.length = f_d.typeVars.length ∧ ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ ∧ τs[j].symbolicIds = ∅ ∧
    τs[j].LiveLifetimes Ξ ∧ (f_d.varIsMove j = true → τs[j].Moveable D Δ) ∧
    (f_d.varIsCopy j = true → Copyable D Δ τs[j]) ∧ (f_d.varIsForget j = true → Forgettable D Δ Ξ ∅ false τs[j])

theorem Ty.replaceDead_freshBelow_live {Γ : LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live) :
    ∀ τ : Ty, (Ty.replaceDead (Γ.freshBelow γ) γ τ).LiveLifetimes (Γ.freshBelow γ) := by
  intro τ
  have hall : ∀ τ : Ty, τ.allLifetimes (fun _ => True) := by
    intro τ
    induction τ using Ty.induct with
    | tuple τs ih => simp only [Ty.allLifetimes]; exact fun τ hτ => ih τ hτ
    | adt T αs τs ih => simp only [Ty.allLifetimes]; exact ⟨fun _ _ => trivial, fun τ hτ => ih τ hτ⟩
    | cons T n τs υs _ ihυ => simp only [Ty.allLifetimes]; exact fun υ hυ => ihυ υ hυ
    | variants T τs V _ ihV => simp only [Ty.allLifetimes]; exact fun υs hυs υ hυ => ihV υs hυs υ hυ
    | fnPtr n C τs τ ihs ih => simp only [Ty.allLifetimes]; exact ⟨fun _ _ => ⟨trivial, trivial⟩, fun τ hτ => ihs τ hτ, ih⟩
    | _ => simp_all [Ty.allLifetimes]
  unfold Ty.LiveLifetimes Ty.replaceDead
  refine Ty.allLifetimes_mapOptLifetimes (P := fun _ => True) (fun α _ => ?_) τ (hall τ)
  have hl : ∀ a, LftLiveOpt (Γ.freshBelow γ) ((Γ.freshBelow γ).replaceDead γ a) := fun a => by
    obtain ⟨l, e, hl⟩ := LftCtx.substDead_live_freshBelow Γ γ a
    rw [LftCtx.substDead_freshBelow_eq hγ, e]; exact hl
  rcases α with _ | (a | b)
  · exact LftLiveOptV_ofOpt.mpr (hl none)
  · exact LftLiveOptV_ofOpt.mpr (hl (some a))
  · trivial

/-- **The callee's type arguments at a call through a server**: the `replace_dead` images of the reading in the
    merged context below `γ` keep BC's premises of `Rv-FnPtr`, the forget clause by `Forgettable.callPtr_inst`. -/
theorem callArgs_of_pin {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {g : String} {f_d : FunDecl}
    (hf : D.HasFunDecl g f_d) {Γm : LftCtx} {γ : Lifetime} (hγ : γ ∉ Γm.live) {βs : List Lifetime}
    {κs : List (Option Lifetime)} {τv : List Ty} (htv : τv.length = f_d.typeVars.length)
    (hγσ : γ ∉ (f_d.sig βs κs τv).fullLifetimes) (hγτ : γ ∉ Tys.fullLifetimes τv)
    (ha : SigArgs D Δ Γm g τv (f_d.sig βs κs τv))
    {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ_out : Ty}
    (hpin : SharedSubtype D Δ (Γm.freshBelow γ) (f_d.sig βs κs τv) (.fnPtr n C τs τ_out))
    (hwV : (Ty.fnPtr n C τs τ_out).WellFormed D Δ) (hγV : γ ∉ (Ty.fnPtr n C τs τ_out).fullLifetimes)
    {αs : List Lifetime} (hαlen : αs.length = n) (hαlive : ∀ α ∈ αs, LftLive Γm α)
    (hclosed : LftVarConstraint.Closed (LftVarConstraint.open (αs.map some) 0 C))
    (hsat : Γm.SatisfiesList (LftVarConstraint.openFree (αs.map some) C)) :
    CallArgs D Δ f_d (Γm.freshBelow γ) (τv.map (Ty.replaceDead (Γm.freshBelow γ) γ)) := by
  classical
  have hRD : ∀ x, ∃ y, (Γm.freshBelow γ).replaceDead γ (some x) = some y := fun x => by
    obtain ⟨l, e, -⟩ := LftCtx.substDead_live_freshBelow Γm γ (some x)
    exact ⟨l, by rw [LftCtx.substDead_freshBelow_eq hγ, e]⟩
  have hwτ : ∀ τ ∈ τv, τ.WellFormed D Δ := fun τ hτ => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
    exact (ha f_d hf j hj).1
  obtain ⟨n₀, C₀, ts₀, t₀, hsig⟩ : ∃ n₀ C₀ ts₀ t₀, f_d.sig βs κs τv = .fnPtr n₀ C₀ ts₀ t₀ := ⟨_, _, _, _, rfl⟩
  have hwσ := FunDecl.sig_wellFormed hD hf (Δ := Δ) βs κs htv hwτ
  rw [hsig] at hwσ hpin hγσ
  have hγC : γ ∉ LftVarConstraint.lifetimes C := fun h => hγV (by
    rw [Ty.fullLifetimes]; exact Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hγC₀ : γ ∉ LftVarConstraint.lifetimes C₀ := fun h => hγσ (by
    rw [Ty.fullLifetimes]; exact Finset.mem_union_left _ (Finset.mem_union_left _ h))
  refine ⟨by simpa using htv, fun j hj => ?_⟩
  have hj' : j < τv.length := by simpa using hj
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ha f_d hf j hj'
  simp only [List.getElem_map]
  refine ⟨Ty.wellFormed_mapOptLifetimes hD _ h₁, by rw [Ty.replaceDead, Ty.symbolicIds_mapOptLifetimes]; exact h₂,
    Ty.replaceDead_freshBelow_live hγ _, fun hmv => Ty.Moveable.mapOpt_slots _ _ (h₃ hmv).2 (h₃ hmv).1,
    fun hc => by rw [Ty.replaceDead]; exact Copyable.mapOpt (h₄ hc) fun x _ => hRD x, fun hfo => ?_⟩
  have hgc := h₅ hfo n₀ C₀ ts₀ t₀ (by rw [hsig])
  have hγτj : γ ∉ τv[j].fullLifetimes := fun h => hγτ (Tys.mem_foldl_fullLifetimes (List.getElem_mem hj') h)
  obtain ⟨γ', hγ'⟩ := Lifetime.exists_fresh (insert γ (Γm.freshBelow γ).live)
  simp only [Finset.mem_insert, not_or] at hγ'
  have hgc' := hgc.morph (LftMorph.freshBelow_away hγ hγ'.2) fun x hx => by
    have hxγ : x ≠ γ := fun e => hγ (e ▸ hx)
    simp only [hxγ, ite_false]; exact Finset.mem_insert_of_mem hx
  rw [LftVarConstraint.substLifetimes_eq_self fun x hx => by simp [show x ≠ γ from fun e => hγC₀ (e ▸ hx)],
    Ty.substLifetimes_eq_self fun x hx => by simp [show x ≠ γ from fun e => hγτj (e ▸ hx)]] at hgc'
  obtain ⟨βs', γ'', hγ'', hfr', hforg⟩ := hgc'
  simp only [Finset.mem_union, not_or] at hγ''
  obtain ⟨γ₂, hγ₂⟩ := Lifetime.exists_fresh ((Γm.freshBelow γ).lifetimes ∪ (Ty.fnPtr n₀ C₀ ts₀ t₀).fullLifetimes ∪
    (Ty.fnPtr n C τs τ_out).fullLifetimes ∪ αs.toFinset ∪ βs'.toFinset)
  have hγ₂' : γ₂ ∉ (Γm.freshBelow γ).lifetimes ∪ (Ty.fnPtr n₀ C₀ ts₀ t₀).fullLifetimes ∪
      (Ty.fnPtr n C τs τ_out).fullLifetimes ∪ αs.toFinset := fun h => hγ₂ (Finset.mem_union_left _ h)
  obtain ⟨ζs, hζlen, hζlive, hsat₀⟩ := SharedSubtype.callPtr_satisfies_source hγ hpin hwV hαlen hαlive hclosed hsat
    hγC hγ₂'
  have hcl₀ : LftVarConstraint.Closed (LftVarConstraint.open (βs'.map some) 0 C₀) := by
    have hl := Ty.ClosedIn.toLCv (A := []) hwσ.closed
    simp only [Ty.LCv, Tys.LCv_iff] at hl
    exact LftVarConstraint.closed_openBody_of_closedIn hfr'.1 hl.1
  refine Forgettable.callPtr_inst hζlen (fun h => hγ₂ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ h))))) hζlive hsat₀
    hγ''.1 hγ''.2.1 (hfr'.mono fun x hx => ?_) (fun h => hγ₂ (Finset.mem_union_right _ (List.mem_toFinset.2 h)))
    hcl₀ hforg
  simp only [Finset.mem_union, Finset.mem_singleton] at hx ⊢
  rcases hx with ((hx | hx) | hx) | hx
  · exact .inl (.inl hx)
  · exact .inl (.inr hx)
  · exact .inr (.inr hx)
  · rcases Finset.mem_insert.1 (Ty.fullLifetimes_mapOpt_substDead_subset _ _ _ hx) with hx | hx
    · exact .inl (.inr hx)
    · exact .inr (.inl hx)

/-- `Eval-CallPtr` through a server at type arguments `τv`: the callee instantiated at the `replace_dead` images of
    `τv` in the merged context below `γ`, with BC's premises on them there. -/
theorem Serves.callTy {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {x : W} {g : String} {τv : List Ty}
    {ρ : Option Lifetime → A} {Γ : LftCtx} {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ_out : Ty}
    {αs : List Lifetime} (h : Serves D Δ x g τv ρ (.fnPtr n C τs τ_out)) (hm : Models ρ Γ x)
    (hlive : ∀ α ∈ Γ.live, Worlds.dead x (ρ (some α)) = false)
    (hwV : (Ty.fnPtr n C τs τ_out).WellFormed D Δ)
    (hαlen : αs.length = n) (hαlive : ∀ α ∈ αs, LftLive Γ α)
    (hclosed : LftVarConstraint.Closed (LftVarConstraint.open (αs.map some) 0 C))
    (hsat : Γ.SatisfiesList (LftVarConstraint.openFree (αs.map some) C))
    (hlivek : ∀ Γ' : LftCtx, Γ.live ⊆ Γ'.live → ∀ τ ∈ τs, (τ.open (αs.map some)).LiveLifetimes Γ')
    (hliveout : ∀ Γ' : LftCtx, Γ.live ⊆ Γ'.live → (τ_out.open (αs.map some)).LiveLifetimes Γ') :
    ∃ Γm γ f_d lγ, Models ρ Γm x ∧ Ctx.Le Γ Γm ∧ Γ.live ⊆ Γm.live ∧
      (∀ α ∈ Γm.live, Worlds.dead x (ρ (some α)) = false) ∧ γ ∉ Γm.live ∧
      D.HasFunDecl g f_d ∧ CallArgs D Δ f_d (Γm.freshBelow γ) (τv.map (Ty.replaceDead (Γm.freshBelow γ) γ)) ∧
      lγ.length = f_d.lifetimes.length ∧
      (∀ α ∈ lγ, LftLive (Γm.freshBelow γ) α) ∧ f_d.inputs.length = τs.length ∧
      (∀ c ∈ f_d.lifetimeConstraints,
        LftLe (Γm.freshBelow γ) (f_d.lftSubst lγ c.shorter) (f_d.lftSubst lγ c.longer)) ∧
      (∀ k (hk : k < τs.length) y τ_k, f_d.inputs[k]? = some (y, τ_k) →
        Subtype D Δ (Γm.freshBelow γ) ∅ (τs[k].open (αs.map some))
          (Ty.substFunDecl f_d lγ (τv.map (Ty.replaceDead (Γm.freshBelow γ) γ)) τ_k)) ∧
      Subtype D Δ (Γm.freshBelow γ) ∅
        (Ty.substFunDecl f_d lγ (τv.map (Ty.replaceDead (Γm.freshBelow γ) γ)) f_d.output)
        (τ_out.open (αs.map some)) := by
  obtain ⟨Γm, γ, f_d, βs, κs, hmm, hle, hkeep, hal, hγ, hγσ, hγV, hγτ, hf, htv, hκ, hfr, ha, hpin⟩ := h.pin hm
  have hsub : Γ.live ⊆ Γm.live := fun α hα => hkeep α hα (hlive α hα)
  have hwτ : ∀ τ ∈ τv, τ.WellFormed D Δ := fun τ hτ => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
    exact (ha f_d hf j hj).1
  have hsatm : Γm.SatisfiesList (LftVarConstraint.openFree (αs.map some) C) :=
    fun c hc => (LftMorph.of_ctxLe hle).lftLe (hsat c hc)
  obtain ⟨lγ, hlen, hl, hin, hcons, hargs, -, hout⟩ :=
    FunDecl.callPtr_collapse hD hf hγ hfr hκ htv hwτ hpin hwV hαlen
      (fun α hα => hsub (hαlive α hα)) hclosed hsatm (hlivek Γm hsub) (hliveout Γm hsub)
  exact ⟨Γm, γ, f_d, lγ, hmm, hle, hsub, hal, hγ, hf,
    callArgs_of_pin hD hf hγ htv hγσ hγτ ha hpin hwV hγV hαlen (fun α hα => hsub (hαlive α hα)) hclosed hsatm,
    hlen, hl, hin, hcons, hargs, hout.1⟩

end Serves

end BorrowCheck.BL.FromBC
