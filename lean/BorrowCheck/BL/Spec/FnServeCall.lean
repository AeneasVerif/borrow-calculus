module

public import BorrowCheck.BL.Spec.FnServeStep
public import BorrowCheck.BL.Spec.HerMap

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L0: a call through a pointer, read in the merged context: the caller's BC facts carried along the collapse. -/

namespace BorrowCheck.BL.FromBC

open BorrowCheck.BC

variable {W : Type*} {A : Type} [Worlds W A]

theorem Ty.open_substLifetimes (c : Lifetime → Lifetime) (αs : List Lifetime) (τ : Ty) :
    (τ.substLifetimes c).open ((αs.map c).map some) = (τ.open (αs.map some)).substLifetimes c := by
  rw [Ty.substLifetimes_openLft c (αs.map some) τ 0]; simp [Function.comp_def]

/-- **The call through a server, from the caller's context.** The caller's facts about its pointer type `τc`
    (BC's `Eval-CallPtr` premises in `Γ`) give the callee's facts in the merged context, read at `c`, at the
    `replace_dead` images `τi` of the reading. -/
theorem Serves.callMerged {D : DeclCtx} (hD : D.WellFormed) {v : W} {g : String} {τv : List Ty}
    {ρm : Option Lifetime → A}
    {Γ Γm : LftCtx} {c : Lifetime → Lifetime} {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ_out : Ty}
    {αs : List Lifetime}
    (hS : Serves D .empty v g τv ρm ((Ty.fnPtr n C τs τ_out).substLifetimes c))
    (hm : Models ρm Γm v)
    (hliveM : ∀ a ∈ Γm.live, Worlds.dead v (ρm (some a)) = false)
    (hmor : LftMorph (Option.map c) Γ Γm) (hcl : ∀ a ∈ Γ.live, c a ∈ Γm.live)
    (hwV : (Ty.fnPtr n C τs τ_out).WellFormed D .empty)
    (hαlen : αs.length = n) (hαlive : ∀ α ∈ αs, LftLive Γ α)
    (hsat : Γ.SatisfiesList (LftVarConstraint.openFree (αs.map some) C))
    (hlivek : ∀ τ ∈ τs, (τ.open (αs.map some)).LiveLifetimes Γ)
    (hliveout : (τ_out.open (αs.map some)).LiveLifetimes Γ) :
    ∃ Γm' γ f_d lγ τi, Models ρm Γm' v ∧ Ctx.Le Γm Γm' ∧ Γm.live ⊆ Γm'.live ∧
      (∀ α ∈ Γm'.live, Worlds.dead v (ρm (some α)) = false) ∧ γ ∉ Γm'.live ∧
      D.HasFunDecl g f_d ∧ τi.map Ty.shape = τv.map Ty.shape ∧ CallArgs D .empty f_d (Γm'.freshBelow γ) τi ∧
      lγ.length = f_d.lifetimes.length ∧
      (∀ α ∈ lγ, LftLive (Γm'.freshBelow γ) α) ∧ f_d.inputs.length = τs.length ∧
      (∀ c ∈ f_d.lifetimeConstraints,
        LftLe (Γm'.freshBelow γ) (f_d.lftSubst lγ c.shorter) (f_d.lftSubst lγ c.longer)) ∧
      (∀ k (hk : k < τs.length) y τ_k, f_d.inputs[k]? = some (y, τ_k) →
        Subtype D .empty (Γm'.freshBelow γ) ∅ ((τs[k].open (αs.map some)).substLifetimes c)
          (Ty.substFunDecl f_d lγ τi τ_k)) ∧
      Subtype D .empty (Γm'.freshBelow γ) ∅ (Ty.substFunDecl f_d lγ τi f_d.output)
        ((τ_out.open (αs.map some)).substLifetimes c) := by
  have hwV' := hwV.substLifetimes c
  have hcons : (Ty.fnPtr n C τs τ_out).substLifetimes c =
      Ty.fnPtr n (LftVarConstraint.mapFree (Option.map c) C) (τs.map (Ty.substLifetimes c))
        (τ_out.substLifetimes c) := by
    rw [Ty.substLifetimes_fnPtr, LftVarConstraint.substLifetimes_eq_mapFree]
  rw [hcons] at hS hwV'
  have hsat' : Γm.SatisfiesList (LftVarConstraint.openFree ((αs.map c).map some)
      (LftVarConstraint.mapFree (Option.map c) C)) := by
    have e := LftVarConstraint.openFree_mapFree_collapse (σ := c) (sd := fun a => a) (RD := Option.map c)
      (fun _ => rfl) (βs := αs) rfl C
    rw [LftVarConstraint.mapFree_id] at e
    rw [← e]
    intro k hk
    obtain ⟨k₀, hk₀, rfl⟩ := List.mem_map.1 hk
    exact hmor.lftLe (hsat k₀ hk₀)
  obtain ⟨Γm', γ, f_d, lγ, h₁, h₂, h₃, hal, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₂, h₁₃⟩ :=
    Serves.callTy hD hS hm hliveM hwV' (αs := αs.map c) (by simp [hαlen])
      (fun α hα => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hα
        exact hcl a (hαlive a ha))
      (fnPtr_closedC hwV' _ (by simp [hαlen])) hsat'
      (fun Γ' hΓ' τ hτ => by
        obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.1 hτ
        rw [Ty.open_substLifetimes]
        exact Ty.LiveLifetimes.rename (fun a ha => hΓ' (hcl a ha)) (hlivek τ₀ hτ₀))
      (fun Γ' hΓ' => by
        rw [Ty.open_substLifetimes]
        exact Ty.LiveLifetimes.rename (fun a ha => hΓ' (hcl a ha)) hliveout)
  refine ⟨Γm', γ, f_d, lγ, _, h₁, h₂, h₃, hal, h₄, h₅, ?_, h₆, h₇, h₈, by simpa using h₉, h₁₀,
    fun k hk y τ_k hy => ?_, ?_⟩
  · rw [List.map_map]
    exact List.map_congr_left fun t _ => by
      simp only [Function.comp_apply]; rw [Ty.replaceDead, Ty.shape_mapOptLifetimes]
  · have := h₁₂ k (by simpa using hk) y τ_k hy
    simp only [List.getElem_map] at this
    rwa [Ty.open_substLifetimes] at this
  · rwa [Ty.open_substLifetimes] at h₁₃

theorem Ty.LiveLifetimes.mem {Γ : LftCtx} {τ : Ty} (h : τ.LiveLifetimes Γ) : ∀ α ∈ τ.lifetimes, α ∈ Γ.live := by
  have h' : τ.allLifetimes (fun x => LftLiveOptV Γ x ∨ x = none) :=
    Ty.allLifetimes_mono (fun _ hx => .inl hx) τ h
  intro α hα
  rcases (Ty.allLifetimes_iff_lifetimes (P := fun x => LftLiveOptV Γ x ∨ x = none) (.inr rfl)
    (fun _ => .inl trivial) τ).1 h' α hα with h | h
  · simpa [LftLiveOptV, LftVar.toFree?, LftLiveOpt] using h
  · cases h

/-- **An argument read in the merged naming.** A type whose lifetimes are live in the caller's context, read by the
    caller, is below its renaming read through the merged naming with any atom at the fresh lifetime. -/
theorem ptr_arg_le [Adts] {w : W} {ι : Interp A} {ρm : Option Lifetime → A} {Γ Γm : LftCtx}
    {c : Lifetime → Lifetime} {γ : Lifetime} {a : A} (h0 : ρm none = ι.lft none)
    (hcl : ∀ x ∈ Γ.live, c x ∈ Γm.live) (hγ : γ ∉ Γm.live)
    (hde : ∀ x, ∀ u, w ≤ u → Worlds.dead u (ρm (some (c x))) = Worlds.dead u (ι.lft (some x)))
    {τ : Ty} (hτ : τ.LiveLifetimes Γ) :
    w ⊩ shareIn ι τ ≤ₕ shareIn { ι with lft := Function.update ρm (some γ) a } (τ.substLifetimes c) := by
  have e : shareIn { ι with lft := Function.update ρm (some γ) a } (τ.substLifetimes c) =
      shareIn { ι with lft := ρm } (τ.substLifetimes c) :=
    shareIn_lft_congr_all (ι := { ι with lft := ρm }) (Function.update_of_ne (by simp) _ _) fun β hβ => by
      rw [Ty.lifetimes_substLifetimes] at hβ
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hβ
      exact Function.update_of_ne (fun k => hγ (by rw [← Option.some.inj k]; exact hcl x (Ty.LiveLifetimes.mem hτ x hx))) _ _
  have hd : ∀ u, w ≤ u → ∀ b : Option Lifetime, Worlds.dead u (ρm (b.map c)) = Worlds.dead u (ι.lft b) := by
    rintro u hu (_ | x)
    · exact congrArg (Worlds.dead u) h0
    · exact hde x u hu
  rw [e]
  exact (shareIn_rename_deathEqH (w := w) (ι := ι) (ρ := ρm) (c := c) hd τ).2

/-- The output read back: the renaming read through the merged naming is below the caller's reading. -/
theorem ptr_arg_ge [Adts] {w : W} {ι : Interp A} {ρm : Option Lifetime → A} {Γ Γm : LftCtx}
    {c : Lifetime → Lifetime} {γ : Lifetime} {a : A} (h0 : ρm none = ι.lft none)
    (hcl : ∀ x ∈ Γ.live, c x ∈ Γm.live) (hγ : γ ∉ Γm.live)
    (hde : ∀ x, ∀ u, w ≤ u → Worlds.dead u (ρm (some (c x))) = Worlds.dead u (ι.lft (some x)))
    {τ : Ty} (hτ : τ.LiveLifetimes Γ) :
    w ⊩ shareIn { ι with lft := Function.update ρm (some γ) a } (τ.substLifetimes c) ≤ₕ shareIn ι τ := by
  have e : shareIn { ι with lft := Function.update ρm (some γ) a } (τ.substLifetimes c) =
      shareIn { ι with lft := ρm } (τ.substLifetimes c) :=
    shareIn_lft_congr_all (ι := { ι with lft := ρm }) (Function.update_of_ne (by simp) _ _) fun β hβ => by
      rw [Ty.lifetimes_substLifetimes] at hβ
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hβ
      exact Function.update_of_ne (fun k => hγ (by rw [← Option.some.inj k]; exact hcl x (Ty.LiveLifetimes.mem hτ x hx))) _ _
  have hd : ∀ u, w ≤ u → ∀ b : Option Lifetime, Worlds.dead u (ρm (b.map c)) = Worlds.dead u (ι.lft b) := by
    rintro u hu (_ | x)
    · exact congrArg (Worlds.dead u) h0
    · exact hde x u hu
  rw [e]
  exact (shareIn_rename_deathEqH (w := w) (ι := ι) (ρ := ρm) (c := c) hd τ).1

/-- BC's facts of a call through a pointer at the instance `lγ` of the callee at the type arguments `τv`, in the
    merged context `Γm` widened by the fresh lifetime `γ`, the caller's types read at `c`. -/
def PtrInst (D : DeclCtx) (f_d : FunDecl) (τv : List Ty) (τs : List Ty) (τ_out : Ty) (αs : List Lifetime)
    (Γm : LftCtx) (c : Lifetime → Lifetime) (γ : Lifetime) (lγ : List Lifetime) : Prop :=
  γ ∉ Γm.live ∧ lγ.length = f_d.lifetimes.length ∧ (∀ α ∈ lγ, LftLive (Γm.freshBelow γ) α) ∧
    f_d.inputs.length = τs.length ∧
    (∀ c ∈ f_d.lifetimeConstraints,
      LftLe (Γm.freshBelow γ) (f_d.lftSubst lγ c.shorter) (f_d.lftSubst lγ c.longer)) ∧
    (∀ k (hk : k < τs.length) y τ_k, f_d.inputs[k]? = some (y, τ_k) →
      Subtype D .empty (Γm.freshBelow γ) ∅ ((τs[k].open (αs.map some)).substLifetimes c)
        (Ty.substFunDecl f_d lγ τv τ_k)) ∧
    Subtype D .empty (Γm.freshBelow γ) ∅ (Ty.substFunDecl f_d lγ τv f_d.output)
      ((τ_out.open (αs.map some)).substLifetimes c) ∧
    CallArgs D .empty f_d (Γm.freshBelow γ) τv

/-- **The two readings merged, then the call.** A server of the caller's pointer type, read at a world where the
    caller's live lifetimes are alive, gives a merged naming `ρm` and context `Γm` into which the caller's context
    maps, and BC's facts of the call at the declared callee, at a reading `τv` of the item's type arguments. -/
theorem serves_callAt [Adts] {v : W} {g : String} {shs : List Shape} {ρc : Option Lifetime → A} {Γ : LftCtx}
    {f_d : FunDecl} {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ_out : Ty} {αs : List Lifetime}
    (hDw : Adts.decls.WellFormed) (hf : Adts.decls.HasFunDecl g f_d)
    {sk : Ty} {sh : Shape} (hS : servesBC v (.item g shs) [] (.ty sk sh) ((Ty.fnPtr n C τs τ_out).slots.map ρc))
    (hrc : (Ty.fnPtr n C τs τ_out).ReadsCode sk sh) (hm : Models ρc Γ v) (hlive : ∀ a ∈ Γ.live, Worlds.dead v (ρc (some a)) = false)
    (hτ : (Ty.fnPtr n C τs τ_out).WellFormed Adts.decls .empty)
    (hαlen : αs.length = n) (hαlive : ∀ α ∈ αs, LftLive Γ α)
    (hsat : Γ.SatisfiesList (LftVarConstraint.openFree (αs.map some) C))
    (hlivek : ∀ τ ∈ τs, (τ.open (αs.map some)).LiveLifetimes Γ)
    (hliveout : (τ_out.open (αs.map some)).LiveLifetimes Γ) :
    ∃ (ρm : Option Lifetime → A) (Γm : LftCtx) (c : Lifetime → Lifetime) (γ : Lifetime) (lγ : List Lifetime)
      (τv : List Ty),
      Models ρm Γm v ∧ (∀ a ∈ Γm.live, Worlds.dead v (ρm (some a)) = false) ∧ ρm none = ρc none ∧
      LftMorph (Option.map c) Γ Γm ∧ (∀ a ∈ Γ.live, c a ∈ Γm.live) ∧
      (∀ a, ∀ u, v ≤ u → Worlds.dead u (ρm (some (c a))) = Worlds.dead u (ρc (some a))) ∧
      τv.map Ty.shape = shs ∧ PtrInst Adts.decls f_d τv τs τ_out αs Γm c γ lγ := by
  obtain ⟨Γ₁, ρm, c, τv, hm₁, hl₁, hmor, hcl, h0, hde, hshs, hS'⟩ :=
    serves_reading_merge hS hrc hm hlive hτ ⟨_, _, _, _, rfl⟩
  obtain ⟨Γm, γ, f_d', lγ, τi, hmm, hle, hsub, hal, hγ, hf', hsh, hca, hlen, hl, hin, hcons, hargs,
    hout⟩ := Serves.callMerged hDw hS' hm₁ hl₁ hmor hcl hτ hαlen hαlive hsat hlivek hliveout
  cases DeclCtx.HasFunDecl.unique hf hf'
  exact ⟨ρm, Γm, c, γ, lγ, τi, hmm, hal, h0, hmor.comp_ctxLe hle, fun a ha => hsub (hcl a ha), hde,
    hsh.trans hshs, hγ, hlen, hl, hin, hcons, hargs, hout, hca⟩

end BorrowCheck.BL.FromBC
