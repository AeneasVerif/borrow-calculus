module

public import BorrowCheck.BC.EvalStatement
public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.OpenClose
public import BorrowCheck.BC.Proofs.EndableSubst
public import BorrowCheck.BC.Proofs.SubstDeclSyntax
public import BorrowCheck.BC.Proofs.ExpandAnnotations
public import BorrowCheck.BC.Proofs.SigWellFormed
public import BorrowCheck.BC.Proofs.LifetimeMaps
public import BorrowCheck.BC.Proofs.WellFormed
public import BorrowCheck.BC.Proofs.FieldTypesExists
public import Mathlib.Data.Set.Lattice.Indexed
public import BorrowCheck.BL.Spec.FromBC

/-! Invariants of the environments BC's judgements reach: valid lifetimes (I1), ordered reserved loans
    (I2), variable names (I3). -/

@[expose] public section

namespace BorrowCheck.BL.Inv

open BorrowCheck.BC BorrowCheck.BL.FromBC

variable {D : DeclCtx} {Δ : TyVarCtx}

section Env

theorem lookup_mem {Ω : Env} {i : Nat} {τ : Ty} (h : Ω.lookup i = some τ) : ∃ x, (x, τ) ∈ Ω.bindings := by
  simp only [Env.lookup, Option.map_eq_some_iff] at h
  obtain ⟨⟨x, τ'⟩, hx, rfl⟩ := h
  exact ⟨x, List.mem_of_getElem? hx⟩

theorem update_mem {Ω : Env} {i : Nat} {τ' : Ty} {x : String} {τ : Ty}
    (h : (x, τ) ∈ (Ω.update i τ').bindings) : (x, τ) ∈ Ω.bindings ∨ τ = τ' := by
  unfold Env.update at h
  split at h
  · rcases List.mem_or_eq_of_mem_set h with h | h
    · exact .inl h
    · exact .inr (Prod.mk.inj h).2
  · exact .inl h

theorem update_names (Ω : Env) (i : Nat) (τ' : Ty) :
    (Ω.update i τ').bindings.map Prod.fst = Ω.bindings.map Prod.fst := by
  unfold Env.update
  split
  · rename_i x τ hx
    apply List.ext_getElem (by simp)
    intro j h₁ h₂
    simp only [List.getElem_map, List.getElem_set]
    split
    · subst_vars
      rw [List.getElem?_eq_some_iff] at hx
      obtain ⟨_, hx⟩ := hx
      rw [hx]
    · rfl
  · rfl

theorem write_names {Ω Ω' : Env} {π : Path} {τ : Ty} (h : Env.Write Ω π τ Ω') :
    Ω'.bindings.map Prod.fst = Ω.bindings.map Prod.fst := by
  obtain ⟨_, rfl, _, _⟩ := h
  exact update_names _ _ _

end Env

section All

variable {Q : Option LftVar → Prop}

/-- A place projection reads a subterm. -/
theorem placeProj_all {Γ : LftCtx} :
    ∀ {τ τ' : Ty} {P : List Proj} {k : Capa} {Pi : PathElems},
      Ty.PlaceProj Γ τ P k τ' Pi → τ.allLifetimes Q → τ'.allLifetimes Q
  | _, _, _, _, _, .base _ _, h => h
  | _, _, _, _, _, .derefBox e _ _ hp, h => by
    subst e; simp only [Ty.allLifetimes] at h; exact placeProj_all hp h
  | _, _, _, _, _, .derefMutBorrow e _ _ hp _, h => by
    subst e; simp only [Ty.allLifetimes] at h; exact placeProj_all hp h.2.2
  | _, _, _, _, _, .derefShrBorrow e _ _ hp _, h => by
    subst e; simp only [Ty.allLifetimes] at h; exact placeProj_all hp h.2
  | _, _, _, _, _, .enterMutLoan e _ _ hp, h => by
    subst e; simp only [Ty.allLifetimes] at h; exact placeProj_all hp h.2
  | _, _, _, _, _, .enterShrLoan e _ _ hp, h => by
    subst e; simp only [Ty.allLifetimes] at h; exact placeProj_all hp h.2
  | _, _, _, _, _, .enterResLoan e _ _ _ hp, h => by
    subst e; simp only [Ty.allLifetimes] at h; exact placeProj_all hp h.2.2.1
  | _, _, _, _, _, .fieldTuple e _ _ hi hp, h => by
    subst e; simp only [Ty.allLifetimes] at h; exact placeProj_all hp (h _ (List.getElem_mem hi))
  | _, _, _, _, _, .fieldCons e _ _ hf hp, h => by
    subst e; simp only [Ty.allLifetimes] at h; exact placeProj_all hp (h _ (List.getElem_mem hf))

/-- A write keeps a property of every lifetime when the written type has it. -/
theorem write_all : ∀ {τ τn τ' : Ty} {Pi : PathElems},
    Ty.Write τ Pi τn τ' → τ.allLifetimes Q → τn.allLifetimes Q → τ'.allLifetimes Q
  | _, _, _, _, .empty _, _, hn => hn
  | _, _, _, _, .derefBox e _ e' hw, h, hn => by
    subst e e'; simp only [Ty.allLifetimes] at h ⊢; exact write_all hw h hn
  | _, _, _, _, .mutBorrow e _ e' hw, h, hn => by
    subst e e'; simp only [Ty.allLifetimes] at h ⊢; exact ⟨h.1, h.2.1, write_all hw h.2.2 hn⟩
  | _, _, _, _, .shrBorrow e _ e' hw, h, hn => by
    subst e e'; simp only [Ty.allLifetimes] at h ⊢; exact ⟨h.1, write_all hw h.2 hn⟩
  | _, _, _, _, .mutLoan e _ e' hw, h, hn => by
    subst e e'; simp only [Ty.allLifetimes] at h ⊢; exact ⟨h.1, write_all hw h.2 hn⟩
  | _, _, _, _, .shrLoan e _ e' hw, h, hn => by
    subst e e'; simp only [Ty.allLifetimes] at h ⊢; exact ⟨h.1, write_all hw h.2 hn⟩
  | _, _, _, _, .resLoan e _ e' hw, h, hn => by
    subst e e'; simp only [Ty.allLifetimes] at h ⊢
    exact ⟨h.1, h.2.1, write_all hw h.2.2.1 hn, h.2.2.2⟩
  | _, _, _, _, .fieldTuple e _ e' hf hw, h, hn => by
    subst e e'
    simp only [Ty.allLifetimes] at h ⊢
    intro σ hσ
    rcases List.mem_or_eq_of_mem_set hσ with hσ | rfl
    · exact h σ hσ
    · exact write_all hw (h _ (List.getElem_mem hf)) hn
  | _, _, _, _, .fieldCons e _ e' hf hw, h, hn => by
    subst e e'
    simp only [Ty.allLifetimes] at h ⊢
    intro σ hσ
    rcases List.mem_or_eq_of_mem_set hσ with hσ | rfl
    · exact h σ hσ
    · exact write_all hw (h _ (List.getElem_mem hf)) hn

/-- A copy has the lifetimes of the value copied. -/
theorem copy_all : ∀ {τ τ' : Ty}, Copy D Δ τ τ' → τ.allLifetimes Q → τ'.allLifetimes Q
  | _, _, .lit _ e', _ => by subst e'; simp [Ty.allLifetimes]
  | _, _, .var _ e' _, _ => by subst e'; simp [Ty.allLifetimes]
  | _, _, .shrBorrow e e', h => by subst e e'; exact h
  | _, _, .tuple e e' hlen hc, h => by
    subst e e'
    simp only [Ty.allLifetimes] at h ⊢
    intro σ hσ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hσ
    exact copy_all (hc i (hlen ▸ hi)) (h _ (List.getElem_mem _))
  | _, _, .shrLoan e hc, h => by
    subst e; simp only [Ty.allLifetimes] at h; exact copy_all hc h.2
  | _, _, .symbolic _ e', _ => by subst e'; simp [Ty.allLifetimes]
  | _, _, .ifThenElse e e' h₀ h₁, h => by
    subst e e'; simp only [Ty.allLifetimes] at h ⊢; exact ⟨copy_all h₀ h.1, copy_all h₁ h.2⟩
  | _, _, .fnPtr e e', h => by subst e e'; exact h
  | _, _, .adt e e' _ _ _ _, h => by subst e e'; exact h
  | _, _, .cons e e' hlen hc, h => by
    subst e e'
    simp only [Ty.allLifetimes] at h ⊢
    intro σ hσ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hσ
    exact copy_all (hc i (hlen ▸ hi)) (h _ (List.getElem_mem _))
  | _, _, .variants e e' _ hnone hlen hc, h => by
    subst e e'
    simp only [Ty.allLifetimes] at h ⊢
    intro υs' hυs' υ hυ
    obtain ⟨n, hlu'⟩ := Variants.exists_lookup_of_mem hυs'
    cases hlu : Variants.lookup _ n with
    | none =>
      have := (hnone n).mp hlu
      rw [hlu'] at this
      cases this
    | some υs =>
      obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hυ
      have hkl := hlen n υs υs' ⟨hlu, hlu'⟩
      exact copy_all (hc n υs υs' ⟨hlu, hlu'⟩ k (by omega) hk')
        (h υs (Variants.lookup_mem hlu) _ (List.getElem_mem (by omega)))

def EnvAll (Q : Option LftVar → Prop) (Ω : Env) : Prop := ∀ x τ, (x, τ) ∈ Ω.bindings → τ.allLifetimes Q

theorem envAll_placeProj {Γ : LftCtx} {Ω : Env} {p : Place} {k : Capa} {τ : Ty} {π : Path}
    (hΩ : EnvAll Q Ω) (h : Env.PlaceProj Γ Ω p k τ π) : τ.allLifetimes Q := by
  obtain ⟨_, _, _, hl, hp⟩ := h
  obtain ⟨x, hx⟩ := lookup_mem hl
  exact placeProj_all hp (hΩ _ _ hx)

theorem envAll_write {Ω Ω' : Env} {π : Path} {τ : Ty}
    (hΩ : EnvAll Q Ω) (hτ : τ.allLifetimes Q) (h : Env.Write Ω π τ Ω') : EnvAll Q Ω' := by
  obtain ⟨_, rfl, hl, hw⟩ := h
  obtain ⟨x, hx⟩ := lookup_mem hl
  intro y σ hσ
  rcases update_mem hσ with hσ | rfl
  · exact hΩ _ _ hσ
  · exact write_all hw (hΩ _ _ hx) hτ

end All

section Lists

theorem forall₂_names {R : Ty → Ty → Prop} {l l' : List (String × Ty)}
    (h : List.Forall₂ (fun p p' => p.1 = p'.1 ∧ R p.2 p'.2) l l') : l.map Prod.fst = l'.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [h.1, ih]

theorem forall₂_mem {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l')
    {b : β} (hb : b ∈ l') : ∃ a ∈ l, R a b := by
  induction h with
  | nil => cases hb
  | cons hr _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., hr⟩
    · obtain ⟨a, ha, hr⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

theorem subtype_names {Γ : LftCtx} : ∀ {Ω Ω' : Env}, Env.Subtype D Δ Γ Ω Ω' →
    Ω.bindings.map Prod.fst = Ω'.bindings.map Prod.fst
  | ⟨[]⟩, ⟨[]⟩, _ => rfl
  | ⟨(_, _) :: _⟩, ⟨(_, _) :: _⟩, h => by
    simp only [Env.Subtype] at h
    obtain ⟨e, _, h⟩ := h
    have := subtype_names h
    simp_all
  | ⟨[]⟩, ⟨_ :: _⟩, h => by simp [Env.Subtype] at h
  | ⟨_ :: _⟩, ⟨[]⟩, h => by simp [Env.Subtype] at h

/-- The environments of a chain of evaluations. -/
theorem chain {I : Env → Prop} {n : Nat} {Ωs : List Env} (hΩs : Ωs.length = n + 1)
    (h0 : I (Ωs[0]'(by omega)))
    (step : ∀ i (hi : i < n), I (Ωs[i]'(by omega)) → I (Ωs[i + 1]'(by omega))) :
    ∀ k (hk : k ≤ n), I (Ωs[k]'(by omega))
  | 0, _ => h0
  | k + 1, hk => step k (by omega) (chain hΩs h0 step k (by omega))

end Lists

section Outcomes

def OutInv (Inv : LftCtx → Env → Prop) (Out : Set Outcome) : Prop :=
  ∀ r Γ Ω, Outcome.state r Γ Ω ∈ Out → Inv Γ Ω

theorem outInv_single {Inv : LftCtx → Env → Prop} {r : Result} {Γ : LftCtx} {Ω : Env} (h : Inv Γ Ω) :
    OutInv Inv {Outcome.state r Γ Ω} := by
  intro r' Γ' Ω' hm
  simp only [Set.mem_singleton_iff, Outcome.state.injEq] at hm
  obtain ⟨_, rfl, rfl⟩ := hm
  exact h

theorem lift_state {o : Outcome} {r : Result} {Γ : LftCtx} {Ω : Env} (h : o.lift = some (.state r Γ Ω)) :
    ∃ r', o = .state r' Γ Ω := by
  obtain ⟨r', Γ', Ω'⟩ := o
  rcases r' with _ | _ | (_ | n) | (_ | n) <;> simp [Outcome.lift] at h <;> obtain ⟨_, rfl, rfl⟩ := h <;>
    exact ⟨_, rfl⟩

end Outcomes

section I1

theorem live_of_le {Γ : LftCtx} {x y : Option Lifetime} (h : LftLe Γ x y) : LftLiveOpt Γ x → LftLiveOpt Γ y := by
  induction h using LftLe.rec with
  | refl => exact fun h => h
  | assum hc => exact fun _ => (Γ.liveValid _ hc).2
  | trans _ _ ih₁ ih₂ => exact ih₂ ∘ ih₁
  | deadLe hd =>
    intro hl
    rcases hd with ⟨e, hn⟩ | e
    · subst e; exact absurd hl hn
    · subst e; exact hl.elim

theorem valid_substLifetimes (σ : Lifetime → Lifetime) {Γ : LftCtx} {τ : Ty} (h : τ.ValidLifetimes Γ) :
    (τ.substLifetimes σ).ValidLifetimes (Γ.substLifetimes σ) := by
  rw [Ty.allValidLifetimes_iff, Ty.allLifetimes_substLifetimes]
  refine Ty.allLifetimes_mono (fun α hα => ?_) τ h
  rcases α with _ | (a | b)
  · simp
  · have hα' : LftValidV Γ (some (.free a)) := hα
    rw [LftValidV_free] at hα'
    simp only [Option.map_some, LftVar.rename]
    rw [LftValidV_free]
    exact Finset.mem_image_of_mem σ hα'
  · simp [LftVar.rename]

theorem envValid_mono {Γ Γ' : LftCtx} {Ω : Env} (hmap : ∀ α, LftLive Γ α → LftLive Γ' α)
    (h : Env.ValidLifetimes Γ Ω) : Env.ValidLifetimes Γ' Ω :=
  fun x τ hx => Ty.ValidLifetimes.mono hmap (h x τ hx)

private theorem mem_foldl_envLifetimes (l : List (String × Ty)) (acc : Finset Lifetime) (α : Lifetime) :
    α ∈ l.foldl (fun s (_, τ) => s ∪ τ.lifetimes) acc ↔
      α ∈ acc ∨ ∃ p ∈ l, α ∈ p.2.lifetimes := by
  induction l generalizing acc with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨q, hq, h⟩)
      · exact .inl h
      · exact .inr ⟨p, .inl rfl, h⟩
      · exact .inr ⟨q, .inr hq, h⟩
    · rintro (h | ⟨q, rfl | hq, h⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr ⟨q, hq, h⟩

theorem mem_envLifetimes_iff {Ω : Env} {α : Lifetime} :
    α ∈ Ω.lifetimes ↔ ∃ p ∈ Ω.bindings, α ∈ p.2.lifetimes := by
  simp [Env.lifetimes, mem_foldl_envLifetimes]

theorem envValid_remove {Γ : LftCtx} {Ω : Env} {α : Lifetime}
    (hv : Env.ValidLifetimes Γ Ω) (hα : α ∉ Ω.lifetimes) :
    Env.ValidLifetimes (Γ.remove α) Ω := by
  intro x τ hx
  have hvτ := hv x τ hx
  rw [Ty.allValidLifetimes_iff_lifetimes] at hvτ ⊢
  intro β hβ
  refine Finset.mem_erase.mpr ⟨fun e => hα ?_, hvτ β hβ⟩
  exact mem_envLifetimes_iff.mpr ⟨(x, τ), hx, e ▸ hβ⟩

theorem extend_nil_live {Γ : LftCtx} {γs : List Lifetime} :
    (Γ.extend γs []).live = Γ.live ∪ γs.toFinset := by
  simp [LftCtx.extend, LftCtx.kill]

/-- The constructor an unfold or match with existential lifetimes writes has valid lifetimes in `Γ.extend γs []`. -/
theorem matchConsExists_valid {Γ : LftCtx} {T : String} {T_d : TypeDecl} {k : Nat}
    {αs : List (Option Lifetime)} {τs : List Ty} {γs : List Lifetime}
    (h : (Ty.adt T (αs.map LftVar.ofOpt) τs).ValidLifetimes Γ) :
    (Ty.cons T k τs ((T_d.ctor k).types.map (Ty.subst (T_d.substParamsExists k αs τs (γs.map some))))).ValidLifetimes
      (Γ.extend γs []) := by
  rw [Ty.ValidLifetimes_adt] at h
  simp only [Ty.ValidLifetimes, Ty.allLifetimes, List.mem_map]
  rintro _ ⟨f, _, rfl⟩
  rw [TypeDecl.substParamsExists_eq_ctorBinders, Ty.subst_substParams]
  refine Ty.substDecl_allValid f (fun a ha => ?_) (fun τ hτ =>
    Ty.ValidLifetimes.mono (fun α hα => by simp only [LftLive, extend_nil_live]; exact Finset.mem_union_left _ hα) (h.2 τ hτ))
  rcases List.mem_append.mp ha with ha | ha
  · rcases a with _ | β
    · exact .inl rfl
    · have hβ := TypeDecl.mem_of_mem_mapIdx_getD ha
      rcases LftValidV_ofOpt.mp (h.1 _ (List.mem_map_of_mem hβ)) with hne | hlive
      · cases hne
      · exact .inr (by simp only [LftLiveOpt, extend_nil_live]; exact Finset.mem_union_left _ hlive)
  · obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp ha
    exact .inr (by simp only [LftLiveOpt, extend_nil_live]; exact Finset.mem_union_right _ (List.mem_toFinset.mpr hγ))

/-- **I1 for `Reorg`.** Every rule of BC's reorganization keeps the lifetimes of the environment valid. -/
theorem reorg_valid {Γ Γ' : LftCtx} {Ω Ω' : Env} (h : Reorg D Δ Γ Ω Γ' Ω') (hv : Env.ValidLifetimes Γ Ω) :
    Env.ValidLifetimes Γ' Ω' := by
  induction h using Reorg.rec with
  | refl => exact hv
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hv)
  | endLifetimes _ _ hend e =>
    subst e
    intro x τ' hx
    obtain ⟨⟨y, τ⟩, _, _, hτ⟩ := forall₂_mem hend hx
    exact hτ.allValid_right
  | equiv hle _ => exact envValid_mono hle.1 hv
  | freshLifetime _ => exact envValid_mono (fun a h => Finset.mem_insert_of_mem h) hv
  | addConstraint _ _ => exact hv
  | collapseLifetimes _ _ _ _ =>
    intro x τ' hx
    simp only [Env.substLifetimes, List.mem_map, Prod.mk.injEq] at hx
    obtain ⟨⟨y, τ⟩, hy, rfl, rfl⟩ := hx
    exact valid_substLifetimes _ (hv _ _ hy)
  | eliminateLifetime _ hα eΓ _ =>
    subst eΓ
    exact envValid_remove hv hα
  | substLifetimes _ _ eΓ eΩ =>
    subst eΓ eΩ
    intro x τ' hx
    simp only [Env.substLifetimes, List.mem_map, Prod.mk.injEq] at hx
    obtain ⟨⟨y, τ⟩, hy, rfl, rfl⟩ := hx
    exact valid_substLifetimes _ (hv _ _ hy)
  | subtype _ hv' => exact hv'
  | fold _ _ _ _ _ _ _ _ hv' => exact hv'
  | unfold hp _ _ _ eΓ hw =>
    subst eΓ
    exact envAll_write
      (envValid_mono (fun a h => by simp only [LftLive, extend_nil_live]; exact Finset.mem_union_left _ h) hv)
      (matchConsExists_valid (envAll_placeProj hv hp)) hw
  | forgetMutBorrow _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv' => exact hv'
  | freshSymbolic _ _ hw => exact envAll_write hv (by simp [Ty.allLifetimes]) hw
  | addIfThenElseTrue _ hp' _ hτ' _ hw =>
    exact envAll_write hv (by simp only [Ty.allLifetimes]; exact ⟨envAll_placeProj hv hp', hτ'⟩) hw
  | addIfThenElseFalse _ hp' _ hτ' _ hw =>
    exact envAll_write hv (by simp only [Ty.allLifetimes]; exact ⟨hτ', envAll_placeProj hv hp'⟩) hw

theorem validV_some {Γ : LftCtx} {a : Lifetime} (h : LftLive Γ a) : LftValidV Γ (LftVar.ofOpt (some a)) :=
  LftValidV_ofOpt.mpr (.inr h)

theorem valid_some {Γ : LftCtx} {a : Lifetime} (h : LftLive Γ a) : LftValid Γ (some a) := .inr h

theorem lit_valid {Γ : LftCtx} (l : Literal.Ty) : (Ty.lit l).ValidLifetimes Γ := by
  simp [Ty.ValidLifetimes, Ty.allLifetimes]

/-- **I1 for `EvalOp`.** Operand evaluation keeps the lifetimes of the environment valid, and the value read
    has valid lifetimes. -/
theorem evalOp_valid {Γ : LftCtx} {Ω Ω' : Env} {op : Operand} {τ : Ty} (h : EvalOp D Δ Γ Ω op τ Ω')
    (hv : Env.ValidLifetimes Γ Ω) : Env.ValidLifetimes Γ Ω' ∧ τ.ValidLifetimes Γ := by
  induction h using EvalOp.rec with
  | move _ hp _ hw => exact ⟨envAll_write hv (by simp [Ty.allLifetimes]) hw, envAll_placeProj hv hp⟩
  | copy _ hp hc => exact ⟨hv, copy_all hc (envAll_placeProj hv hp)⟩
  | literal _ e => subst e; exact ⟨hv, lit_valid _⟩
  | literalValue _ e => subst e; exact ⟨hv, lit_valid _⟩
  | tuple _ e hops hτs hΩs h0 hn _ ih =>
    subst e hn
    have hc := chain (I := Env.ValidLifetimes _) hΩs (by rw [h0]; exact hv)
      (fun i hi hvi => (ih i hi hvi).1)
    refine ⟨hc _ le_rfl, ?_⟩
    simp only [Ty.ValidLifetimes, Ty.allLifetimes]
    intro σ hσ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hσ
    exact (ih i (by omega) (hc i (by omega))).2
  | cons _ e _ _ _ _ _ _ hυs hΩs h0 hm _ _ _ ih =>
    subst e hm
    have hc := chain (I := Env.ValidLifetimes _) hΩs (by rw [h0]; exact hv)
      (fun i hi hvi => (ih i hi hvi).1)
    refine ⟨hc _ le_rfl, ?_⟩
    simp only [Ty.ValidLifetimes, Ty.allLifetimes]
    intro σ hσ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hσ
    exact (ih i (by omega) (hc i (by omega))).2

/-- **I1 for `EvalRv`.** -/
theorem evalRv_valid (hD : D.WellFormed) {Γ : LftCtx} {Ω Ω' : Env} {rv : Rvalue} {τ : Ty}
    (h : EvalRv D Δ Γ Ω rv τ Ω') (hv : Env.ValidLifetimes Γ Ω) :
    Env.ValidLifetimes Γ Ω' ∧ τ.ValidLifetimes Γ := by
  cases h with
  | op _ hop => exact evalOp_valid hop hv
  | mutBorrow _ hp _ hτp hβ hge hw e =>
    subst e
    have hα := live_of_le hge hβ
    refine ⟨envAll_write hv ?_ hw, ?_⟩
    · simp only [Ty.allLifetimes]; exact ⟨validV_some hα, hτp⟩
    · simp only [Ty.ValidLifetimes, Ty.allLifetimes]
      exact ⟨validV_some hβ, hτp, envAll_placeProj hv hp⟩
  | shrBorrowFresh _ _ hβ hge hτ hw e =>
    subst e
    have hα := live_of_le hge hβ
    refine ⟨envAll_write hv ?_ hw, ?_⟩
    · simp only [Ty.allLifetimes]; exact ⟨validV_some hα, hτ⟩
    · simp only [Ty.ValidLifetimes, Ty.allLifetimes]; exact ⟨validV_some hβ, hτ⟩
  | shrBorrowBorrow _ _ hβ _ _ hτ e =>
    subst e
    exact ⟨hv, by simp only [Ty.ValidLifetimes, Ty.allLifetimes]; exact ⟨validV_some hβ, hτ⟩⟩
  | shrBorrowLoan _ _ hβ _ _ hτ e =>
    subst e
    exact ⟨hv, by simp only [Ty.ValidLifetimes, Ty.allLifetimes]; exact ⟨validV_some hβ, hτ⟩⟩
  | resBorrow _ hp hα hle _ _ hτp hτf hw e =>
    subst e
    have hβ := live_of_le hle hα
    refine ⟨envAll_write hv ?_ hw, ?_⟩
    · simp only [Ty.allLifetimes]
      exact ⟨validV_some hα, hτp, envAll_placeProj hv hp, validV_some hβ, hτf⟩
    · simp only [Ty.ValidLifetimes, Ty.allLifetimes]
      exact ⟨validV_some hα, hτp, validV_some hβ, hτf⟩
  | fnPtr _ hf _ _ _ e _ hαs _ _ hτs hwf =>
    subst e
    refine ⟨hv, ?_⟩
    rw [hf.fnSig_eq]
    refine FunDecl.sig_allValid hD hf ?_ ?_ ?_
    · intro κ hκ
      simp only [LftVar.openFreeList, List.mem_map] at hκ
      obtain ⟨a, ha, rfl⟩ := hκ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact .inr (hαs i hi)
    · intro τ hτ
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
      exact Ty.LiveLifetimes.allValid _ (hτs j hj)
    · intro τ hτ
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
      exact Ty.WellFormed.closed _ (hwf j hj)
  | boolNot _ hop e => subst e; exact ⟨(evalOp_valid hop hv).1, lit_valid _⟩
  | binOpArith _ h₁ h₂ e => subst e; exact ⟨(evalOp_valid h₂ (evalOp_valid h₁ hv).1).1, lit_valid _⟩
  | binOpCmp _ h₁ h₂ e => subst e; exact ⟨(evalOp_valid h₂ (evalOp_valid h₁ hv).1).1, lit_valid _⟩
  | binOpBoolCmp _ h₁ h₂ e => subst e; exact ⟨(evalOp_valid h₂ (evalOp_valid h₁ hv).1).1, lit_valid _⟩
  | intNot _ hop e => subst e; exact ⟨(evalOp_valid hop hv).1, lit_valid _⟩
  | intNeg _ hop _ e => subst e; exact ⟨(evalOp_valid hop hv).1, lit_valid _⟩
  | binOpBit _ h₁ h₂ e => subst e; exact ⟨(evalOp_valid h₂ (evalOp_valid h₁ hv).1).1, lit_valid _⟩
  | binOpBoolBit _ h₁ h₂ e => subst e; exact ⟨(evalOp_valid h₂ (evalOp_valid h₁ hv).1).1, lit_valid _⟩
  | binOpShift _ h₁ h₂ e => subst e; exact ⟨(evalOp_valid h₂ (evalOp_valid h₁ hv).1).1, lit_valid _⟩
  | intCast _ hop e => subst e; exact ⟨(evalOp_valid hop hv).1, lit_valid _⟩
  | boolCast _ hop e => subst e; exact ⟨(evalOp_valid hop hv).1, lit_valid _⟩
  | new _ hop e =>
    subst e
    obtain ⟨h₁, h₂⟩ := evalOp_valid hop hv
    exact ⟨h₁, by simpa [Ty.ValidLifetimes, Ty.allLifetimes] using h₂⟩

/-- The type a call writes has valid lifetimes when its lifetime and type arguments are live. -/
theorem callOutput_valid {Γ : LftCtx} {f_d : FunDecl} {αs : List Lifetime} {τs : List Ty}
    (hαs : ∀ i (hi : i < αs.length), LftLive Γ αs[i]) (hτs : ∀ j (hj : j < τs.length), τs[j].LiveLifetimes Γ)
    (τ : Ty) : (Ty.subst (f_d.substParams (αs.map some) τs) τ).ValidLifetimes Γ := by
  rw [FunDecl.substParams_eq_binders, Ty.subst_substParams]
  refine Ty.substDecl_allValid τ ?_ ?_
  · intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact valid_some (hαs i hi)
  · intro τ hτ
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
    exact Ty.LiveLifetimes.allValid _ (hτs j hj)

/-- The constructor a match writes has valid lifetimes when the ADT matched has. -/
theorem matchCons_valid {Γ : LftCtx} {T : String} {T_d : TypeDecl} {k : Nat} {αs : List (Option Lifetime)}
    {τs : List Ty} (h : (Ty.adt T (αs.map LftVar.ofOpt) τs).ValidLifetimes Γ) :
    (Ty.cons T k τs ((T_d.ctor k).types.map (Ty.subst (T_d.substParams αs τs)))).ValidLifetimes Γ := by
  rw [Ty.ValidLifetimes_adt] at h
  simp only [Ty.ValidLifetimes, Ty.allLifetimes, List.mem_map]
  rintro _ ⟨f, _, rfl⟩
  rw [Ty.subst_substParams]
  refine Ty.substDecl_allValid f (fun a ha => ?_) h.2
  exact LftValidV_ofOpt.mp (h.1 _ (List.mem_map_of_mem ha))

/-- The constructor a variant-set match writes has valid lifetimes when the variant set matched has. -/
theorem matchVariants_valid {Γ : LftCtx} {T : String} {k : Nat} {τs : List Ty}
    {V : List (Option (List Ty))} {υs : List Ty}
    (h : (Ty.variants T τs V).ValidLifetimes Γ) (hlu : Variants.lookup V k = some υs) :
    (Ty.cons T k τs υs).ValidLifetimes Γ := by
  simp only [Ty.ValidLifetimes, Ty.allLifetimes] at h ⊢
  exact h υs (Variants.lookup_mem hlu)

end I1

section Generic

variable {Inv : LftCtx → Env → Prop}

/-- What an invariant must satisfy, rule by rule, to be kept by `EvalStmt` and `EvalBlock`: the
    statements that change the environment are a write after operands or an rvalue, a match that unfolds an
    ADT, a loop that enters its invariant, a switch on a symbol that expands the environment. -/
structure Preserves (D : DeclCtx) (Δ : TyVarCtx) (Inv : LftCtx → Env → Prop) : Prop where
  reorg : ∀ {Γ Γ' Ω Ω'}, Reorg D Δ Γ Ω Γ' Ω' → Inv Γ Ω → Inv Γ' Ω'
  op : ∀ {Γ Ω Ω' op τ}, EvalOp D Δ Γ Ω op τ Ω' → Inv Γ Ω → Inv Γ Ω'
  assign : ∀ {Γ Ω Ω₁ Ω₂ rv τ p τ_d π}, EvalRv D Δ Γ Ω rv τ Ω₁ → Env.PlaceProj Γ Ω₁ p .mut τ_d π →
    Compat D τ τ_d → Env.Write Ω₁ π τ Ω₂ → Inv Γ Ω → Inv Γ Ω₂
  write : ∀ {Γ Ω Ω' p π τ τ_d}, τ.ValidLifetimes Γ → Env.PlaceProj Γ Ω p .mut τ_d π → Compat D τ τ_d →
    Env.Write Ω π τ Ω' → Inv Γ Ω → Inv Γ Ω'
  matchAdt : ∀ {Γ Ω Ω' p π} {T : String} {T_d : TypeDecl} {k : Nat} {αs : List (Option Lifetime)}
    {τs : List Ty} {γs : List Lifetime},
    Env.PlaceProj Γ Ω p .immut (.adt T (αs.map LftVar.ofOpt) τs) π → D.HasTypeDecl T T_d →
    k < T_d.constructors.length → Fresh (T_d.ctorExists k).length γs Γ.lifetimes →
    (T_d.ctorExists k ≠ [] → EnvNoShared Ω π) →
    Env.Write Ω π (.cons T k τs ((T_d.ctor k).types.map (Ty.subst (T_d.substParamsExists k αs τs (γs.map some))))) Ω' →
    Inv Γ Ω → Inv (Γ.extend γs []) Ω'
  matchVariants : ∀ {Γ Ω Ω' p π} {T : String} {T_d : TypeDecl} {k : Nat} {τs : List Ty}
    {V : List (Option (List Ty))} {υs : List Ty},
    Env.PlaceProj Γ Ω p .immut (.variants T τs V) π → D.HasTypeDecl T T_d →
    k < T_d.constructors.length → Variants.lookup V k = some υs →
    Env.Write Ω π (.cons T k τs υs) Ω' → Inv Γ Ω → Inv Γ Ω'
  loop : ∀ {Γ Γ_f Ω Ω_f}, Γ.Le Γ_f → Env.Subtype D Δ Γ Ω Ω_f → Env.ValidLifetimes Γ_f Ω_f →
    Inv Γ Ω → Inv Γ_f Ω_f
  expand : ∀ {Γ Ω Ω' s b}, Env.Expand s b Ω Ω' → Inv Γ Ω → Inv Γ Ω'

/-- A derivation whose outcomes all satisfy the invariant, inside the outcomes of a given one. -/
def TrimStmt (D : DeclCtx) (Δ : TyVarCtx) (Inv : LftCtx → Env → Prop) (Γ : LftCtx) (Ω : Env) (s : Statement)
    (Out : Set Outcome) : Prop :=
  ∃ Out' ⊆ Out, EvalStmt D Δ Γ Ω s Out' ∧ OutInv Inv Out'

def TrimBlock (D : DeclCtx) (Δ : TyVarCtx) (Inv : LftCtx → Env → Prop) (Γ : LftCtx) (Ω : Env) (b : Block)
    (Out : Set Outcome) : Prop :=
  ∃ Out' ⊆ Out, EvalBlock D Δ Γ Ω b Out' ∧ OutInv Inv Out'

theorem trimStmt_single {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {r : Result} {Γ' : LftCtx}
    {Ω' : Env} (h : EvalStmt D Δ Γ Ω s Out) (e : Out = {.state r Γ' Ω'}) (hi : Inv Γ' Ω') :
    TrimStmt D Δ Inv Γ Ω s Out :=
  ⟨Out, subset_rfl, h, e ▸ outInv_single hi⟩

open Classical in
mutual
theorem Preserves.stmt (H : Preserves D Δ Inv) : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome},
    EvalStmt D Δ Γ Ω s Out → Inv Γ Ω → TrimStmt D Δ Inv Γ Ω s Out
  | _, _, _, _, h@(.abort _ e), _ => ⟨_, subset_rfl, h, by subst e; intro _ _ _ h; exact h.elim⟩
  | _, _, _, _, h@(.nop _ e), hi => trimStmt_single h e hi
  | _, _, _, _, h@(.return _ e), hi => trimStmt_single h e hi
  | _, _, _, _, h@(.break _ e), hi => trimStmt_single h e hi
  | _, _, _, _, h@(.continue _ e), hi => trimStmt_single h e hi
  | _, _, _, _, h@(.assign _ hrv hp _ hc hw e), hi => trimStmt_single h e (H.assign hrv hp hc hw hi)
  | _, _, _, _, h@(.free _ hp _ hc hw e), hi =>
    trimStmt_single h e (H.write (by simp [Ty.ValidLifetimes, Ty.allLifetimes]) hp (.bot rfl hc) hw hi)
  | Γ, Ω, _, Out, .switch (b_other := b_other) (Out_other := Out_other) e hp hlit hcov hb hsub ho hosub, hi => by
    have ih := fun lit hlit => H.block (hb lit hlit) hi
    choose O hO hev hinv using ih
    have iho : ∃ Oo, Oo ⊆ Out ∧ (∀ b, b_other = some b → EvalBlock D Δ Γ Ω b Oo) ∧ OutInv Inv Oo := by
      cases hbo : b_other with
      | none =>
        refine ⟨∅, Set.empty_subset _, fun b h => ?_, fun _ _ _ h => ?_⟩
        · cases h
        · simp at h
      | some b =>
        obtain ⟨Oo, hOo, hevo, hinvo⟩ := H.block (ho b hbo) hi
        exact ⟨Oo, hOo.trans (hosub b hbo), fun b' h => by cases h; exact hevo, hinvo⟩
    obtain ⟨Oo, hOo, hevo, hinvo⟩ := iho
    refine ⟨(⋃ lit, ⋃ hlit, O lit hlit) ∪ Oo, ?_, ?_, ?_⟩
    · exact Set.union_subset (Set.iUnion₂_subset fun lit hlit => (hO lit hlit).trans (hsub lit hlit)) hOo
    · exact .switch e hp hlit hcov hev (fun lit hlit => Set.subset_union_of_subset_left
        (Set.subset_iUnion₂ (s := fun lit hlit => O lit hlit) lit hlit) _)
        hevo (fun _ _ => Set.subset_union_right)
    · intro r Γ' Ω' hm
      rcases hm with hm | hm
      · rw [Set.mem_iUnion₂] at hm
        obtain ⟨lit, hlit, hm⟩ := hm
        exact hinv lit hlit r Γ' Ω' hm
      · exact hinvo r Γ' Ω' hm
  | _, _, _, _, .matchCons e hp hn hbl hb hsub, hi => by
    obtain ⟨O, hO, hev, hinv⟩ := H.block hb hi
    exact ⟨O, hO.trans hsub, .matchCons e hp hn hbl hev subset_rfl, hinv⟩
  | _, _, _, _, .matchAdt e hp hT hk hn hfr hΓs hns hσ hw hb hsub, hi => by
    have ih := fun k hk' =>
      H.block (hb k hk') (hΓs k hk' ▸ H.matchAdt hp hT (hk k hk') (hfr k hk') (hns k hk') (hσ k hk' ▸ hw k hk') hi)
    choose O hO hev hinv using ih
    refine ⟨⋃ k, ⋃ hk, O k hk, Set.iUnion₂_subset fun k hk => (hO k hk).trans (hsub k hk), ?_, ?_⟩
    · exact .matchAdt e hp hT hk hn hfr hΓs hns hσ hw hev
        (fun k hk => Set.subset_iUnion₂ (s := fun k hk => O k hk) k hk)
    · intro r Γ' Ω' hm
      rw [Set.mem_iUnion₂] at hm
      obtain ⟨k, hk, hm⟩ := hm
      exact hinv k hk r Γ' Ω' hm
  | Γ, _, _, _, .matchVariants (V := V) (branches := branches) (Ωs := Ωs) (Outs := Outs)
      e hp hT hk hcov hw hb hsub, hi => by
    have ih : ∀ k (hk' : k ∈ branches), ∃ O : Set Outcome,
        (∀ υs, Variants.lookup V k = some υs →
          O ⊆ Outs k hk' ∧ EvalBlock D Δ Γ (Ωs k hk') branches[k] O ∧ OutInv Inv O) ∧
        (Variants.lookup V k = none → O = ∅) := by
      intro k hk'
      cases hlu : Variants.lookup V k with
      | none => exact ⟨∅, fun _ h => by simp at h, fun _ => rfl⟩
      | some υs =>
        obtain ⟨O, hO, hev, hinv⟩ := H.block (hb k hk' υs hlu) (H.matchVariants hp hT (hk k hk') hlu (hw k hk' υs hlu) hi)
        exact ⟨O, fun _ _ => ⟨hO, hev, hinv⟩, fun h => by simp at h⟩
    choose O hO using ih
    refine ⟨⋃ k, ⋃ hk', O k hk', ?_, ?_, ?_⟩
    · refine Set.iUnion₂_subset fun k hk' => ?_
      cases hlu : Variants.lookup V k with
      | none => rw [(hO k hk').2 hlu]; exact Set.empty_subset _
      | some υs => exact ((hO k hk').1 υs hlu).1.trans (hsub k hk' υs hlu)
    · exact .matchVariants e hp hT hk hcov hw
        (fun k hk' υs hlu => ((hO k hk').1 υs hlu).2.1)
        (fun k hk' _ _ => Set.subset_iUnion₂ (s := fun k hk' => O k hk') k hk')
    · intro r Γ' Ω' hm
      rw [Set.mem_iUnion₂] at hm
      obtain ⟨k, hk', hm⟩ := hm
      cases hlu : Variants.lookup V k with
      | none => rw [(hO k hk').2 hlu] at hm; exact hm.elim
      | some υs => exact ((hO k hk').1 υs hlu).2.2 r Γ' Ω' hm
  | _, _, _, _, .loop e hle hsub hv hb hout e', hi => by
    subst e'
    obtain ⟨O, hO, hev, hinv⟩ := H.block hb (H.loop hle hsub hv hi)
    refine ⟨{o' | ∃ o ∈ O, o.lift = some o'}, fun o' ⟨o, ho, hl⟩ => ⟨o, hO ho, hl⟩, ?_, ?_⟩
    · exact .loop e hle hsub hv hev (fun r' Γ' Ω' ho => hout r' Γ' Ω' (hO ho)) rfl
    · intro r Γ' Ω' ⟨o, ho, hl⟩
      obtain ⟨r', rfl⟩ := lift_state hl
      exact hinv r' Γ' Ω' ho
  | _, _, _, _, h@(.call _ _ _ _ hm _ hσ hαs hτs _ _ _ _ _ hΩs h0 _ hops _ hτo hp _ hc hw e), hi => by
    refine trimStmt_single h e ?_
    subst hm hτo hσ
    have hch := chain (I := Inv _) hΩs (by rw [h0]; exact hi) (fun i hi hvi => H.op (hops i hi) hvi)
    exact H.write (callOutput_valid hαs hτs _) hp hc hw (hch _ le_rfl)
  | _, _, _, _, h@(.callPtr _ hΩs hopf _ _ _ _ _ _ _ hlive hm _ _ _ hops _ hp _ hc hw e), hi => by
    refine trimStmt_single h e ?_
    subst hm
    have hch := chain (I := Inv _) hΩs (H.op hopf hi) (fun i hi hvi => H.op (hops i hi) hvi)
    exact H.write (Ty.LiveLifetimes.allValid _ hlive) hp hc hw (hch _ le_rfl)
  | _, _, _, _, .switchSymbolic e hdom ht hf hp het hbt hef hbf hsub, hi => by
    obtain ⟨Ot, hOt, hevt, hinvt⟩ := H.block hbt (H.expand het hi)
    obtain ⟨Of, hOf, hevf, hinvf⟩ := H.block hbf (H.expand hef hi)
    refine ⟨Ot ∪ Of, (Set.union_subset_union hOt hOf).trans hsub, ?_, ?_⟩
    · exact .switchSymbolic e hdom ht hf hp het hevt hef hevf subset_rfl
    · intro r Γ' Ω' hm
      rcases hm with hm | hm
      · exact hinvt r Γ' Ω' hm
      · exact hinvf r Γ' Ω' hm

theorem Preserves.block (H : Preserves D Δ Inv) : ∀ {Γ : LftCtx} {Ω : Env} {b : Block} {Out : Set Outcome},
    EvalBlock D Δ Γ Ω b Out → Inv Γ Ω → TrimBlock D Δ Inv Γ Ω b Out
  | _, _, _, _, h@(.empty _ hr e), hi => ⟨_, subset_rfl, h, by subst e; exact outInv_single (H.reorg hr hi)⟩
  | _, _, _, _, .seq (b_tail := b_tail) (Out := Os) (cont := cont) e hr hs hk hcont e', hi => by
    subst e'
    obtain ⟨Os', hOs, hevs, hinvs⟩ := H.stmt hs (H.reorg hr hi)
    have ih : ∀ o (ho : o ∈ Os'), ∃ O : Set Outcome,
        (∀ Γo Ωo, o = .state .unit Γo Ωo → O ⊆ cont o (hOs ho) ∧ EvalBlock D Δ Γo Ωo b_tail O ∧
          OutInv Inv O) ∧ ((∀ Γo Ωo, o ≠ .state .unit Γo Ωo) → O = {o}) := by
      intro o ho
      by_cases hu : ∃ Γo Ωo, o = .state .unit Γo Ωo
      · obtain ⟨Γo, Ωo, rfl⟩ := hu
        obtain ⟨O, hO, hev, hinv⟩ := H.block (hk _ (hOs ho) Γo Ωo rfl) (hinvs _ _ _ ho)
        refine ⟨O, fun Γ' Ω' e => ?_, fun hne => absurd rfl (hne Γo Ωo)⟩
        simp only [Outcome.state.injEq, true_and] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨hO, hev, hinv⟩
      · simp only [not_exists] at hu
        exact ⟨{o}, fun Γo Ωo e => absurd e (hu Γo Ωo), fun _ => rfl⟩
    choose cont' hcont' using ih
    refine ⟨⋃ o, ⋃ ho, cont' o ho, ?_, ?_, ?_⟩
    · refine Set.iUnion₂_subset fun o ho => ?_
      refine subset_trans ?_ (Set.subset_iUnion₂ (s := fun o ho => cont o ho) o (hOs ho))
      by_cases hu : ∃ Γo Ωo, o = .state .unit Γo Ωo
      · obtain ⟨Γo, Ωo, e⟩ := hu
        exact ((hcont' o ho).1 Γo Ωo e).1
      · simp only [not_exists] at hu
        rw [(hcont' o ho).2 hu, hcont o (hOs ho) hu]
    · exact .seq e hr hevs (fun o ho Γo Ωo eo => ((hcont' o ho).1 Γo Ωo eo).2.1)
        (fun o ho hne => (hcont' o ho).2 hne) rfl
    · intro r Γ' Ω' hm
      rw [Set.mem_iUnion₂] at hm
      obtain ⟨o, ho, hm⟩ := hm
      by_cases hu : ∃ Γo Ωo, o = .state .unit Γo Ωo
      · obtain ⟨Γo, Ωo, eo⟩ := hu
        exact ((hcont' o ho).1 Γo Ωo eo).2.2 r Γ' Ω' hm
      · simp only [not_exists] at hu
        rw [(hcont' o ho).2 hu, Set.mem_singleton_iff] at hm
        subst hm
        exact hinvs _ _ _ ho
end

end Generic

section I1Main

/-- The environment a function body starts from has valid lifetimes. -/
theorem fnEnv_valid {f_d : FunDecl} (hwf : f_d.WellFormed D) :
    Env.ValidLifetimes (f_d.lftCtx hwf.validLftCtx) f_d.env := by
  intro x τ hx
  simp only [FunDecl.env, List.mem_append, List.mem_map, List.mem_reverse, List.mem_singleton] at hx
  rcases hx with (⟨_, _, e⟩ | hx) | e
  · cases e; simp [Ty.ValidLifetimes, Ty.allLifetimes]
  · rw [Ty.allValidLifetimes_iff_lifetimes]
    intro α hα
    have hsig := hwf.2.2.2.2.1 τ (by simp only [List.mem_append, List.mem_map]; exact .inl ⟨_, hx, rfl⟩)
    exact List.mem_toFinset.mpr (List.mem_toFinset.mp (hsig.1 hα))
  · cases e; simp [Ty.ValidLifetimes, Ty.allLifetimes]

end I1Main

section I3

/-- **I3 for `Reorg`.** -/
theorem reorg_names {Γ Γ' : LftCtx} {Ω Ω' : Env} (h : Reorg D Δ Γ Ω Γ' Ω') :
    Ω'.bindings.map Prod.fst = Ω.bindings.map Prod.fst := by
  induction h using Reorg.rec with
  | refl => rfl
  | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁
  | endLifetimes _ _ hend _ => exact (forall₂_names hend).symm
  | equiv _ _ => rfl
  | freshLifetime _ => rfl
  | addConstraint _ _ => rfl
  | collapseLifetimes _ _ _ _ => simp [Env.substLifetimes, List.map_map, Function.comp_def]
  | eliminateLifetime _ _ _ _ => rfl
  | substLifetimes _ _ _ eΩ => subst eΩ; simp [Env.substLifetimes, List.map_map, Function.comp_def]
  | subtype hs _ => exact (subtype_names hs).symm
  | fold _ _ _ _ _ _ hw _ _ => exact write_names hw
  | unfold _ _ _ _ _ hw => exact write_names hw
  | forgetMutBorrow _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw _ _ => exact write_names hw
  | freshSymbolic _ _ hw => exact write_names hw
  | addIfThenElseTrue _ _ _ _ _ hw => exact write_names hw
  | addIfThenElseFalse _ _ _ _ _ hw => exact write_names hw

/-- **I3 for `EvalOp`.** -/
theorem evalOp_names {Γ : LftCtx} {Ω Ω' : Env} {op : Operand} {τ : Ty} (h : EvalOp D Δ Γ Ω op τ Ω') :
    Ω'.bindings.map Prod.fst = Ω.bindings.map Prod.fst := by
  induction h using EvalOp.rec with
  | move _ _ _ hw => exact write_names hw
  | copy => rfl
  | literal => rfl
  | literalValue => rfl
  | @tuple Ω₀ _ _ _ _ _ _ _ _ _ _ _ hΩs h0 hn _ ih =>
    subst hn
    have hc := chain (I := fun Ω' => Ω'.bindings.map Prod.fst = Ω₀.bindings.map Prod.fst) hΩs (by rw [h0])
      (fun i hi hvi => (ih i hi).trans hvi)
    exact hc _ le_rfl
  | @cons Ω₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hΩs h0 hn _ _ _ ih =>
    subst hn
    have hc := chain (I := fun Ω' => Ω'.bindings.map Prod.fst = Ω₀.bindings.map Prod.fst) hΩs (by rw [h0])
      (fun i hi hvi => (ih i hi).trans hvi)
    exact hc _ le_rfl

/-- **I3 for `EvalRv`.** -/
theorem evalRv_names {Γ : LftCtx} {Ω Ω' : Env} {rv : Rvalue} {τ : Ty} (h : EvalRv D Δ Γ Ω rv τ Ω') :
    Ω'.bindings.map Prod.fst = Ω.bindings.map Prod.fst := by
  cases h with
  | op _ hop => exact evalOp_names hop
  | mutBorrow _ _ _ _ _ _ hw _ => exact write_names hw
  | shrBorrowFresh _ _ _ _ _ hw _ => exact write_names hw
  | shrBorrowBorrow => rfl
  | shrBorrowLoan => rfl
  | resBorrow _ _ _ _ _ _ _ _ hw _ => exact write_names hw
  | fnPtr => rfl
  | boolNot _ hop _ => exact evalOp_names hop
  | binOpArith _ h₁ h₂ _ => exact (evalOp_names h₂).trans (evalOp_names h₁)
  | binOpCmp _ h₁ h₂ _ => exact (evalOp_names h₂).trans (evalOp_names h₁)
  | binOpBoolCmp _ h₁ h₂ _ => exact (evalOp_names h₂).trans (evalOp_names h₁)
  | intNot _ hop _ => exact evalOp_names hop
  | intNeg _ hop _ _ => exact evalOp_names hop
  | binOpBit _ h₁ h₂ _ => exact (evalOp_names h₂).trans (evalOp_names h₁)
  | binOpBoolBit _ h₁ h₂ _ => exact (evalOp_names h₂).trans (evalOp_names h₁)
  | binOpShift _ h₁ h₂ _ => exact (evalOp_names h₂).trans (evalOp_names h₁)
  | intCast _ hop _ => exact evalOp_names hop
  | boolCast _ hop _ => exact evalOp_names hop
  | new _ hop _ => exact evalOp_names hop

theorem preserves_names (L : List String) :
    Preserves D Δ (fun _ Ω => Ω.bindings.map Prod.fst = L) where
  reorg h hn := (reorg_names h).trans hn
  op h hn := (evalOp_names h).trans hn
  assign hrv _ _ hw hn := (write_names hw).trans ((evalRv_names hrv).trans hn)
  write _ _ _ hw hn := (write_names hw).trans hn
  matchAdt _ _ _ _ _ hw hn := (write_names hw).trans hn
  matchVariants _ _ _ _ hw hn := (write_names hw).trans hn
  loop _ hs _ hn := (subtype_names hs).symm.trans hn
  expand he hn := (forall₂_names he).symm.trans hn

theorem evalBlock_names {Γ : LftCtx} {Ω : Env} {b : Block} {Out : Set Outcome}
    (h : EvalBlock D Δ Γ Ω b Out) :
    ∃ Out' ⊆ Out, EvalBlock D Δ Γ Ω b Out' ∧
      ∀ r Γ' Ω', .state r Γ' Ω' ∈ Out' → Ω'.bindings.map Prod.fst = Ω.bindings.map Prod.fst :=
  (preserves_names _).block h rfl

end I3

section Counterexamples

/-! The parts of a reached environment at `∅` are not kept endable: `Reorg-Subtype` with
    `Subtype-MutableBorrow-Dead-Right` turns an endable `⊥ (&∅ mut u32)` (a moved-out borrow whose lifetime
    ended) into `&∅ mut (u32 | ⊥ u32)`, whose `Ty.Endable` asks `⊥ u32 ≤ u32`. -/

end Counterexamples

end BorrowCheck.BL.Inv

end
