module

public import BorrowCheck.BL.Sem.LookRunPureLoc
public import BorrowCheck.BL.Sem.NarrowWalkNPureLoc

@[expose] public noncomputable section

/-! L4, located: the look's run with the registry's datum at each crossed dead wrapper (`LookDomS`); UP along the run
    puts that datum in place of the content (`LookDomS.up`), so (DEAD-SELF) holds at the witness by construction. -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.ResCore

open Iris
open Worlds (dead dead_mono)

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K]

/-- The registry's datum at a dead wrapper: an unfolding of the content that pays the promise and is funded. -/
def SelfPay (L : Slot → (Share CAtom K B × Loc) → Prop) (D : Atom → Prop) (w : World) (c : Share CAtom K B × Loc)
    (P : Share CAtom K B) : Prop :=
  ∃ R, Res L D c R ∧ (∀ v, w ≤ v → v ⊩ R ≤ₕ P) ∧ R.FundedH w

/-- `LookDom` with the registry's datum at each crossed dead wrapper whose continuation is not `none`. -/
inductive LookDomS (w : World) (L : Slot → (Share CAtom K B × Loc) → Prop) (D : Atom → Prop)
    (E : Share CAtom K B × Loc → Prop) : Share CAtom K B × Loc → Share CAtom K B → List SStepG → Prop
  | stop {c : Share CAtom K B × Loc} {U : Share CAtom K B} : E c → LookDomS w L D E c U []
  | pin {σ U : Share CAtom K B} {ss : List SStepG} {y : Nat} {ℓ : Loc} :
      LookDomS w L D E (σ, ℓ) U ss → LookDomS w L D E (.pin y σ, ℓ) U ss
  | lend {X U : Share CAtom K B} {ss : List SStepG} {s : Slot} {ℓ : Loc} :
      LookDomS w L D E (X, ℓ) U ss → LookDomS w L D E (.life .show s X, ℓ) U ss
  | claim {t : Slot} {P U : Share CAtom K B} {ss : List SStepG} {c' : Share CAtom K B × Loc} {ℓ : Loc} :
      D t.atom → L t c' → c'.2 = ℓ → SatH L D w c' P → LookDomS w L D E c' U ss →
      LookDomS w L D E (.life .none t P, ℓ) U ss
  | cont {C P σ U : Share CAtom K B} {ss : List SStepG} {e : Slot} {ℓ : Loc} :
      D e.atom → ((∀ L₀, σ ≠ .none L₀) → SelfPay L D w (C, ℓ) P) → LookDomS w L D E (σ, ℓ) U ss →
      LookDomS w L D E (.life (.edit C P) e σ, ℓ) U ss
  | loan {c : Share CAtom K B × Loc} {m : Slot} {u : Share CAtom K B} {ss : List SStepG} :
      dead w m = true → LookDomS w L D E c u ss → LookDomS w L D E c (.life .none m u) (.loan :: ss)
  | shr {c : Share CAtom K B × Loc} {m : Slot} {u : Share CAtom K B} {ss : List SStepG} :
      LookDomS w L D E c u ss → LookDomS w L D E c (.life .show m u) (.shr :: ss)
  | tup {σs Us : List (Share CAtom K B)} {i : Nat} {u : Share CAtom K B} {ss : List SStepG} {ℓ : Loc}
      (hi : i < σs.length) : Us[i]? = some u → LookDomS w L D E (σs[i], LocGeom.field ℓ i) u ss →
      LookDomS w L D E (.tuple σs, ℓ) (.tuple Us) (.tup i :: ss)
  | con {σs us : List (Share CAtom K B)} {b : B} {n j : Nat} {u : Share CAtom K B} {ss : List SStepG} {ℓ : Loc}
      (hj : j < σs.length) : us[j]? = some u → LookDomS w L D E (σs[j], LocGeom.cfield ℓ n j) u ss →
      LookDomS w L D E (.variant b [(n, σs)], ℓ) (.variant b [(n, us)]) (.con n j :: ss)
  | box {σ u : Share CAtom K B} {b : B} {y : Nat} {ss : List SStepG} {ℓ ℓ' : Loc} :
      Leaf.isRef (K := K) b = false → LocGeom.addr ℓ' = y → LookDomS w L D E (σ, ℓ') u ss →
      LookDomS w L D E (.ptr b (.pin y σ), ℓ) (.ptr b u) (.box :: ss)
  | ref {σ u : Share CAtom K B} {b : B} {y : Nat} {ss : List SStepG} {ℓ ℓ' : Loc} :
      Leaf.isRef (K := K) b = true → LocGeom.addr ℓ' = y → LookDomS w L D E (σ, ℓ') u ss →
      LookDomS w L D E (.ptr b (.pin y σ), ℓ) (.ptr b u) (.ref :: ss)
  | key {C P C_U P_U : Share CAtom K B} {e a' : Slot} {L₀ L₁ : Layout B} {ss : List SStepG} {ℓ : Loc} :
      dead w e = false → dead w a' = false → LookDomS w L D E (C, ℓ) C_U ss →
      LookDomS w L D E (.life (.edit C P) e (.none L₀), ℓ) (.life (.edit C_U P_U) a' (.none L₁)) (.key :: ss)
  | own {C P κ C_U P_U F : Share CAtom K B} {e a' m : Slot} {ss : List SStepG} {ℓ : Loc} :
      dead w e = false → dead w a' = false → κ.hollow (dead w) = true → LookDomS w L D E (C, ℓ) C_U ss →
      LookDomS w L D E (.life (.edit C P) e κ, ℓ) (.life (.edit C_U P_U) a' (.life .none m F)) (.own :: ss)

section Run

variable {w : World} {L L' : Slot → (Share CAtom K B × Loc) → Prop} {D D' : Atom → Prop}
  {E : Share CAtom K B × Loc → Prop}

theorem SatH.mono (hL : ∀ t c, L t c → L' t c) (hD : ∀ a, D a → D' a) {c : Share CAtom K B × Loc}
    {P : Share CAtom K B} (h : SatH L D w c P) : SatH L' D' w c P :=
  let ⟨R, hR, hle⟩ := h; ⟨R, hR.mono hL hD, hle⟩

theorem SelfPay.mono (hL : ∀ t c, L t c → L' t c) (hD : ∀ a, D a → D' a) {c : Share CAtom K B × Loc}
    {P : Share CAtom K B} (h : SelfPay L D w c P) : SelfPay L' D' w c P :=
  let ⟨R, hR, h1, h2⟩ := h; ⟨R, hR.mono hL hD, h1, h2⟩

theorem LookDomS.mono (hL : ∀ t c, L t c → L' t c) (hD : ∀ a, D a → D' a) {c : Share CAtom K B × Loc}
    {U : Share CAtom K B} {ss : List SStepG} (h : LookDomS w L D E c U ss) : LookDomS w L' D' E c U ss := by
  induction h with
  | stop he => exact .stop he
  | pin _ ih => exact .pin ih
  | lend _ ih => exact .lend ih
  | claim hd hc hl hs _ ih => exact .claim (hD _ hd) (hL _ _ hc) hl (hs.mono hL hD) ih
  | cont hd hp _ ih => exact .cont (hD _ hd) (fun h => (hp h).mono hL hD) ih
  | loan hm _ ih => exact .loan hm ih
  | shr _ ih => exact .shr ih
  | tup hi hu _ ih => exact .tup hi hu ih
  | con hj hu _ ih => exact .con hj hu ih
  | box hk hy _ ih => exact .box hk hy ih
  | ref hk hy _ ih => exact .ref hk hy ih
  | key he ha _ ih => exact .key he ha ih
  | own he ha hκ _ ih => exact .own he ha hκ ih

theorem LookDom.monoE {E' : Share CAtom K B × Loc → Prop} (hE : ∀ c, E c → E' c) {c : Share CAtom K B × Loc}
    {U : Share CAtom K B} {ss : List SStepG} (h : LookDom w L D E c U ss) : LookDom w L D E' c U ss := by
  induction h with
  | stop he => exact .stop (hE _ he)
  | pin _ ih => exact .pin ih
  | lend _ ih => exact .lend ih
  | claim hd hc hl hs _ ih => exact .claim hd hc hl hs ih
  | cont hd _ ih => exact .cont hd ih
  | loan hm _ ih => exact .loan hm ih
  | shr _ ih => exact .shr ih
  | tup hi hu _ ih => exact .tup hi hu ih
  | con hj hu _ ih => exact .con hj hu ih
  | box hk hy _ ih => exact .box hk hy ih
  | ref hk hy _ ih => exact .ref hk hy ih
  | key he ha _ ih => exact .key he ha ih
  | own he ha hκ _ ih => exact .own he ha hκ ih

/-- UP along the run, with the registry's datum put in place of the content at each crossed dead wrapper: an
    unfolding below any unfolding `R` of the stored code that walks to the end and satisfies `WalkDSN`. -/
theorem LookDomS.up (hD : ∀ a, D a → a ∈ w.dead) (hfun : ∀ t c₁ c₂, L t c₁ → L t c₂ → c₁ = c₂)
    {Q : Share CAtom K B → Prop}
    (hend : ∀ ce R, E ce → Res L D ce R → ∃ z, Res L D ce z ∧ w ⊩ z ≤ₕ R ∧ z.isNone = false ∧ Q z ∧
      WalkDSN w (fun e : CAtom => D e.atom) z [])
    {c : Share CAtom K B × Loc} {U : Share CAtom K B} {ss : List SStepG}
    (h : LookDomS w L D E c U ss) {R : Share CAtom K B} (h₂ : Res L D c R) :
    ∃ R'' z, Res L D c R'' ∧ w ⊩ R'' ≤ₕ R ∧ z.isNone = false ∧ Q z ∧
      STKg w (fun e : CAtom => D e.atom) R'' U ss z ∧ WalkDSN w (fun e : CAtom => D e.atom) R'' ss := by
  have hN : ∀ e : CAtom, D e.atom → dead w e := fun e h => dead_of_D hD h
  induction h generalizing R with
  | @stop c U he =>
    obtain ⟨z, h1, h2, h3, h4, h5⟩ := hend c R he h₂
    exact ⟨z, z, h1, h2, h3, h4, .nil, h5⟩
  | pin _ ih =>
    obtain ⟨ρ, rfl, h'⟩ := ResF.inv_pin h₂
    obtain ⟨R₁, z, h1, h2, h3, h4, h5, h6⟩ := ih h'
    exact ⟨_, z, .pin h1, leHf_trans pin_leHf (leHf_trans h2 leHf_pin), h3, h4, .pin h5, walkDSN_pin h6⟩
  | lend _ ih =>
    obtain ⟨ρ, rfl, h'⟩ := ResF.inv_show h₂
    obtain ⟨R₁, z, h1, h2, h3, h4, h5, h6⟩ := ih h'
    exact ⟨_, z, .lend h1, leHf_show_same h2, h3, h4, .lend h5, walkDSN_lend h6⟩
  | @claim t P U ss c' ℓ hdt hc hcl hsat _ ih =>
    rcases ResF.inv_none h₂ with rfl | ⟨c'', -, hc'', -, hlay, -, h'⟩
    · obtain ⟨R₀, h₀, hle₀⟩ := hsat
      obtain ⟨R₁, z, h1, h2, h3, h4, h5, h6⟩ := ih h₀
      have hle : w ⊩ R₁ ≤ₕ P := leHf_trans h2 hle₀
      exact ⟨R₁, z, .claim hdt hc hcl (layout_eq_of_leHf hle) (STKgQ.not_none h5 h3) h1,
        (leHf_loan_dead (dead_of_D hD hdt)).2 hle, h3, h4, h5, h6⟩
    · obtain rfl := hfun _ _ _ hc'' hc
      obtain ⟨R₁, z, h1, h2, h3, h4, h5, h6⟩ := ih h'
      exact ⟨R₁, z, .claim hdt hc hcl ((layout_eq_of_leHf h2).trans hlay) (STKgQ.not_none h5 h3) h1, h2, h3, h4,
        h5, h6⟩
  | @cont C P σ U ss e ℓ hde hpay _ ih =>
    obtain ⟨X, Rσ, rfl, hσ⟩ : ∃ X Rσ, R = .life (.edit X P) e Rσ ∧ Res L D (σ, ℓ) Rσ := by
      rcases ResF.inv_edit h₂ with rfl | ⟨R₂, rfl, -⟩ | ⟨R₂, Rσ, rfl, -, -, hσ⟩
      · exact ⟨C, σ, rfl, .keep⟩
      · exact ⟨R₂, σ, rfl, .keep⟩
      · exact ⟨R₂, Rσ, rfl, hσ⟩
    obtain ⟨R₁, z, h1, h2, h3, h4, h5, h6⟩ := ih hσ
    have hσn : σ.isNone = false := by
      cases σ with
      | none L₀ => have := STKgQ.not_none h5 h3; rw [ResF.inv_noneLeaf h1] at this; exact this
      | _ => rfl
    obtain ⟨RC, hRC, hRP, hF⟩ := hpay fun L₀ e' => by subst e'; simp [Share.isNone] at hσn
    refine ⟨_, z, .editD hde hRC h1,
      leHf_trans (leHf_edit_of (leHf_refl _ _) (leHf_refl _ _) h2 (fun _ _ => id)
        fun hn => absurd (ResF.none_inv hσ hn) (by simp [hσn])) (leHf_deadContent (hN _ hde) hRP hF),
      h3, h4, .cont hde h5, walkDSN_repl ?_ (fun P' => (walkDS_funded hN hF P').walkDSN) h6⟩
    intro C₀ P₀ e₀ σ₀ ez _ v hv
    cases ez
    exact ⟨hRP v hv, FundedH.mono hF hv⟩
  | loan hm _ ih =>
    obtain ⟨R₁, z, h1, h2, h3, h4, h5, h6⟩ := ih h₂
    exact ⟨R₁, z, h1, h2, h3, h4, .loan hm h5, h6.loan⟩
  | shr _ ih =>
    obtain ⟨R₁, z, h1, h2, h3, h4, h5, h6⟩ := ih h₂
    exact ⟨R₁, z, h1, h2, h3, h4, .shr h5, h6.shr⟩
  | @tup σs Us i u ss ℓ hi hu _ ih =>
    obtain ⟨ρs, rfl, hl, hs⟩ := ResF.inv_tuple h₂
    obtain ⟨R₁, z, h1, h2, h3, h4, h5, h6⟩ := ih (hs i hi (by omega))
    refine ⟨.tuple (ρs.set i R₁), z, ResF.tuple (by simp [hl]) (fun j hj hj' => ?_),
      leHf_tuple (dsrep_forall₂_set (fun _ => leHf_refl _ _) ρs i (by omega) _ h2), h3, h4,
      .tup (by simp; omega) hu (by simpa using h5), walkDSN_tup h6⟩
    simp only [List.getElem_set]
    split_ifs with hji
    · subst hji; exact h1
    · exact hs j hj (by simpa using hj')
  | @con σs us b n j u ss ℓ hj hu _ ih =>
    obtain ⟨ρs, rfl, hl, hs⟩ := ResF.inv_con h₂
    obtain ⟨R₁, z, h1, h2, h3, h4, h5, h6⟩ := ih (hs j hj (by omega))
    refine ⟨.variant b [(n, ρs.set j R₁)], z, ResF.con (by simp [hl]) (fun i hi hi' => ?_),
      leHf_con (dsrep_forall₂_set (fun _ => leHf_refl _ _) ρs j (by omega) _ h2), h3, h4,
      .con (by simp; omega) hu (by simpa using h5), walkDSN_con h6⟩
    simp only [List.getElem_set]
    split_ifs with hji
    · subst hji; exact h1
    · exact hs i hi (by simpa using hi')
  | box hk hy _ ih =>
    obtain ⟨ρ, rfl, h'⟩ := ResF.inv_ptrAt hy h₂
    obtain ⟨R₁, z, h1, h2, h3, h4, h5, h6⟩ := ih h'
    exact ⟨_, z, .ptr hy h1, leHf_ptr (leHf_trans pin_leHf (leHf_trans h2 leHf_pin)), h3, h4, .box hk (.pin h5),
      walkDSN_ptr (.inl rfl) (walkDSN_pin h6)⟩
  | ref hk hy _ ih =>
    obtain ⟨ρ, rfl, h'⟩ := ResF.inv_ptrAt hy h₂
    obtain ⟨R₁, z, h1, h2, h3, h4, h5, h6⟩ := ih h'
    exact ⟨_, z, .ptr hy h1, leHf_ptr (leHf_trans pin_leHf (leHf_trans h2 leHf_pin)), h3, h4, .ref hk (.pin h5),
      walkDSN_ptr (.inr rfl) (walkDSN_pin h6)⟩
  | @key C P C_U P_U e a' L₀ L₁ ss ℓ he' ha' _ ih =>
    obtain ⟨X, rfl, hX⟩ : ∃ X, R = .life (.edit X P) e (.none L₀) ∧ Res L D (C, ℓ) X := by
      rcases ResF.inv_edit h₂ with rfl | ⟨R₂, rfl, h'⟩ | ⟨R₂, Rσ, rfl, hd, -, -⟩
      · exact ⟨C, rfl, .keep⟩
      · exact ⟨R₂, rfl, h'⟩
      · exact absurd (dead_of_D hD hd) (by rw [he']; simp)
    obtain ⟨R₁, z, h1, h2, h3, h4, h5, h6⟩ := ih hX
    exact ⟨_, z, .edit h1, leHf_edit_of h2 (leHf_refl _ _) (leHf_refl _ _) (fun _ _ => id) id, h3, h4,
      .key ha' he' h5, walkDSN_live (fun h => by rw [hN _ h] at he'; cases he') (.inl rfl) h6⟩
  | @own C P κ C_U P_U F e a' m ss ℓ he' ha' hκ _ ih =>
    obtain ⟨X, rfl, hX⟩ : ∃ X, R = .life (.edit X P) e κ ∧ Res L D (C, ℓ) X := by
      rcases ResF.inv_edit h₂ with rfl | ⟨R₂, rfl, h'⟩ | ⟨R₂, Rσ, rfl, hd, -, -⟩
      · exact ⟨C, rfl, .keep⟩
      · exact ⟨R₂, rfl, h'⟩
      · exact absurd (dead_of_D hD hd) (by rw [he']; simp)
    obtain ⟨R₁, z, h1, h2, h3, h4, h5, h6⟩ := ih hX
    exact ⟨_, z, .edit h1, leHf_edit_of h2 (leHf_refl _ _) (leHf_refl _ _) (fun _ _ => id) id, h3, h4,
      .own ha' he' hκ trivial h5, walkDSN_live (fun h => by rw [hN _ h] at he'; cases he') (.inr rfl) h6⟩

end Run

section Decl

open BorrowCheck.BC FromBC

variable [Adts] {Δ : DeclCtx} [AdtsDecls Δ] {T₀ : String} {T_d : TypeDecl} {αs : List (Option Lifetime)}
  {τs : List Ty} {ι : Interp CAtom}

/-- Case 3 after a look whose run carries the registry's datum: no (DEAD-SELF) hypothesis. -/
theorem look_narrow_showS (hΔ : Δ.WellFormed) (hd : Δ.HasTypeDecl T₀ T_d) (hlen : τs.length = T_d.typeVars.length)
    {w : World} {L : Slot → (Share CAtom BCK Shape × Loc) → Prop} {D : Atom → Prop}
    (hD : ∀ a, D a → a ∈ w.dead) (hfun : ∀ t c₁ c₂, L t c₁ → L t c₂ → c₁ = c₂)
    {X R U U' : Share CAtom BCK Shape} {a : CAtom} {ℓ : Loc} {ss : List SStepG} {k : Nat}
    (hS : SetAtG (shareIn ι (.adt T₀ (αs.map LftVar.ofOpt) τs)) (shareIn ι (ctorTy T_d T₀ αs τs k)) U ss U')
    (hrun : LookDomS w L D (fun c => ∃ b xs, c.1 = .con b k xs) (X, ℓ) U ss)
    (hsat : Res L D (X, ℓ) R) (hle : w ⊩ R ≤ₕ .life .show a U) :
    ∃ R'', Res L D (X, ℓ) R'' ∧ w ⊩ R'' ≤ₕ .life .show a U' := by
  obtain ⟨R'', z, h1, h2, -, ⟨b, xs, rfl⟩, h5, h6⟩ := hrun.up (Q := fun z => ∃ b xs, z = .con b k xs) hD hfun
    (fun ce R₀ ⟨b, xs, e⟩ hR => by
      obtain ⟨c₁, ℓ₁⟩ := ce
      dsimp only at e; subst e
      obtain ⟨ρs, rfl, -, -⟩ := ResF.inv_con hR
      exact ⟨_, hR, leHf_refl _ _, rfl, ⟨b, ρs, rfl⟩, walkDSN_variant_nil⟩) hsat
  exact ⟨R'', h1, narrowHgS_showN hΔ hd hlen hS h5 (fun e h => dead_of_D hD h) h6 (leHf_trans h2 hle)⟩

end Decl

section Variants

open BorrowCheck.BC FromBC

variable [Adts] {T₀ : String} {τs : List Ty} {V : List (Option (List Ty))} {ι : Interp CAtom}

/-- Case 3 after a look whose run carries the registry's datum, for a set of variants. -/
theorem look_narrow_showS_variants
    {w : World} {L : Slot → (Share CAtom BCK Shape × Loc) → Prop} {D : Atom → Prop}
    (hD : ∀ a, D a → a ∈ w.dead) (hfun : ∀ t c₁ c₂, L t c₁ → L t c₂ → c₁ = c₂)
    {X R U U' : Share CAtom BCK Shape} {a : CAtom} {ℓ : Loc} {ss : List SStepG} {k : Nat}
    (hS : SetAtG (shareIn ι (.variants T₀ τs V)) (shareIn ι (variantsCtorTy T₀ τs V k)) U ss U')
    (hrun : LookDomS w L D (fun c => ∃ b xs, c.1 = .con b k xs) (X, ℓ) U ss)
    (hsat : Res L D (X, ℓ) R) (hle : w ⊩ R ≤ₕ .life .show a U) :
    ∃ R'', Res L D (X, ℓ) R'' ∧ w ⊩ R'' ≤ₕ .life .show a U' := by
  obtain ⟨R'', z, h1, h2, -, ⟨b, xs, rfl⟩, h5, h6⟩ := hrun.up (Q := fun z => ∃ b xs, z = .con b k xs) hD hfun
    (fun ce R₀ ⟨b, xs, e⟩ hR => by
      obtain ⟨c₁, ℓ₁⟩ := ce
      dsimp only at e; subst e
      obtain ⟨ρs, rfl, -, -⟩ := ResF.inv_con hR
      exact ⟨_, hR, leHf_refl _ _, rfl, ⟨b, ρs, rfl⟩, walkDSN_variant_nil⟩) hsat
  exact ⟨R'', h1, narrowHgS_showN_variants hS h5 (fun e h => dead_of_D hD h) h6 (leHf_trans h2 hle)⟩

end Variants

end BorrowCheck.BL.ResCore
