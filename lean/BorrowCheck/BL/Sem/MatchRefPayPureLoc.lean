module

public import BorrowCheck.BL.Sem.RunPayPureLoc
public import BorrowCheck.BL.Sem.MatchRefPinPureLoc

@[expose] public noncomputable section

/-! L4, located: case 4's OWN-SIDE on the paid run (`LookDomS`): UP along the run with the plug at the read cell
    (`ResC.up` of `.ptr (pinsR (.rd J))`), so (DEAD-SELF) holds at the witness by construction. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Worlds (dead dead_mono)

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K]

section Leaf

variable {w : World} {b b' : B} {y : Nat} {ys : List Nat} {ρ T T' : Share CAtom K B} {a β : CAtom} {L₀ L : Layout B}

/-- `narrowHgS_show_readP` under `WalkDSN`. -/
theorem narrowHgS_show_readPN {N : CAtom → Prop} (hN : ∀ e, N e → dead w e = true) {x T₀ T₀' : Share CAtom K B}
    {s : CAtom} {ss : List SStepG}
    (hS : SetAtG (.ptr b' (.life (.read T) β (.none L))) (.ptr b' (.life (.read T') β (.none L))) T₀ ss T₀')
    (hK : STKg w N x T₀ ss (.ptr b (.pin y (pinsR ys (.life (.read ρ) a (.none L₀)))))) (hβ : dead w β = false)
    (hF : w ⊩ ρ ≤ʳ T') (hDS : WalkDSN w N x ss) (h : w ⊩ x ≤ₕ .life .show s T₀) : w ⊩ x ≤ₕ .life .show s T₀' := by
  obtain ⟨hF', hP, hdd⟩ := leHf_show_iff.1 h
  obtain ⟨r, p, hh⟩ := narrowHgS_genN (old := .ptr b' (.life (.read T) β (.none L)))
    (new := .ptr b' (.life (.read T') β (.none L))) hN rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ => ⟨by simp [Share.hd], by simp [Share.hd]⟩)
    (show (Share.ptr b' (.life (.read T) β (.none L)) : Share CAtom K B).hollow (dead w) = false by
      simp [Share.hollow, hβ]) hK
    ⟨nfz_readP fun t ht => leR_mono hF ht, npayH_readP, nhdH_readP fun t ht => leR_mono hF ht⟩ hS hF' hDS
  exact leHf_show_iff.2 ⟨r w le_rfl hF', p.pays le_rfl hP, fun v hv ha => NFullH.of p hh r v hv (hdd v hv ha)⟩

end Leaf

section Own

variable {w : World} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}

/-- `own_side_coreP` on the paid run: the plug is put in at the run's end by UP. -/
theorem own_side_coreS (hD : ∀ a, D a → a ∈ w.dead) (hfun : ∀ t c₁ c₂, L t c₁ → L t c₂ → c₁ = c₂)
    {X R T₀ U U' ρ ρ_c ρ'' W' : Share CAtom K B} {ℓ ℓz ℓ_y : Loc} {ss : List SStepG} {b b' : B} {y : Nat}
    {ys : List Nat} {a₀ β : Slot} {L₀ L₁ : Layout B} {N' : CAtom → Prop} {Lk : CAtom → CAtom → Prop}
    {p : List NStep} {k : Nat}
    (hsat : Res L D (X, ℓ) R) (hRT : w ⊩ R ≤ʳ T₀)
    (hrun : LookDomS w L D (fun c => c = (.ptr b (.pin y (pinsR ys (.life (.read ρ) a₀ (.none L₀)))), ℓz))
      (X, ℓ) T₀ ss) (hy : LocGeom.addr ℓ_y = y)
    (hG : GetAtG (.ptr b' (.life (.read U) β (.none L₁))) T₀ ss)
    (ha₀ : dead w a₀ = false) (hβ : dead w β = false)
    (hst : Res L D (ρ_c, ℓ_y) ρ) (h'' : ResC w L D (ρ_c, ℓ_y) ρ'') (e'' : ρ''.er = W'.er)
    (hE : EndsAt N' Lk W' U p k) (hA : U.NarrowAt p k U') (hN' : ∀ e, N' e → dead w e = true)
    (hLk : ∀ e e', Lk e e' → ∀ u, w ≤ u → dead u e = true → dead u e' = true) :
    ∃ R'' ρ₃, Res L D (X, ℓ) R'' ∧ w ⊩ R'' ≤ₕ R ∧
      STKg w (fun e : CAtom => D e.atom) R'' T₀ ss (.ptr b (.pin y (pinsR ys (.life (.read ρ₃) a₀ (.none L₀))))) ∧
      w ⊩ ρ₃ ≤ʳ U' ∧ WalkDSN w (fun e : CAtom => D e.atom) R'' ss := by
  obtain ⟨J, hJ, hJ'⟩ := ResC.dia hfun h'' hst
  have hplug : ResC w L D (.ptr b (.pin y (pinsR ys (.life (.read ρ) a₀ (.none L₀)))), ℓz)
      (.ptr b (.pin y (pinsR ys (.life (.read J) a₀ (.none L₀))))) := .ptr hy (ResC.pinsR (.rd hJ))
  obtain ⟨R'', z, h3, h2, -, ⟨ρ₃, ℓ₃, rfl, hρ₃⟩, hK', hW⟩ := hrun.up
    (Q := fun z => ∃ ρ₃ ℓ₃, z = .ptr b (.pin y (pinsR ys (.life (.read ρ₃) a₀ (.none L₀)))) ∧ Res L D (J, ℓ₃) ρ₃)
    hD hfun (fun ce R₀ hce hR₀ => by
      subst hce
      obtain ⟨z, hz, hle⟩ := ResC.up hD hfun hplug hR₀
      obtain ⟨ρ₃, ℓ₃, rfl, hρ₃⟩ : ∃ ρ₃ ℓ₃, z = .ptr b (.pin y (pinsR ys (.life (.read ρ₃) a₀ (.none L₀)))) ∧
          Res L D (J, ℓ₃) ρ₃ := by
        rcases ResF.inv_ptr hz with rfl | ⟨y', X', ℓ', ρ₀, e, -, rfl, h0⟩
        · exact ⟨J, ℓ_y, rfl, .keep⟩
        · simp only [Share.pin.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          obtain ⟨R₁, rfl, h0'⟩ := ResF.inv_pinsR h0
          rcases ResF.inv_read h0' with rfl | ⟨ρ', L', -, e, rfl, h'⟩
          · exact ⟨J, ℓ', rfl, .keep⟩
          · cases e; exact ⟨ρ', ℓ', rfl, h'⟩
      exact ⟨_, ResF.trans (ResC.res hplug) hz, hle, rfl, ⟨ρ₃, ℓ₃, rfl, hρ₃⟩,
        fun _ _ _ _ hc _ => by cases hc⟩) hsat
  have hN : ∀ e : CAtom, D e.atom → dead w e = true := fun e h => dead_of_D hD h
  have hF0 : w ⊩ ρ₃ ≤ʳ U :=
    ptr_read_leRP ha₀ hβ (hK'.leR_get hN hG (by simp [Share.hollow, hβ]) (leR_trans (leHf_leR h2) hRT))
  have hE3 : EndsAt N' Lk ρ₃ U p k := ResCore.EndsAt.res (ResCore.EndsAt.res (hE.er e''.symm) hJ') hρ₃
  exact ⟨R'', ρ₃, h3, h2, hK', narrowR hN' hLk hE3 hA w le_rfl hF0, hW⟩

/-- `own_side_revealP` on the paid run: no (DEAD-SELF) hypothesis. -/
theorem own_side_revealS {L L' : Slot → (Share CAtom K B × Loc) → Prop} {D D' : Atom → Prop}
    (hL : ∀ t c, L t c → L' t c) (hDD : ∀ a, D a → D' a) (hD' : ∀ a, D' a → a ∈ w.dead)
    (hfun' : ∀ t c₁ c₂, L' t c₁ → L' t c₂ → c₁ = c₂)
    {X R T₀ T₀' U U' ρ ρ_c r₁ ρo Wo : Share CAtom K B} {s : CAtom} {ℓ ℓz ℓ_y : Loc} {ss : List SStepG} {b b' : B}
    {y : Nat} {ys : List Nat} {a₀ β : Slot} {L₀ L₁ : Layout B} {p : List NStep} {k : Nat} {Ds : Atom → Prop}
    (hsat : Res L D (X, ℓ) R) (hle : w ⊩ R ≤ₕ .life .show s T₀)
    (hrun : LookDomS w L' D' (fun c => c = (.ptr b (.pin y (pinsR ys (.life (.read ρ) a₀ (.none L₀)))), ℓz))
      (X, ℓ) T₀ ss) (hy : LocGeom.addr ℓ_y = y)
    (hS : SetAtG (.ptr b' (.life (.read U) β (.none L₁))) (.ptr b' (.life (.read U') β (.none L₁))) T₀ ss T₀')
    (ha₀ : dead w a₀ = false) (hβ : dead w β = false) (hst : Res L D (ρ_c, ℓ_y) ρ)
    (h₁ : ResC w L' D' (ρ_c, ℓ_y) r₁) (he : r₁.er = ρo.er) (hW : ResC w L' D' (ρo, ℓ_y) Wo)
    (hE : EndsAt (fun e : CAtom => Ds e.atom) (LinkW w) Wo U p k) (hDs : ∀ a, Ds a → a ∈ w.dead)
    (hA : U.NarrowAt p k U') :
    ∃ R'', Res L' D' (X, ℓ) R'' ∧ w ⊩ R'' ≤ₕ .life .show s T₀' := by
  obtain ⟨ρ'', h'', e''⟩ := ResC.back hW h₁ he
  obtain ⟨R'', ρ₃, h3, h2, hK', hF, hDS⟩ := own_side_coreS hD' hfun' (hsat.mono hL hDD)
    (leR_show_iff.1 (leHf_leR hle)) hrun hy hS.getAtG ha₀ hβ (hst.mono hL hDD) h'' e'' hE hA
    (fun e h => dead_of_D hDs h) (fun e e' h u hu hd => h u hu hd)
  exact ⟨R'', h3, narrowHgS_show_readPN (fun e h => dead_of_D hD' h) hS hK' hβ hF hDS (leHf_trans h2 hle)⟩

end Own

end BorrowCheck.BL.ResCore
