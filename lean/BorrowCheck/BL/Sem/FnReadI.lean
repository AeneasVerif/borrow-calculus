module

public import BorrowCheck.BL.Sem.FnWitnessI
public import BorrowCheck.BL.Spec.FnLeHead

@[expose] public noncomputable section

/-! L4: reading a value below a pointer type: the function pointer of a witness that serves the type. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL


namespace RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]

local notation "T" => tProp GF (LCode Loc K B)

/-- **A value below a pointer type** is the function pointer of a witness code `kw`, in a cell of the pointer's
    shape, whose code serves the type from now on. -/
theorem ownVI_fnTy {k : K} {ats : List CAtom} {b : B} {v : Val} :
    ownVI (GF := GF) (Loc := Loc) (.fn (.ty k) ats b) v ⊢@{T}
      ∃ kw asw, liftI (LeafI.fnInterp Loc kw b v) ∗ fact fun w => FnServe.serves w kw asw k ats := by
  unfold ownVI
  iintro ⟨%σ, HS, Hv⟩
  have hhd : ∀ (ρ : Share CAtom K B) (h : Head CAtom K B), (∀ d : CAtom → Bool, (ρ.hd d) = h) →
      h.isAbsurd = false → (∀ n xs, h ≠ .fn n xs b) → leS (GF := GF) (Loc := Loc) ρ (.fn (.ty k) ats b) ⊢@{T} False := by
    intro ρ h hd ha hn
    refine fact_elim.trans ((now_elim (φ := False) fun w hw => ?_).trans (pure_elim' fun f => False.elim f))
    rcases le_fnTy_head (leHf_le hw) with e | ⟨n, xs, e, -⟩
    · rw [hd] at e; rw [ha] at e; exact Bool.noConfusion e
    · rw [hd] at e; exact hn n xs e
  by_cases hfn : ∃ n xs b', σ = .fn n xs b'
  · obtain ⟨n, xs, b', rfl⟩ := hfn
    ihave #Hle := (satV_rigid (GF := GF) (Loc := Loc) (σ := .fn n xs b') (τ := .fn (.ty k) ats b)
      (by exact trivial)) $$ HS
    cases n with
    | ty _ => iexfalso; simp only [valI]; iexact Hv
    | decl kw =>
      have hb' : leS (GF := GF) (Loc := Loc) (.fn (.decl kw) xs b') (.fn (.ty k) ats b) ⊢@{T} ⌜b' = b⌝ :=
        fact_elim.trans (now_elim fun _ hw => (le_fnDecl_fnTy (leHf_le hw)).1)
      ihave %hb := hb' $$ Hle
      subst hb
      have hv' : valI (GF := GF) (Loc := Loc) (Share.fn (.decl kw) xs b') v ⊢@{T}
          liftI (LeafI.fnInterp Loc kw b' v) := by rw [valI]
      have hs : leS (GF := GF) (Loc := Loc) (.fn (.decl kw) xs b') (.fn (.ty k) ats b') ⊢@{T}
          fact fun w => FnServe.serves w kw xs k ats := fact_mono fun _ hw => (le_fnDecl_fnTy (leHf_le hw)).2
      iexists kw, xs
      isplitl [Hv]
      · iapply hv'; iexact Hv
      · iapply hs; iexact Hle
  · have hw : ValHead σ ∨ ∀ v', valI (GF := GF) (Loc := Loc) σ v' ⊢ False := by
      cases σ <;> first | exact .inl trivial | exact .inr fun _ => by rw [valI]
    rcases hw with hw | hf
    · ihave ⟨%R, %hR, #Hle⟩ := (satV_open (GF := GF) (Loc := Loc) (σ := σ) (τ := .fn (.ty k) ats b)) $$ HS
      obtain ⟨hRv, hvoid, -, hfnR⟩ := hR.valHead hw
      iexfalso
      cases R with
      | fn n xs b' => exact absurd ⟨n, xs, b', hfnR n xs b' rfl⟩ hfn
      | val k' => iclear Hv; iapply (hhd (.val k') (.val k') (fun _ => rfl) rfl (by simp)); iexact Hle
      | empty L => iclear Hv; iapply (hhd (.empty L) (.empty L) (fun _ => rfl) rfl (by simp)); iexact Hle
      | tuple σs => iclear Hv; iapply (hhd (.tuple σs) (.tuple σs) (fun _ => rfl) rfl (by simp)); iexact Hle
      | ptr b₀ σ₀ => iclear Hv; iapply (hhd (.ptr b₀ σ₀) (.ptr b₀ σ₀) (fun _ => rfl) rfl (by simp)); iexact Hle
      | variant b₀ alts =>
        cases alts with
        | nil =>
          iapply (valI_void (GF := GF) (Loc := Loc) (hvoid (by exact trivial))); iexact Hv
        | cons a alts =>
          iclear Hv; iapply (hhd (.variant b₀ (a :: alts)) (.variant b₀ (a :: alts)) (fun _ => rfl) rfl (by simp)); iexact Hle
      | ex ats σ' =>
        cases σ' with
        | variant b₀ alts =>
          cases alts with
          | nil => iapply (valI_void (GF := GF) (Loc := Loc) (hvoid (by exact trivial))); iexact Hv
          | cons a alts =>
            iclear Hv
            iapply (hhd (.ex ats (.variant b₀ (a :: alts))) (.ex ats b₀ (a :: alts)) (fun _ => rfl) rfl (by simp))
            iexact Hle
        | _ => iapply (valI_void (GF := GF) (Loc := Loc) (hvoid (by exact trivial))); iexact Hv
      | _ => exact hRv.elim
    · iexfalso; iapply (hf v); iexact Hv

end RawI

end BorrowCheck.BL
