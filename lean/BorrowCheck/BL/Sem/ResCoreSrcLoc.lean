module

public import BorrowCheck.BL.Sem.ResCoreLoc
public import BorrowCheck.BL.Sem.DnfLoc

@[expose] public noncomputable section

/-! L4, located: block A's unfolding lemmas on the core's `ResF`: `gap`, `reloc`, `unpinTop`, `carriesLaid`,
    `unpin` and RES-SRC (inversion at the source head of a normal code). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL

namespace ResCore

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B]

section Block

variable {f : Bool} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}

theorem dnfs_mem {d : CAtom → Bool} : ∀ {σs : List (Share CAtom K B)}, Share.dnfs d σs = true →
    ∀ σ ∈ σs, σ.dnf d = true
  | [], _, _, h => by simp at h
  | τ :: σs, h, σ, hσ => by
    simp only [Share.dnfs, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hσ with rfl | hσ
    · exact h.1
    · exact dnfs_mem h.2 σ hσ

theorem dnf_edit_of_not_none {d : CAtom → Bool} {C P κ : Share CAtom K B} {e : Slot} (hκ : ∀ L, κ ≠ .none L) :
    (Share.life (.edit C P) e κ).dnf d = (!d e && κ.silent d) := by
  cases κ <;> simp_all [Share.dnf]

/-- `Res.gap`: at a code in deep normal form, a gap of the code is a gap of the unfolding. -/
theorem ResF.gap {d : CAtom → Bool} (hD : ∀ e : Slot, D e.atom → d e = true) {q : Share CAtom K B × Loc}
    {R : Share CAtom K B} (h : ResF f L D q R) (hn : q.1.dnf d = true) (hg : q.1.Gap d) : R.Gap d := by
  induction h with
  | keep => exact hg
  | @tuple σs ρs ℓ hl _ ih =>
    cases hg with
    | tuple hσ hg =>
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hσ
      exact .tuple (List.getElem_mem (by omega))
        (ih i hi (by omega) (dnfs_mem (by simpa [Share.dnf] using hn) _ (List.getElem_mem hi)) hg)
  | @con σs ρs b n ℓ hl _ ih =>
    cases hg with
    | variant ha hσ hg =>
      obtain rfl := List.mem_singleton.mp ha
      dsimp only at hσ
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hσ
      have hn' : Share.dnfs d σs = true := by
        simpa [Share.dnf, Share.dnfAlts] using hn
      exact .variant (a := (n, ρs)) (List.mem_singleton_self _)
        (show ρs[i]'(by omega) ∈ ρs from List.getElem_mem _)
        (ih i hi (by omega) (dnfs_mem hn' _ (List.getElem_mem hi)) hg)
  | ptr => cases hg
  | pin _ ih =>
    cases hg with
    | pin hg => exact .pin (ih (by simpa [Share.dnf] using hn) hg)
  | @ex ats σs ρs b n ℓ hl _ ih =>
    cases hg with
    | ex _ hg =>
      cases hg with
      | variant ha hσ hg =>
        obtain rfl := List.mem_singleton.mp ha
        dsimp only at hσ
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hσ
        have hn' : Share.dnfs d σs = true := by
          simpa [Share.dnf, Share.dnfAlts] using hn
        exact .ex rfl (.variant (a := (n, ρs)) (List.mem_singleton_self _)
          (show ρs[i]'(by omega) ∈ ρs from List.getElem_mem _)
          (ih i hi (by omega) (dnfs_mem hn' _ (List.getElem_mem hi)) hg))
  | edit =>
    cases hg with
    | live hπ => exact (hπ _ _ rfl).elim
    | liveEdit ha hs => exact .liveEdit ha hs
    | dead ha hg => exact .dead ha hg
  | @editD C P σ R_C Rσ e ℓ hd _ hσ =>
    have hde := hD e hd
    cases hg with
    | live hπ => exact (hπ _ _ rfl).elim
    | liveEdit ha => simp [hde] at ha
    | dead ha hg =>
      by_cases hκ : ∃ L₀, σ = .none L₀
      · obtain ⟨L₀, rfl⟩ := hκ
        rw [ResF.inv_noneLeaf hσ]
        exact .dead ha .none
      · have := dnf_edit_of_not_none (d := d) (C := C) (P := P) (e := e) fun L₀ e' => hκ ⟨L₀, e'⟩
        simp_all
  | claim hd =>
    have := hD _ hd
    simp_all [Share.dnf]
  | lend =>
    cases hg with
    | live _ ha => exact .live (fun _ _ e => by cases e) ha
    | dead ha => simp_all [Share.dnf]
  | rd =>
    cases hg with
    | live _ ha => exact .live (fun _ _ e => by cases e) ha
    | dead ha hg => exact .dead ha hg

end Block

section Src

variable {A : Type}

theorem unpin_not_pin {K B : Type} : ∀ (σ : Share A K B) (x : Nat) (τ : Share A K B), σ.unpin ≠ .pin x τ
  | .pin _ σ, x, τ => by simpa [Share.unpin] using unpin_not_pin σ x τ
  | .val _, _, _ | .empty _, _, _ | .tuple _, _, _ | .variant _ _, _, _ | .ptr _ _, _, _ | .none _, _, _
  | .life _ _ _, _, _ | .nom .., _, _ | .fn .., _, _ | .ex _ _, _, _ => by simp [Share.unpin]

theorem unpin_unpin {K B : Type} : ∀ σ : Share A K B, σ.unpin.unpin = σ.unpin
  | .pin _ σ => by simpa [Share.unpin] using unpin_unpin σ
  | .val _ | .empty _ | .tuple _ | .variant _ _ | .ptr _ _ | .none _ | .life _ _ _ | .nom .. | .fn .. | .ex _ _ => rfl

theorem loanTop_unpin {K B : Type} {d : A → Bool} {σ : Share A K B} : σ.unpin.LoanTop d ↔ σ.LoanTop d := by
  simp only [Share.LoanTop, unpin_unpin]

theorem sizeOf_stripD_le {d : CAtom → Bool} : ∀ σ : Share CAtom K B, sizeOf (RawI.stripD d σ) ≤ sizeOf σ
  | .pin x σ => by
    have := sizeOf_stripD_le (d := d) σ
    simp only [RawI.stripD, Share.pin.sizeOf_spec]; omega
  | .life (.edit C P) a σ => by
    have := sizeOf_stripD_le (d := d) σ
    simp only [RawI.stripD]
    split
    · simp only [Share.life.sizeOf_spec]; omega
    · exact Nat.le_refl _
  | .val _ | .empty _ | .tuple _ | .variant _ _ | .ptr _ _ | .none _ | .nom .. | .fn .. | .ex _ _ => by simp [RawI.stripD]
  | .life .none _ _ | .life .show _ _ | .life (.read _) _ _ => by simp [RawI.stripD]

theorem stripD_ne_edit {d : CAtom → Bool} {C P κ : Share CAtom K B} {e : Slot} :
    RawI.stripD d κ ≠ .life (.edit C P) e κ := fun h => by
  have h₁ := sizeOf_stripD_le (d := d) κ
  rw [h] at h₁
  simp only [Share.life.sizeOf_spec] at h₁
  omega

variable {f : Bool} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}

/-- `Res.unpin`: below the pins on top, unless the code is a dead loan under them. -/
theorem ResF.unpin {d : CAtom → Bool} (hD : ∀ e : Slot, D e.atom → d e = true) {q : Share CAtom K B × Loc}
    {R : Share CAtom K B} (h : ResF f L D q R) (ha : ¬ q.1.LoanTop d) : ResF f L D (q.1.unpin, q.2) R.unpin := by
  induction h with
  | keep => exact .keep
  | tuple hl hs => exact .tuple hl hs
  | con hl hs => exact .con hl hs
  | ptr hy h' => exact .ptr hy h'
  | pin _ ih => exact ih ha
  | ex hl hs => exact .ex hl hs
  | edit h' => exact .edit h'
  | editD hd h' h'' => exact .editD hd h' h''
  | claim hd => exact (ha (by simpa [Share.LoanTop, Share.unpin] using hD _ hd)).elim
  | lend h' => exact .lend h'
  | rd hf h' => exact .rd hf h'

end Src

end ResCore

end BorrowCheck.BL
