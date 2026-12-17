module

public import BorrowCheck.BL.Typing.RuleMatchSplitI
public import BorrowCheck.BL.Sem.MatchOwnPureLoc
public import BorrowCheck.BC.Proofs.AllValid

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.unusedVariables false

/-! L6: the owner's `match` at the level of types — a `LoanPathP` read through `shareIn` is the bound's path of the
    look (`GetAtG`), BC's write along it is `SetAtG` (`loanPathP_write`), its crossed loans are dead lifetimes and its
    keys / owners live ones (`PathAts`); BC's `Env.Write` of case 3 and case 1 split at the owner's place. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC
open BorrowCheck.BL.ResCore (PathAts)

theorem LoanPathP.write_shape {Γ : LftCtx} {τ τa τn τo : Ty} {P : List Proj} {Pi : PathElems} {ss : List SStepG}
    (h : LoanPathP Γ τ P Pi τa ss) (hw : Ty.Write τ Pi τn τo) (hs : τn.shape = τa.shape) : τo.shape = τ.shape := by
  induction h generalizing τo with
  | base => rw [write_nil_inv hw]; exact hs
  | @field τs i _ _ _ _ hi _ ih =>
    obtain ⟨τ₁, _hi, rfl, hw'⟩ := write_tuple_inv hw rfl rfl
    have := ih hw' hs
    simp only [Ty.shape, List.map_set, this]
    rw [show τs[i].shape = (τs.map Ty.shape)[i]'(by simpa using hi) from (List.getElem_map ..).symm,
      List.set_getElem_self]
  | cons hf _ ih =>
    obtain ⟨τ₁, _hi, rfl, hw'⟩ := write_cons_inv' hw rfl rfl
    simp [Ty.shape]
  | box _ ih =>
    obtain ⟨τ₁, rfl, hw'⟩ := write_box_inv' hw
    simp [Ty.shape, ih hw' hs]
  | mutLoan _ _ ih =>
    obtain ⟨τ₁, rfl, hw'⟩ := write_mutLoan_inv' hw
    simp [Ty.shape, ih hw' hs]
  | shrLoan _ ih =>
    obtain ⟨τ₁, rfl, hw'⟩ := write_shrLoan_inv hw
    simp [Ty.shape, ih hw' hs]
  | resLoan _ _ ih =>
    obtain ⟨τ₁, rfl, hw'⟩ := write_resLoan_inv hw
    simp [Ty.shape, ih hw' hs]
  | mutBorrow _ ih =>
    obtain ⟨τ₁, rfl, hw'⟩ := write_mutBorrow_inv'' hw
    simp [Ty.shape, ih hw' hs]

variable {D : DeclCtx} {ι : Interp CAtom}

/-- The bound's path of the look: a `LoanPathP` read through `shareIn`. -/
theorem loanPathP_getAtG {Γ : LftCtx} {τ τa : Ty} {P : List Proj} {Pi : PathElems} {ss : List SStepG}
    (h : LoanPathP Γ τ P Pi τa ss) (hF : τ.Formed D) : GetAtG (shareIn ι τa) (shareIn ι τ) ss := by
  induction h with
  | base => exact .nil
  | field hi _ ih =>
    rw [shareIn_tuple]
    exact .tup (by simp [hi]) (ih ((Ty.Formed.tuple_iff ..).1 hF _ (List.getElem_mem hi)))
  | cons hf _ ih =>
    rw [shareIn_cons]
    exact .con (by simp [hf]) (ih (((Ty.Formed.cons_iff ..).1 hF).2 _ (List.getElem_mem hf)))
  | box _ ih =>
    rw [shareIn_box]
    exact .box (isRef_box _) (pinOf_shareIn ι _) (ih ((Ty.Formed.box_iff ..).1 hF))
  | mutLoan _ _ ih =>
    rw [shareIn_mutLoan]
    exact .loan (ih ((Ty.Formed.mutLoan_iff ..).1 hF))
  | shrLoan _ ih =>
    rw [shareIn_shrLoan]
    exact .shr (ih ((Ty.Formed.shrLoan_iff ..).1 hF))
  | resLoan _ _ ih =>
    rw [shareIn_resLoan (Inv.enterResLoan_shape_of_formed hF)]
    exact .own (ih ((Ty.Formed.resLoan_iff ..).1 hF).2.1)
  | mutBorrow _ ih =>
    rw [shareIn_mutBorrow]
    exact .ref (isRef_mutBorrow _ _) rfl (.key (ih ((Ty.Formed.mutBorrow_iff ..).1 hF).2))

/-- `loanPathP_write`: BC's write along a `LoanPathP` is the narrowing's write `SetAtG` of the bound. -/
theorem loanPathP_write {Γ : LftCtx} {τ τa τn τo : Ty} {P : List Proj} {Pi : PathElems} {ss : List SStepG}
    (h : LoanPathP Γ τ P Pi τa ss) (hF : τ.Formed D) (hw : Ty.Write τ Pi τn τo) (hs : τn.shape = τa.shape) :
    SetAtG (shareIn ι τa) (shareIn ι τn) (shareIn ι τ) ss (shareIn ι τo) := by
  induction h generalizing τo with
  | base => rw [write_nil_inv hw]; exact .nil
  | @field τs i _ _ _ _ hi _ ih =>
    obtain ⟨τ₁, _hi, rfl, hw'⟩ := write_tuple_inv hw rfl rfl
    rw [shareIn_tuple, shareIn_tuple, List.map_set]
    exact .tup (by simp [hi]) (ih ((Ty.Formed.tuple_iff ..).1 hF _ (List.getElem_mem hi)) hw' hs)
  | @cons Tn n τs υs f _ _ _ _ hf _ ih =>
    obtain ⟨τ₁, _hi, rfl, hw'⟩ := write_cons_inv' hw rfl rfl
    rw [shareIn_cons, shareIn_cons, List.map_set]
    exact .con (by simp [hf]) (ih (((Ty.Formed.cons_iff ..).1 hF).2 _ (List.getElem_mem hf)) hw' hs)
  | @box τ₀ _ _ _ _ hL ih =>
    obtain ⟨τ₁, rfl, hw'⟩ := write_box_inv' hw
    have e : ι.shapeOf τ₁ = ι.shapeOf τ₀ := by simp only [Interp.shapeOf, hL.write_shape hw' hs]
    rw [shareIn_box, shareIn_box, e]
    exact .box (isRef_box _) (pinOf_shareIn ι _) (ih ((Ty.Formed.box_iff ..).1 hF) hw' hs)
  | mutLoan _ _ ih =>
    obtain ⟨τ₁, rfl, hw'⟩ := write_mutLoan_inv' hw
    rw [shareIn_mutLoan, shareIn_mutLoan]
    exact .loan (ih ((Ty.Formed.mutLoan_iff ..).1 hF) hw' hs)
  | shrLoan _ ih =>
    obtain ⟨τ₁, rfl, hw'⟩ := write_shrLoan_inv hw
    rw [shareIn_shrLoan, shareIn_shrLoan]
    exact .shr (ih ((Ty.Formed.shrLoan_iff ..).1 hF) hw' hs)
  | @resLoan α β τ_p τ_c τ_f _ _ _ _ _ hL ih =>
    obtain ⟨τ₁, rfl, hw'⟩ := write_resLoan_inv hw
    have hcf := Inv.enterResLoan_shape_of_formed hF
    have h₁ : τ₁.shape = τ_f.shape := (hL.write_shape hw' hs).trans hcf
    rw [shareIn_resLoan hcf, shareIn_resLoan h₁]
    exact .own (ih ((Ty.Formed.resLoan_iff ..).1 hF).2.1 hw' hs)
  | @mutBorrow α τ_p τ_c _ _ _ _ hL ih =>
    obtain ⟨τ₁, rfl, hw'⟩ := write_mutBorrow_inv'' hw
    have e : τ₁.shape = τ_c.shape := hL.write_shape hw' hs
    have e₁ : ι.shapeOf τ₁ = ι.shapeOf τ_c := by simp only [Interp.shapeOf, e]
    have e₂ : ι.layoutOf τ₁ = ι.layoutOf τ_c := by simp only [Interp.layoutOf, e₁]
    rw [shareIn_mutBorrow, shareIn_mutBorrow, e₁, e₂]
    exact .ref (isRef_mutBorrow _ _) rfl (.key (ih ((Ty.Formed.mutBorrow_iff ..).1 hF).2 hw' hs))

/-- The bound's side of the look along a `LoanPathP`: crossed loans are dead lifetimes of `Γ` (BC's premise), keys
    and owners live ones (Enter-ReservedLoan's premise; at a mutable reference, K2 from the valid-lifetimes invariant). -/
theorem loanPathP_pathAts {Γ : LftCtx} {τ τa : Ty} {P : List Proj} {Pi : PathElems} {ss : List SStepG}
    (h : LoanPathP Γ τ P Pi τa ss) (hF : τ.Formed D) (hV : Ty.ValidLifetimes Γ τ) :
    PathAts (fun m => ∃ α, LftDead Γ α ∧ m = ι.lft α) (fun m => ∃ α, LftLiveOpt Γ α ∧ m = ι.lft α)
      (shareIn ι τ) ss := by
  induction h with
  | base => exact .nil
  | field hi _ ih =>
    rw [shareIn_tuple]
    exact .tup (by simp [hi]) (ih ((Ty.Formed.tuple_iff ..).1 hF _ (List.getElem_mem hi))
      (Ty.ValidLifetimes_tuple.1 hV _ (List.getElem_mem hi)))
  | cons hf _ ih =>
    rw [shareIn_cons]
    exact .con (by simp [hf]) (ih (((Ty.Formed.cons_iff ..).1 hF).2 _ (List.getElem_mem hf))
      (Ty.ValidLifetimes_cons.1 hV _ (List.getElem_mem hf)))
  | box _ ih =>
    rw [shareIn_box]
    exact .box (ih ((Ty.Formed.box_iff ..).1 hF) (Ty.ValidLifetimes_box.1 hV))
  | @mutLoan α _ _ _ _ _ hd _ ih =>
    rw [shareIn_mutLoan]
    exact .loan ⟨α, hd, by simp⟩ (ih ((Ty.Formed.mutLoan_iff ..).1 hF) (Ty.ValidLifetimes_mutLoan.1 hV).2)
  | shrLoan _ ih =>
    rw [shareIn_shrLoan]
    exact .shr (ih ((Ty.Formed.shrLoan_iff ..).1 hF) (Ty.ValidLifetimes_shrLoan.1 hV).2)
  | @resLoan α β _ _ _ _ _ _ _ hα _ ih =>
    rw [shareIn_resLoan (Inv.enterResLoan_shape_of_formed hF)]
    exact .own ⟨α, hα, by simp⟩ (ih ((Ty.Formed.resLoan_iff ..).1 hF).2.1 (Ty.ValidLifetimes_resLoan.1 hV).2.2.2.1)
  | @mutBorrow α _ _ _ _ _ _ _ ih =>
    rw [shareIn_mutBorrow]
    obtain ⟨hα, -, hc⟩ := Ty.ValidLifetimes_mutBorrow.1 hV
    have hl : LftLiveOpt Γ (some α) := by
      simp only [LftValidV, LftValid, LftVar.toFree?] at hα
      rcases hα with h | h
      · cases h
      · exact h
    exact .ref (.key ⟨some α, hl, rfl⟩ (ih ((Ty.Formed.mutBorrow_iff ..).1 hF).2 hc))

end BorrowCheck.BL.RulesI
