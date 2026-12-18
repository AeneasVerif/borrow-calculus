module

public import BorrowCheck.BC.Proofs.Tactics.WP

@[expose] public section

/-!
# Weakest preconditions for the steps on existential lifetimes

The reorganizations Reorg-Fold, Reorg-Unfold and Reorg-Forget-MutableBorrow
before a block, in the form used by the tactics `bc_fold`, `bc_reveal` and
`bc_forget_mut` (`BorrowCheck.BC.Tactics`). Eval-Match-Adt revealing the
existential lifetimes of the matched constructor (`wpStmt_matchAdtEx`, used by
`bc_step`) is in `BorrowCheck.BC.Proofs.Tactics.WP`.
-/

namespace BorrowCheck.BC.Tactics

open BorrowCheck.BC

/-- Reorg-Fold before a block. -/
theorem wpBlock_fold {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {b : Block} {Q : Outcome → Prop} {p : Place} {π : Path} {τ τ' : Ty}
    {γs : List Lifetime}
    (hacc : Env.PlaceProj Γ Ω p .mut τ π) (hfold : Fold D Δ Γ γs τ τ')
    (hlive : γs.toFinset ⊆ Γ.live) (hfrozen : γs.toFinset ∩ Γ.frozen = ∅)
    (hunc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer →
      c.shorter ∉ γs.toFinset ∧ c.longer ∉ γs.toFinset)
    (hend : γs ≠ [] → Env.Endable D Δ Γ Ω) (hw : Env.Write Ω π τ' Ω')
    (hvalid : Env.ValidLifetimes (Γ.kill γs.toFinset) Ω')
    (h : WPBlock D Δ (Γ.kill γs.toFinset) Ω' b Q) :
    WPBlock D Δ Γ Ω b Q :=
  wpBlock_directReorg (.fold hacc hfold hlive hfrozen hunc hend hw rfl hvalid) h

/-- Reorg-Unfold before a block, revealing the existential lifetimes as `γs`. -/
theorem wpBlock_unfold {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {b : Block} {Q : Outcome → Prop} {p : Place} {π : Path} {T : String}
    {αs : List (Option Lifetime)} {τs : List Ty} {T_d : TypeDecl} {γs : List Lifetime}
    (hacc : Env.PlaceProj Γ Ω p .mut (.adt T (αs.map LftVar.ofOpt) τs) π)
    (hdecl : D.HasTypeDecl T T_d) (hone : T_d.constructors.length = 1)
    (hfresh : Fresh (T_d.ctorExists 0).length γs Γ.lifetimes)
    (hw : Env.Write Ω π (.cons T 0 τs (T_d.fieldTypesExists 0 αs τs (γs.map some))) Ω')
    (h : WPBlock D Δ (Γ.extend γs []) Ω' b Q) :
    WPBlock D Δ Γ Ω b Q :=
  wpBlock_directReorg (.unfold hacc hdecl hone hfresh rfl hw) h

/-- Reorg-Forget-MutableBorrow before a block. -/
theorem wpBlock_forgetMutBorrow {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {b : Block} {Q : Outcome → Prop} {p : Place} {π : Path} {β : Lifetime}
    {τ_p τ_c : Ty} {n : Nat} {Pis : List PathElems} {γss : List (List Lifetime)}
    {τs υs υs' : List Ty}
    (hacc : Env.PlaceProj Γ Ω p .mut (.mutBorrow (some β) τ_p τ_c) π)
    (hlenPi : Pis.length = γss.length) (hlenγ : γss.length = n)
    (hlenτ : τs.length = n + 1) (hlenυ : υs.length = n) (hlenυ' : υs'.length = n)
    (h₀ : τs[0] = τ_c)
    (hsteps : ∀ k (hk : k < n),
      NoBorrowLoanPath τs[k] Pis[k] ∧
      Ty.Read τs[k] Pis[k] υs[k] ∧
      Fold D Δ (Γ.killOpt (some β)) γss[k] υs[k] υs'[k] ∧
      Ty.Write τs[k] Pis[k] υs'[k] τs[k + 1])
    (hnd : γss.flatten.Nodup)
    (hlive : γss.flatten.toFinset ⊆ Γ.live)
    (hfrozen : γss.flatten.toFinset ∩ Γ.frozen = ∅)
    (hβ : β ∉ γss.flatten.toFinset)
    (hunc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer →
      c.shorter ∉ γss.flatten.toFinset ∧ c.longer ∉ γss.flatten.toFinset)
    (hdisj : γss.flatten.toFinset ∩ (τs[n].lifetimes ∪ τ_p.lifetimes) = ∅)
    (hend : γss.flatten.toFinset ≠ ∅ → Env.Endable D Δ Γ Ω)
    (hsub : Subtype D Δ (Γ.killOpt (some β)) ∅ τs[n] τ_p)
    (hforget : Forgettable D Δ (Γ.extendConstraints
      (γss.flatten.toFinset.image (fun γ => (⟨β, γ⟩ : LftConstraint)))) ∅ true τ_c)
    (hw : Env.Write Ω π (.bot (.mutBorrow (some β) τ_p τ_c)) Ω')
    (hvalid : Env.ValidLifetimes (Γ.kill γss.flatten.toFinset) Ω')
    (h : WPBlock D Δ (Γ.kill γss.flatten.toFinset) Ω' b Q) :
    WPBlock D Δ Γ Ω b Q :=
  wpBlock_directReorg (.forgetMutBorrow hacc hlenPi hlenγ hlenτ hlenυ hlenυ' h₀ rfl
    hsteps hnd hlive hfrozen hβ hunc hdisj hend hsub hforget hw rfl hvalid) h

end BorrowCheck.BC.Tactics

end
