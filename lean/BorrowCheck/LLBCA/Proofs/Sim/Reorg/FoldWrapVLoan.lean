module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldWrapV
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ArlLoanPath

/-!
# WRAP-V-F below a fake mutable loan of a folded field (#15, round 32)

The fold-pass twin of the End walk's WRAP-V-IN below the fake mutable loan of an activated
reserved loan (`Env.ExitWrapVStep.of_inArl`, `Reorg/EndLifetimes/WrapV.lean`, w3): the node `N`
lies at a structural path `R₁` of the content `v` of a fake mutable loan `FML(γ, v)`, itself at a
structural path `R₀` of the field `k` of a folded value `K`. The field typing reaches the loan's
image `⌊γ mut toBC v⌋` at some target node `t` (`hout`, the outer rebuild), and the loan-level
re-check `⌊γ mut toBC v⌋ ≤ t` descends (`BC.SubtypeTF.arlTop_inv`, its `ArlPreTop` outcome) to a
prefix of `R₁`'s image where `N` passes a mutable loan type `⌊ρ mut τ'⌋` at a live `ρ` by
Subtype-MutableLoan-RightForget (`hin`, the inner rebuild). `N` is wrapped as the self-typed
`VML(ρ, ρ, N, toBC N, [])` (`Env.FoldWrapVStep.of_selfTyped`, over the loan spine
`R₀ ++ loan :: R₁`); the field re-check is the two rebuilds composed with the leaf
`BC.SubtypeTF.selfRecheck_fwv`. Proof-side; no rule, invariant or statement change.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- Proof-only (round 32): the outcome of the transparent descent along a structural path `P` of
    the source to **any** node `u` (as `SubtypeTF.ArlFound`, without asking `u`'s image to be a
    head, nor the index bound): the target node `t` reached, `u`'s subtyping below it, and the
    rebuild for any replacement of `u`. -/
def SubtypeTF.ArlFoundAny_fwv (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet)
    (σ τ : Ty) (P : PathElems) (u : Ty) : Prop :=
  ∃ t Α', Ty.ArlPathAt D τ P t ∧ SubtypeTF D Δ Γ Α' u t ∧
    ∀ w σ', Ty.ReplaceAt σ P u w σ' → SubtypeTF D Δ Γ Α' w t → SubtypeTF D Δ Γ Α σ' τ

/-- One step of the descent to any node (w3's `SubtypeTF.arlPath_step`, without the head and
    the index bound of the found node). -/
theorem SubtypeTF.arlPathAny_step_fwv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σ σ₀ u : Ty} {e : PathElem} {P : PathElems} (hD : D.WellFormed) (hσ : σ.StructHead)
    (hwf : σ.WellFormed D Δ)
    (h₁ : Ty.StructAt σ [e] σ₀)
    (hrep : ∀ P' u' w σ', Ty.ReplaceAt σ (e :: P') u' w σ' →
      ∃ σ₀', Ty.ReplaceAt σ₀ P' u' w σ₀' ∧ Ty.ReplaceAt σ [e] σ₀ σ₀' σ')
    (ih : ∀ {Α : LftSet} {τ : Ty}, SubtypeTF D Δ Γ Α σ₀ τ →
      SubtypeTF.ArlFoundAny_fwv D Δ Γ Α σ₀ τ P u ∨ SubtypeTF.ArlPre D Δ Γ Α σ₀ τ P)
    {Α : LftSet} {τ : Ty} (h : SubtypeTF D Δ Γ Α σ τ) :
    SubtypeTF.ArlFoundAny_fwv D Δ Γ Α σ τ (e :: P) u ∨
      SubtypeTF.ArlPre D Δ Γ Α σ τ (e :: P) := by
  rcases SubtypeTF.arlPeel (τ.size + 1) (Nat.lt_succ_self _) hσ h with
    ⟨τ₀, Α₀, hp, hh, hs, -, hi, hr⟩ | ⟨τ₀, Α₀, hp, hj, hi, hr⟩
  swap
  · exact .inr (SubtypeTF.ArlPre.of_peel hp hj hi hr)
  rcases SubtypeTF.arlChild_step hD hσ hwf h₁ hh hs with ⟨τu, hstep, hlu, hsu, hru⟩ | hjDR
  swap
  · exact .inr (SubtypeTF.ArlPre.of_peel hp hjDR hi hr)
  rcases ih hsu with ⟨t, Α', hpt, hut, hrt⟩ |
      ⟨P₁, P₂, u₁, t, Α', hP, hst, hpt, hjt, hit, hrt⟩
  · refine .inl ⟨t, Α', hp.stepWith hstep hpt, hut, fun w σ' hr' hw => ?_⟩
    obtain ⟨σ₀', hr₀, hr₁⟩ := hrep P u w σ' hr'
    exact hr σ' (hru σ₀' σ' hr₁ (hrt w σ₀' hr₀ hw))
  · refine .inr ⟨e :: P₁, P₂, u₁, t, Α', by rw [hP]; rfl, h₁.cons_arlLoan hst,
      hp.stepWith hstep hpt, hjt, ?_, fun w σ' hr' hw => ?_⟩
    · rcases hi with hi | hi
      · rcases hit with hit | hit
        · left
          rw [Ty.alphaS_cons_arlLoan h₁]
          exact hit.trans_arlLoan (AlphaRetarget.alphaS_arlLoan hst
            (AlphaRetarget.alphaS_arlLoan h₁ hi))
        · exact .inr (Ty.ArlHasShr.stepWith hp hstep hit)
      · exact .inr hi.nil_any
    · obtain ⟨σ₀', hr₀, hr₁⟩ := hrep P₁ u₁ w σ' hr'
      exact hr σ' (hru σ₀' σ' hr₁ (hrt w σ₀' hr₀ hw))

/-- **The transparent descent along a structural path to any node** (w3's
    `SubtypeTF.arlPath_inv` without its conditions on the node: the descent stops at `u` itself,
    before peeling the target there). -/
theorem SubtypeTF.arlPathAny_fwv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (hD : D.WellFormed) :
    ∀ {σ P u}, Ty.StructAt σ P u → ∀ {Α : LftSet} {τ : Ty},
      σ.WellFormed D Δ → SubtypeTF D Δ Γ Α σ τ →
      SubtypeTF.ArlFoundAny_fwv D Δ Γ Α σ τ P u ∨ SubtypeTF.ArlPre D Δ Γ Α σ τ P := by
  intro σ P u hσ
  induction hσ with
  | nil =>
      intro Α τ _ h
      refine .inl ⟨τ, Α, .nil, h, fun w σ' hrep hw => ?_⟩
      cases hrep
      exact hw
  | @box σ₀ u P hσ₀ ih =>
      intro Α τ hwf h
      have hwf₀ := Ty.WellFormed.box_iff.mp hwf
      refine SubtypeTF.arlPathAny_step_fwv hD (show (Ty.box σ₀).StructHead from trivial) hwf
        (.box .nil) (fun P' u' w σ' hr => ?_) (fun h' => ih hwf₀ h') h
      cases hr with
      | box hr' => exact ⟨_, hr', .box .nil⟩
  | @tuple σs i σ₀ u P hget hσ₀ ih =>
      intro Α τ hwf h
      have hwf₀ := Ty.WellFormed.tuple_iff.mp hwf _ (List.mem_of_getElem? hget)
      refine SubtypeTF.arlPathAny_step_fwv hD (show (Ty.tuple σs).StructHead from trivial) hwf
        (.tuple hget .nil) (fun P' u' w σ' hr => ?_) (fun h' => ih hwf₀ h') h
      cases hr with
      | tuple hg hr' =>
          rw [hget] at hg
          cases hg
          exact ⟨_, hr', .tuple hget .nil⟩
  | @cons T n τs υs k υ u P hget hσ₀ ih =>
      intro Α τ hwf h
      have hwf₀ := (Ty.WellFormed.cons_iff.mp hwf).2.2 _ (List.mem_of_getElem? hget)
      refine SubtypeTF.arlPathAny_step_fwv hD (show (Ty.cons T n τs υs).StructHead from trivial)
        hwf (.cons hget .nil) (fun P' u' w σ' hr => ?_) (fun h' => ih hwf₀ h') h
      cases hr with
      | cons hg hr' =>
          rw [hget] at hg
          cases hg
          exact ⟨_, hr', .cons hget .nil⟩
  | @mutBorrow α τ_p τ_c u P hσ₀ ih =>
      intro Α τ hwf h
      have hwf₀ := (Ty.WellFormed.mutBorrow_iff.mp hwf).2.2.1
      refine SubtypeTF.arlPathAny_step_fwv hD
        (show (Ty.mutBorrow α τ_p τ_c).StructHead from trivial) hwf (.mutBorrow .nil)
        (fun P' u' w σ' hr => ?_) (fun h' => ih hwf₀ h') h
      cases hr with
      | mutBorrow hr' => exact ⟨_, hr', .mutBorrow .nil⟩

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- A structural path to a node, then a loan spine below it, is a loan spine. -/
theorem Value.StructAlong.loanSpine_append_fwv {act : Bool} :
    ∀ (R : PathElems) {v x : Value} {P : PathElems}, v.StructAlong R → Read v R x →
      x.LoanSpineAlong act P → v.LoanSpineAlong act (R ++ P)
  | [], v, x, P, _, hr, hx => by
      cases Read.det hr (.base rfl rfl)
      exact hx
  | e :: R, v, x, P, h, hr, hx => by
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      cases v with
      | box w =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact Value.StructAlong.loanSpine_append_fwv R h hcr hx
          | _ => exact h.elim
      | mutBorrow _ _ _ _ _ w =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact Value.StructAlong.loanSpine_append_fwv R h hcr hx
          | _ => exact h.elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨w, hw, hP⟩ := h
              simp only [Value.childAt, hw, Option.some.injEq] at hc
              subst hc
              exact ⟨w, hw, Value.StructAlong.loanSpine_append_fwv R hP hcr hx⟩
          | _ => exact h.elim
      | adt T n cons αs τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨w, hw, hP⟩ := h
                  simp only [Value.childAt, hw, Option.some.injEq] at hc
                  subst hc
                  exact ⟨w, hw, Value.StructAlong.loanSpine_append_fwv R hP hcr hx⟩
              | _ => exact h.elim
          | false =>
              cases e with
              | _ => exact h.elim
      | _ =>
          cases e with
          | _ => exact h.elim

/-- **The descent of a field typing to a mutable borrow below a fake mutable loan of the field**
    (round 32): along the structural path `R₀` to the loan, either the descent stops above the
    loan by a node judgement (`BC.SubtypeTF.ArlPre`), or it reaches the loan's image at a target
    node `t` (with the outer rebuild), and then the loan-level re-check descends along the
    structural path `R₁` of its content (`BC.SubtypeTF.arlTop_inv`). `Env.FoldWrapVStep.of_loanIn`
    consumes the second case with `arlTop_inv`'s `ArlPreTop` outcome at a RightForget. -/
theorem Value.fieldLoan_descent_fwv {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {f v : Value} {F : BC.Ty} {R₀ R₁ : PathElems} {γ : Option Lifetime}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hD : D.WellFormed) (hwff : f.toBC.WellFormed D Δ) (hsub : BC.SubtypeTF D Δ Γ Α f.toBC F)
    (hR₀ : f.StructAlong R₀) (hrL : Read f R₀ (.fakeMutLoan γ v)) (hR₁ : v.StructAlong R₁)
    (hrM : Read v R₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    BC.SubtypeTF.ArlPre D Δ Γ Α f.toBC F (PathElems.toBCS R₀) ∨
      ∃ t Α₁, BC.Ty.ArlPathAt D F (PathElems.toBCS R₀) t ∧
        (∀ w σ', BC.Ty.ReplaceAt f.toBC (PathElems.toBCS R₀)
            (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) w σ' →
          BC.SubtypeTF D Δ Γ Α₁ w t → BC.SubtypeTF D Δ Γ Α σ' F) ∧
        BC.SubtypeTF.ArlTopRes D Δ Γ Α₁ γ v.toBC t (PathElems.toBCS R₁)
          (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC := by
  have hst : BC.Ty.StructAt f.toBC (PathElems.toBCS R₀)
      (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) := by
    simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] using Read.structAt_toBC hrL hR₀
  have hvwf : v.toBC.WellFormed D Δ := (BC.Ty.WellFormed.mutLoan_iff.mp (hst.wellFormed hwff)).1
  rcases BC.SubtypeTF.arlPathAny_fwv hD hst hwff hsub with ⟨t, Α₁, hp, hs, hr⟩ | hpre
  · exact .inr ⟨t, Α₁, hp, hr, BC.SubtypeTF.arlTop_inv hD (t.size + 1) (Nat.lt_succ_self _)
      (Read.structAt_toBC hrM hR₁) (by simp [Value.toBC, BC.Ty.StructHead])
      (fun _ _ _ _ h => by simp [Value.toBC] at h) hvwf hs⟩
  · exact .inl hpre

/-- **WRAP-V-F below a fake mutable loan, self-typed** (round 32): see the module docstring. The
    outer rebuild `hout` re-checks the field for any replacement of the loan's image at the
    structural path `R₀` against the target node `t` reached there (index `Α₁`); the inner rebuild
    `hin` re-checks the loan against `t` for any replacement of `N`'s image at `R₁` against
    `⌊ρ mut τ'⌋` (index `Α'`); `kill(Γ^Ω, ρ) ⊢ toBC N ≤ τ'` and `toBC N`'s forgettability at `Α'`
    give the leaf. Round 43: for any side condition `Mb` met by `N`. -/
theorem Env.FoldWrapVStepM.of_loanIn {Mb : Value → Prop} {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {R₀ R₁ : PathElems} {γ : Option Lifetime}
    {v N : Value} {ρ : Lifetime} {τ' t : BC.Ty} {Α₁ Α' : BC.LftSet}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hR₀ : vs[k].StructAlong R₀) (hrL : Read vs[k] R₀ (.fakeMutLoan γ v))
    (hR₁ : v.StructAlong R₁) (hrN : Read v R₁ N) (hρ : BC.LftLive (Env.hctx Γ Ω) ρ)
    (hkill : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ)) Α' N.toBC τ')
    (hfN : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true N.toBC)
    (hin : ∀ w σ', BC.Ty.ReplaceAt v.toBC (PathElems.toBCS R₁) N.toBC w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ') →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α₁ (.mutLoan (BC.LftVar.ofOpt γ) σ') t)
    (hout : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) (w σ' : BC.Ty),
        BC.Ty.ReplaceAt vs[k].toBC (PathElems.toBCS R₀)
          (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) w σ' →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α₁ w t →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) σ'
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hmb : Mb N) :
    ∃ out, Env.FoldWrapVStepM Mb D Δ Γ Ω (Ω.update i out) := by
  have hP : vs[k].LoanSpineAlong false (R₀ ++ .loan :: R₁) :=
    Value.StructAlong.loanSpine_append_fwv R₀ hR₀ hrL (Value.StructAlong.loanSpine R₁ hR₁)
  have hrP : Read vs[k] (R₀ ++ .loan :: R₁) N := hrL.append (Read.cons_iff.mpr ⟨v, rfl, hrN⟩)
  refine Env.FoldWrapVStepM.of_selfTyped hwf hhw hcur hget hQ hrK hk hP hrP hρ hfN
    (fun T_d hT hk' f' hwv => ?_) hmb
  obtain ⟨c, c', hc, hwc, hwo⟩ := Write.split hwv
  cases Read.det hc hrL
  obtain ⟨v', hw'⟩ := read_write_exists hrN (.virtualMutLoan ρ ρ N N.toBC [])
  cases Write.det hwc (.fakeMutLoan rfl rfl rfl hw')
  have hrep₁ := Write.toBC_replaceAt_struct R₁ hR₁ hrN hw'
  have hrep₀ := Write.toBC_replaceAt_struct R₀ hR₀ hrL hwo
  have hvml : (Value.virtualMutLoan ρ ρ N N.toBC []).toBC =
      .mutLoan (BC.LftVar.ofOpt (some ρ)) N.toBC := by
    simp [Value.toBC, latestFuture]
  have hleaf : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'
      (Value.virtualMutLoan ρ ρ N N.toBC []).toBC (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ') :=
    hvml ▸ BC.SubtypeTF.selfRecheck_fwv hkill hfN
  have hloan := hin _ _ hrep₁ hleaf
  simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hrep₀
  exact (hout T_d hT hk' _ _ hrep₀ hloan).toSubtype

/-- **WRAP-V-F below a fake mutable loan** (the fold-pass step):
    `Env.FoldWrapVStepM.of_loanIn`. -/
theorem Env.FoldWrapVStep.of_loanIn {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {R₀ R₁ : PathElems} {γ : Option Lifetime}
    {v N : Value} {ρ : Lifetime} {τ' t : BC.Ty} {Α₁ Α' : BC.LftSet}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hR₀ : vs[k].StructAlong R₀) (hrL : Read vs[k] R₀ (.fakeMutLoan γ v))
    (hR₁ : v.StructAlong R₁) (hrN : Read v R₁ N) (hρ : BC.LftLive (Env.hctx Γ Ω) ρ)
    (hkill : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ)) Α' N.toBC τ')
    (hfN : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true N.toBC)
    (hin : ∀ w σ', BC.Ty.ReplaceAt v.toBC (PathElems.toBCS R₁) N.toBC w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ') →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α₁ (.mutLoan (BC.LftVar.ofOpt γ) σ') t)
    (hout : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) (w σ' : BC.Ty),
        BC.Ty.ReplaceAt vs[k].toBC (PathElems.toBCS R₀)
          (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) w σ' →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α₁ w t →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) σ'
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hmb : ∃ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read N R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        PathElem.bot ∉ R ∧ N.NoVmlAlong R) :
    ∃ out, Env.FoldWrapVStep D Δ Γ Ω (Ω.update i out) :=
  Env.FoldWrapVStepM.of_loanIn hwf hhw hcur hget hQ hrK hk hR₀ hrL hR₁ hrN hρ hkill hfN hin hout
    hmb

/-- **WRAP-V-F₀ below a fake mutable loan** (the realization step):
    `Env.FoldWrapVStepM.of_loanIn`. -/
theorem Env.FoldWrapVStep₀.of_loanIn₀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {R₀ R₁ : PathElems} {γ : Option Lifetime}
    {v N : Value} {ρ : Lifetime} {τ' t : BC.Ty} {Α₁ Α' : BC.LftSet}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hR₀ : vs[k].StructAlong R₀) (hrL : Read vs[k] R₀ (.fakeMutLoan γ v))
    (hR₁ : v.StructAlong R₁) (hrN : Read v R₁ N) (hρ : BC.LftLive (Env.hctx Γ Ω) ρ)
    (hkill : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ)) Α' N.toBC τ')
    (hfN : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true N.toBC)
    (hin : ∀ w σ', BC.Ty.ReplaceAt v.toBC (PathElems.toBCS R₁) N.toBC w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ') →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α₁ (.mutLoan (BC.LftVar.ofOpt γ) σ') t)
    (hout : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) (w σ' : BC.Ty),
        BC.Ty.ReplaceAt vs[k].toBC (PathElems.toBCS R₀)
          (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) w σ' →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α₁ w t →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) σ'
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ out, Env.FoldWrapVStep₀ D Δ Γ Ω (Ω.update i out) :=
  Env.FoldWrapVStepM.of_loanIn hwf hhw hcur hget hQ hrK hk hR₀ hrL hR₁ hrN hρ hkill hfN hin hout
    trivial

end BorrowCheck.LLBCA

end
