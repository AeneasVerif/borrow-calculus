module

public import BorrowCheck.LLBCA.Proofs.Typing.ToCompat
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedSharedHidden
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedVariance
public import BorrowCheck.LLBCA.Proofs.PinLink

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- The type arguments related by the premises of `SharedSubtype-Adt` have the
    same shapes. -/
private theorem adtArgs_toShape {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime}
    {ε : Polarity} {T_d : BC.TypeDecl}
    {τs τs' : List BC.Value} (hlen : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SharedSubtypeMixedV D Δ Γ G ε (T_d.tyVarVariance j) τs[j] (τs'[j]'(by omega))) :
    ∀ j (hj : j < τs.length), τs[j].shape = (τs'[j]'(by omega)).shape := by
  have key : ∀ {p : BC.Variance} {a b : BC.Value}, SharedSubtypeMixedV D Δ Γ G ε p a b →
      a.shape = b.shape := by
    intro p a b h
    cases h with
    | covariant h => exact h.pkill.toShape
    | contravariant h => exact h.pkill.toShape.symm
    | invariant h _ => exact h.pkill.toShape
  exact fun j hj => key (hτ j hj)

/-- A shared view at a mutable-loan type `.mutLoan β f` either comes from a
    rule whose BC premise can absorb any further BC step from `.mutLoan β f`, or
    carries a view of the payload `f` below `β`. The split avoids needing `β` to
    be dead in `Γ.kill β`, which fails for a bound `β` (reachable in BC through
    `Lft-Dead-Le`). -/
private theorem SharedSubtypeVTP.loanView (hD : D.WellFormed) {Δ : TyVarCtx} {Γ_b Γ : LftCtx}
    {v : Value} {τ : BC.Value} (h : SharedSubtypeVTP Γ_b D Δ Γ v τ) :
    ∀ {β : Option Lifetime} {f}, τ = .mutLoan β f →
      (∀ {τ'}, SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) (.mutLoan β f) τ' →
        SharedSubtypeVTP Γ_b D Δ Γ v τ') ∨
      SharedSubtypeVTP Γ_b D Δ (Γ.kill β) v f := by
  induction h with
  | lit hv ht hs => intro β f he; cases ht; cases he
  | fnPtr hv hτ =>
      intro β f he
      subst he
      cases hτ
  | symbolicElim hv ht hi ih | symbolicSubtype hv ht hi ih
  | ifThenElseTrue hv ht hi ht' ih | ifThenElseFalse hv ht ht' hi ih =>
      intro β f he
      cases ht
      cases he
  | var hv ht hc => intro β f he; cases ht; cases he
  | tuple hv ht hl hs ih => intro β f he; cases ht; cases he
  | mutBorrow hv ht hb hp hc ih => intro β f he; cases ht; cases he
  | cyclicMutBorrow hv ht hb hp hc => intro β f he; cases ht; cases he
  | deadMutBorrow hv ht hb hp hc => intro β f he; cases ht; cases he
  | shrBorrow hv ht hb hi => intro β f he; cases ht; cases he
  | deadShrBorrow hv ht hb hi => intro β f he; cases ht; cases he
  | mutLoan hv hb hm hs =>
      intro β f he
      subst he
      exact .inl fun hτ => .mutLoan hv hb hm (.transRule hs hτ)
  | virtualMutLoan hv hb hm hs =>
      intro β f he
      subst he
      exact .inl fun hτ => .virtualMutLoan hv hb hm (.transRule hs hτ)
  | cyclicMutLoan hv hm hs =>
      intro β f he
      subst he
      exact .inl fun hτ => .cyclicMutLoan hv hm (.transRule hs hτ)
  | fakeMutLoan hv ht hb hi ih =>
      intro β f he
      cases ht
      injection he with hβ hf
      rw [BC.LftVar.monadLift_inj] at hβ
      subst hβ hf
      exact .inr (.fakeMutLoanSkip hv (SharedSubtypeVTP.kill hD _ hi))
  | virtualMutLoanSkip hv hi ih =>
      intro β f he
      rcases ih he with hl | hr
      · exact .inl fun hτ => .virtualMutLoanSkip hv (hl hτ)
      · exact .inr (.virtualMutLoanSkip hv hr)
  | fakeMutLoanSkip hv hi ih =>
      intro β f he
      rcases ih he with hl | hr
      · exact .inl fun hτ => .fakeMutLoanSkip hv (hl hτ)
      · exact .inr (.fakeMutLoanSkip hv hr)
  | resLoan hv ha hb hp hc hm hs ih =>
      intro β f he
      subst he
      exact .inl fun hτ => .resLoan hv ha hb hp hc hm (.transRule hs hτ)
  | resBorrow hv ha hb hm hf hs =>
      intro β f he
      subst he
      exact .inl fun hτ => .resBorrow hv ha hb hm hf (.transRule hs hτ)
  | cyclicResLoan hv hb hm hs =>
      intro β f he
      subst he
      exact .inl fun hτ => .cyclicResLoan hv hb hm (.transRule hs hτ)
  | cyclicResBorrow hv ht hb hm hf hc => intro β f he; cases ht; cases he
  | activatedResLoan hv ht hd hp hc hi ih => intro β f he; cases ht; cases he
  | activatedResBorrow hv ht hi ih => intro β f he; cases ht; cases he
  | activatedResLoanSkip hv hi ih =>
      intro β f he
      rcases ih he with hl | hr
      · exact .inl fun hτ => .activatedResLoanSkip hv (hl hτ)
      · exact .inr (.activatedResLoanSkip hv hr)
  | activatedResBorrowSkip hv hi ih =>
      intro β f he
      rcases ih he with hl | hr
      · exact .inl fun hτ => .activatedResBorrowSkip hv (hl hτ)
      · exact .inr (.activatedResBorrowSkip hv hr)
  | shrLoan hv ht hi ih => intro β f he; cases ht; cases he
  | box hv ht hi ih => intro β f he; cases ht; cases he
  | botBot hv ht hc => intro β f he; cases ht; cases he
  | botEnter hv hi ih =>
      intro β f he
      rcases ih he with hl | hr
      · exact .inl fun hτ => .botEnter hv (hl hτ)
      · exact .inr (.botEnter hv hr)
  | adt hv ht => intro β f he; cases ht; cases he
  | cons hv ht => intro β f he; cases ht; cases he
  | bot ht hc => intro β f he; cases ht; cases he
  | shrLoanLeft hv hi ih =>
      intro β f he
      rcases ih he with hl | hr
      · exact .inl fun hτ => .shrLoanLeft hv (hl hτ)
      · exact .inr (.shrLoanLeft hv hr)
  | mutLoanRight ht hi ih =>
      intro β f he
      cases ht
      injection he with hβ hf
      rw [BC.LftVar.monadLift_inj] at hβ
      subst hβ hf
      exact .inr hi
  | shrLoanRight ht hi ih => intro β f he; cases ht; cases he
  | resLoanDeadRight ht hd hpc hcf hi ih => intro β f he; cases ht; cases he
  | resBorrowRight ht hi ih => intro β f he; cases ht; cases he

private theorem SharedSubtypeVTP.literal_view {Δ : TyVarCtx} {Γ_b Γ : LftCtx}
    {lv : Literal} {l : BC.Literal.Ty}
    (h : SharedSubtypeVTP Γ_b D Δ Γ (.lit none lv) (.lit l)) :
    SharedSubtypeGhost D Δ Γ (.lit (.val lv.lit)) (.lit l) := by
  cases h with
  | lit hv ht hs => cases hv; cases ht; exact hs
  | var hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv
  | shrBorrow hv | deadShrBorrow hv
  | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv | fakeMutLoan hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | resLoan hv | resBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | activatedResLoanSkip hv | activatedResBorrowSkip hv | shrLoan hv | box hv
  | botBot hv | botEnter hv | adt hv | cons hv | shrLoanLeft hv
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv
  | fnPtr hv => cases hv
  | bot ht | mutLoanRight ht | shrLoanRight ht
  | resLoanDeadRight ht | resBorrowRight ht => cases ht

/-- **Shared P-fields at `±Γ_b`** (RC-18, RC-18b): two instantiations of an ADT related by
    `SharedSubtypeMixed-Adt` at `±Γ_b` have their instantiated fields related at `±Γ_b`, from the
    argument steps and the comparisons in `Γ` of the guarded arguments
    (`BC.TypeDecl.fieldTypes_sharedSubtypeMixedPol`). -/
private theorem adtFields_pm {Δ : TyVarCtx} {Γ Γ_b : LftCtx} (hD : D.WellFormed)
    {T : String} {T_d : BC.TypeDecl} (hdB : D.HasTypeDecl T T_d) {n : Nat}
    {αs αs' : List (Option BC.Lifetime)} {τs τs' : List BC.Value}
    (hok : BC.SubstWfOk D T_d Δ.toBC τs τs') (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), BC.LftComp Γ.toLftCtx (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SharedSubtypeMixedV D Δ Γ Γ.ghosts (.pm Γ_b) (T_d.tyVarVariance j) τs[j] τs'[j])
    (hbc : ∀ j (hj : j < τs.length), Guarded D T_d j →
      BC.SharedSubtypeV D Δ.toBC Γ.toLftCtx (T_d.tyVarVariance j) τs[j] τs'[j]) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length),
      SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) (T_d.fieldTypes n αs τs)[k]
        ((T_d.fieldTypes n αs' τs')[k]'(by
          simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk)) :=
  BC.TypeDecl.fieldTypes_sharedSubtypeMixedPol (fun _ h => by cases h)
    (hD.consistent hdB) (hD.wfVarianceCond hdB) (hD.wellFormedCtors hdB) hok
    hlenα hα hlenτ hτ hbc

/-- The function-pointer leaves of a mixed derivation in `Γ₀` at `G₀` weaken into
    `Γ^ghost`; after killing `α^?` on both sides they weaken into `kill(Γ, α^?)^ghost`. -/
private theorem killCtx_le {Γ₀ Γ : LftCtx} {G₀ : Finset BC.Lifetime}
    (hK : BC.Ctx.Le (Γ₀.toLftCtx.killSet G₀) Γ.killGhosts) (α : Option BC.Lifetime) :
    BC.Ctx.Le ((Γ₀.kill α).toLftCtx.killSet G₀) (Γ.kill α).killGhosts :=
  ((BC.Ctx.Le.kill_killSet Γ₀.toLftCtx α G₀).trans (hK.kill α)).trans
    (Γ.kill_killGhosts_le α)

/-- Killing a lifetime in the reading context keeps the ghosts of `G` it drops dead. -/
private theorem GhostsDropDead.kill_right {Γ : LftCtx} {G : Finset BC.Lifetime}
    (h : GhostsDropDead Γ.toLftCtx G Γ.ghosts) (α : Option BC.Lifetime) :
    GhostsDropDead (Γ.kill α).toLftCtx G (Γ.kill α).ghosts := by
  intro g hg hn hl
  by_cases hgΓ : g ∈ Γ.ghosts
  · exact hn (Finset.mem_inter.mpr ⟨hgΓ, hl⟩)
  · cases α with
    | none => exact h g hg hgΓ hl
    | some a => exact h g hg hgΓ (BC.LftLive.of_killSet hl)

set_option maxHeartbeats 1000000 in
/-- Shared subtyping from well-formed LLBCα values composes with a `⊢_ghost` shared
    subtyping step. -/
theorem SharedSubtypeVTP.transGhost {Δ : TyVarCtx} {Γ_b Γ Γwf : LftCtx} {Αwf : BC.LftSet}
    {allowDead : Bool} {v : Value} {τ τ' : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γwf Αwf allowDead)
    (h : SharedSubtypeVTP Γ_b D Δ Γ v τ)
    (h' : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) τ τ') :
    SharedSubtypeVTP Γ_b D Δ Γ v τ' := by
  /- Recurse on the value for field and hidden-wrapper descent, and induct on
     the mixed derivation for value-preserving steps and primitive composition.
     Generalizing the observation context `(Γ₀, G₀)` of the derivation (its skeleton
     weakens into `Γ`, its function-pointer leaves into `Γ^ghost`) permits the
     recursive loan steps to kill lifetimes without changing the derivation used by
     the induction. -/
  have keyBorrow : ∀ {Γ_b Γwf : LftCtx} {Αwf : BC.LftSet} {allowDead : Bool}
      {v : Value},
      (∀ {Γ₀ Γwf₀ : LftCtx} {Αwf₀ : BC.LftSet} {allowDead₀ : Bool}
          {v₀ : Value} {τ₀ τ₀' : BC.Value},
        v₀.WellFormed D Δ Γwf₀ Αwf₀ allowDead₀ →
        SharedSubtypeVTP Γ_b D Δ Γ₀ v₀ τ₀ →
        SharedSubtypeGhostPol D Δ Γ₀ (.pm Γ_b) τ₀ τ₀' →
        sizeOf v₀ < sizeOf v →
        SharedSubtypeVTP Γ_b D Δ Γ₀ v₀ τ₀') →
      v.WellFormed D Δ Γwf Αwf allowDead →
      ∀ {Γ : LftCtx} {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : BC.Value},
      BC.LftLe Γ β α → SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) τ'_p τ_p →
      SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) τ_c τ'_c →
      SharedSubtypeVTP Γ_b D Δ Γ v (.mutBorrow α τ_p τ_c) →
      SharedSubtypeVTP Γ_b D Δ Γ v (.mutBorrow β τ'_p τ'_c) := by
    intro Γ_b Γwf Αwf allowDead v ihv hwf Γ α β τ_p τ'_p τ_c τ'_c hα hpromise hcurrent h
    have hstep : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) _ _ := SharedSubtypeMixed.mutBorrow rfl rfl hα hpromise hcurrent
    cases h with
    | fnPtr hv hτ => cases hτ
    | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
        cases ht
    | resLoan hv ha hb hp hc hm hs =>
        exact .resLoan hv ha hb hp hc hm (.transRule hs hstep)
    | resBorrow hv ha hb hm hf hs =>
        exact .resBorrow hv ha hb hm hf (.transRule hs hstep)
    | cyclicResLoan hv hb hm hs =>
        exact .cyclicResLoan hv hb hm (.transRule hs hstep)
    | cyclicResBorrow hv ht hb hm hf hc =>
        injection ht
        subst_free
        exact .cyclicResBorrow rfl rfl (BC.LftLe.trans hα hb) hm
          (.transRule hpromise hf) (SharedSubtypeMixed.transRule hc hcurrent)
    | activatedResLoan hv ht => simp at ht
    | activatedResBorrow hv ht => simp at ht
    | activatedResLoanSkip hv hi =>
        subst hv
        exact .activatedResLoanSkip rfl
          (ihv hwf.2.2.1 hi hstep (by
            simp only [Value.activatedResLoan.sizeOf_spec]; omega))
    | activatedResBorrowSkip hv hi =>
        subst hv
        exact .activatedResBorrowSkip rfl
          (ihv hwf.2.1 hi hstep (by
            simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
    | resLoanDeadRight ht => simp at ht
    | resBorrowRight ht => simp at ht
    | var hv hτ hcontains => simp at hτ
    | mutBorrow hv hτ hα₀ hpromise₀ hinner =>
        injection hτ
        subst_free
        exact .mutBorrow rfl rfl (BC.LftLe.trans hα hα₀)
          (.transRule hpromise.pkill hpromise₀)
          (ihv hwf.2.2.2.1 hinner hcurrent (by
            simp only [Value.mutBorrow.sizeOf_spec]; omega))
    | deadMutBorrow hv hτ hα₀ hpromise₀ hinner =>
        injection hτ
        subst_free
        exact .deadMutBorrow rfl rfl (BC.LftLe.trans hα hα₀)
          (.transRule hpromise.pkill hpromise₀)
          (.transRule hinner hcurrent.pkill)
    | virtualMutLoanSkip hv hinner =>
        subst_vars
        exact .virtualMutLoanSkip rfl (ihv hwf.1 hinner hstep (by
          simp only [Value.virtualMutLoan.sizeOf_spec]; omega))
    | fakeMutLoanSkip hv hinner =>
        subst_vars
        exact .fakeMutLoanSkip rfl (ihv hwf hinner hstep (by
          simp only [Value.fakeMutLoan.sizeOf_spec]; omega))
    | shrLoanLeft hv hinner =>
        subst_vars
        exact .shrLoanLeft rfl (ihv hwf.2 hinner hstep (by
          simp only [Value.shrLoan.sizeOf_spec]; omega))
    | botEnter hv hinner =>
        subst_vars
        exact .botEnter rfl (ihv hwf.2.2.1 hinner hstep (by
          simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]; omega))
    | lit hv hτ hs => simp at hτ
    | tuple hv hτ hlen hcomponents => simp at hτ
    | shrBorrow hv hτ hα₀ hinner => simp at hτ
    | deadShrBorrow hv hτ hα₀ hinner => simp at hτ
    | mutLoan hv hα₀ hmem hinner =>
        exact .mutLoan hv hα₀ hmem (.transRule hinner hstep)
    | virtualMutLoan hv hα₀ hmem hinner =>
        exact .virtualMutLoan hv hα₀ hmem (.transRule hinner hstep)
    | fakeMutLoan hv hτ hα₀ hinner => simp at hτ
    | shrLoan hv hτ hinner => simp at hτ
    | box hv hτ hinner => simp at hτ
    | botBot hv hτ hcompat => simp at hτ
    | bot hτ hcompat => simp at hτ
    | mutLoanRight hτ hinner => simp at hτ
    | shrLoanRight hτ hinner => simp at hτ
    | adt hv hτ => simp at hτ
    | cons hv hτ hcompat hlen hfields => simp at hτ
    | cyclicMutLoan hv hmem hinner =>
        exact .cyclicMutLoan hv hmem (.transRule hinner hstep)
    | cyclicMutBorrow hv hτ hαC hpromiseC hinnerC =>
        injection hτ
        subst_free
        exact .cyclicMutBorrow rfl rfl (BC.LftLe.trans hα hαC)
          (.transRule hpromise.pkill hpromiseC)
          (.transRule hinnerC hcurrent.pkill)
  have keyInner : ∀ {Γ_b Γwf : LftCtx} {Αwf : BC.LftSet} {allowDead : Bool}
      {v : Value},
      (∀ {Γ₀ Γwf₀ : LftCtx} {Αwf₀ : BC.LftSet} {allowDead₀ : Bool}
          {v₀ : Value} {τ₀ τ₀' : BC.Value},
        v₀.WellFormed D Δ Γwf₀ Αwf₀ allowDead₀ →
        SharedSubtypeVTP Γ_b D Δ Γ₀ v₀ τ₀ →
        SharedSubtypeGhostPol D Δ Γ₀ (.pm Γ_b) τ₀ τ₀' →
        sizeOf v₀ < sizeOf v →
        SharedSubtypeVTP Γ_b D Δ Γ₀ v₀ τ₀') →
      v.WellFormed D Δ Γwf Αwf allowDead →
      ∀ {Γ₀ : LftCtx} {G₀ : Finset BC.Lifetime} {τ τ' : BC.Value},
      SharedSubtypeMixed D Δ Γ₀ G₀ (.pm Γ_b) τ τ' →
      ∀ {Γ : LftCtx}, BC.Ctx.Le Γ₀.toLftCtx Γ.toLftCtx →
      BC.Ctx.Le (Γ₀.toLftCtx.killSet G₀) Γ.killGhosts →
      Γ.ghosts ⊆ G₀ ∧ GhostsDropDead Γ.toLftCtx G₀ Γ.ghosts →
      SharedSubtypeVTP Γ_b D Δ Γ v τ →
      SharedSubtypeVTP Γ_b D Δ Γ v τ' := by
    intro Γ_b Γwf Αwf allowDead v ihv hwf Γ₀ G₀ τ τ' h'
    /- A step between function-pointer types, read at `±Γ_b` in the reading context (`-FnPtr-Pos`
       or `-FnPtr-Link` node): the pointer is re-pinned by `PinProt.linkShared` (PS-2), the loans
       compose their views (RC-18), the hidden wrappers recurse. -/
    have fnCase : ∀ {Γ : LftCtx} {n n' : Nat} {C C' : List BC.LftVarConstraint}
        {τs τs' : List BC.Value} {τo τo' : BC.Value},
        SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) (.fnPtr n C τs τo) (.fnPtr n' C' τs' τo') →
        SharedSubtypeVTP Γ_b D Δ Γ v (.fnPtr n C τs τo) →
        SharedSubtypeVTP Γ_b D Δ Γ v (.fnPtr n' C' τs' τo') := by
      intro Γ n n' C C' τs τs' τo τo' hstep h
      have htgt : (BC.Value.fnPtr n' C' τs' τo') = .fnPtr n' C' τs' τo' := rfl
      cases h with
      | fnPtr hv hτ hs' =>
          -- PS-2 (RC-18): the step is read at `±Γ_b`, so it re-pins the pointer (RC-19).
          cases hτ
          exact .fnPtr hv htgt (PinProt.linkShared hs' hstep htgt)
      | lit hv ht hs => cases ht
      | symbolicElim hv ht hi => cases ht
      | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht => cases ht
      | mutLoan hv ha hm hs => exact .mutLoan hv ha hm (.transRule hs hstep)
      | virtualMutLoan hv ha hm hs => exact .virtualMutLoan hv ha hm (.transRule hs hstep)
      | cyclicMutLoan hv hm hs => exact .cyclicMutLoan hv hm (.transRule hs hstep)
      | resLoan hv ha hb hp hc hm hs => exact .resLoan hv ha hb hp hc hm (.transRule hs hstep)
      | resBorrow hv ha hb hm hf hs => exact .resBorrow hv ha hb hm hf (.transRule hs hstep)
      | cyclicResLoan hv hb hm hs => exact .cyclicResLoan hv hb hm (.transRule hs hstep)
      | virtualMutLoanSkip hv hi =>
          subst v
          exact .virtualMutLoanSkip rfl (ihv hwf.1 hi hstep (by
            simp only [Value.virtualMutLoan.sizeOf_spec]; omega))
      | fakeMutLoanSkip hv hi =>
          subst v
          exact .fakeMutLoanSkip rfl (ihv hwf hi hstep (by
            simp only [Value.fakeMutLoan.sizeOf_spec]; omega))
      | activatedResLoanSkip hv hi =>
          subst v
          exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep (by
            simp only [Value.activatedResLoan.sizeOf_spec]; omega))
      | activatedResBorrowSkip hv hi =>
          subst v
          exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep (by
            simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
      | shrLoanLeft hv hi =>
          subst v
          exact .shrLoanLeft rfl (ihv hwf.2 hi hstep (by
            simp only [Value.shrLoan.sizeOf_spec]; omega))
      | botEnter hv hi =>
          subst v
          exact .botEnter rfl (ihv hwf.2.2.1 hi hstep (by
            simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]; omega))
      | var hv ht | tuple hv ht | mutBorrow hv ht | deadMutBorrow hv ht
      | cyclicMutBorrow hv ht | shrBorrow hv ht | deadShrBorrow hv ht
      | fakeMutLoan hv ht | cyclicResBorrow hv ht | activatedResLoan hv ht
      | activatedResBorrow hv ht | shrLoan hv ht | box hv ht | botBot hv ht
      | adt hv ht | cons hv ht => cases ht
      | bot ht | mutLoanRight ht | shrLoanRight ht
      | resLoanDeadRight ht | resBorrowRight ht => cases ht
    generalize hε : Polarity.pm Γ_b = ε at h'
    induction h' using SharedSubtypeMixed.rec
        (motive_2 := fun _ _ _ _ _ _ _ => True) with
        | fnPtr hc => subst hε; cases hc
        | fnPtrPos hmem hsource htarget hlen hfr hcl' hΓ' hcl hsat hpar hout ihPar ihOut =>
            subst hε
            intro Γ hΓ hK hG h
            have hstep := (SharedSubtypeMixed.fnPtrPos hmem hsource htarget hlen hfr hcl' hΓ' hcl
              hsat hpar hout).transport_pol hΓ (KillSub.of_le_dead hΓ hG.2) (.pm_sub hG.1)
            subst hsource; subst htarget
            exact fnCase hstep h
        | fnPtrLink hsource htarget hneg ihNeg =>
            injection hε with hb
            subst hb
            intro Γ hΓ hK hG h
            have hstep := (SharedSubtypeMixed.fnPtrLink hsource htarget hneg).transport_pol hΓ (KillSub.of_le_dead hΓ hG.2)
              (.pm_sub hG.1)
            subst hsource; subst htarget
            exact fnCase hstep h
        | fnPtrNegKill => cases hε
        | fnPtrNegLocal => cases hε
        | covariant h ih => trivial
        | contravariant h ih => trivial
        | invariant h₀₁ h₁₀ ih₀₁ ih₁₀ => trivial
        | transRule h₀₁ h₁₂ ih₀₁ ih₁₂ =>
            subst hε
            intro Γ hΓ hK hG h
            exact ih₁₂ rfl hΓ hK hG (ih₀₁ rfl hΓ hK hG h)
        | refl heq =>
            subst hε
            intro Γ hΓ hK hG h
            subst heq
            exact h
        | @literalValue Γbase G₀ ε₀ src tgt lit hsource htarget =>
            subst hε
            intro Γ hΓ hK hG h
            subst src; subst tgt
            have hstep : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) _ _ := SharedSubtypeMixed.literalValue (D := D) (Δ := Δ) (Γ := Γ)
              (lit := lit) rfl rfl
            cases h with
            | fnPtr hv hτ => cases hτ
            | lit hv ht hs =>
                cases ht
                exact .lit hv rfl (.transRule hs hstep.pkill)
            | symbolicElim hv ht hi =>
                cases ht
                exact .symbolicElim hv rfl (.lit rfl rfl (SharedSubtypeMixed.transRule hi.literal_view hstep.pkill))
            | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht => cases ht
            | mutLoan hv ha hm hs => exact .mutLoan hv ha hm (.transRule hs hstep)
            | virtualMutLoan hv ha hm hs => exact .virtualMutLoan hv ha hm (.transRule hs hstep)
            | cyclicMutLoan hv hm hs => exact .cyclicMutLoan hv hm (.transRule hs hstep)
            | resLoan hv ha hb hp hc hm hs => exact .resLoan hv ha hb hp hc hm (.transRule hs hstep)
            | resBorrow hv ha hb hm hf hs => exact .resBorrow hv ha hb hm hf (.transRule hs hstep)
            | cyclicResLoan hv hb hm hs => exact .cyclicResLoan hv hb hm (.transRule hs hstep)
            | virtualMutLoanSkip hv hi =>
                subst v
                exact .virtualMutLoanSkip rfl (ihv hwf.1 hi hstep (by
                  simp only [Value.virtualMutLoan.sizeOf_spec]; omega))
            | fakeMutLoanSkip hv hi =>
                subst v
                exact .fakeMutLoanSkip rfl (ihv hwf hi hstep (by
                  simp only [Value.fakeMutLoan.sizeOf_spec]; omega))
            | activatedResLoanSkip hv hi =>
                subst v
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep (by
                  simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst v
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep (by
                  simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | shrLoanLeft hv hi =>
                subst v
                exact .shrLoanLeft rfl (ihv hwf.2 hi hstep (by
                  simp only [Value.shrLoan.sizeOf_spec]; omega))
            | botEnter hv hi =>
                subst v
                exact .botEnter rfl (ihv hwf.2.2.1 hi hstep (by
                  simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | var hv ht | tuple hv ht | mutBorrow hv ht | deadMutBorrow hv ht
            | cyclicMutBorrow hv ht | shrBorrow hv ht | deadShrBorrow hv ht
            | fakeMutLoan hv ht | cyclicResBorrow hv ht | activatedResLoan hv ht
            | activatedResBorrow hv ht | shrLoan hv ht | box hv ht | botBot hv ht
            | adt hv ht | cons hv ht => cases ht
            | bot ht | mutLoanRight ht | shrLoanRight ht
            | resLoanDeadRight ht | resBorrowRight ht => cases ht
        | @symbolicElim Γbase G₀ ε₀ src tgt s l hsource htarget =>
            subst hε
            intro Γ hΓ hK hG h
            subst src; subst tgt
            have hstep : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) _ _ := SharedSubtypeMixed.symbolicElim (D := D) (Δ := Δ) (Γ := Γ)
              (s := s) (τ_lit := l) rfl rfl
            cases h with
            | fnPtr hv hτ => cases hτ
            | symbolicSubtype hv ht hi =>
                cases ht
                exact .symbolicElim hv rfl hi
            | lit hv ht | symbolicElim hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | mutLoan hv ha hm hs => exact .mutLoan hv ha hm (.transRule hs hstep)
            | virtualMutLoan hv ha hm hs => exact .virtualMutLoan hv ha hm (.transRule hs hstep)
            | cyclicMutLoan hv hm hs => exact .cyclicMutLoan hv hm (.transRule hs hstep)
            | resLoan hv ha hb hp hc hm hs => exact .resLoan hv ha hb hp hc hm (.transRule hs hstep)
            | resBorrow hv ha hb hm hf hs => exact .resBorrow hv ha hb hm hf (.transRule hs hstep)
            | cyclicResLoan hv hb hm hs => exact .cyclicResLoan hv hb hm (.transRule hs hstep)
            | virtualMutLoanSkip hv hi =>
                subst v
                exact .virtualMutLoanSkip rfl (ihv hwf.1 hi hstep (by
                  simp only [Value.virtualMutLoan.sizeOf_spec]; omega))
            | fakeMutLoanSkip hv hi =>
                subst v
                exact .fakeMutLoanSkip rfl (ihv hwf hi hstep (by
                  simp only [Value.fakeMutLoan.sizeOf_spec]; omega))
            | activatedResLoanSkip hv hi =>
                subst v
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep (by
                  simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst v
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep (by
                  simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | shrLoanLeft hv hi =>
                subst v
                exact .shrLoanLeft rfl (ihv hwf.2 hi hstep (by
                  simp only [Value.shrLoan.sizeOf_spec]; omega))
            | botEnter hv hi =>
                subst v
                exact .botEnter rfl (ihv hwf.2.2.1 hi hstep (by
                  simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | var hv ht | tuple hv ht | mutBorrow hv ht | deadMutBorrow hv ht
            | cyclicMutBorrow hv ht | shrBorrow hv ht | deadShrBorrow hv ht
            | fakeMutLoan hv ht | cyclicResBorrow hv ht | activatedResLoan hv ht
            | activatedResBorrow hv ht | shrLoan hv ht | box hv ht | botBot hv ht
            | adt hv ht | cons hv ht => cases ht
            | bot ht | mutLoanRight ht | shrLoanRight ht
            | resLoanDeadRight ht | resBorrowRight ht => cases ht
        | @symbolicSubtype Γbase G₀ ε₀ src tgt s l l' hsource htarget hinner ihInner =>
            subst hε
            intro Γ hΓ hK hG h
            subst src; subst tgt
            have hl := hinner.transport_pol hΓ (KillSub.of_le_dead hΓ hG.2) (.pm_sub hG.1)
            have hstep : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) _ _ := SharedSubtypeMixed.symbolicSubtype (s := s) rfl rfl hl
            cases h with
            | fnPtr hv hτ => cases hτ
            | symbolicSubtype hv ht hi =>
                cases ht
                exact .symbolicSubtype hv rfl (.lit rfl rfl (SharedSubtypeMixed.transRule hi.literal_view hl.pkill))
            | lit hv ht | symbolicElim hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | mutLoan hv ha hm hs => exact .mutLoan hv ha hm (.transRule hs hstep)
            | virtualMutLoan hv ha hm hs => exact .virtualMutLoan hv ha hm (.transRule hs hstep)
            | cyclicMutLoan hv hm hs => exact .cyclicMutLoan hv hm (.transRule hs hstep)
            | resLoan hv ha hb hp hc hm hs => exact .resLoan hv ha hb hp hc hm (.transRule hs hstep)
            | resBorrow hv ha hb hm hf hs => exact .resBorrow hv ha hb hm hf (.transRule hs hstep)
            | cyclicResLoan hv hb hm hs => exact .cyclicResLoan hv hb hm (.transRule hs hstep)
            | virtualMutLoanSkip hv hi =>
                subst v
                exact .virtualMutLoanSkip rfl (ihv hwf.1 hi hstep (by
                  simp only [Value.virtualMutLoan.sizeOf_spec]; omega))
            | fakeMutLoanSkip hv hi =>
                subst v
                exact .fakeMutLoanSkip rfl (ihv hwf hi hstep (by
                  simp only [Value.fakeMutLoan.sizeOf_spec]; omega))
            | activatedResLoanSkip hv hi =>
                subst v
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep (by
                  simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst v
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep (by
                  simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | shrLoanLeft hv hi =>
                subst v
                exact .shrLoanLeft rfl (ihv hwf.2 hi hstep (by
                  simp only [Value.shrLoan.sizeOf_spec]; omega))
            | botEnter hv hi =>
                subst v
                exact .botEnter rfl (ihv hwf.2.2.1 hi hstep (by
                  simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | var hv ht | tuple hv ht | mutBorrow hv ht | deadMutBorrow hv ht
            | cyclicMutBorrow hv ht | shrBorrow hv ht | deadShrBorrow hv ht
            | fakeMutLoan hv ht | cyclicResBorrow hv ht | activatedResLoan hv ht
            | activatedResBorrow hv ht | shrLoan hv ht | box hv ht | botBot hv ht
            | adt hv ht | cons hv ht => cases ht
            | bot ht | mutLoanRight ht | shrLoanRight ht
            | resLoanDeadRight ht | resBorrowRight ht => cases ht
        | @ifThenElse Γbase G₀ ε₀ src tgt τ₀ τ₁ τ'₀ τ'₁ s hsource htarget h₀ h₁ ih₀ ih₁ =>
            subst hε
            intro Γ hΓ hK hG h
            subst src; subst tgt
            have hb₀ := h₀.transport_pol hΓ (KillSub.of_le_dead hΓ hG.2) (.pm_sub hG.1)
            have hb₁ := h₁.transport_pol hΓ (KillSub.of_le_dead hΓ hG.2) (.pm_sub hG.1)
            have hstep : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) _ _ := SharedSubtypeMixed.ifThenElse (s := s) rfl rfl hb₀ hb₁
            cases h with
            | fnPtr hv hτ => cases hτ
            | ifThenElseTrue hv ht hi ha =>
                cases ht
                subst v
                exact .ifThenElseTrue rfl rfl
                  (ihv hwf.1 hi hb₀ (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
                  (.transRule ha hb₁.pkill)
            | ifThenElseFalse hv ht ha hi =>
                cases ht
                subst v
                exact .ifThenElseFalse rfl rfl (.transRule ha hb₀.pkill)
                  (ihv hwf.1 hi hb₁ (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
            | lit hv ht | symbolicElim hv ht | symbolicSubtype hv ht => cases ht
            | mutLoan hv ha hm hs => exact .mutLoan hv ha hm (.transRule hs hstep)
            | virtualMutLoan hv ha hm hs => exact .virtualMutLoan hv ha hm (.transRule hs hstep)
            | cyclicMutLoan hv hm hs => exact .cyclicMutLoan hv hm (.transRule hs hstep)
            | resLoan hv ha hb hp hc hm hs => exact .resLoan hv ha hb hp hc hm (.transRule hs hstep)
            | resBorrow hv ha hb hm hf hs => exact .resBorrow hv ha hb hm hf (.transRule hs hstep)
            | cyclicResLoan hv hb hm hs => exact .cyclicResLoan hv hb hm (.transRule hs hstep)
            | virtualMutLoanSkip hv hi =>
                subst v
                exact .virtualMutLoanSkip rfl (ihv hwf.1 hi hstep (by
                  simp only [Value.virtualMutLoan.sizeOf_spec]; omega))
            | fakeMutLoanSkip hv hi =>
                subst v
                exact .fakeMutLoanSkip rfl (ihv hwf hi hstep (by
                  simp only [Value.fakeMutLoan.sizeOf_spec]; omega))
            | activatedResLoanSkip hv hi =>
                subst v
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep (by
                  simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst v
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep (by
                  simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | shrLoanLeft hv hi =>
                subst v
                exact .shrLoanLeft rfl (ihv hwf.2 hi hstep (by
                  simp only [Value.shrLoan.sizeOf_spec]; omega))
            | botEnter hv hi =>
                subst v
                exact .botEnter rfl (ihv hwf.2.2.1 hi hstep (by
                  simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | var hv ht | tuple hv ht | mutBorrow hv ht | deadMutBorrow hv ht
            | cyclicMutBorrow hv ht | shrBorrow hv ht | deadShrBorrow hv ht
            | fakeMutLoan hv ht | cyclicResBorrow hv ht | activatedResLoan hv ht
            | activatedResBorrow hv ht | shrLoan hv ht | box hv ht | botBot hv ht
            | adt hv ht | cons hv ht => cases ht
            | bot ht | mutLoanRight ht | shrLoanRight ht
            | resLoanDeadRight ht | resBorrowRight ht => cases ht
        | bot hsource htarget hcompat =>
            subst hε
            intro Γ hΓ hK hG h
            subst hsource
            subst htarget
            exact .bot rfl
              ((SharedSubtypeVTP.toCompat
                (Γ := Γ) (Γwf := Γwf) hD hwf h).compat hcompat)
        | mutLoanRight hsource htarget hinner ihInner =>
            subst hε
            intro Γ hΓ hK hG h
            subst hsource
            subst htarget
            rename_i α τ'_inner
            have hctx := BC.Ctx.Le.kill_self Γ α
            exact .mutLoanRight rfl
              (ihInner rfl (BC.Ctx.Le.kill hΓ _) (killCtx_le hK _)
                ⟨(LftCtx.ghosts_kill_sub _ _).trans hG.1, hG.2.kill_right _⟩ (h.kill hD α))
        | shrLoanRight hsource htarget hinner ihInner =>
            subst hε
            intro Γ hΓ hK hG h
            subst hsource
            subst htarget
            exact .shrLoanRight rfl
              (ihInner rfl hΓ hK hG h)
        | resLoanDeadRight hsource htarget hd hpc hcf =>
            subst hε
            intro Γ hΓ hK hG h
            subst hsource
            exact .resLoanDeadRight htarget (hΓ.lftDead hd) hpc hcf h
        | resBorrowRight hsource htarget =>
            subst hε
            intro Γ hΓ hK hG h
            subst hsource
            exact .resBorrowRight htarget h
        | resLoan hsource htarget ha hb hp hc hf ihC ihF =>
            subst hε
            intro Γ hΓ hK hG h
            replace ha := hΓ.lftLe ha
            replace hb := hΓ.lftLe hb
            replace hc := hc.transport_pol hΓ (KillSub.of_le_dead hΓ hG.2) (.pm_sub hG.1)
            replace hf := hf.transport_pol hΓ (KillSub.of_le_dead hΓ hG.2) (.pm_sub hG.1)
            subst hsource
            subst htarget
            rename_i α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f
            have hstep : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) _ _ := SharedSubtypeMixed.resLoan rfl rfl ha hb hp hc hf
            have hwt := (hstep.pkill.wellFormedL_iff hD (h.closed hD hwf)).mp (h.wellFormed hD hwf)
            cases h with
            | fnPtr hv hτ => cases hτ
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | lit hv ht => simp at ht
            | var hv ht => cases ht
            | tuple hv ht => cases ht
            | mutBorrow hv ht => cases ht
            | cyclicMutBorrow hv ht => cases ht
            | deadMutBorrow hv ht => cases ht
            | shrBorrow hv ht => cases ht
            | deadShrBorrow hv ht => cases ht
            | fakeMutLoan hv ht => cases ht
            | cyclicResBorrow hv ht => cases ht
            | activatedResBorrow hv ht => cases ht
            | shrLoan hv ht => cases ht
            | box hv ht => cases ht
            | botBot hv ht => cases ht
            | adt hv ht => cases ht
            | cons hv ht => cases ht
            | bot ht => cases ht
            | mutLoanRight ht => cases ht
            | shrLoanRight ht => cases ht
            | resBorrowRight ht => cases ht
            | mutLoan hv hb₀ hm hs =>
                exact .mutLoan hv hb₀ hm (.transRule hs hstep)
            | virtualMutLoan hv hb₀ hm hs =>
                exact .virtualMutLoan hv hb₀ hm (.transRule hs hstep)
            | cyclicMutLoan hv hm hs =>
                exact .cyclicMutLoan hv hm (.transRule hs hstep)
            | resLoan hv ha₀ hb₀ hp₀ hc₀ hm hs =>
                exact .resLoan hv ha₀ hb₀ hp₀ hc₀ hm (.transRule hs hstep)
            | resBorrow hv ha₀ hb₀ hm hf₀ hs =>
                exact .resBorrow hv ha₀ hb₀ hm hf₀ (.transRule hs hstep)
            | cyclicResLoan hv hb₀ hm hs =>
                exact .cyclicResLoan hv hb₀ hm (.transRule hs hstep)
            | activatedResLoan hv ht hd hp₀ hc₀ hi =>
                injection ht
                subst_free
                exact .activatedResLoan rfl rfl (hd.leDead ha) (hp₀.trans hp)
                  (SharedSubtypeMixed.transRule hc₀ hc.pkill)
                  (ihv hwf.2.2.1 hi (.mutLoan rfl rfl hb hf)
                    (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | resLoanDeadRight ht hd hpc hcf hi =>
                injection ht
                subst_free
                rw [BC.Value.WellFormedL.resLoan_iff] at hwt
                refine .resLoanDeadRight rfl (hd.leDead ha) hwt.1
                  (hwt.1.symm.trans hwt.2.1) ?_
                rcases hi.loanView hD rfl with hl | hr
                · exact hl (.mutLoan rfl rfl hb hf)
                · exact .mutLoanRight rfl (ihF (by trivial) (hΓ.trans (BC.Ctx.Le.kill_self Γ β'))
                    (hK.trans (LftCtx.killGhosts_le_kill Γ β'))
                    ⟨(LftCtx.ghosts_kill_sub _ _).trans hG.1, hG.2.kill_right _⟩
                    (hr.mono_read hD
                      (by rw [LftCtx.toLftCtx_kill, LftCtx.toLftCtx_kill]; exact BC.Ctx.Le.kill_le hb)
                      (LftCtx.killGhosts_kill_le_of_lftLe hb)
                      (LftCtx.ghosts_kill_of_le (LftCtx.ghosts_kill_sub _ _)
                        (by rw [LftCtx.toLftCtx_kill, LftCtx.toLftCtx_kill]
                            exact BC.Ctx.Le.kill_le hb))
                      (GhostsDropDead.kill_of_sub Γ β' (LftCtx.ghosts_kill_sub _ _))))
            | virtualMutLoanSkip hv hi =>
                subst hv
                exact .virtualMutLoanSkip rfl (ihv hwf.1 hi hstep
                  (by simp only [Value.virtualMutLoan.sizeOf_spec]; omega))
            | fakeMutLoanSkip hv hi =>
                subst hv
                exact .fakeMutLoanSkip rfl (ihv hwf hi hstep
                  (by simp only [Value.fakeMutLoan.sizeOf_spec]; omega))
            | shrLoanLeft hv hi =>
                subst hv
                exact .shrLoanLeft rfl (ihv hwf.2 hi hstep
                  (by simp only [Value.shrLoan.sizeOf_spec]; omega))
            | botEnter hv hi =>
                subst hv
                exact .botEnter rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
        | resBorrow hsource htarget ha hb hp hf ihP =>
            subst hε
            intro Γ hΓ hK hG h
            replace ha := hΓ.lftLe ha
            replace hb := hΓ.lftLe hb
            replace hp := hp.transport_pol hΓ (KillSub.of_le_dead hΓ hG.2) (.pm_sub hG.1)
            replace hf := hf.transport_pol hΓ (KillSub.of_le_dead hΓ hG.2) (.pm_sub hG.1)
            subst hsource
            subst htarget
            have hstep : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) _ _ := SharedSubtypeMixed.resBorrow rfl rfl ha hb hp hf
            cases h with
            | fnPtr hv hτ => cases hτ
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | lit hv ht => simp at ht
            | var hv ht => cases ht
            | tuple hv ht => cases ht
            | mutBorrow hv ht => cases ht
            | cyclicMutBorrow hv ht => cases ht
            | deadMutBorrow hv ht => cases ht
            | shrBorrow hv ht => cases ht
            | deadShrBorrow hv ht => cases ht
            | fakeMutLoan hv ht => cases ht
            | cyclicResBorrow hv ht => cases ht
            | activatedResLoan hv ht => cases ht
            | shrLoan hv ht => cases ht
            | box hv ht => cases ht
            | botBot hv ht => cases ht
            | adt hv ht => cases ht
            | cons hv ht => cases ht
            | bot ht => cases ht
            | mutLoanRight ht => cases ht
            | shrLoanRight ht => cases ht
            | resLoanDeadRight ht => cases ht
            | mutLoan hv hb₀ hm hs =>
                exact .mutLoan hv hb₀ hm (.transRule hs hstep)
            | virtualMutLoan hv hb₀ hm hs =>
                exact .virtualMutLoan hv hb₀ hm (.transRule hs hstep)
            | cyclicMutLoan hv hm hs =>
                exact .cyclicMutLoan hv hm (.transRule hs hstep)
            | resLoan hv ha₀ hb₀ hp₀ hc₀ hm hs =>
                exact .resLoan hv ha₀ hb₀ hp₀ hc₀ hm (.transRule hs hstep)
            | resBorrow hv ha₀ hb₀ hm hf₀ hs =>
                exact .resBorrow hv ha₀ hb₀ hm hf₀ (.transRule hs hstep)
            | cyclicResLoan hv hb₀ hm hs =>
                exact .cyclicResLoan hv hb₀ hm (.transRule hs hstep)
            | activatedResBorrow hv ht hi =>
                injection ht
                subst_free
                exact .activatedResBorrow rfl rfl
                  (ihv hwf.2.1 hi (.mutBorrow rfl rfl hb hf hp)
                    (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resBorrowRight ht hi =>
                injection ht
                subst_free
                exact .resBorrowRight rfl
                  (keyBorrow ihv hwf hb hf hp hi)
            | virtualMutLoanSkip hv hi =>
                subst hv
                exact .virtualMutLoanSkip rfl (ihv hwf.1 hi hstep
                  (by simp only [Value.virtualMutLoan.sizeOf_spec]; omega))
            | fakeMutLoanSkip hv hi =>
                subst hv
                exact .fakeMutLoanSkip rfl (ihv hwf hi hstep
                  (by simp only [Value.fakeMutLoan.sizeOf_spec]; omega))
            | shrLoanLeft hv hi =>
                subst hv
                exact .shrLoanLeft rfl (ihv hwf.2 hi hstep
                  (by simp only [Value.shrLoan.sizeOf_spec]; omega))
            | botEnter hv hi =>
                subst hv
                exact .botEnter rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
        | @resLoanActivate Γbase G₀ ε₀ src tgt α β p c f hsource htarget hd hpc hcf =>
            subst hε
            intro Γ hΓ hK hG h
            replace hd := hΓ.lftDead hd
            subst hsource
            subst htarget
            have hstep : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) _ _ := SharedSubtypeMixed.resLoanActivate (Δ := Δ) (β := β)
              rfl rfl hd hpc hcf
            cases h with
            | fnPtr hv hτ => cases hτ
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | lit hv ht => simp at ht
            | var hv ht => cases ht
            | tuple hv ht => cases ht
            | mutBorrow hv ht => cases ht
            | cyclicMutBorrow hv ht => cases ht
            | deadMutBorrow hv ht => cases ht
            | shrBorrow hv ht => cases ht
            | deadShrBorrow hv ht => cases ht
            | fakeMutLoan hv ht => cases ht
            | cyclicResBorrow hv ht => cases ht
            | activatedResBorrow hv ht => cases ht
            | shrLoan hv ht => cases ht
            | box hv ht => cases ht
            | botBot hv ht => cases ht
            | adt hv ht => cases ht
            | cons hv ht => cases ht
            | bot ht => cases ht
            | mutLoanRight ht => cases ht
            | shrLoanRight ht => cases ht
            | resBorrowRight ht => cases ht
            | mutLoan hv hb hm hs =>
                exact .mutLoan hv hb hm (.transRule hs hstep)
            | virtualMutLoan hv hb hm hs =>
                exact .virtualMutLoan hv hb hm (.transRule hs hstep)
            | cyclicMutLoan hv hm hs =>
                exact .cyclicMutLoan hv hm (.transRule hs hstep)
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (.transRule hs hstep)
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (.transRule hs hstep)
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (.transRule hs hstep)
            | activatedResLoan hv ht hd hp hc hi =>
                injection ht
                subst_free
                exact .activatedResLoanSkip rfl hi
            | resLoanDeadRight ht hd hpc hcf hi =>
                injection ht
                subst_free
                exact hi
            | virtualMutLoanSkip hv hi =>
                subst hv
                exact .virtualMutLoanSkip rfl (ihv hwf.1 hi hstep
                  (by simp only [Value.virtualMutLoan.sizeOf_spec]; omega))
            | fakeMutLoanSkip hv hi =>
                subst hv
                exact .fakeMutLoanSkip rfl (ihv hwf hi hstep
                  (by simp only [Value.fakeMutLoan.sizeOf_spec]; omega))
            | shrLoanLeft hv hi =>
                subst hv
                exact .shrLoanLeft rfl (ihv hwf.2 hi hstep
                  (by simp only [Value.shrLoan.sizeOf_spec]; omega))
            | botEnter hv hi =>
                subst hv
                exact .botEnter rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
        | @resBorrowActivate Γbase G₀ ε₀ src tgt α β p f hsource htarget hd =>
            subst hε
            intro Γ hΓ hK hG h
            replace hd := hΓ.lftDead hd
            subst hsource
            subst htarget
            have hstep : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) _ _ := SharedSubtypeMixed.resBorrowActivate (D := D) (Δ := Δ)
              (β := β) (τ_p := p) (τ_f := f) rfl rfl hd
            cases h with
            | fnPtr hv hτ => cases hτ
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | lit hv ht => simp at ht
            | var hv ht => cases ht
            | tuple hv ht => cases ht
            | mutBorrow hv ht => cases ht
            | cyclicMutBorrow hv ht => cases ht
            | deadMutBorrow hv ht => cases ht
            | shrBorrow hv ht => cases ht
            | deadShrBorrow hv ht => cases ht
            | fakeMutLoan hv ht => cases ht
            | cyclicResBorrow hv ht => cases ht
            | activatedResLoan hv ht => cases ht
            | shrLoan hv ht => cases ht
            | box hv ht => cases ht
            | botBot hv ht => cases ht
            | adt hv ht => cases ht
            | cons hv ht => cases ht
            | bot ht => cases ht
            | mutLoanRight ht => cases ht
            | shrLoanRight ht => cases ht
            | resLoanDeadRight ht => cases ht
            | mutLoan hv hb hm hs =>
                exact .mutLoan hv hb hm (.transRule hs hstep)
            | virtualMutLoan hv hb hm hs =>
                exact .virtualMutLoan hv hb hm (.transRule hs hstep)
            | cyclicMutLoan hv hm hs =>
                exact .cyclicMutLoan hv hm (.transRule hs hstep)
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (.transRule hs hstep)
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (.transRule hs hstep)
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (.transRule hs hstep)
            | activatedResBorrow hv ht hi =>
                injection ht
                subst_free
                exact .activatedResBorrowSkip rfl hi
            | resBorrowRight ht hi =>
                injection ht
                subst_free
                exact hi
            | virtualMutLoanSkip hv hi =>
                subst hv
                exact .virtualMutLoanSkip rfl (ihv hwf.1 hi hstep
                  (by simp only [Value.virtualMutLoan.sizeOf_spec]; omega))
            | fakeMutLoanSkip hv hi =>
                subst hv
                exact .fakeMutLoanSkip rfl (ihv hwf hi hstep
                  (by simp only [Value.fakeMutLoan.sizeOf_spec]; omega))
            | shrLoanLeft hv hi =>
                subst hv
                exact .shrLoanLeft rfl (ihv hwf.2 hi hstep
                  (by simp only [Value.shrLoan.sizeOf_spec]; omega))
            | botEnter hv hi =>
                subst hv
                exact .botEnter rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
        | mutBorrow hsource htarget hα hpromise hcurrent ihCurrent =>
            subst hε
            intro Γ hΓ hK hG h
            replace hα := hΓ.lftLe hα
            replace hpromise := hpromise.transport_pol hΓ (KillSub.of_le_dead hΓ hG.2) (.pm_sub hG.1)
            replace hcurrent := hcurrent.transport_pol hΓ (KillSub.of_le_dead hΓ hG.2) (.pm_sub hG.1)
            subst hsource
            subst htarget
            rename_i α β τ_p τ'_p τ_c τ'_c
            have hstep : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) _ _ := SharedSubtypeMixed.mutBorrow rfl rfl hα hpromise hcurrent
            cases h with
            | fnPtr hv hτ => cases hτ
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (.transRule hs hstep)
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (.transRule hs hstep)
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (.transRule hs hstep)
            | cyclicResBorrow hv ht hb hm hf hc =>
                injection ht
                subst_free
                exact .cyclicResBorrow rfl rfl (BC.LftLe.trans hα hb) hm
                  (.transRule hpromise hf) (SharedSubtypeMixed.transRule hc hcurrent)
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl
                  (ihv hwf.2.2.1 hi hstep (by
                    simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl
                  (ihv hwf.2.1 hi hstep (by
                    simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowRight ht => simp at ht
            | var hv hτ hcontains => simp at hτ
            | mutBorrow hv hτ hα₀ hpromise₀ hinner =>
                injection hτ
                subst_free
                exact .mutBorrow rfl rfl (BC.LftLe.trans hα hα₀)
                  (.transRule hpromise.pkill hpromise₀)
                  (ihv hwf.2.2.2.1 hinner hcurrent (by
                    simp only [Value.mutBorrow.sizeOf_spec]
                    omega))
            | deadMutBorrow hv hτ hα₀ hpromise₀ hinner =>
                injection hτ
                subst_free
                exact .deadMutBorrow rfl rfl (BC.LftLe.trans hα hα₀)
                  (.transRule hpromise.pkill hpromise₀)
                  (.transRule hinner hcurrent.pkill)
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner
                    (.mutBorrow rfl rfl hα hpromise hcurrent) (by
                      simp only [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ τ_source v_inner
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner
                    (.mutBorrow rfl rfl hα hpromise hcurrent) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec]
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner
                    (.mutBorrow rfl rfl hα hpromise hcurrent) (by
                      simp only [Value.shrLoan.sizeOf_spec]
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner
                    (.mutBorrow rfl rfl hα hpromise hcurrent) (by
                      simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | lit hv hτ => simp at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | shrBorrow hv hτ hα₀ hinner => simp at hτ
            | deadShrBorrow hv hτ hα₀ hinner => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (SharedSubtypeMixed.transRule
                    hinner
                    (.mutBorrow rfl rfl hα hpromise hcurrent))
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (SharedSubtypeMixed.transRule
                    hinner
                    (.mutBorrow rfl rfl hα hpromise hcurrent))
            | fakeMutLoan hv hτ hα₀ hinner => simp at hτ
            | shrLoan hv hτ hinner => simp at hτ
            | box hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | mutLoanRight hτ hinner => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | adt hv hτ => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (SharedSubtypeMixed.transRule
                    hinner
                    (.mutBorrow rfl rfl hα hpromise hcurrent))
            | cyclicMutBorrow hv hτ hαC hpromiseC hinnerC =>
                injection hτ
                subst_free
                exact .cyclicMutBorrow rfl rfl
                  (BC.LftLe.trans hα hαC)
                  (.transRule hpromise.pkill hpromiseC)
                  (.transRule hinnerC hcurrent.pkill)
        | shrBorrow hsource htarget hα hcurrent ihCurrent =>
            subst hε
            intro Γ hΓ hK hG h
            replace hα := hΓ.lftLe hα
            replace hcurrent := hcurrent.transport_pol hΓ (KillSub.of_le_dead hΓ hG.2) (.pm_sub hG.1)
            subst hsource
            subst htarget
            rename_i α β τ_inner τ'_inner
            have hstep : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) _ _ := SharedSubtypeMixed.shrBorrow rfl rfl hα hcurrent
            cases h with
            | fnPtr hv hτ => cases hτ
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (.transRule hs hstep)
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (.transRule hs hstep)
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (.transRule hs hstep)
            | cyclicResBorrow hv ht => simp at ht
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl
                  (ihv hwf.2.2.1 hi hstep (by
                    simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl
                  (ihv hwf.2.1 hi hstep (by
                    simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowRight ht => simp at ht
            | var hv hτ hcontains => simp at hτ
            | shrBorrow hv hτ hα₀ hinner =>
                injection hτ
                subst_free
                exact .shrBorrow rfl rfl (BC.LftLe.trans hα hα₀)
                  (SharedSubtypeMixed.transRule hinner hcurrent)
            | deadShrBorrow hv hτ hα₀ hinner =>
                injection hτ
                subst_free
                exact .deadShrBorrow rfl rfl (BC.LftLe.trans hα hα₀)
                  (.transRule hinner hcurrent)
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner
                    (.shrBorrow rfl rfl hα hcurrent) (by
                      simp only [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ v_inner
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner
                    (.shrBorrow rfl rfl hα hcurrent) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec]
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner
                    (.shrBorrow rfl rfl hα hcurrent) (by
                      simp only [Value.shrLoan.sizeOf_spec]
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner
                    (.shrBorrow rfl rfl hα hcurrent) (by
                      simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | lit hv hτ => simp at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | mutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (SharedSubtypeMixed.transRule
                    hinner
                    (.shrBorrow rfl rfl hα hcurrent))
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (SharedSubtypeMixed.transRule
                    hinner
                    (.shrBorrow rfl rfl hα hcurrent))
            | fakeMutLoan hv hτ hα₀ hinner => simp at hτ
            | shrLoan hv hτ hinner => simp at hτ
            | box hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | mutLoanRight hτ hinner => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | adt hv hτ => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (SharedSubtypeMixed.transRule
                    hinner
                    (.shrBorrow rfl rfl hα hcurrent))
            | cyclicMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
        | @mutLoan Γbase G₀ ε₀ src tgt α β τ_inner τ'_inner hsource htarget hα hcurrent ihCurrent =>
            subst hε
            intro Γ hΓ hK hG h
            replace hα := hΓ.lftLe hα
            replace hcurrent := hcurrent.transport_pol hΓ (KillSub.of_le_dead hΓ hG.2) (.pm_sub hG.1)
            subst hsource
            subst htarget
            have hstep : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) _ _ := SharedSubtypeMixed.mutLoan rfl rfl hα hcurrent
            cases h with
            | fnPtr hv hτ => cases hτ
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (.transRule hs hstep)
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (.transRule hs hstep)
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (.transRule hs hstep)
            | cyclicResBorrow hv ht => simp at ht
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl
                  (ihv hwf.2.2.1 hi hstep (by
                    simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl
                  (ihv hwf.2.1 hi hstep (by
                    simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowRight ht => simp at ht
            | var hv hτ hcontains => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (SharedSubtypeMixed.transRule
                    hinner
                    (.mutLoan rfl rfl hα hcurrent))
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (SharedSubtypeMixed.transRule
                    hinner
                    (.mutLoan rfl rfl hα hcurrent))
            | fakeMutLoan hv hτ hα₀ hinner =>
                injection hτ
                subst_free
                rename_i α₁ β₀ v_inner τ_source
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoan rfl rfl (BC.LftLe.trans hα₀ hα)
                  (ihv hwf hinner hcurrent (by
                    simp only [Value.fakeMutLoan.sizeOf_spec]
                    omega))
            | mutLoanRight hτ hinner =>
                injection hτ
                subst_free
                rename_i α₀ τ_source
                have hctx : BC.Ctx.Le (Γ.kill α₀) (Γ.kill β) :=
                  BC.Ctx.Le.kill_le hα
                exact .mutLoanRight rfl
                  (ihCurrent (by trivial) (BC.Ctx.Le.trans hΓ (BC.Ctx.Le.kill_self Γ β))
                    (hK.trans (LftCtx.killGhosts_le_kill Γ β))
                    ⟨(LftCtx.ghosts_kill_sub _ _).trans hG.1, hG.2.kill_right _⟩
                    (hinner.mono_read hD hctx (LftCtx.killGhosts_kill_le_of_lftLe hα)
                      (LftCtx.ghosts_kill_of_le (LftCtx.ghosts_kill_sub _ _) hctx)
                      (GhostsDropDead.kill_of_sub Γ β (LftCtx.ghosts_kill_sub _ _))))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner
                    (.mutLoan rfl rfl hα hcurrent) (by
                      simp only [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ v_inner
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner
                    (.mutLoan rfl rfl hα hcurrent) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec]
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner
                    (.mutLoan rfl rfl hα hcurrent) (by
                      simp only [Value.shrLoan.sizeOf_spec]
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner
                    (.mutLoan rfl rfl hα hcurrent) (by
                      simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | lit hv hτ => simp at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | mutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | shrBorrow hv hτ hα₀ hinner => simp at hτ
            | deadShrBorrow hv hτ hα₀ hinner => simp at hτ
            | shrLoan hv hτ hinner => simp at hτ
            | box hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | adt hv hτ => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (SharedSubtypeMixed.transRule
                    hinner
                    (.mutLoan rfl rfl hα hcurrent))
            | cyclicMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
        | shrLoan hsource htarget hcurrent ihCurrent =>
            subst hε
            intro Γ hΓ hK hG h
            replace hcurrent := hcurrent.transport_pol hΓ (KillSub.of_le_dead hΓ hG.2) (.pm_sub hG.1)
            subst hsource
            subst htarget
            rename_i α β τ_inner τ'_inner
            have hstep : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) _ _ := SharedSubtypeMixed.shrLoan (α := α) (β := β) rfl rfl hcurrent
            cases h with
            | fnPtr hv hτ => cases hτ
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (.transRule hs hstep)
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (.transRule hs hstep)
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (.transRule hs hstep)
            | cyclicResBorrow hv ht => simp at ht
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowRight ht => simp at ht
            | var hv hτ hcontains => simp at hτ
            | shrLoan hv hτ hinner =>
                injection hτ
                subst_free
                rename_i ℓ α₁ β₀ v_inner τ_source
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoan rfl rfl
                  (ihv hwf hinner hcurrent (by
                    simp only [Value.shrLoan.sizeOf_spec]
                    omega))
            | shrLoanRight hτ hinner =>
                injection hτ
                subst_free
                exact .shrLoanRight rfl
                  (ihCurrent (by trivial) hΓ hK hG hinner)
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner
                    (.shrLoan rfl rfl hcurrent) (by
                      simp only [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ v_inner
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner
                    (.shrLoan rfl rfl hcurrent) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec]
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner
                    (.shrLoan rfl rfl hcurrent) (by
                      simp only [Value.shrLoan.sizeOf_spec]
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner
                    (.shrLoan rfl rfl hcurrent) (by
                      simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | lit hv hτ => simp at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | mutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | shrBorrow hv hτ hα₀ hinner => simp at hτ
            | deadShrBorrow hv hτ hα₀ hinner => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (SharedSubtypeMixed.transRule
                    hinner
                    (.shrLoan rfl rfl hcurrent))
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (SharedSubtypeMixed.transRule
                    hinner
                    (.shrLoan rfl rfl hcurrent))
            | fakeMutLoan hv hτ hα₀ hinner => simp at hτ
            | box hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | mutLoanRight hτ hinner => simp at hτ
            | adt hv hτ => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (SharedSubtypeMixed.transRule
                    hinner
                    (.shrLoan rfl rfl hcurrent))
            | cyclicMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
        | box hsource htarget hcurrent ihCurrent =>
            subst hε
            intro Γ hΓ hK hG h
            replace hcurrent := hcurrent.transport_pol hΓ (KillSub.of_le_dead hΓ hG.2) (.pm_sub hG.1)
            subst hsource
            subst htarget
            rename_i τ_inner τ'_inner
            have hstep : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) _ _ := SharedSubtypeMixed.box rfl rfl hcurrent
            cases h with
            | fnPtr hv hτ => cases hτ
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (.transRule hs hstep)
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (.transRule hs hstep)
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (.transRule hs hstep)
            | cyclicResBorrow hv ht => simp at ht
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowRight ht => simp at ht
            | var hv hτ hcontains => simp at hτ
            | box hv hτ hinner =>
                injection hτ
                subst_free
                rename_i v_inner τ_source
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .box rfl rfl
                  (ihv hwf hinner hcurrent (by
                    simp only [Value.box.sizeOf_spec]
                    omega))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner
                    (.box rfl rfl hcurrent) (by
                      simp only [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ v_inner
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner (.box rfl rfl hcurrent) (by
                    simp only [Value.fakeMutLoan.sizeOf_spec]
                    omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner (.box rfl rfl hcurrent) (by
                    simp only [Value.shrLoan.sizeOf_spec]
                    omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner (.box rfl rfl hcurrent) (by
                    simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                    omega))
            | lit hv hτ => simp at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | mutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | shrBorrow hv hτ hα₀ hinner => simp at hτ
            | deadShrBorrow hv hτ hα₀ hinner => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (SharedSubtypeMixed.transRule
                    hinner (.box rfl rfl hcurrent))
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (SharedSubtypeMixed.transRule
                    hinner (.box rfl rfl hcurrent))
            | fakeMutLoan hv hτ hα₀ hinner => simp at hτ
            | shrLoan hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | mutLoanRight hτ hinner => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | adt hv hτ => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (SharedSubtypeMixed.transRule
                    hinner (.box rfl rfl hcurrent))
            | cyclicMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
        | @tuple Γbase G₀ ε₀ src tgt τs τs' hsource htarget hlen hcomponents ihComponents =>
            subst hε
            intro Γ hΓ hK hG h
            replace hcomponents := fun i hi => (hcomponents i hi).transport_pol hΓ (KillSub.of_le_dead hΓ hG.2) (.pm_sub hG.1)
            subst hsource
            subst htarget
            have htuple : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) (.tuple τs) (.tuple τs') :=
              .tuple rfl rfl hlen hcomponents
            cases h with
            | fnPtr hv hτ => cases hτ
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (.transRule hs htuple)
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (.transRule hs htuple)
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (.transRule hs htuple)
            | cyclicResBorrow hv ht => simp at ht
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi htuple
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi htuple
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowRight ht => simp at ht
            | var hv hτ hcontains => simp at hτ
            | tuple hv hτ hlen₀ hcomponents₀ =>
                injection hτ
                subst_free
                rename_i vs τs₀
                exact .tuple rfl rfl (by omega) (fun i hi => by
                  have hi₀ : i < τs₀.length := by omega
                  exact ihv (Values.WellFormed.get hwf i hi)
                    (hcomponents₀ i hi) (hcomponents i hi₀)
                    (Value.getElem_size_lt vs i hi))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner
                    htuple (by
                      simp only [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ v_inner
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner htuple (by
                    simp only [Value.fakeMutLoan.sizeOf_spec]
                    omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner htuple (by
                    simp only [Value.shrLoan.sizeOf_spec]
                    omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner htuple (by
                    simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                    omega))
            | lit hv hτ => simp at hτ
            | mutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | shrBorrow hv hτ hα₀ hinner => simp at hτ
            | deadShrBorrow hv hτ hα₀ hinner => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (SharedSubtypeMixed.transRule
                    hinner htuple)
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (SharedSubtypeMixed.transRule
                    hinner htuple)
            | fakeMutLoan hv hτ hα₀ hinner => simp at hτ
            | shrLoan hv hτ hinner => simp at hτ
            | box hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | mutLoanRight hτ hinner => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | adt hv hτ => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (SharedSubtypeMixed.transRule
                    hinner htuple)
            | cyclicMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
        | @mutLoanDeadLeft Γbase G₀ ε₀ src tgt α_lft τ_source τ_target hsource htarget hdead hcurrent ihCurrent =>
            subst hε
            intro Γ hΓ hK hG h
            replace hdead := hΓ.lftDead hdead
            replace hcurrent := hcurrent.transport_pol hΓ (KillSub.of_le_dead hΓ hG.2) (.pm_sub hG.1)
            subst hsource
            subst htarget
            have houter : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) _ _ := SharedSubtypeMixed.mutLoanDeadLeft rfl rfl hdead hcurrent
            cases h with
            | fnPtr hv hτ => cases hτ
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (.transRule hs houter)
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (.transRule hs houter)
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (.transRule hs houter)
            | cyclicResBorrow hv ht => simp at ht
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi houter
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi houter
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowRight ht => simp at ht
            | var hv hτ hcontains => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (SharedSubtypeMixed.transRule
                    hinner houter)
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (SharedSubtypeMixed.transRule
                    hinner houter)
            | fakeMutLoan hv hτ hα₀ hinner =>
                injection hτ
                subst_free
                rename_i α₀ v_inner τ_source
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner hcurrent (by
                    simp only [Value.fakeMutLoan.sizeOf_spec]
                    omega))
            | mutLoanRight hτ hinner =>
                injection hτ
                subst_free
                rename_i α₀ τ_source
                cases α₀ with
                | none =>
                    rw [LftCtx.kill_none] at hinner
                    exact ihCurrent (by trivial) hΓ hK hG hinner
                | some α₀ =>
                    have hkill := BC.Ctx.Le.kill_self Γ (some α₀)
                    have hback := BC.Ctx.Le.kill_dead_reverse hdead
                    exact (ihCurrent (by trivial) (hΓ.trans hkill)
                      (hK.trans (LftCtx.killGhosts_le_kill Γ (some α₀)))
                      ⟨(LftCtx.ghosts_kill_sub _ _).trans hG.1, hG.2.kill_right _⟩ hinner).mono_read hD hback
                      (LftCtx.kill_dead_killGhosts_le hdead) (LftCtx.ghosts_kill_of_le subset_rfl hback)
                      (GhostsDropDead.of_sub (LftCtx.ghosts_kill_sub _ _))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner houter (by
                    simp only [Value.virtualMutLoan.sizeOf_spec]
                    omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ v_inner
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner houter (by
                    simp only [Value.fakeMutLoan.sizeOf_spec]
                    omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner houter (by
                    simp only [Value.shrLoan.sizeOf_spec]
                    omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner houter (by
                    simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                    omega))
            | lit hv hτ => simp at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | mutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | shrBorrow hv hτ hα₀ hinner => simp at hτ
            | deadShrBorrow hv hτ hα₀ hinner => simp at hτ
            | shrLoan hv hτ hinner => simp at hτ
            | box hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | adt hv hτ => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (SharedSubtypeMixed.transRule
                    hinner houter)
            | cyclicMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
        | @shrLoanLeft Γbase G₀ ε₀ src tgt α_lft τ_source τ_target hsource htarget hcurrent ihCurrent =>
            subst hε
            intro Γ hΓ hK hG h
            replace hcurrent := hcurrent.transport_pol hΓ (KillSub.of_le_dead hΓ hG.2) (.pm_sub hG.1)
            subst hsource
            subst htarget
            have houter : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) _ _ := SharedSubtypeMixed.shrLoanLeft (α := α_lft) rfl rfl hcurrent
            cases h with
            | fnPtr hv hτ => cases hτ
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (.transRule hs houter)
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (.transRule hs houter)
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (.transRule hs houter)
            | cyclicResBorrow hv ht => simp at ht
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi houter
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi houter
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowRight ht => simp at ht
            | var hv hτ hcontains => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (SharedSubtypeMixed.transRule
                    hinner
                    houter)
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (SharedSubtypeMixed.transRule
                    hinner
                    houter)
            | shrLoan hv hτ hinner =>
                injection hτ
                subst_free
                rename_i ℓ α₀ v_inner τ_source
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner hcurrent (by
                    simp only [Value.shrLoan.sizeOf_spec]
                    omega))
            | shrLoanRight hτ hinner =>
                injection hτ
                subst_free
                exact ihCurrent (by trivial) hΓ hK hG hinner
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner houter (by
                    simp only [Value.virtualMutLoan.sizeOf_spec]
                    omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ v_inner
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner houter (by
                    simp only [Value.fakeMutLoan.sizeOf_spec]
                    omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner houter (by
                    simp only [Value.shrLoan.sizeOf_spec]
                    omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner houter (by
                    simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                    omega))
            | lit hv hτ => simp at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | mutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | shrBorrow hv hτ hα₀ hinner => simp at hτ
            | deadShrBorrow hv hτ hα₀ hinner => simp at hτ
            | fakeMutLoan hv hτ hα₀ hinner => simp at hτ
            | box hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | mutLoanRight hτ hinner => simp at hτ
            | adt hv hτ => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (SharedSubtypeMixed.transRule
                    hinner
                    houter)
            | cyclicMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
        | adt hsource htarget hdB hlenα hlenτ hlft hargs hbc ihArgs =>
            subst hε
            intro Γ hΓ hK hG h
            replace hlft := fun i hi => (hlft i hi).mono hΓ
            replace hargs := fun i hi => (hargs i hi).transport_pol hΓ (KillSub.of_le_dead hΓ hG.2) (.pm_sub hG.1)
            replace hbc := fun j hj hne hg => (hbc j hj hne hg).mono hΓ
            subst hsource
            subst htarget
            have hstep : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) _ _ := SharedSubtypeMixed.adt rfl rfl hdB hlenα hlenτ hlft hargs hbc
            cases h with
            | fnPtr hv hτ => cases hτ
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (.transRule hs hstep)
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (.transRule hs hstep)
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (.transRule hs hstep)
            | cyclicResBorrow hv ht => simp at ht
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl
                  (ihv hwf.2.2.1 hi hstep (by
                    simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl
                  (ihv hwf.2.1 hi hstep (by
                    simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowRight ht => simp at ht
            | adt hv hτ hdV hlenαV hlenτV hcompat hm hfieldTypes hlen hfields =>
                /- Both the intermediate `τ` and the target `τ'` are folded ADTs.
                   The BC `SharedSubtype-Adt` step carries the pointwise
                   lifetime/type-argument premises (`hlenα`, `hlft`, `hlenτ`,
                   `hargs`), which `TypeDecl.fieldTypes_sharedSubtype` turns into a
                   BC shared subtyping between the field types at the two argument
                   tuples. Composing `SharedSubtype-Adt`'s own field premises
                   (`hfields`, at the intermediate arguments) with those field
                   steps through `ihv` (on the strictly smaller `vs[k]`) supplies
                   the field premises at the target arguments. -/
                injection hτ
                subst_free
                have hwfCur := SharedSubtypeVTP.wellFormed hD hwf
                  (.adt rfl rfl hdV hlenαV hlenτV hcompat hm rfl hlen hfields)
                have hcCur := SharedSubtypeVTP.closed hD hwf
                  (.adt rfl rfl hdV hlenαV hlenτV hcompat hm rfl hlen hfields)
                obtain rfl := hdB.unique hdV
                have hstep : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) _ _ := SharedSubtypeMixed.adt rfl rfl hdB hlenα hlenτ hlft hargs hbc
                have hwfTgt := (hstep.pkill.wellFormedL_iff hD hcCur).mp hwfCur
                obtain ⟨⟨_, hdCur, _, hlenTVcur⟩, hargsCur⟩ :=
                  BC.Value.WellFormedL.adt_iff.mp hwfCur
                obtain rfl := hdB.unique hdCur
                obtain ⟨⟨_, hdTgt, hlenLftTgt, hlenTVtgt⟩, hargsTgt⟩ :=
                  BC.Value.WellFormedL.adt_iff.mp hwfTgt
                obtain rfl := hdB.unique hdTgt
                have hcCur := SharedSubtypeVTP.closed hD hwf
                  (.adt rfl rfl hdV hlenαV hlenτV hcompat hm rfl hlen hfields)
                have hcTgt := (hstep.pkill.closed_iff hD).mp hcCur
                simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.Values.LC_iff,
                  List.forall_mem_map, BC.LftVar.LC_ofOpt, implies_true, true_and]
                  at hcCur hcTgt
                have hok : BC.SubstWfOk D _ Δ.toBC _ _ :=
                  ⟨hD, hlenTVcur, hlenTVtgt, hargsCur, hargsTgt, by
                    refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
                    simp only [List.getElem_map]
                    exact adtArgs_toShape hlenτ hargs j (by simpa using hj), hcCur, hcTgt⟩
                refine .adt rfl rfl hdB (by simpa using hlenLftTgt.symm) (hlenτV.trans hlenτ)
                  (fun j hj => (hcompat j hj).trans
                    (BC.Compat.ofShapeRec (hargsCur _ (List.getElem_mem (by omega)))
                      (hargsTgt _ (List.getElem_mem (by omega)))
                      (hcCur _ (List.getElem_mem (by omega)))
                      (hcTgt _ (List.getElem_mem (by omega)))
                      (adtArgs_toShape hlenτ hargs j (by omega))))
                  hm rfl (by
                    simp only [BC.TypeDecl.fieldTypes, List.length_map] at hlen ⊢
                    omega) (fun k hk hk' => ?_)
                have hkS := hlen ▸ hk
                refine ihv (Values.WellFormed.get hwf.2.1 k hk) (hfields k hk hkS)
                  (adtFields_pm hD hdB hok hlenα hlft hlenτ hargs (fun j hj hg => hbc j hj (by simp) hg) k hkS) ?_
                have hvlt := Values.getElem_sizeOf_lt _ k hk
                simp only [Value.adt.sizeOf_spec]
                omega
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner (.adt rfl rfl hdB hlenα hlenτ hlft hargs hbc) (by
                      simp only [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i a0 tsrc vinner
                change vinner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner (.adt rfl rfl hdB hlenα hlenτ hlft hargs hbc) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec]
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i l0 a0 vinner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner (.adt rfl rfl hdB hlenα hlenτ hlft hargs hbc) (by
                      simp only [Value.shrLoan.sizeOf_spec]
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner (.adt rfl rfl hdB hlenα hlenτ hlft hargs hbc) (by
                      simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | mutLoan hv ha0 hmem hinner =>
                subst hv
                exact .mutLoan rfl ha0 hmem
                  (SharedSubtypeMixed.transRule
                    hinner (.adt rfl rfl hdB hlenα hlenτ hlft hargs hbc))
            | virtualMutLoan hv ha0 hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl ha0 hmem
                  (SharedSubtypeMixed.transRule
                    hinner (.adt rfl rfl hdB hlenα hlenτ hlft hargs hbc))
            | var hv hτ hcontains => simp at hτ
            | lit hv hτ => simp at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | mutBorrow hv hτ ha0 hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ ha0 hpromise hinner => simp at hτ
            | shrBorrow hv hτ ha0 hinner => simp at hτ
            | deadShrBorrow hv hτ ha0 hinner => simp at hτ
            | fakeMutLoan hv hτ ha0 hinner => simp at hτ
            | shrLoan hv hτ hinner => simp at hτ
            | box hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | mutLoanRight hτ hinner => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (SharedSubtypeMixed.transRule
                    hinner (.adt rfl rfl hdB hlenα hlenτ hlft hargs hbc))
            | cyclicMutBorrow hv hτ ha0 hpromise hinner => simp at hτ
        | cons hsource htarget hlenτ hargs hlenυ hfields ihFields =>
            subst hε
            intro Γ hΓ hK hG h
            replace hfields := fun i hi => (hfields i hi).transport_pol hΓ (KillSub.of_le_dead hΓ hG.2) (.pm_sub hG.1)
            subst hsource
            subst htarget
            rename_i T m τs τs' υs υs'
            have hstep : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) _ _ := SharedSubtypeMixed.cons (T := T) (n := m)
              rfl rfl hlenτ hargs hlenυ hfields
            cases h with
            | fnPtr hv hτ => cases hτ
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (.transRule hs hstep)
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (.transRule hs hstep)
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (.transRule hs hstep)
            | cyclicResBorrow hv ht => simp at ht
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowRight ht => simp at ht
            | cons hv hτ hlenτV hcompat hlenv hfieldsv =>
                injection hτ
                subst_free
                refine .cons rfl rfl (hlenτV.trans hlenτ)
                  (fun j hj => (hcompat j hj).trans (hargs j (by omega)))
                  (by omega) (fun k hk => ?_)
                have hkμ := hlenv ▸ hk
                apply ihv (Values.WellFormed.get hwf.2.1 k hk)
                  (hfieldsv k hk) (hfields k hkμ)
                have hvlt := Values.getElem_sizeOf_lt _ k hk
                simp only [Value.adt.sizeOf_spec]
                omega
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner (.cons rfl rfl hlenτ hargs hlenυ hfields) (by
                      simp only [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i a0 tsrc vinner
                change vinner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner (.cons rfl rfl hlenτ hargs hlenυ hfields) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec]
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i l0 a0 vinner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner (.cons rfl rfl hlenτ hargs hlenυ hfields) (by
                      simp only [Value.shrLoan.sizeOf_spec]
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner (.cons rfl rfl hlenτ hargs hlenυ hfields) (by
                      simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | mutLoan hv ha0 hmem hinner =>
                subst hv
                exact .mutLoan rfl ha0 hmem
                  (SharedSubtypeMixed.transRule
                    hinner (.cons rfl rfl hlenτ hargs hlenυ hfields))
            | virtualMutLoan hv ha0 hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl ha0 hmem
                  (SharedSubtypeMixed.transRule
                    hinner (.cons rfl rfl hlenτ hargs hlenυ hfields))
            | var hv hτ hcontains => simp at hτ
            | lit hv hτ => simp at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | mutBorrow hv hτ ha0 hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ ha0 hpromise hinner => simp at hτ
            | shrBorrow hv hτ ha0 hinner => simp at hτ
            | deadShrBorrow hv hτ ha0 hinner => simp at hτ
            | fakeMutLoan hv hτ ha0 hinner => simp at hτ
            | shrLoan hv hτ hinner => simp at hτ
            | box hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | mutLoanRight hτ hinner => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | adt hv hτ => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (SharedSubtypeMixed.transRule
                    hinner (.cons rfl rfl hlenτ hargs hlenυ hfields))
            | cyclicMutBorrow hv hτ ha0 hpromise hinner => simp at hτ
        | consAdt hsource htarget hdB hlenα hlenτ hargs hnidx hfieldTypes hlenυ hfields ihFields =>
            subst hε
            intro Γ hΓ hK hG h
            replace hfields := fun i hi => (hfields i hi).transport_pol hΓ (KillSub.of_le_dead hΓ hG.2) (.pm_sub hG.1)
            subst hsource
            subst htarget
            have hstep : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) _ _ := SharedSubtypeMixed.consAdt rfl rfl hdB hlenα hlenτ hargs
              hnidx hfieldTypes hlenυ hfields
            cases h with
            | fnPtr hv hτ => cases hτ
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (.transRule hs hstep)
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (.transRule hs hstep)
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (.transRule hs hstep)
            | cyclicResBorrow hv ht => simp at ht
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowRight ht => simp at ht
            | cons hv hτ hlenτV hcompat hlenv hfieldsv =>
                /- Compose the field steps via `ihv` on strictly smaller values;
                   compose annotation compatibility separately. -/
                injection hτ
                subst_free
                refine .adt rfl rfl hdB hlenα (hlenτV.trans hlenτ)
                  (fun j hj => (hcompat j hj).trans (hargs j (by omega)))
                  hnidx rfl (by omega) (fun k hk hk' => ?_)
                refine ihv (Values.WellFormed.get hwf.2.1 k hk)
                  (hfieldsv k hk) (hfields k (by omega)) ?_
                have hvlt := Values.getElem_sizeOf_lt _ k hk
                simp only [Value.adt.sizeOf_spec]
                omega
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner (.consAdt rfl rfl hdB hlenα hlenτ hargs hnidx rfl hlenυ hfields) (by
                      simp only [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i a0 tsrc vinner
                change vinner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner (.consAdt rfl rfl hdB hlenα hlenτ hargs hnidx rfl hlenυ hfields) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec]
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i l0 a0 vinner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner (.consAdt rfl rfl hdB hlenα hlenτ hargs hnidx rfl hlenυ hfields) (by
                      simp only [Value.shrLoan.sizeOf_spec]
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner (.consAdt rfl rfl hdB hlenα hlenτ hargs hnidx rfl hlenυ hfields) (by
                      simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | mutLoan hv ha0 hmem hinner =>
                subst hv
                exact .mutLoan rfl ha0 hmem
                  (SharedSubtypeMixed.transRule
                    hinner (.consAdt rfl rfl hdB hlenα hlenτ hargs hnidx hfieldTypes hlenυ hfields))
            | virtualMutLoan hv ha0 hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl ha0 hmem
                  (SharedSubtypeMixed.transRule
                    hinner (.consAdt rfl rfl hdB hlenα hlenτ hargs hnidx hfieldTypes hlenυ hfields))
            | var hv hτ hcontains => simp at hτ
            | lit hv hτ => simp at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | mutBorrow hv hτ ha0 hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ ha0 hpromise hinner => simp at hτ
            | shrBorrow hv hτ ha0 hinner => simp at hτ
            | deadShrBorrow hv hτ ha0 hinner => simp at hτ
            | fakeMutLoan hv hτ ha0 hinner => simp at hτ
            | shrLoan hv hτ hinner => simp at hτ
            | box hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | mutLoanRight hτ hinner => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | adt hv hτ => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (SharedSubtypeMixed.transRule
                    hinner (.consAdt rfl rfl hdB hlenα hlenτ hargs hnidx hfieldTypes hlenυ hfields))
            | cyclicMutBorrow hv hτ ha0 hpromise hinner => simp at hτ
        | adtStruct hsource htarget hdB hlenα hone hlenτ hargs hfieldTypes hlenυ hfields ihFields =>
            subst hε
            intro Γ hΓ hK hG h
            replace hfields := fun i hi => (hfields i hi).transport_pol hΓ (KillSub.of_le_dead hΓ hG.2) (.pm_sub hG.1)
            subst hsource
            subst htarget
            have hstep : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) _ _ := SharedSubtypeMixed.adtStruct rfl rfl hdB hlenα hone hlenτ
              hargs hfieldTypes hlenυ hfields
            cases h with
            | fnPtr hv hτ => cases hτ
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (.transRule hs hstep)
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (.transRule hs hstep)
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (.transRule hs hstep)
            | cyclicResBorrow hv ht => simp at ht
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowRight ht => simp at ht
            | adt hv hτ hdV hlenαV hlenτV hcompatv hmv hfieldTypesv hlenv hfieldsv =>
                /- `SharedSubtype-Adt` carries its field premises `hfieldsv`
                   (`vs[k] ≤ˢ (fieldTypes m ᾱ' τ̄')[k]`), instantiated at the target
                   ADT's arguments. `Adt-Struct` forces a single constructor
                   (`hone`), so `m = 0` and those field types are exactly the
                   `Adt-Struct` field types read by `hfields` (`(fieldTypes 0 …)[k]
                   ≤ υs[k]`). Composing the two pointwise through `ihv` closes the
                   `SharedSubtype-Cons` field premises. -/
                injection hτ
                subst_free
                obtain rfl := hdB.unique hdV
                obtain rfl := Nat.lt_one_iff.mp (hone ▸ hmv)
                refine .cons rfl rfl (hlenτV.trans hlenτ)
                  (fun j hj => (hcompatv j hj).trans (hargs j (by omega)))
                  (by omega) (fun k hk => ?_)
                have hkf := hlenv ▸ hk
                refine ihv (Values.WellFormed.get hwf.2.1 k hk)
                  (hfieldsv k hk hkf) (hfields k hkf) ?_
                have hvlt := Values.getElem_sizeOf_lt _ k hk
                simp only [Value.adt.sizeOf_spec]
                omega
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner (.adtStruct rfl rfl hdB hlenα hone hlenτ hargs rfl hlenυ hfields) (by
                      simp only [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i a0 tsrc vinner
                change vinner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner (.adtStruct rfl rfl hdB hlenα hone hlenτ hargs rfl hlenυ hfields) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec]
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i l0 a0 vinner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner (.adtStruct rfl rfl hdB hlenα hone hlenτ hargs rfl hlenυ hfields) (by
                      simp only [Value.shrLoan.sizeOf_spec]
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner (.adtStruct rfl rfl hdB hlenα hone hlenτ hargs rfl hlenυ hfields) (by
                      simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | mutLoan hv ha0 hmem hinner =>
                subst hv
                exact .mutLoan rfl ha0 hmem
                  (SharedSubtypeMixed.transRule
                    hinner (.adtStruct rfl rfl hdB hlenα hone hlenτ hargs hfieldTypes hlenυ hfields))
            | virtualMutLoan hv ha0 hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl ha0 hmem
                  (SharedSubtypeMixed.transRule
                    hinner (.adtStruct rfl rfl hdB hlenα hone hlenτ hargs hfieldTypes hlenυ hfields))
            | var hv hτ hcontains => simp at hτ
            | lit hv hτ => simp at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | mutBorrow hv hτ ha0 hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ ha0 hpromise hinner => simp at hτ
            | shrBorrow hv hτ ha0 hinner => simp at hτ
            | deadShrBorrow hv hτ ha0 hinner => simp at hτ
            | fakeMutLoan hv hτ ha0 hinner => simp at hτ
            | shrLoan hv hτ hinner => simp at hτ
            | box hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | mutLoanRight hτ hinner => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | cons hv hτ hcompat hlen hfieldsv => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (SharedSubtypeMixed.transRule
                    hinner (.adtStruct rfl rfl hdB hlenα hone hlenτ hargs hfieldTypes hlenυ hfields))
            | cyclicMutBorrow hv hτ ha0 hpromise hinner => simp at hτ
  have key : ∀ N, ∀ {Γ_b Γ Γwf : LftCtx} {Αwf : BC.LftSet} {allowDead : Bool}
      {v : Value} {τ τ' : BC.Value},
      v.WellFormed D Δ Γwf Αwf allowDead →
      SharedSubtypeVTP Γ_b D Δ Γ v τ →
      SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) τ τ' →
      sizeOf v < N →
      SharedSubtypeVTP Γ_b D Δ Γ v τ' := by
    intro N
    induction N with
    | zero =>
        intro Γ_b Γ Γwf Αwf allowDead v τ τ' hwf h h' hv
        omega
    | succ N ihN =>
        intro Γ_b Γ Γwf Αwf allowDead v τ τ' hwf h h' hv
        exact keyInner
          (fun hwf₀ h₀ h₀' hlt => ihN hwf₀ h₀ h₀' (by omega)) hwf
          h' (BC.Ctx.Le.refl _) (BC.Ctx.Le.refl _) ⟨subset_rfl, GhostsDropDead.of_sub subset_rfl⟩ h
  exact key (sizeOf v + 1) hwf h h' (by omega)

/-- Shared subtyping from well-formed LLBCα values composes with BC shared
    subtyping. -/
theorem SharedSubtypeVTP.trans {Δ : TyVarCtx} {Γ_b Γ Γwf : LftCtx} {Αwf : BC.LftSet}
    {allowDead : Bool} {v : Value} {τ τ' : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γwf Αwf allowDead)
    (h : SharedSubtypeVTP Γ_b D Δ Γ v τ)
    (h' : BC.SharedSubtype D Δ.toBC Γ τ τ') :
    SharedSubtypeVTP Γ_b D Δ Γ v τ' :=
  h.transGhost hD hwf (.of_bc_pm h')

/-- A well-formed value admits its deterministic BC conversion as a shared view.

    Moved here (from `Typing/ToBC.lean`, now deleted) so that its folded-ADT case can
    use `SharedSubtypeVTP.trans`: a field value is shared-below its own `toBC`
    (`ih`), whose ordinary BC subtype to the declared field type (`Value.WellFormed`'s
    `HasType` clause, turned into a shared subtype by `BC.Subtype.toShared`) then
    composes to the `SharedSubtype-Adt` field premise `vs[k] ≤ˢ (fieldTypes m ᾱ τ̄)[k]`. -/
theorem Value.WellFormed.shared_toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (hD : D.WellFormed) (hwf : v.WellFormed D Δ Γ Α allowDead) :
    SharedSubtypeVT D Δ Γ v v.toBC := by
  have key : ∀ n, ∀ {Α : BC.LftSet} {v : Value}, v.WellFormed D Δ Γ Α allowDead →
      sizeOf v < n → SharedSubtypeVT D Δ Γ v v.toBC := by
    intro n
    induction n with
    | zero =>
        intro Α v hwf hsize
        omega
    | succ n ih =>
        intro Α v hwf hsize
        cases v with
        | fnPtr f τs τ_fn =>
            simpa only [Value.toBC] using hwf.fnPtr_selfView
        | lit q lv =>
            have hscalar : SharedSubtypeGhost D Δ Γ
                (.lit (.val lv.lit)) (.lit lv.toBC) := by
              obtain ⟨transparent, lit⟩ := lv
              cases transparent with
              | false => exact .literalValue rfl rfl
              | true => exact .refl rfl
            cases q with
            | none => exact .lit rfl (by simp only [Value.toBC]) hscalar
            | some tag =>
                obtain ⟨s, visible⟩ := tag
                cases visible with
                | false =>
                    exact .symbolicElim rfl (by simp only [Value.toBC]) (.lit rfl rfl hscalar)
                | true =>
                    exact .symbolicSubtype rfl (by simp only [Value.toBC]) (.lit rfl rfl hscalar)
        | ifThenElse s b v τ_i_0 τ =>
            have hinner := ih hwf.1 (by simp only [Value.ifThenElse.sizeOf_spec] at hsize; omega)
            cases b with
            | false =>
                exact .ifThenElseFalse rfl (by simp [Value.toBC]) hwf.2.2.2.1 hinner
            | true =>
                exact .ifThenElseTrue rfl (by simp [Value.toBC]) hinner hwf.2.2.2.1
        | var name v =>
            obtain ⟨τ, hlookup, _⟩ := hwf
            exact .var rfl (by simp only [Value.toBC]) ⟨τ, hlookup⟩
        | tuple vs =>
            exact .tuple (τs := vs.map Value.toBC)
              rfl (by simp only [Value.toBC])
              (by simp) (fun i hi => by
                simpa only [List.getElem_map] using
                  ih (Values.WellFormed.get hwf i hi)
                    (by
                      have hcomponent := Value.getElem_size_lt vs i hi
                      omega))
        | mutLoan vis ℓ α₀ α τ_f τs =>
            /- `toBC`'s visible-ML case keeps the BC mutable-loan wrapper, so the shared
               view is reflexive; `toBC`'s hidden-ML case drops it, and
               SharedSubtype-MutableLoan-Dead-Left bridges the gap using the
               deadness that well-formedness forces on a hidden loan. -/
            cases vis with
            | false =>
                exact .mutLoan rfl hwf.1 (latestFuture_mem τ_f τs)
                  (.mutLoanDeadLeft rfl (by simp only [Value.toBC])
                    (hwf.2.1 rfl)
                    (SharedSubtypeMixed.refl (Δ := Δ) rfl))
            | true =>
                exact .mutLoan rfl hwf.1 (latestFuture_mem τ_f τs)
                  (SharedSubtypeMixed.refl (Δ := Δ) (by simp only [Value.toBC]; rfl))
        | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
            exact .mutBorrow rfl (by simp only [Value.toBC])
              hwf.1 (hwf.2.2.1.toSharedRec hD hwf.2.2.2.2.toL)
              (ih hwf.2.2.2.1 (by simp_all; omega))
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
            obtain ⟨_, _, hwfP, _, hsub, hshr, _⟩ := hwf
            exact .deadMutBorrow rfl (by simp only [Value.toBC])
              (BC.LftLe.refl rfl) (hsub.toSharedRec hD hwfP.toL) hshr
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
            /- A cyclic mutable borrow is a dead borrow, so its shared view is
               its stored lifetime and stored types, bounded by its pins. -/
            obtain ⟨_, _, _, _, hwfP, _, hsub, hshr, _⟩ := hwf
            exact .cyclicMutBorrow rfl (by simp only [Value.toBC])
              (BC.LftLe.refl rfl) (hsub.toSharedRec hD hwfP.toL) hshr
        | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
            cases vis with
            | false =>
                exact .cyclicMutLoan rfl
                  (latestFuture_mem τ_f τs)
                  (.mutLoanDeadLeft rfl (by simp only [Value.toBC])
                    (hwf.1 rfl)
                    (SharedSubtypeMixed.refl (Δ := Δ) rfl))
            | true =>
                exact .cyclicMutLoan (β := α) rfl
                  (latestFuture_mem τ_f τs)
                  (SharedSubtypeMixed.refl (Δ := Δ)
                    (by simp only [Value.toBC]))
        | virtualMutLoan α₀ α v τ_f τs =>
            exact .virtualMutLoan rfl hwf.2.1
              (latestFuture_mem τ_f τs)
              (SharedSubtypeMixed.refl (Δ := Δ)
                (by simp only [Value.toBC]; rfl))
        | fakeMutLoan α v =>
            exact .fakeMutLoan rfl (by simp only [Value.toBC])
              (BC.LftLe.refl rfl)
              (ih hwf (by
                simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
                omega))
        | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
            have hsource := hwf
            obtain ⟨hα, hβ, hab, hc, hcp, hpf, hs, hh, hvis, hwp, hwf, hts⟩ := hwf
            have hview := ih hc (by
              simp only [Value.resLoan.sizeOf_spec] at hsize
              omega)
            have hwlatest : (latestFuture τ_f τs).WellFormedL D Δ.toBC := by
              rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with he | hm
              · rw [he]
                exact (hwf).toL
              · exact (hts _ hm).toL
            cases res with
            | true =>
                exact .resLoan rfl hα hβ (.refl rfl) hview
                  (latestFuture_mem τ_f τs) (.refl (by simp only [Value.toBC]))
            | false =>
                cases vis with
                | false =>
                    simpa only [Value.toBC] using
                      SharedSubtypeVT.resLoan_hidden_future hD hsource (hvis rfl)
                        (latestFuture_mem τ_f τs) (BC.SharedSubtype.refl rfl)
                | true =>
                    have hwlatestC : (latestFuture τ_f τs).Closed := by
                      rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with he | hm
                      · rw [he]
                        exact BC.Value.WellFormed.closed _ hwf
                      · exact BC.Value.WellFormed.closed _ (hts _ hm)
                    have hcf := BC.Compat.ofShapeRec hc.toBC hwlatest (hc.weak hD).toBC_closed
                      hwlatestC
                      (hcp.toShape.trans (hpf.toShape.trans hs.latestFuture_shape.symm))
                    exact .resLoan rfl hα hβ (.refl rfl) hview
                      (latestFuture_mem τ_f τs)
                      (.resLoanActivate rfl (by simp only [Value.toBC])
                        (hh rfl).1 hcp.symm hcf)
        | resBorrow res_b ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
            cases res_b with
            | false =>
                simpa only [Value.toBC] using SharedSubtypeVT.resBorrow_mutable_view hD hwf
            | true =>
                exact .resBorrow rfl hwf.1 hwf.2.1 (latestFuture_mem τ_p τs)
                  (hwf.2.2.2.2.2.2.1.toSharedRecPol hD hwf.2.2.2.2.2.2.2.2.1.toL)
                  (.refl (by simp only [Value.toBC]; rfl))
        | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
            cases vis with
            | true =>
                exact .cyclicResLoan rfl hwf.1 (latestFuture_mem τ_f τs)
                  (.refl (by simp only [Value.toBC]; rfl))
            | false =>
                exact .cyclicResLoan rfl hwf.1 (latestFuture_mem τ_f τs)
                  (.mutLoanDeadLeft rfl (by simp only [Value.toBC])
                    (hwf.2.1 rfl) (.refl rfl))
        | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
            exact .cyclicResBorrow rfl (by simp only [Value.toBC]) hwf.1
              (latestFuture_mem τ_p τs) (hwf.2.2.2.1.toSharedRecPol hD hwf.2.2.2.2.2.1.toL)
              (.refl rfl)
        | activatedResLoan α τ_p τ_c β τ_f v_l =>
            have hi := ih hwf.2.2.1 (by
              simp only [Value.activatedResLoan.sizeOf_spec] at hsize
              omega)
            exact .activatedResLoan rfl (by simp only [Value.toBC]) hwf.1
              (.refl rfl) (.refl rfl)
              (SharedSubtypeVTP.transGhost hD hwf.2.2.1 hi
                (hwf.2.2.2.toSharedRecPol hD hwf.2.2.1.toBC))
        | activatedResBorrow α τ_p β τ_f v_b =>
            have hi := ih hwf.2.1 (by
              simp only [Value.activatedResBorrow.sizeOf_spec] at hsize
              omega)
            exact .activatedResBorrow (α' := α) rfl (by simp only [Value.toBC])
              (SharedSubtypeVTP.transGhost hD hwf.2.1 hi
                (hwf.2.2.toSharedRecPol hD hwf.2.1.toBC))
        | shrLoan vis ℓ α v =>
            /- `toBC`'s visible-SL case keeps the BC shared-loan wrapper, so the
               shared view is `SharedSubtype-SharedLoan`; `toBC`'s hidden-SL case
               drops it, and `SharedSubtype-SharedLoan-Left`, which carries no
               side condition, bridges the gap. -/
            cases vis with
            | true =>
                exact .shrLoan (β := α) rfl (by simp only [Value.toBC])
                  (ih hwf.2 (by
                    simp only [Value.shrLoan.sizeOf_spec] at hsize
                    omega))
            | false =>
                exact .shrLoanLeft rfl
                  (by
                    simp only [Value.toBC]
                    exact ih hwf.2 (by
                      simp only [Value.shrLoan.sizeOf_spec] at hsize
                      omega))
        | shrBorrow ℓ α₀ τ₀ α τ =>
            exact .shrBorrow rfl (by simp only [Value.toBC]) hwf.1 hwf.2.1
        | deadShrBorrow α τ₀ τ =>
            exact .deadShrBorrow rfl (by simp only [Value.toBC])
              (BC.LftLe.refl rfl) hwf.2.2.1
        | box v =>
            exact .box rfl (by simp only [Value.toBC]) (ih hwf (by
              simp only [Value.box.sizeOf_spec] at hsize
              omega))
        | bot v τ =>
            exact .botBot rfl (by simp only [Value.toBC]) (BC.Compat.refl rfl)
        | adt T m cons αs τs vs =>
            obtain ⟨⟨T_d, hd, hshape, hlenα, _, hnlt, hfield_clause⟩, hvs, hwfa⟩ := hwf
            have hfields : ∀ k (hk : k < vs.length),
                SharedSubtypeVT D Δ Γ vs[k] vs[k].toBC := by
              intro k hk
              refine ih (Values.WellFormed.get hvs k hk) ?_
              have hcomponent := Values.getElem_sizeOf_lt vs k hk
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
            cases cons with
            | true =>
                refine .cons (μs := vs.map Value.toBC)
                  rfl (by simp only [Value.toBC]) rfl (fun _ _ => BC.Compat.refl rfl)
                  (by simp) (fun k hk => ?_)
                simpa only [List.getElem_map] using hfields k hk
            | false =>
                have hsome : ∃ lfts, αs = some lfts := by
                  cases αs with
                  | none => simp at hshape
                  | some lfts => exact ⟨lfts, rfl⟩
                obtain ⟨lfts, rfl⟩ := hsome
                simp only [Option.getD_some] at hfield_clause
                obtain ⟨hlen, _, hhas⟩ := hfield_clause _ rfl
                refine .adt rfl (by simp only [Value.toBC, coeLft_eq_map]) hd
                  (by simpa using hlenα lfts rfl) rfl (fun _ _ => BC.Compat.refl rfl)
                  hnlt rfl hlen (fun k hk hk' => ?_)
                /- `SharedSubtype-Adt`'s field premise `vs[k] ≤ˢ (fieldTypes m ᾱ τ̄)[k]`
                   follows by `SharedSubtypeVTP.transGhost`: `ih` gives
                   `vs[k] ≤ˢ vs[k].toBC`, and `Value.WellFormed`'s typing (`¬cons`) clause
                   gives `vs[k].toBC ≤ (fieldTypes m ᾱ τ̄)[k]` in `⊢_ghost`, which
                   `SubtypeMixed.toSharedRec` turns into a `⊢_ghost` shared step. -/
                have hwfk := Values.WellFormed.get hvs k hk
                exact SharedSubtypeVTP.transGhost hD hwfk (hfields k hk)
                  ((hhas trivial k hk hk').toSharedRecPol hD hwfk.toBC)
  exact key (sizeOf v + 1) hwf (Nat.lt_succ_self _)

end BorrowCheck.LLBCA

end
