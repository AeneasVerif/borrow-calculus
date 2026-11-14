module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.G19Descent
public import BorrowCheck.BC.Proofs.HR.RegularViews

/-!
# G19 (a) across typed nodes (round 34)

A subject below the written output may be reached through a **typed node**: a node whose BC view
does not show the child itself but a stored type the child is typed against (a folded ADT field,
`HasType (Γ.kill ζ) υ τf`; the content of a pinned mutable borrow, `HasType Γ v τ_c`; round 35:
the contents of the activated reserved pairs, an ARL's at the mutable loan of its future). Along the
child's regular subtyping into the stored type the subject's view either has a covariant view
`t ≤ α` in the stored type (`BC.Subtype.covView`), which the node's BC view shows
(`Value.TypedChild`) — then `t` is a covariant view of `v_out.toBC` below the hidden unprotected
`α₀`, impossible at the relaxed `End {γ}` (`ReorgEnd.CallPtrProv.covView_not_le_hidden`) — or it is
lost (`BC.Value.CovLost`). So the G19 (a) subjects reached through one typed node are reduced to
the lost views (`ReorgEnd.CallPtrProv.typedStep_lost`). Round 35 (Route F of Q-DR,
`reports/bc3-inv-qdr.md`, `reports/bc3-atk-qdr.md`): the views and borrow nodes are taken through
reserved-loan futures (`BC.Value.CovViewF`, `BC/Proofs/HR/FnptrViewsF.lean`), so
ReservedLoan-Dead-Right keeps the node, and the vacuity of a kept node uses
`ReorgEnd.CallPtrProv.covViewF_not_le_hidden`. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only: **`c` is a typed child of `y`** (round 34; round 35: views and nodes also through
    reserved-loan futures): `c` has the stored type `τ` in `Θ`, and every covariant view
    (`BC.Value.CovViewF`) and borrow node of `τ` is one of `y`'s BC view. -/
def Value.TypedChild (D : BC.DeclCtx) (Δ : TyVarCtx) (Θ : BC.LftCtx) (Α : BC.LftSet)
    (y c : Value) (τ : BC.Value) : Prop :=
  HasType D Δ Θ Α c τ ∧ (∀ {t : Option Lifetime}, BC.Value.CovViewF D τ t →
    BC.Value.CovViewF D y.toBC t) ∧ ∀ {t : Option Lifetime} {P C : BC.Value},
    BC.Value.CovNode D τ t P C → BC.Value.CovNode D y.toBC t P C

/-- The coercion of a list of optional lifetimes is the pointwise coercion. -/
private theorem coe_list_ofOpt_g19 (αs : List (Option Lifetime)) :
    (αs : List (Option BC.LftVar)) = αs.map BC.LftVar.ofOpt := by
  induction αs with
  | nil => rfl
  | cons a as ih =>
      show BC.LftVar.ofOpt a :: (as : List (Option BC.LftVar)) = _
      rw [ih]
      rfl

/-- A field of a folded value of a constructor without existential lifetime is a typed child,
    at its declared field type (the field typing of `Value.WellFormed`). -/
theorem Value.TypedChild.fold {Δ : TyVarCtx} {Θ : BC.LftCtx} {Α : BC.LftSet} {T : String}
    {T_d : BC.TypeDecl} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Value}
    {τs : List BC.Value} {υs : List Value} {ζ : Option Lifetime} {φ : Bool} {υ : Value}
    {τf : BC.Value} (hd : D.HasTypeDecl T T_d) (hex : T_d.ctorExists n = [])
    (hτf : τf ∈ T_d.fieldTypes n αs τs []) (hty : HasType D Δ Θ Α υ τf) :
    Value.TypedChild D Δ Θ Α (.adt T n false (some (αs, θ₀)) τs υs [] ζ φ) υ τf :=
  ⟨hty, fun ht => by
    simp only [Value.toBC]
    exact .adt (by rw [coe_list_ofOpt_g19]) hd hex hτf ht, fun hn => by
    simp only [Value.toBC]
    exact .adt (by rw [coe_list_ofOpt_g19]) hd hex hτf hn⟩

/-- The content of a pinned mutable borrow is a typed child, at the stored current. -/
theorem Value.TypedChild.pinnedMutBorrow {Δ : TyVarCtx} {Θ : BC.LftCtx} {ℓ : LoanId}
    {α₀ : Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Value} {v : Value}
    (hty : HasType D Δ Θ ∅ v τ_c) :
    Value.TypedChild D Δ Θ ∅ (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v) v τ_c :=
  ⟨hty, fun ht => by
    simp only [Value.toBC]
    exact .mutBorrowCurrent rfl ht, fun hn => by
    simp only [Value.toBC]
    exact .mutBorrowCurrent rfl hn⟩

/-- The contents of an activated reserved loan are a typed child, at the mutable loan of its
    future (`Value.WellFormed`'s `HasType Γ Α v_l (.mutLoan β τ_f)`): the loan's content is the
    reserved loan's **future** (`reports/bc3-atk-qdr.md` claim 4, `BC.Value.CovViewF.resLoanFuture`). -/
theorem Value.TypedChild.activatedResLoan {Δ : TyVarCtx} {Θ : BC.LftCtx} {Α : BC.LftSet}
    {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value} {v_l : Value}
    (hty : HasType D Δ Θ Α v_l (.mutLoan β τ_f)) :
    Value.TypedChild D Δ Θ Α (.activatedResLoan α τ_p τ_c β τ_f v_l) v_l (.mutLoan β τ_f) :=
  ⟨hty, fun ht => by
    simp only [Value.toBC]
    exact .resLoanFuture rfl ht.inv, fun hn => by
    simp only [Value.toBC]
    exact .resLoanFuture rfl hn.inv⟩

/-- The contents of an activated reserved borrow are a typed child, at the mutable borrow
    `&β mut (τ_f | τ_p)` (`Value.WellFormed`): its own node is the reserved borrow's node and its
    current the reserved borrow's promise. -/
theorem Value.TypedChild.activatedResBorrow {Δ : TyVarCtx} {Θ : BC.LftCtx} {Α : BC.LftSet}
    {α β : Option Lifetime} {τ_p τ_f : BC.Value} {v_b : Value}
    (hty : HasType D Δ Θ Α v_b (.mutBorrow β τ_f τ_p)) :
    Value.TypedChild D Δ Θ Α (.activatedResBorrow α τ_p β τ_f v_b) v_b (.mutBorrow β τ_f τ_p) :=
  ⟨hty, fun ht => by
    simp only [Value.toBC]
    rcases ht.inv with hb | ht
    · exact .resBorrow (by rw [hb])
    · exact .resBorrowPromise rfl ht, fun hn => by
    simp only [Value.toBC]
    rcases hn.inv with ⟨hb, rfl, rfl⟩ | hn
    · exact .resBorrow (by rw [hb])
    · exact .resBorrowPromise rfl hn⟩

/-- **A typed step keeps the subject's view or loses it** (round 34): a mutable borrow reached
    covariantly from a typed child of `y` has its view `α` below a covariant view (through
    futures) of `y`'s BC view, or lost along the child's typing (`BC.Subtype.covView`). -/
theorem Value.TypedChild.covRes {Δ : TyVarCtx} (hD : D.WellFormed) {Θ : BC.LftCtx}
    {Α : BC.LftSet} {y c : Value} {τ : BC.Value} (htc : Value.TypedChild D Δ Θ Α y c τ)
    {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
    {w : Value} (hsee : Value.CovSeeAt c S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    (∃ t, BC.Value.CovViewF D y.toBC t ∧ BC.LftLe Θ t α) ∨ BC.Value.CovLost D Δ.toBC Θ α := by
  rcases BC.Subtype.covView hD htc.1 hsee.subject_covView with ⟨t, ht, hl⟩ | hL
  · exact .inl ⟨t, htc.2.1 ht.toF, hl⟩
  · exact .inr hL

/-- **G19 (a) through one typed node** (round 34): at the relaxed `End {γ}`, a subject reached
    from `v_out` covariantly to a node `y`, then into a typed child of `y` (typed in a context
    `Θ` weaker than the phase context), then covariantly, with its initial lifetime hidden and
    unprotected in the phase and its view below it, has its view **lost** along the child's
    typing: a kept view would be a covariant view of `v_out.toBC` below `α₀`
    (`ReorgEnd.CallPtrProv.covView_not_le_hidden`). -/
theorem ReorgEnd.CallPtrProv.typedStep_lost {Δ : TyVarCtx} {Γ : BC.LftCtx} {γ : Lifetime}
    {Ω : Env} {π_d : Path} {v_out : Value} {τ'_out : BC.Value}
    (hp : ReorgEnd.CallPtrProv D Δ Γ γ Ω π_d v_out τ'_out) (hD : D.WellFormed)
    (hhw : Ω.hidden.toFinset ∩ ((Γ.freshBelow γ).killSet {γ}).lifetimes = ∅)
    {S₁ S₂ : PathElems} {y c : Value} {Θ : BC.LftCtx} {Α : BC.LftSet} {τ : BC.Value}
    (hy : Value.CovSeeAt v_out S₁ y) (htc : Value.TypedChild D Δ Θ Α y c τ)
    (hΘ : BC.Ctx.Le Θ (Env.hctx ((Γ.freshBelow γ).killSet {γ}) Ω))
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {w : Value}
    (hsee : Value.CovSeeAt c S₂ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hα₀ : α₀ ∈ Ω.hidden)
    (hprot : α₀ ∉ Env.prot ((Γ.freshBelow γ).killSet {γ}) Ω)
    (hle : BC.LftLe (Env.hctx ((Γ.freshBelow γ).killSet {γ}) Ω) α (some α₀)) :
    BC.Value.CovLost D Δ.toBC Θ α := by
  rcases htc.covRes hD hsee with ⟨t, ht, hl⟩ | hL
  · exact (hp.covViewF_not_le_hidden hD hhw (hy.covViewF ht) hα₀ hprot
      ((hΘ.lftLe hl).trans hle)).elim
  · exact hL

/-- **The subject's borrow node across a typed step** (round 34b): from a well-formed child view,
    the subject's node `&α mut (τ_p | toBC(w))` is kept as a node of `y`'s BC view, forgotten with
    its kill-step in `Θ` (`BC.Subtype.covNode`). -/
theorem Value.TypedChild.nodeRes {Δ : TyVarCtx} (hD : D.WellFormed) {Θ : BC.LftCtx}
    {Α : BC.LftSet} {y c : Value} {τ : BC.Value} (htc : Value.TypedChild D Δ Θ Α y c τ)
    (hwc : c.toBC.WellFormed D Δ.toBC) {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {w : Value}
    (hsee : Value.CovSeeAt c S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    BC.Value.NodeRes D Δ.toBC Θ y.toBC α τ_p w.toBC :=
  (BC.Subtype.covNode hD htc.1 hwc hsee.subject_covNode).map htc.2.2

/-- **G19 (a) through one typed node, with the kill-form** (round 34b): as
    `ReorgEnd.CallPtrProv.typedStep_lost`, tracking the subject's borrow node: a kept node is
    vacuous (its view is a covariant view of `v_out.toBC` below `α₀`), a node forgotten by a
    forgettable type (Subtype-Bot, RightForget, ReservedLoan-Activate) gives the subject's
    kill-form in the phase context (round 35: no escape remains). -/
theorem ReorgEnd.CallPtrProv.typedStep_killForm {Δ : TyVarCtx} {Γ : BC.LftCtx} {γ : Lifetime}
    {Ω : Env} {π_d : Path} {v_out : Value} {τ'_out : BC.Value}
    (hp : ReorgEnd.CallPtrProv D Δ Γ γ Ω π_d v_out τ'_out) (hD : D.WellFormed)
    (hhw : Ω.hidden.toFinset ∩ ((Γ.freshBelow γ).killSet {γ}).lifetimes = ∅)
    {S₁ S₂ : PathElems} {y c : Value} {Θ : BC.LftCtx} {Α : BC.LftSet} {τ : BC.Value}
    (hy : Value.CovSeeAt v_out S₁ y) (htc : Value.TypedChild D Δ Θ Α y c τ)
    (hwc : c.toBC.WellFormed D Δ.toBC)
    (hΘ : BC.Ctx.Le Θ (Env.hctx ((Γ.freshBelow γ).killSet {γ}) Ω))
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {w : Value}
    (hsee : Value.CovSeeAt c S₂ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hα₀ : α₀ ∈ Ω.hidden)
    (hprot : α₀ ∉ Env.prot ((Γ.freshBelow γ).killSet {γ}) Ω)
    (hle : BC.LftLe (Env.hctx ((Γ.freshBelow γ).killSet {γ}) Ω) α (some α₀)) :
    HasType D Δ ((Env.hctx ((Γ.freshBelow γ).killSet {γ}) Ω).kill α) ∅ w τ_p := by
  rcases htc.nodeRes hD hwc hsee with ⟨t, P', C', hn, hl, -, -⟩ | hk
  · exact (hp.covViewF_not_le_hidden hD hhw (hy.covViewF hn.covViewF) hα₀ hprot
      ((hΘ.lftLe hl).trans hle)).elim
  · exact BC.Subtype.mono (hΘ.kill α) hk


/-- Proof-only: **a descent through covariant reads and typed children** (round 34b): from `v`,
    a `Value.CovSeeAt` read, then, any number of times, a typed child (typed in a context below
    `Ξ`, with a well-formed BC view) followed by a `Value.CovSeeAt` read, reaching `m`. -/
inductive Value.TypedPath (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) : Value → Value → Prop
  | see {v m : Value} {S : PathElems} : Value.CovSeeAt v S m → Value.TypedPath D Δ Ξ v m
  | typed {v y c m : Value} {S : PathElems} {Θ : BC.LftCtx} {Α : BC.LftSet} {τ : BC.Value} :
      Value.CovSeeAt v S y → Value.TypedChild D Δ Θ Α y c τ → c.toBC.WellFormed D Δ.toBC →
      BC.Ctx.Le Θ Ξ → Value.TypedPath D Δ Ξ c m → Value.TypedPath D Δ Ξ v m

/-- Proof-only: **the fate of a borrow node `&g mut (P | C)` along a typed path, in `Ξ`**: a node
    of the source's BC view (view `t ≤ g`, current growing and promise shrinking in `kill(Ξ, g)`),
    or the kill-step in `kill(Ξ, g)`. -/
def Value.TypedRes (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (v : Value)
    (g : Option Lifetime) (P C : BC.Value) : Prop :=
  (∃ t P' C', BC.Value.CovNode D v.toBC t P' C' ∧ BC.LftLe Ξ t g ∧
      BC.Subtype D Δ.toBC (Ξ.kill g) ∅ C C' ∧ BC.Subtype D Δ.toBC (Ξ.kill g) ∅ P' P) ∨
    BC.Subtype D Δ.toBC (Ξ.kill g) ∅ C P

/-- **Borrow nodes along a typed path** (round 34b): each typed step is `BC.Subtype.covNode`,
    its relations transported to `Ξ` (`Ctx.Le`) and composed with the inner ones
    (`Ctx.Le.kill_le` along the views). -/
theorem Value.TypedPath.typedRes {Δ : TyVarCtx} (hD : D.WellFormed) {Ξ : BC.LftCtx}
    {v m : Value} (h : Value.TypedPath D Δ Ξ v m) {g : Option Lifetime} {P C : BC.Value}
    (hm : BC.Value.CovNode D m.toBC g P C) : Value.TypedRes D Δ Ξ v g P C := by
  induction h with
  | see hs => exact .inl ⟨g, P, C, hs.covNode hm, .refl rfl, .refl rfl, .refl rfl⟩
  | @typed v y c m S Θ Α τ hs htc hwc hΘ _ ih =>
      rcases ih hm with ⟨t, P₁, C₁, hn₁, hl₁, hc₁, hp₁⟩ | hk
      · have hk₁ : BC.Ctx.Le (Ξ.kill t) (Ξ.kill g) := BC.Ctx.Le.kill_le hl₁
        have hθ : BC.Ctx.Le (Θ.kill t) (Ξ.kill g) := (hΘ.kill t).trans hk₁
        rcases BC.Subtype.covNode hD htc.1 hwc hn₁ with ⟨t₂, P₂, C₂, hn₂, hl₂, hc₂, hp₂⟩ | hk₂
        · exact .inl ⟨t₂, P₂, C₂, hs.covNode (htc.2.2 hn₂), (hΘ.lftLe hl₂).trans hl₁,
            .transRule hc₁ (BC.Subtype.mono hθ hc₂), .transRule (BC.Subtype.mono hθ hp₂) hp₁⟩
        · exact .inr (.transRule hc₁ (.transRule (BC.Subtype.mono hθ hk₂) hp₁))
      · exact .inr hk

/-- **G19 (a) along a typed path** (round 34b): at the relaxed `End {γ}`, a subject reached from
    `v_out` along a `Value.TypedPath` in the phase context, with its initial lifetime hidden and
    unprotected in the phase and its view below it, has its kill-form in the phase context: a
    kept node is vacuous (`ReorgEnd.CallPtrProv.covViewF_not_le_hidden`); round 35: no escape
    remains. -/
theorem ReorgEnd.CallPtrProv.typedPath_killForm {Δ : TyVarCtx} {Γ : BC.LftCtx} {γ : Lifetime}
    {Ω : Env} {π_d : Path} {v_out : Value} {τ'_out : BC.Value}
    (hp : ReorgEnd.CallPtrProv D Δ Γ γ Ω π_d v_out τ'_out) (hD : D.WellFormed)
    (hhw : Ω.hidden.toFinset ∩ ((Γ.freshBelow γ).killSet {γ}).lifetimes = ∅)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {w : Value}
    (hpath : Value.TypedPath D Δ (Env.hctx ((Γ.freshBelow γ).killSet {γ}) Ω) v_out
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hα₀ : α₀ ∈ Ω.hidden)
    (hprot : α₀ ∉ Env.prot ((Γ.freshBelow γ).killSet {γ}) Ω)
    (hle : BC.LftLe (Env.hctx ((Γ.freshBelow γ).killSet {γ}) Ω) α (some α₀)) :
    HasType D Δ ((Env.hctx ((Γ.freshBelow γ).killSet {γ}) Ω).kill α) ∅ w τ_p := by
  have hsub : BC.Value.CovNode D (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC α τ_p w.toBC :=
    .mutBorrow (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt])
  rcases hpath.typedRes hD hsub with ⟨t, P', C', hn, hl, -, -⟩ | hk
  · exact (hp.covViewF_not_le_hidden hD hhw hn.covViewF hα₀ hprot (hl.trans hle)).elim
  · exact hk

end BorrowCheck.LLBCA

end
