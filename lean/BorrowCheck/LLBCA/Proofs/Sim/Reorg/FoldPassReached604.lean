module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassReached602
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassArlNone604
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassRLL604

/-!
# The ARL-none clause refined by DR-RUN-J at `Z = M` (round m604A)

`reports/bc3-wA-m604.md`, item (2). Round m602A's leftovers `Env.JAboveLeftR_m602A` /
`Env.JAboveLeftF_m602A` keep, besides the (Reached) clause, the ARL-NONE clause (a GOOD container
judges a node `N` above an activated reserved loan `V = ARL(α, τp, τc, none, τf, v)` whose view is
forgettable at the descended judged index but which is not LLBCα-forgettable at its own index).
Here that clause is refined by `Env.arlNoneDJA_m604A` / `Env.arlNoneDJF_m604A` (DR-RUN-J with ONE
level `V` and `Z = M`, a datum `Env.DrJNOn_m604A` refutes): when the subject lies in `V`'s content
along an `SLPathRX` path, what is left is `Env.ArlNoneLeft_m604A` — the congruent descent of the
content's typing to the subject stops, or every congruent decomposition reaching it has an image
`u_M` that is not forgettable at every index or lies at an UNSAFE path of `τf` (a mutable borrow's or
a reservation's current crossed); for a mutable-borrow image (index-free by the forgettability of
`V`'s view, `BC.Forgettable.arlImageMB_m604A`) only the unsafe path is left.

Proof-only; no rule, invariant or top-level statement changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-! ### No ReservedLoan-Left stop at a crossed reservation in any activated level -/

/-- Proof-only (round m604A): **the levels below `V` with no crossed-reservation ReservedLoan-Left
    stop at any activated level** — `Value.LevelsG_m602A` whose activated levels `X` (content `cX`,
    stored `σX`, index `Ι`) carry `¬ Env.RLLCrossed_m604A Ι cX σX` along their content path (to the
    subject, or to the next level). -/
inductive Value.LevelsGR_m604A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (Mv : Value) :
    BC.LftSet → Value → PathElems → Prop
  | actLeaf {Ι : BC.LftSet} {X cX : Value} {σX : BC.Ty} {PX : PathElems} {PX' : BC.PathElems} :
      X.actStored = some σX → X.childAt .loan = some cX → cX.SLPathRX_m585 PX PX' →
      Read cX PX Mv → ¬ Env.RLLCrossed_m604A D Δ Γh Ι cX σX PX' →
      Value.LevelsGR_m604A D Δ Γh Mv Ι X (.loan :: PX)
  | actNode {Ι : BC.LftSet} {X cX Y : Value} {σX : BC.Ty} {SY PY : PathElems}
      {SY' : BC.PathElems} :
      X.actStored = some σX → X.childAt .loan = some cX → cX.SLPathRX_m585 SY SY' →
      Read cX SY Y → ¬ Env.RLLCrossed_m604A D Δ Γh Ι cX σX SY' →
      Value.LevelsGR_m604A D Δ Γh Mv (Value.alphaAt Γh Ι cX SY) Y PY →
      Value.LevelsGR_m604A D Δ Γh Mv Ι X (.loan :: (SY ++ PY))
  | foldLeaf {Ι : BC.LftSet} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
      {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
      {f : Value} {Q : PathElems} :
      vs[k]? = some f → f.LoanSpineAlong false Q → Read f Q Mv →
      Value.LevelsGR_m604A D Δ Γh Mv Ι (.adt T n false (some (αs, θ)) τs vs ηs none φ)
        (.field k :: Q)
  | foldNode {Ι : BC.LftSet} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
      {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
      {f Y : Value} {P PY : PathElems} :
      vs[k]? = some f → f.LoanSpineAlong false P → Read f P Y →
      Value.LevelsGR_m604A D Δ Γh Mv (Value.alphaAt Γh Ι f P) Y PY →
      Value.LevelsGR_m604A D Δ Γh Mv Ι (.adt T n false (some (αs, θ)) τs vs ηs none φ)
        (.field k :: (P ++ PY))

/-- **With no guarded ACT-LIFT candidate, the levels below `V` have no crossed-reservation
    ReservedLoan-Left stop** (round m604A): by induction on the levels, each activated level `X`
    located at its absolute path `QX` (a folded spine: a prefix of the subject's pin path), its index
    `alphaAt ∅ root QX`; such a stop would be a candidate (`Env.rllCandG_m604A`). -/
theorem Value.LevelsG_m602A.noRLL_m604A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) {i : Nat} {x : String} {root : Value}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hnC : ¬ Env.PassActSlrCandG_m604A D Δ Γ₀ Ω) {Mv X : Value} {PX : PathElems}
    (hlev : Value.LevelsG_m602A D Mv X PX) :
    ∀ {QX : PathElems}, root.PinAlong (QX ++ PX) → Read root QX X →
      Value.LevelsGR_m604A D Δ (Env.hctx Γ₀ Ω) Mv
        (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root QX) X PX := by
  induction hlev with
  | @actLeaf X cX σX PX PX' hs hc hSX hrM =>
      intro QX hpa hrX
      have hQX : root.FoldedSpineAlong QX := Value.PinAlong.foldedSpine _ (Value.PinAlong.prefix hpa)
      exact .actLeaf hs hc hSX hrM fun hst =>
        hnC (Env.rllCandG_m604A hinv hcur hget hQX hrX hs hc hSX hst)
  | @actNode X cX Y σX SY PY SY' hs hc hSY hrY _ ih =>
      intro QX hpa hrX
      have hQX : root.FoldedSpineAlong QX := Value.PinAlong.foldedSpine _ (Value.PinAlong.prefix hpa)
      have hrY' : Read root (QX ++ .loan :: SY) Y := hrX.append (Read.cons_iff.mpr ⟨cX, hc, hrY⟩)
      have hpaY : root.PinAlong ((QX ++ .loan :: SY) ++ PY) := by simpa using hpa
      have hαY : Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root (QX ++ .loan :: SY) =
          Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root QX) cX SY := by
        rw [Value.alphaAt_append hrX]
        cases X with
        | activatedResBorrow =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            rfl
        | activatedResLoan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            rfl
        | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
          | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
          | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | tuple | variants | box | adt | bot | fnPtr
          | ifThenElse => simp [Value.actStored] at hs
      have hY := ih hpaY hrY'
      rw [hαY] at hY
      exact .actNode hs hc hSY hrY (fun hst =>
        hnC (Env.rllCandG_m604A hinv hcur hget hQX hrX hs hc hSY hst)) hY
  | foldLeaf _ _ _ hf hQ hrM =>
      intro QX _ _
      exact .foldLeaf hf hQ hrM
  | @foldNode T n αs θ τs vs ηs φ j k τj Pa hs rK τmp τmc f Y P PY _ _ _ hf hP hrY _ ih =>
      intro QX hpa hrX
      have hrY' : Read root (QX ++ .field k :: P) Y := hrX.append (.fieldAdt rfl hf rfl hrY)
      have hpaY : root.PinAlong ((QX ++ .field k :: P) ++ PY) := by simpa using hpa
      have hαY : Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root (QX ++ .field k :: P) =
          Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root QX) f P := by
        rw [Value.alphaAt_append hrX]
        simp only [Value.alphaAt, hf]
      have hY := ih hpaY hrY'
      rw [hαY] at hY
      exact .foldNode hf hP hrY hY

/-- Proof-only (round m604A): **what DR-RUN-J at `Z = M` through the ARL `V` leaves** (index `Ι` =
    `V`'s LLBCα index): for `V = ARL(α, τp, τc, none, τf, v)` (stored type `σV`) and the subject at an
    `SLPathRX` path `PX` of the content `v`:
    * the congruent descent of `v`'s typing against `σV` to the subject reaches it or stops
      (`BC.SubtypeTF.CongrPDescRes_m600A`, information), but NOT by Subtype-ReservedLoan-Left at a
      crossed reservation (`Env.RLLCrossed_m604A`: that is an ACT-LIFT candidate with a guarded
      rebuild, `Env.rllCandG_m604A`, a pass step `fold_pass_actSlrG_m604A`);
    * every congruent decomposition reaching the subject with a MUTABLE-BORROW image at `.loan :: P₀`
      has `P₀` UNSAFE in `τf` (no `BC.Ty.ReplXS_m604A` replacement by `⊥`: a mutable borrow's or a
      reservation's current crossed);
    * every congruent decomposition reaching the subject with an image forgettable at every index
      has `P₀` unsafe. -/
def Env.ArlNoneLeft_m604A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (Ι : BC.LftSet)
    (V : Value) (PV : PathElems) (Mv : Value) : Prop :=
  ∀ (α : Option Lifetime) (τp τc τf : BC.Ty) (v : Value) (σV : BC.Ty),
    V = .activatedResLoan α τp τc none τf v → V.actStored = some σV →
    ∀ (PX : PathElems) (PX' : BC.PathElems), PV = .loan :: PX → v.SLPathRX_m585 PX PX' →
      BC.SubtypeTF.CongrPDescRes_m600A D Δ.toBC Γh Ι v.toBC σV PX' Mv.toBC ∧
      ¬ Env.RLLCrossed_m604A D Δ Γh Ι v σV PX' ∧
      (∀ (P₀ : BC.PathElems) (r : Option Lifetime) (PM CM : BC.Ty) (Β : BC.LftSet),
        BC.CongrP_m595A D Δ.toBC Γh Ι v.toBC σV PX' (.loan :: P₀) Mv.toBC
          (.mutBorrow (BC.LftVar.ofOpt r) PM CM) Β →
        ¬ ∃ τ', BC.Ty.ReplXS_m604A τf P₀ (.mutBorrow (BC.LftVar.ofOpt r) PM CM)
          (.bot (.mutBorrow (BC.LftVar.ofOpt r) PM CM)) τ') ∧
      ∀ (P₀ : BC.PathElems) (u_M : BC.Ty) (Β : BC.LftSet),
        BC.CongrP_m595A D Δ.toBC Γh Ι v.toBC σV PX' (.loan :: P₀) Mv.toBC u_M Β →
        (∀ Α, BC.Forgettable D Δ.toBC Γh Α false u_M) →
        ¬ ∃ τ', BC.Ty.ReplXS_m604A τf P₀ u_M (.bot u_M) τ'

/-- Proof-only (round m604A): **the activated container's J-ABOVE leftover** — round m602A's
    `Env.JAboveLeftR_m602A` with the ARL-none clause refined by `Env.ArlNoneLeft_m604A`. -/
def Env.JAboveLeftR_m604A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (root : Value)
    (Q : PathElems) (c : Value) (τ_s : BC.Ty) (S : PathElems) (V : Value) (PV : PathElems)
    (Mv : Value) (a : Lifetime) : Prop :=
  (∃ (t : BC.Ty) (Α' : BC.LftSet), BC.SubtypeTF D Δ.toBC Γh Α' V.toBC t ∧
    BC.SubtypeTF.DescTgt_m186B D Δ.toBC τ_s t ∧ t.lifetimes ⊆ τ_s.lifetimes ∧
    BC.LftSet.ArlBound Γh (Value.alphaAt Γh ∅ root Q) τ_s Α' ∧
    Value.SrcFiltV_m584A Γh τ_s c S Α' ∧
    (∀ N' c', Write c S N' c' → BC.SubtypeTF D Δ.toBC Γh Α' N'.toBC t →
      BC.SubtypeTF D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q) c'.toBC τ_s) ∧
    ¬ BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' V.toBC t ∧
    Env.ReachedLeftG_m602A D Δ Γh (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) c S) V PV t Α' a
      Mv ∧
    (Value.LevelsG_m602A D Mv V PV →
      Value.LevelsGR_m604A D Δ Γh Mv (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) c S) V PV)) ∨
  ((∃ (R₁ R₂ : PathElems) (N : Value) (P₂ : BC.PathElems) (t : BC.Ty) (Α' : BC.LftSet),
    S = R₁ ++ R₂ ∧ c.LoanSpineAlong false R₁ ∧ Read c R₁ N ∧ N.SLPathFP R₂ P₂ ∧
    BC.PathElem.deref ∉ P₂ ∧ BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' N.toBC t ∧
    ((∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p) ∧
    (∀ N'' c'', Write c R₁ N'' c'' → BC.SubtypeTF D Δ.toBC Γh Α' N''.toBC t →
      BC.SubtypeTF D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q) c''.toBC τ_s) ∧
    (∃ Α'' : BC.LftSet, BC.Forgettable D Δ.toBC Γh Α'' false V.toBC) ∧
    ¬ Forgettable D Δ Γh (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) c S) false V ∧
    ∃ (α : Option Lifetime) (τp τc τf : BC.Ty) (v : Value),
      V = .activatedResLoan α τp τc none τf v) ∧
   Env.ArlNoneLeft_m604A D Δ Γh (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) c S) V PV Mv)

/-- Proof-only (round m604A): **the fold-field container's J-ABOVE leftover** — round m602A's
    `Env.JAboveLeftF_m602A` with the ARL-none clause refined by `Env.ArlNoneLeft_m604A`. -/
def Env.JAboveLeftF_m604A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (root : Value)
    (Q₀ : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (τs : List BC.Ty)
    (ηs : List Lifetime) (k : Nat) (f : Value) (S : PathElems) (V : Value) (PV : PathElems)
    (Mv : Value) (a : Lifetime) : Prop :=
  ∃ (T_d : BC.TypeDecl), D.HasTypeDecl T T_d ∧
    ∃ hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
    (∃ (t : BC.Ty) (Α' : BC.LftSet), BC.SubtypeTF D Δ.toBC Γh Α' V.toBC t ∧
      BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] t ∧
      t.lifetimes ⊆ (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes ∧
      BC.LftSet.ArlBound Γh (Value.alphaAt Γh ∅ root Q₀)
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Α' ∧
      Value.SrcFiltV_m584A Γh (T_d.fieldTypesExists n αs τs (ηs.map some))[k] f S Α' ∧
      (∀ N' f', Write f S N' f' → BC.SubtypeTF D Δ.toBC Γh Α' N'.toBC t →
        BC.SubtypeTF D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q₀) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
      ¬ BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' V.toBC t ∧
      Env.ReachedLeftG_m602A D Δ Γh (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) f S) V PV t Α'
        a Mv ∧
      (Value.LevelsG_m602A D Mv V PV →
        Value.LevelsGR_m604A D Δ Γh Mv (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) f S) V PV))
      ∨
    ((∃ (R₁ R₂ : PathElems) (N : Value) (P₂ : BC.PathElems) (t : BC.Ty) (Α' : BC.LftSet),
      S = R₁ ++ R₂ ∧ f.LoanSpineAlong false R₁ ∧ Read f R₁ N ∧ N.SLPathFP R₂ P₂ ∧
      BC.PathElem.deref ∉ P₂ ∧ BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' N.toBC t ∧
      ((∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p) ∧
      (∀ N'' f'', Write f R₁ N'' f'' → BC.SubtypeTF D Δ.toBC Γh Α' N''.toBC t →
        BC.SubtypeTF D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q₀) f''.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
      (∃ Α'' : BC.LftSet, BC.Forgettable D Δ.toBC Γh Α'' false V.toBC) ∧
      ¬ Forgettable D Δ Γh (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) f S) false V ∧
      ∃ (α : Option Lifetime) (τp τc τf : BC.Ty) (v : Value),
        V = .activatedResLoan α τp τc none τf v) ∧
     Env.ArlNoneLeft_m604A D Δ Γh (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) f S) V PV Mv)

/-- The subject read below an activated node's content. -/
theorem Read.content_m604A {root V v M : Value} {P PX : PathElems} (hr : Read root (P ++ .loan :: PX) M)
    (hrV : Read root P V) (hc : V.childAt .loan = some v) : Read v PX M := by
  obtain ⟨y, hy, hyr⟩ := hr.split
  cases Read.det hy hrV
  obtain ⟨c₁, hc₁, hcr⟩ := Read.cons_iff.mp hyr
  rw [hc] at hc₁
  cases hc₁
  exact hcr

/-- **The ARL-none clause's leftover at a `V` well formed at its index** (round m604A; the common
    core of both refinements): the descent information from the content's typing
    (`BC.SubtypeTF.congrPDesc_m600A`), the mutable-borrow image's index-freeness
    (`BC.Forgettable.arlImageMB_m604A`), and for any image forgettable at every index at a safe path
    the datum `hdat` (DR-RUN-J at `Z = M`), refuted. -/
theorem Env.arlNoneLeft_of_m604A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    (hD : D.WellFormed) {Ι : BC.LftSet} {ad : Bool} {V Mv : Value} {PV : PathElems}
    (hwfV : V.WellFormed D Δ Γh Ι ad)
    (hrMv : ∀ PX, PV = .loan :: PX → ∀ v, V.childAt .loan = some v → Read v PX Mv)
    (hfV : ∃ Α'' : BC.LftSet, BC.Forgettable D Δ.toBC Γh Α'' false V.toBC)
    (hnr : ∀ (v : Value) (σV : BC.Ty) (PX : PathElems) (PX' : BC.PathElems),
      V.actStored = some σV → V.childAt .loan = some v → v.SLPathRX_m585 PX PX' →
      ¬ Env.RLLCrossed_m604A D Δ Γh Ι v σV PX')
    (hno : ∀ (α : Option Lifetime) (τp τc τf : BC.Ty) (v : Value) (σV : BC.Ty),
      V = .activatedResLoan α τp τc none τf v → V.actStored = some σV →
      ∀ (PX : PathElems) (PX' : BC.PathElems), PV = .loan :: PX → v.SLPathRX_m585 PX PX' →
      ∀ (P₀ : BC.PathElems) (u_M : BC.Ty) (Β : BC.LftSet),
        BC.CongrP_m595A D Δ.toBC Γh Ι v.toBC σV PX' (.loan :: P₀) Mv.toBC u_M Β →
        (∀ Α, BC.Forgettable D Δ.toBC Γh Α false u_M) →
        ∀ τ', BC.Ty.ReplXS_m604A τf P₀ u_M (.bot u_M) τ' → False) :
    Env.ArlNoneLeft_m604A D Δ Γh Ι V PV Mv := by
  intro α τp τc τf v σV hV hsV PX PX' hPV hRX
  have hcV : V.childAt .loan = some v := by rw [hV]; rfl
  have hrM := hrMv PX hPV v hcV
  obtain ⟨-, -, hσwf, hty⟩ := Value.comp_facts_m571A hsV hcV hwfV
  have hwfc := Value.actStored_wellFormed hsV hcV hwfV
  have hcwf : v.toBC.WellFormed D Δ.toBC := (hwfc.weak hD).toBCWF
  refine ⟨BC.SubtypeTF.congrPDesc_m600A hD (v.toBC.size + 1) (σV.size + 1) (Nat.lt_succ_self _)
    (Nat.lt_succ_self _) (hRX.read_toBC hrM) hcwf (hty.toTransFree hD hcwf),
    hnr v σV PX PX' hsV hcV hRX, ?_,
    fun P₀ u_M Β hcp hfu ⟨τ', hsafe⟩ => hno α τp τc τf v σV hV hsV PX PX' hPV hRX P₀ u_M Β hcp hfu
      τ' hsafe⟩
  intro P₀ r PM CM Β hcp ⟨τ', hsafe⟩
  have hwV : V.toBC.WellFormed D Δ.toBC := (hwfV.weak hD).toBCWF
  subst hV
  simp only [Value.actStored, Option.some.injEq] at hsV
  subst hsV
  have hat := hcp.readT
  cases hat with
  | mutLoan hat' =>
      obtain ⟨Α'', hf''⟩ := hfV
      simp only [Value.toBC] at hwV hf''
      exact hno α τp τc τf v _ rfl rfl PX PX' hPV hRX P₀ _ Β hcp
        (BC.Forgettable.arlImageMB_m604A (α := α) (β := none) hD hwV hf'' hat') τ' hsafe

/-- **Refining the activated container's ARL-none clause** (round m604A): with no DR-RUN-JN datum on
    the subject's path, `Env.JAboveLeftR_m602A` is `Env.JAboveLeftR_m604A` (the datum of
    `Env.arlNoneDJA_m604A`, via `Env.DrJOn_m593B.toJN_m604A`, is refuted). -/
theorem Env.JAboveLeftR_m602A.refine_m604A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) {π_b : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    {Q S PV : PathElems} {u c V : Value} {τ_s : BC.Ty}
    (hπ : π_b.projs = Q ++ .loan :: (S ++ PV)) (hrK : Read root Q u)
    (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c)
    (hS : c.LoanSpineAlong false S) (hrV : Read c S V)
    (hJA : Env.JAboveLeftR_m602A D Δ (Env.hctx Γ₀ Ω) root Q c τ_s S V PV
      (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) a)
    (hnJ : ¬ Env.DrJNOn_m604A D Δ Γ₀ Ω root π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hcur : π_b.pos < Ω.curFrame.bindings.length) (hnC : ¬ Env.PassActSlrCandG_m604A D Δ Γ₀ Ω) :
    Env.JAboveLeftR_m604A D Δ (Env.hctx Γ₀ Ω) root Q c τ_s S V PV
      (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) a := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwfL : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hpQ : root.PinAlong Q := Value.PinAlong.prefix (B := .loan :: (S ++ PV)) (hπ ▸ hpa)
  have hwfu := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ hmem)
    (Value.PinAlong.foldedSpine Q hpQ)
  have hwfV := Value.WellFormed.read_at_spine hrV (Value.actStored_wellFormed hs hc hwfu)
    (Value.LoanSpineAlong.foldedSpine S hS)
  have hrAllV : Read root (Q ++ .loan :: S) V := hrK.append (Read.cons_iff.mpr ⟨c, hc, hrV⟩)
  have hQV : root.FoldedSpineAlong (Q ++ .loan :: S) := Value.PinAlong.foldedSpine _
    (Value.PinAlong.prefix (B := PV) (by rw [hπ] at hpa; simpa using hpa))
  have hαV : Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root (Q ++ .loan :: S) =
      Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q) c S := by
    rw [Value.alphaAt_append hrK]
    cases u with
    | activatedResBorrow =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        rfl
    | activatedResLoan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        rfl
    | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
      | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
      | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | tuple | variants | box | adt | bot | fnPtr
      | ifThenElse => simp [Value.actStored] at hs
  rcases hJA with ⟨t, Α', h1, h2, h3, h4, h5, h6, h7, h8⟩ | harl
  · refine .inl ⟨t, Α', h1, h2, h3, h4, h5, h6, h7, h8, fun hlev => ?_⟩
    have hY := hlev.noRLL_m604A hinv hcur hget hnC (QX := Q ++ .loan :: S)
      (by rw [hπ] at hpa; simpa using hpa) hrAllV
    rw [hαV] at hY
    exact hY
  refine .inr ⟨harl, ?_⟩
  obtain ⟨R₁, R₂, N, P₂, t, Α', hSR, hls₁, hrN, hsm, hnd, hj, hsh, hreb, hfV, -, -⟩ := harl
  refine Env.arlNoneLeft_of_m604A hD hwfV (fun PX hPV v hcV => ?_) hfV
    (fun v σV PX PX' hsV hcV hRX hrc => hnC (Env.rllCandG_m604A hinv hcur hget hQV hrAllV hsV hcV
      hRX (by rw [hαV]; exact hrc))) ?_
  · have hr := hrr
    have he : π_b.projs = (Q ++ .loan :: S) ++ .loan :: PX := by rw [hπ, hPV]; simp
    rw [he] at hr
    exact Read.content_m604A hr hrAllV hcV
  intro α τp τc τf v σV hV hsV PX PX' hPV hRX P₀ u_M Β hcp hfu τ' hsafe
  exact hnJ (Env.DrJOn_m593B.toJN_m604A (.inl ⟨Q, S, PV, u, c, V, τ_s, hπ, hrK, hs, hc, hS, hrV,
    Env.arlNoneDJA_m604A hinv hget hrr hpa hπ hrK hs hc hS hrV hSR hls₁ hrN hsm hnd hj hsh hreb hV
      hPV hRX hsV hcp hfu hsafe⟩))

/-- **Refining the fold-field container's ARL-none clause** (round m604A; the twin of
    `Env.JAboveLeftR_m602A.refine_m604A`, datum `Env.arlNoneDJF_m604A`). -/
theorem Env.JAboveLeftF_m602A.refine_m604A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) {π_b : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    {Q₀ S PV : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat} {f V : Value}
    (hπ : π_b.projs = Q₀ ++ .field k :: (S ++ PV))
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ)) τs vs ηs none φ)) (hf : vs[k]? = some f)
    (hS : f.LoanSpineAlong false S) (hrV : Read f S V)
    (hJF : Env.JAboveLeftF_m602A D Δ (Env.hctx Γ₀ Ω) root Q₀ T n αs τs ηs k f S V PV
      (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) a)
    (hnJ : ¬ Env.DrJNOn_m604A D Δ Γ₀ Ω root π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hcur : π_b.pos < Ω.curFrame.bindings.length) (hnC : ¬ Env.PassActSlrCandG_m604A D Δ Γ₀ Ω) :
    Env.JAboveLeftF_m604A D Δ (Env.hctx Γ₀ Ω) root Q₀ T n αs τs ηs k f S V PV
      (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) a := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwfL : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hpQ : root.PinAlong Q₀ := Value.PinAlong.prefix (B := .field k :: (S ++ PV)) (hπ ▸ hpa)
  have hwfK := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ hmem)
    (Value.PinAlong.foldedSpine Q₀ hpQ)
  obtain ⟨hkv, hfk⟩ := List.getElem?_eq_some_iff.mp hf
  obtain ⟨hwff, -⟩ := hwfK.foldedField hkv
  rw [hfk] at hwff
  have hwfV := Value.WellFormed.read_at_spine hrV hwff (Value.LoanSpineAlong.foldedSpine S hS)
  have hrAllV : Read root (Q₀ ++ .field k :: S) V := hrK.append (.fieldAdt rfl hf rfl hrV)
  have hQV : root.FoldedSpineAlong (Q₀ ++ .field k :: S) := Value.PinAlong.foldedSpine _
    (Value.PinAlong.prefix (B := PV) (by rw [hπ] at hpa; simpa using hpa))
  have hαV : Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root (Q₀ ++ .field k :: S) =
      Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) f S := by
    rw [Value.alphaAt_append hrK]
    simp only [Value.alphaAt, hf]
  obtain ⟨T_d, hT, hk', ⟨t, Α', h1, h2, h3, h4, h5, h6, h7, h8⟩ | harl⟩ := hJF
  · refine ⟨T_d, hT, hk', .inl ⟨t, Α', h1, h2, h3, h4, h5, h6, h7, h8, fun hlev => ?_⟩⟩
    have hY := hlev.noRLL_m604A hinv hcur hget hnC (QX := Q₀ ++ .field k :: S)
      (by rw [hπ] at hpa; simpa using hpa) hrAllV
    rw [hαV] at hY
    exact hY
  refine ⟨T_d, hT, hk', .inr ⟨harl, ?_⟩⟩
  obtain ⟨R₁, R₂, N, P₂, t, Α', hSR, hls₁, hrN, hsm, hnd, hj, hsh, hreb, hfV, -, -⟩ := harl
  refine Env.arlNoneLeft_of_m604A hD hwfV (fun PX hPV v hcV => ?_) hfV
    (fun v σV PX PX' hsV hcV hRX hrc => hnC (Env.rllCandG_m604A hinv hcur hget hQV hrAllV hsV hcV
      hRX (by rw [hαV]; exact hrc))) ?_
  · have hr := hrr
    have he : π_b.projs = (Q₀ ++ .field k :: S) ++ .loan :: PX := by rw [hπ, hPV]; simp
    rw [he] at hr
    exact Read.content_m604A hr hrAllV hcV
  intro α τp τc τf v σV hV hsV PX PX' hPV hRX P₀ u_M Β hcp hfu τ' hsafe
  exact hnJ (Env.DrJOn_m593B.toJN_m604A (.inr ⟨Q₀, S, PV, T, n, αs, θ, τs, vs, ηs, φ, k, f, V, hπ,
    hrK, hf, hS, hrV,
    Env.arlNoneDJF_m604A hinv hget hrr hpa hπ hrK hf hS hrV hT hk' hSR hls₁ hrN hsm hnd hj hsh
      hreb hV hPV hRX hsV hcp hfu hsafe⟩))

end BorrowCheck.LLBCA

end
