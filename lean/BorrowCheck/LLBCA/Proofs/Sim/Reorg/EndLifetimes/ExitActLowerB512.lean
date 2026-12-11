module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitNRaise335
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActLower

/-!
# ActLOWER-B: re-choosing the stored types of an activated reserved BORROW in a fold field (round m512A)

`reports/bc3-wI-m510.md` hunt 3 (crate HG-X), `reports/bc3-wA-m512.md`. An activated reserved borrow
`ARB(a, τ_p, β, τ_f, c)` held in the field of a fold is BC-invisible (the fold's view is its header),
so its STORED types are not re-typed by BC's Reorg-Subtype: they may keep naming a lifetime the
view of a later fold hides (`'g` at HG-X), while the field's declared type (the BC image of the
ARB's position) has moved. **ActLOWER-B** (`Env.ActLowerBStep_m512A`, exit cascade kind 14; the exit
twin of the pass's SYNC-FB `Env.PassSyncFBAt_m484A` and of the walk's AR-RAISE): in the CURRENT
frame, the ARB's stored types are re-chosen as `(τ'_p, τ'_f)`, its content kept — LLBCα
Subtype-ActivatedReservedBorrow (the BC header subtyping, the content Refl, the content's re-check
against the new stored type `&β mut (τ'_f | τ'_p)`), the new field re-checked against the fold's
field type, (CF) at the written position. The node keeps its children (`Value.SameFold`), so the
cascade's position / cover / kit carries are those of a same-children node in a fold field
(kind 4's and kind 6's). Proof-side; no rule or invariant changes.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (round m512A): **ActLOWER-B** (exit cascade kind 14). In the named binding `i` of the
    CURRENT frame, the folded value `K` is read at `Q` along a folded spine; inside its field `k`,
    the activated reserved borrow `ARB(a, τ_p, β, τ_f, c)` at the loan spine `P` gets the stored
    types `(τ'_p, τ'_f)`, its content kept, by the LLBCα subtyping of the node at its index; the new
    node is well formed there and its stored types valid; the new field re-checks against `K`'s
    field type; and (CF) holds at the written position. -/
def Env.ActLowerBStep_m512A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (a β : Option Lifetime) (τ_p τ_f τ'_p τ'_f : BC.Ty) (c f' : Value),
    Ω.bindings[i]? = some (.named x, root) ∧ i < Ω.curFrame.bindings.length ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].LoanSpineAlong false P ∧
    Read vs[k] P (.activatedResBorrow a τ_p β τ_f c) ∧
    Write vs[k] P (.activatedResBorrow a τ'_p β τ'_f c) f' ∧
    (∀ Λ, Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) Λ
      (.activatedResBorrow a τ_p β τ_f c) (.activatedResBorrow a τ'_p β τ'_f c)) ∧
    (Value.activatedResBorrow a τ'_p β τ'_f c).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    τ'_p.ValidLifetimes (Env.hctx Γ Ω) ∧ τ'_f.ValidLifetimes (Env.hctx Γ Ω) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .field k :: P⟩ ∧
    Ω' = Ω.update i out

/-- The re-typed activated reserved borrow keeps its children. -/
theorem Value.childAt_arbStored_m512A (a β : Option Lifetime) (τ_p τ_f τ'_p τ'_f : BC.Ty)
    (c : Value) (e : PathElem) :
    (Value.activatedResBorrow a τ'_p β τ'_f c).childAt e =
      (Value.activatedResBorrow a τ_p β τ_f c).childAt e := by
  cases e with
  | deref | loan | bot | var | cycle | field | ifThenElse => rfl

/-- The re-typed activated reserved borrow keeps its visible and pin children. -/
theorem Value.arbStored_children_m512A (a β : Option Lifetime) (τ_p τ_f τ'_p τ'_f : BC.Ty)
    (c : Value) :
    (∀ e, (Value.activatedResBorrow a τ'_p β τ'_f c).visibleChildAt e =
      (Value.activatedResBorrow a τ_p β τ_f c).visibleChildAt e) ∧
    (∀ e, (Value.activatedResBorrow a τ'_p β τ'_f c).pinChildAt e =
      (Value.activatedResBorrow a τ_p β τ_f c).pinChildAt e) :=
  ⟨fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl,
    fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl⟩

private theorem actLowerB_vav_getElem {Γ : BC.LftCtx} :
    ∀ {vs : List Value}, Values.AllValidLifetimes Γ vs →
      ∀ k (hk : k < vs.length), vs[k].AllValidLifetimes Γ
  | [], _, k, hk => by simp at hk
  | _ :: _, h, 0, _ => h.1
  | _ :: _, h, k + 1, hk => actLowerB_vav_getElem h.2 k (by simpa using hk)

private theorem actLowerB_vav_set {Γ : BC.LftCtx} {w : Value} (hw : w.AllValidLifetimes Γ) :
    ∀ {vs : List Value}, Values.AllValidLifetimes Γ vs → ∀ k,
      Values.AllValidLifetimes Γ (vs.set k w)
  | [], _, _ => by simp [Values.AllValidLifetimes]
  | _ :: _, h, 0 => ⟨hw, h.2⟩
  | _ :: _, h, k + 1 => ⟨h.1, actLowerB_vav_set hw h.2 k⟩

/-- **One ActLOWER-B is a `Reorg-Subtype`** keeping the structural invariants and the BC view (as
    `Env.NestedRaiseStep_m334I.reorg`, with the leaf given). -/
theorem Env.ActLowerBStep_m512A.reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hcc : Ω.ClosedCycles)
    (h : Env.ActLowerBStep_m512A D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, β, τ_p, τ_f, τ'_p, τ'_f,
    c, f', hget, -, hQ, hrK, hwK, hwfK, hP, hrc, hwP, hleafSub, hleafWf, hvalp, hvalf, hre, -,
    rfl⟩ := h
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hHLf : vs[k].HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  have hsubf : ∀ Λ', Ω.loanSet ⊆ Λ' → Subtype D Δ Γh ΑK Λ' vs[k] f' := fun Λ' hΛ' =>
    Subtype.write_spine hD P hP (fun h _ => by cases h) hwff hrc hwP
      (hrf.loanSet_subset.trans hΛ') fun Λ'' _ => hleafSub Λ''
  have hwff' : f'.WellFormed D Δ Γh ΑK :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hleafWf
  have hfty : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Compat D f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
        BC.Subtype D Δ.toBC (Γh.killOpt ζ) ΑK f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d hT hk'
    obtain ⟨hcf, -⟩ := hfield T_d hT hk'
    exact ⟨.trans (BC.Compat.symm
      (Subtype.weak_compat (hsubf _ subset_rfl) hD (hwff.weak hD)).2) hcf, hre T_d hT hk'⟩
  obtain ⟨hwfK', -⟩ := Value.WellFormed.replaceFoldedField (Λ := Ω.loanSet) hwfK hk hfty
    hwff' hsubf
  have hto : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).toBC =
      (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).toBC := Value.toBC_wrapFoldedField k _
  have hs : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq hD Q hQ hrK hwK hto hwfRoot.to_allowDead (fun Λ' hΛ' =>
      (Value.WellFormed.replaceFoldedField (Λ := Λ') hwfK hk hfty hwff'
        fun Λ'' h => hsubf Λ'' (hΛ'.trans h)).2) _ subset_rfl
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs) hwfK'
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).AllValidLifetimes Γh :=
    halRoot.read hrK
  obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₅⟩ := halK
  have half : vs[k].AllValidLifetimes Γh := actLowerB_vav_getElem ha₅ k hk
  have half' : f'.AllValidLifetimes Γh := half.write hwP (by
    obtain ⟨h1, h2, h3, -, -⟩ := half.read hrc
    exact ⟨h1, h2, h3, hvalp, hvalf⟩)
  have halOut := halRoot.write hwK
    (show (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).AllValidLifetimes Γh from
      ⟨ha₁, ha₂, ha₃, ha₄, actLowerB_vav_set half' ha₅ k⟩)
  have hmbK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).MutBorrowLinked D Δ Γh Ω :=
    hwf.mutBorrowLinked_hctx_of_envRead (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
  have hsbK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).SharedBorrowLinked D Δ Γh Ω :=
    hwf.sharedBorrowLinked_hctx_of_envRead (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
  have hmbf : vs[k].MutBorrowLinked D Δ Γh Ω := hwf.mutBorrowLinked_hctx_of_envRead hrf
  have hsbf : vs[k].SharedBorrowLinked D Δ Γh Ω := hwf.sharedBorrowLinked_hctx_of_envRead hrf
  have hrcE : EnvRead Ω ⟨i, (Q ++ [.field k]) ++ P⟩ (.activatedResBorrow a τ_p β τ_f c) :=
    EnvRead.append hrf hrc
  have hmbf' : f'.MutBorrowLinked D Δ Γh Ω := hwP.mutBorrowLinked hmbf
    (Value.mutBorrowLinked_sameChildren (Value.childAt_arbStored_m512A a β τ_p τ_f τ'_p τ'_f c)
      (fun _ _ _ _ _ _ he => by cases he) (hwf.mutBorrowLinked_hctx_of_envRead hrcE))
  have hsbf' : f'.SharedBorrowLinked D Δ Γh Ω := hwP.sharedBorrowLinked hsbf
    (Value.sharedBorrowLinked_sameChildren (Value.childAt_arbStored_m512A a β τ_p τ_f τ'_p τ'_f c)
      (fun _ _ _ _ _ he => by cases he) (hwf.sharedBorrowLinked_hctx_of_envRead hrcE))
  have hmbK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).MutBorrowLinked
      D Δ Γh Ω := fun hr => by
    rcases Read.of_replaceFoldedField hk hr (fun _ _ _ _ _ _ _ _ _ h => by cases h) with
      ⟨Q', hQ'⟩ | ⟨R, hR⟩
    · exact hmbK hQ'
    · exact hmbf' hR
  have hsbK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).SharedBorrowLinked
      D Δ Γh Ω := fun hr => by
    rcases Read.of_replaceFoldedField hk hr (fun _ _ _ _ _ _ _ _ _ h => by cases h) with
      ⟨Q', hQ'⟩ | ⟨R, hR⟩
    · exact hsbK hQ'
    · exact hsbf' hR
  have hmbOut : out.MutBorrowLinked D Δ Γh Ω :=
    hwK.mutBorrowLinked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead) hmbK'
  have hsbOut : out.SharedBorrowLinked D Δ Γh Ω :=
    hwK.sharedBorrowLinked (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead) hsbK'
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs halOut hwfOut hmbOut hsbOut
    (Value.ACKept.of_anchors (hwK.anchors_of_anchors hrK
      (Value.anchors_setField hk (hwP.anchors_of_anchors hrc ⟨id, id⟩))))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hhw hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  exact ⟨Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv),
    hwf', hb.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed hacyc,
    hcc.update_subtype hl hs, Env.toBC_update_of_toBC hl (hwK.toBC_congr hrK hto),
    hb, hb.hidden_eq, hb.anchors_eq⟩

/-- **ActLOWER-B, retarget data** (a current-frame write: `Env.RetargetFacts.updateCur`). -/
theorem Env.RetargetFacts.actLowerBStep_m512A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.ActLowerBStep_m512A D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.RetargetFacts D Δ Γ Ω Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.anchors = Ω.anchors := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ :=
    h.reorg hwf hinv.hiddenWf hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, β, τ_p, τ_f, τ'_p, τ'_f,
    c, f', hget, hi, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, rfl⟩ := h
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hrAll : Read root (Q ++ .field k :: P) (.activatedResBorrow a τ_p β τ_f c) :=
    hrK.append (.fieldAdt rfl hget' rfl hrc)
  have hwAll : Write root (Q ++ .field k :: P) (.activatedResBorrow a τ'_p β τ'_f c) out :=
    Write.append hrK (.fieldAdt rfl hget' rfl rfl hwP) hwK
  have hto' : out.toBC = root.toBC := hwK.toBC_congr hrK (Value.toBC_wrapFoldedField k _)
  have hres : root.ResKept out := Write.resKept_of_kept hwAll hrAll fun r hr' => by
    simpa only [Value.resFalseLoans] using hr'
  exact ⟨hr, Env.RetargetFacts.updateCur hinv.hiddenWf hinv.outerRevealedCovered hget hi hb hh
    hto' hres, hto, ha⟩

/-- **ActLOWER-B keeps the FKS-free part of `sim_inv`.** -/
theorem Env.ActLowerBStep_m512A.simInvariantCore {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.ActLowerBStep_m512A D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantCore D Δ Γ Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨hr, hf, hto, ha⟩ := Env.RetargetFacts.actLowerBStep_m512A hinv h
  exact ⟨hr, hf.simInvariantCore hinv, hto, hf.hidden, ha⟩

end BorrowCheck.LLBCA

end
