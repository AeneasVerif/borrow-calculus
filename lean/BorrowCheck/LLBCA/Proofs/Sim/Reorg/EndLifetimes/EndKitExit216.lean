module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLive
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.InsertBotBack

/-!
# The End kit across the live steps of the exit pass (round m216A)

`Env.ExitLiveStepCarryE_m115I` (the step contract of the End exit's pass) returns
`Env.EndKit_m196C D Δ Γ Ω → Env.EndKit_m196C D Δ Γ Ω'` since round m216A, so that the kit is read
from the rows `Env.SimKitOpen.bridge` / `fksVA` once, at the START of the exit pass
(`end_pins_exit_carry_of`), instead of at its end. `Env.exitLiveStepCarryE_all` proves the new
conclusion step kind by step kind with the lemmas below. A half of the kit that is not yet proved
across a step kind is a NAMED residue: it is read at that step's target from the rows
(`Env.SimInvariantPending.endKit_bridge_m200B`), inside the existing rows' use; no new row.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- A read in the content of a container read at `Q`. -/
theorem EnvRead.inContent_m216A {Ω : Env} {i : Nat} {root K c x : Value} {Q S : PathElems}
    {e₀ : PathElem} (hl : Ω.lookup i = some root) (hK : Read root Q K)
    (hc : K.childAt e₀ = some c) (h : EnvRead Ω ⟨i, Q ++ e₀ :: S⟩ x) : Read c S x := by
  cases h with
  | base hl' hr =>
      cases Option.some.inj (hl'.symm.trans hl)
      obtain ⟨m, hm, hmS⟩ := Read.split hr
      cases Read.det hm hK
      obtain ⟨c₁, hc₁, hS⟩ := Read.cons_iff.mp hmS
      rw [hc] at hc₁
      cases hc₁
      exact hS

/-- **A crossed borrow of a write in the content of a container** (`K`, typed: its BC view does not
    read its content) keeps its BC view, or lies in the content, above the written node. -/
theorem EnvWrite.crossedInContent_m216A {Ω Ω₁ : Env} {i : Nat} {root K new : Value}
    {Q P : PathElems} {e₀ : PathElem} (hw : EnvWrite Ω ⟨i, Q ++ e₀ :: P⟩ new Ω₁)
    (hl : Ω.lookup i = some root) (hK : Read root Q K) (hct : K.IsContentContainer)
    {q : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w₀ w : Value} {S : PathElems}
    (hq₁ : EnvRead Ω₁ q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (h₀ : EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀))
    (hπ : (⟨i, Q ++ e₀ :: P⟩ : Path) = q ++ (.deref :: S)) :
    w.toBC = w₀.toBC ∨ ∃ S', q = ⟨i, Q ++ e₀ :: S'⟩ ∧ P = S' ++ .deref :: S := by
  obtain ⟨p, Q'⟩ := q
  have hπp : i = p := congrArg Path.pos hπ
  have hπ' : Q ++ e₀ :: P = Q' ++ .deref :: S := congrArg Path.projs hπ
  subst hπp
  by_cases hkept : ∃ w₁, EnvRead Ω ⟨i, Q'⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₁) ∧ w.toBC = w₁.toBC
  · obtain ⟨w₁, h₁, he⟩ := hkept
    cases EnvRead.det h₀ h₁
    exact .inl he
  · rcases EnvWrite.mutBorrow_notKept_cases hw hl rfl hK hct hq₁ hkept with
      ⟨S'', hq, -⟩ | ⟨-, -, S₀, S', -, -, hqS⟩
    · exfalso
      have h1 : Q' = (Q ++ e₀ :: P) ++ S'' := congrArg Path.projs hq
      have h2 := congrArg List.length h1
      have h3 := congrArg List.length hπ'
      simp only [List.length_append, List.length_cons] at h2 h3
      omega
    · change Q' = Q ++ e₀ :: S' at hqS
      subst hqS
      refine .inr ⟨S', rfl, ?_⟩
      simpa using hπ'

/-- **The End kit across the terminal `⊥`-WRAP** (`Env.ExitWrapStep`). Landing and promise:
    proved (`Env.landingOuter_botWrap_m196C`). Kill-step half (KS-a, KS-b): proved
    (`Env.endKS_wrapBack_m216A` on `EnvWrite.insertBot_back`): a crossed borrow above the content
    container keeps its BC view (`EnvWrite.crossedInContent_m216A`), inside it the field arm crosses
    no mutable borrow (F-N) and the activated arm in an outer frame records the kept form
    (`Env.ActCrossKeptT_m131A.transfer_m213A`). F‴ₕ: proved for the field arm and for an activated
    arm in an outer frame; **residue** for an activated arm in the current frame (no crossing clause
    there; read at the target from row `fksVA`, `hinv'.endKit_bridge_m200B`). -/
theorem Env.EndKit_m196C.exitWrap_m216A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hk : Env.EndKit_m196C D Δ Γ Ω) (hcore : Env.SimInvariantCore D Δ Γ Ω)
    (hpre : Env.EndPinPremises D Δ Γ Ω) (hw : Env.ExitWrapStep D Δ Γ Ω Ω')
    (hinv' : Env.SimInvariantPending D Δ Γ Ω') : Env.EndKit_m196C D Δ Γ Ω' := by
  obtain ⟨-, -, -, -, -, hhid, hanc, -, -, -⟩ := hw.facts hcore hpre
  have hanc' : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := fun p => by rw [hanc]
  have hV := hcore.visNS_m216A
  /- the write and the crossing facts of either arm -/
  obtain ⟨i, root, out, Q, K, K', e₀, P, c, c', old, τ_b, hl, hK, hwKr, hct, hc, hc', hrc, hwK₁,
      rfl, hcr⟩ : ∃ (i : Nat) (root out : Value) (Q : PathElems) (K K' : Value) (e₀ : PathElem)
      (P : PathElems) (c c' old : Value) (τ_b : BC.Ty),
      Ω.lookup i = some root ∧ Read root Q K ∧ Write root Q K' out ∧ K.IsContentContainer ∧
      K.childAt e₀ = some c ∧ K'.childAt e₀ = some c' ∧ Read c P old ∧
      Write K (e₀ :: P) (.bot (some old) τ_b) K' ∧ Ω' = Ω.update i out ∧
      ((∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
          (τ_p_0 τ_p : BC.Ty) (w : Value), P = P₁ ++ .deref :: P₂ →
          ¬ Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) ∨
        (Ω.curFrame.bindings.length ≤ i →
          Env.ActCrossKeptT_m131A D Δ (Env.hctx Γ Ω) (fun _ _ => True) c c' P)) := by
    rcases hw with ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, -, hrK, hwK, hs, hc, -, -,
        hrc, hwP, -, -, -, -, -, -, -, -, -, hkept, rfl⟩ |
      ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, -, hrK,
        hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, -, hnc, rfl⟩
    · obtain ⟨hctK, -⟩ := Value.actStored_contentContainer hs c'
      have hc' : (u.actSet c').childAt .loan = some c' := by
        cases u with
        | activatedResBorrow => simp [Value.actSet, Value.childAt]
        | activatedResLoan => simp [Value.actSet, Value.childAt]
        | _ => simp [Value.actStored] at hs
      obtain ⟨-, -, -, hwu, -⟩ := Env.ActWrapStep.readWrite hrK hwK hs hc hrc hwP
      exact ⟨i, root, out, Q, u, u.actSet c', .loan, P, c, c', n, τ_b,
        by simp [Env.lookup, hget], hrK, hwK, hctK, hc, hc', hrc, hwu, rfl, .inr hkept⟩
    · have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
      exact ⟨i, root, out, Q, .adt T n false (some (αs, θ₀)) τs vs ηs ζ φ,
        .adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ, .field k, P, vs[k], f', c, τ_b,
        by simp [Env.lookup, hget], hrK, hwK, by simp [Value.IsContentContainer],
        by simp [Value.childAt, hk], by simp [Value.childAt, hk], hrc,
        .fieldAdt rfl hget' rfl rfl hwP, rfl,
        .inl fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hP => hnc P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hP⟩
  have hl₁ : (Ω.update i out).lookup i = some out := Env.lookup_update_self hl
  have hK' : Read out Q K' := Write.readback hwKr
  have hrAll : Read root (Q ++ e₀ :: P) old := hK.append (Read.cons_iff.mpr ⟨c, hc, hrc⟩)
  have hr : EnvRead Ω ⟨i, Q ++ e₀ :: P⟩ old := .base hl hrAll
  have hww : EnvWrite Ω ⟨i, Q ++ e₀ :: P⟩ (.bot (some old) τ_b) (Ω.update i out) :=
    .base hl (Write.append hK hwK₁ hwKr) rfl
  have hland := Env.landingOuter_botWrap_m196C hk.loansLandedOuter hk.promiseLandedOuter hr hww
    (fun a => by rw [hhid]) hanc'
  /- the crossing transfer, in a class of borrows where the activated arm's clause applies -/
  have hcross : ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₀ w : Value)
      (S : PathElems), EnvRead (Ω.update i out) q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
      ⟨i, Q ++ e₀ :: P⟩ = q ++ (.deref :: S) →
      ((∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
          (τ_p_0 τ_p : BC.Ty) (w : Value), P = P₁ ++ .deref :: P₂ →
          ¬ Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) ∨
        Env.ActCrossKeptT_m131A D Δ (Env.hctx Γ Ω) (fun _ _ => True) c c' P) →
      ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
        HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p := by
    intro q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ hcl b ht
    rcases hww.crossedInContent_m216A hl hK hct hq h₀ hπ with he | ⟨S', rfl, hP⟩
    · unfold HasType at ht ⊢
      rw [he]
      exact ht
    · have hr₀ : Read c S' (.mutBorrow ℓ α₀ (some a) τ0 τp w₀) :=
        EnvRead.inContent_m216A hl hK hc h₀
      have hr₁ : Read c' S' (.mutBorrow ℓ α₀ (some a) τ0 τp w) :=
        EnvRead.inContent_m216A hl₁ hK' hc' hq
      rcases hcl with hnc | hkt
      · exact absurd hr₀ (hnc S' S ℓ α₀ (some a) τ0 τp w₀ hP)
      · exact hkt.transfer_m213A hP hr₀ hr₁ b ht
  have hpos : ∀ (q : Path) (S : PathElems), (⟨i, Q ++ e₀ :: P⟩ : Path) = q ++ (.deref :: S) →
      q.pos = i := fun q S h => (congrArg Path.pos h).symm
  have hs := Env.endKS_wrapBack_m216A hk.simKitKS hk.fksViewHidUnprot hV hww hhid hanc'
    (fun q ℓ α₀ α τ0 τp w' hq => (Call.EnvWrite.insertBot_back hr hww hq).imp
      (fun ⟨T', h1, h2, h3, _⟩ => ⟨T', h1, h2, h3⟩) id)
    (fun q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ _ ⟨ho, _⟩ => hcross q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ
      (hcr.imp id fun h => h (by
        unfold Env.OutsideCurFrame at ho
        rw [hpos q S hπ] at ho
        exact ho)))
  refine ⟨hland.1, hland.2, hs.1, ?_⟩
  by_cases hfr : Ω.curFrame.bindings.length ≤ i
  · exact hs.2 fun q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ _ _ =>
      hcross q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ (hcr.imp id fun h => h hfr)
  · rcases hcr with hnc | -
    · exact hs.2 fun q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ _ _ =>
        hcross q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ (.inl hnc)
    · /- residue: an activated WRAP in the current frame has no crossing clause -/
      exact hinv'.endKit_bridge_m200B.fksViewHidUnprot

/-- The End kit read from the rows `Env.SimKitOpen.bridge` / `fksVA` at a state of the FKS-free part
    of `sim_inv` (the residue of the step kinds below; the twin of
    `Env.SimInvariantPending.endKit_bridge_m200B` at a state of the cascade). -/
theorem Env.SimInvariantCore.endKitBridge_m216A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimInvariantCore D Δ Γ Ω) : Env.EndKit_m196C D Δ Γ Ω :=
  ⟨by simpa only [Env.consAnonList_nil] using h.core.loansLandedOuterTODO,
    by simpa only [Env.consAnonList_nil] using h.core.promiseLandedOuterTODO,
    h.core.killStepFieldsTODO,
    by simpa only [Env.consAnonList_nil] using h.core.fksViewHidUnprotTODO⟩

/-- **The kill-step half across a rewrite of one node in a container's content** (the cascade:
    LOWER, NORM, ActLOWER, DEMOTE in a folded value's field, ActNORM in an activated node's
    content): a node with the same fold data, no live mutable borrow, written at `P` below the
    container `K` read at `Q`. KS-a / KS-b from the crossing transfer in an outer frame
    (`hclKS`); F‴ₕ given the crossing transfer in any frame (the hypothesis of the second
    conjunct). -/
theorem Env.endKS_inContent_m216A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {root out K K' c c' old new : Value} {Q P : PathElems} {e₀ : PathElem}
    (hks : Env.SimKitKS D Δ Γ [] Ω) (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hV : Env.VisNS_m216A Γ Ω) (hl : Ω.lookup i = some root) (hK : Read root Q K)
    (hwK : Write root Q K' out) (hct : K.IsContentContainer) (hc : K.childAt e₀ = some c)
    (hc' : K'.childAt e₀ = some c') (hrc : Read c P old) (hwK₁ : Write K (e₀ :: P) new K')
    (hs : old.SameFold new) (hhid : (Ω.update i out).hidden = Ω.hidden)
    (hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors)
    (hnew : ∀ ℓ α₀ a τ_p_0 τ_p w, new ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)
    (hclKS : Ω.curFrame.bindings.length ≤ i →
      ∀ (S' S : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₀ w : Value),
        P = S' ++ .deref :: S → Read c S' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
        Read c' S' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → Write w₀ S new w →
        ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
          HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p) :
    Env.SimKitKS D Δ Γ [] (Ω.update i out) ∧
      ((∀ (S' S : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₀ w : Value),
        P = S' ++ .deref :: S → Read c S' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
        Read c' S' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → Write w₀ S new w →
        ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
          HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p) →
        Env.FksViewHidUnprot_m112D D Δ Γ (Ω.update i out)) := by
  have hl₁ : (Ω.update i out).lookup i = some out := Env.lookup_update_self hl
  have hK' : Read out Q K' := Write.readback hwK
  have hr : EnvRead Ω ⟨i, Q ++ e₀ :: P⟩ old :=
    .base hl (hK.append (Read.cons_iff.mpr ⟨c, hc, hrc⟩))
  have hw : EnvWrite Ω ⟨i, Q ++ e₀ :: P⟩ new (Ω.update i out) :=
    .base hl (Write.append hK hwK₁ hwK) rfl
  /- a crossed borrow keeps its BC view or is in the content, where the clause applies -/
  have hcross : ∀ (G : Prop), (G → ∀ (S' S : PathElems) (ℓ : LoanId) (α₀ a : Lifetime)
        (τ_p_0 τ_p : BC.Ty) (w₀ w : Value),
        P = S' ++ .deref :: S → Read c S' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
        Read c' S' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → Write w₀ S new w →
        ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
          HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p) →
      ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₀ w : Value)
        (S : PathElems), EnvRead (Ω.update i out) q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
        EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
        ⟨i, Q ++ e₀ :: P⟩ = q ++ (.deref :: S) → Write w₀ S new w → (q.pos = i → G) →
        ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
          HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p := by
    intro G hcl q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ hW hG b ht
    rcases hw.crossedInContent_m216A hl hK hct hq h₀ hπ with he | ⟨S', rfl, hP⟩
    · unfold HasType at ht ⊢
      rw [he]
      exact ht
    · exact hcl (hG rfl) S' S ℓ α₀ a τ0 τp w₀ w hP (EnvRead.inContent_m216A hl hK hc h₀)
        (EnvRead.inContent_m216A hl₁ hK' hc' hq) hW b ht
  have hss := Env.endKS_sameFold_m216A hks hfv hV hr hw hs hhid hanc hnew
    fun q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ hW ⟨ho, _⟩ =>
      hcross _ hclKS q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ hW fun hp => by
        unfold Env.OutsideCurFrame at ho
        rw [hp] at ho
        exact ho
  exact ⟨hss.1, fun hF => hss.2 fun q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ hW _ =>
    hcross True (fun _ => hF) q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ hW fun _ => trivial⟩

/-- **The End kit across one step of the live cascade.** Per step kind (round m216A):
    - DEMOTE: KS-a, KS-b and F‴ₕ proved (the relation's crossing transfer holds in every context
      and frame);
    - NORM (outer: no crossing in the field), ActNORM (outer: the kept form), ActLOWER (outer: the
      transfer in every context): KS-a, KS-b proved; F‴ₕ **residue** (no crossing clause in the
      current frame);
    - LOWER: KS-a, KS-b and F‴ₕ **residue** (no crossing clause: a borrow crossed above the
      lowered fold changes its content's BC view by the header lowering; argued TRUE by type
      equivalence where the lowered lifetime is dead, `reports/bc3-wC-m196.md` cp. 4, not proved);
    - landing and promise: proved at NORM and ActNORM (`Env.LoansLandedOuter.update_same_m98I`,
      `Env.PromiseLandedOuter.update_same_m203A`: a same-shape rewrite lowering a view to `∅`);
      **residue** at LOWER, ActLOWER, DEMOTE (m196's write-shape lemmas, argued TRUE, not
      written: a header / future-type change of an anchor, a demoted reserved loan becoming a
      soft subject).
    A residue half is read at the step's target from the rows
    (`Env.SimInvariantCore.endKitBridge_m216A`). -/
theorem Env.EndKit_m196C.cascadeStep_m216A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hk : Env.EndKit_m196C D Δ Γ Ω) (hcore : Env.SimInvariantCore D Δ Γ Ω)
    (hpre : Env.EndPinPremises D Δ Γ Ω) (hst : Env.ExitCascadeStep D Δ Γ Ω Ω')
    (hcore' : Env.SimInvariantCore D Δ Γ Ω') : Env.EndKit_m196C D Δ Γ Ω' := by
  obtain ⟨-, -, -, -, -, hhid, hanc, -, -⟩ := Env.ExitCascadeStep.facts hcore hpre hst
  have hanc' : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := fun p => by rw [hanc]
  have hV := hcore.visNS_m216A
  have hR := hcore'.endKitBridge_m216A
  obtain ⟨i, hL | hN | hA | hAL | hDm⟩ := hst
  · exact hR
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk', P, ℓ, α₀, α, τ_p_0, τ_p, w,
      f', act, hget, -, hrK, hwK, -, -, -, hrc, hwP, -, -, -, hout, rfl⟩ := hN
    have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk'
    have hss := Env.endKS_inContent_m216A (e₀ := .field k) (c' := f') hk.simKitKS hk.fksViewHidUnprot hV
      (by simp [Env.lookup, hget]) hrK hwK (by simp [Value.IsContentContainer])
      (by simp [Value.childAt, hk']) (by simp [Value.childAt, hk']) hrc
      (.fieldAdt rfl hget' rfl rfl hwP) (Value.SameFold.mutBorrow ℓ α₀ α none τ_p_0 τ_p w) hhid
      hanc' (fun _ _ _ _ _ _ he => by cases he)
      fun ho S' S ℓ' α₀' a' τ0 τp w₀ _ hP hr₀ _ _ =>
        absurd hr₀ ((hout ho).1 S' S ℓ' α₀' (some a') τ0 τp w₀ hP)
    have hmbL : ∀ {W : PathElems}, Write root W
        (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) out → Read root W (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        Env.LoansLandedOuter D Γ (Ω.update i out) ∧ Env.PromiseLandedOuter D Γ (Ω.update i out) :=
      fun hwA hrA => ⟨Env.LoansLandedOuter.update_same_m98I hk.loansLandedOuter hget hwA hrA
        Value.walkHeadEq_mutBorrow_tuD Value.anchorHeadEq_mutBorrow_tuD
        Value.walkHeadEq_mutBorrow_tuD Value.anchorHeadEq_mutBorrow_tuD
        (fun _ hl => absurd hl (Value.not_hardLoanAt_tuD
          (Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he)
            (fun _ _ _ _ _ he => by cases he)) (by exact fun h => h) _))
        (fun _ h => by simp [Value.SoftNode] at h)
        (fun a => by rw [hhid]) hanc',
        Env.PromiseLandedOuter.update_same_m203A hk.promiseLandedOuter hget hwA hrA
        Value.walkHeadEq_mutBorrow_tuD Value.anchorHeadEq_mutBorrow_tuD
        Value.walkHeadEq_mutBorrow_tuD Value.anchorHeadEq_mutBorrow_tuD
        (fun _ _ _ _ _ _ he => by
          cases he
          exact ⟨α, rfl, .inr rfl⟩)
        (fun _ hl => absurd hl (Value.not_hardLoanAt_tuD
          (Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he)
            (fun _ _ _ _ _ he => by cases he)) (by exact fun h => h) _))
        (fun _ h => by simp [Value.SoftNode] at h)
        (fun a => by rw [hhid]) hanc'⟩
    have hl := hmbL (Write.append hrK (.fieldAdt rfl hget' rfl rfl hwP) hwK)
      (hrK.append (.fieldAdt rfl hget' rfl hrc))
    exact ⟨hl.1, hl.2, hss.1, hR.fksViewHidUnprot⟩
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, -, hrK, hwK, hs,
      hc, -, -, hrc, hwP, -, -, -, hout, rfl⟩ := hA
    obtain ⟨hctK, -⟩ := Value.actStored_contentContainer hs c'
    have hc' : (u.actSet c').childAt .loan = some c' := by
      cases u with
      | activatedResBorrow => simp [Value.actSet, Value.childAt]
      | activatedResLoan => simp [Value.actSet, Value.childAt]
      | _ => simp [Value.actStored] at hs
    obtain ⟨-, -, -, hwu, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    have hss := Env.endKS_inContent_m216A (e₀ := .loan) hk.simKitKS hk.fksViewHidUnprot hV
      (by simp [Env.lookup, hget]) hrK hwK hctK hc hc' hrc hwu
      (Value.SameFold.mutBorrow ℓ α₀ α none τ_p_0 τ_p w) hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he)
      fun ho S' S ℓ' α₀' a' τ0 τp w₀ w' hP hr₀ hr₁ _ =>
        (hout ho).2.2.2.transfer_m213A hP hr₀ hr₁
    have hmbL : ∀ {W : PathElems}, Write root W
        (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) out → Read root W (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        Env.LoansLandedOuter D Γ (Ω.update i out) ∧ Env.PromiseLandedOuter D Γ (Ω.update i out) :=
      fun hwA hrA => ⟨Env.LoansLandedOuter.update_same_m98I hk.loansLandedOuter hget hwA hrA
        Value.walkHeadEq_mutBorrow_tuD Value.anchorHeadEq_mutBorrow_tuD
        Value.walkHeadEq_mutBorrow_tuD Value.anchorHeadEq_mutBorrow_tuD
        (fun _ hl => absurd hl (Value.not_hardLoanAt_tuD
          (Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he)
            (fun _ _ _ _ _ he => by cases he)) (by exact fun h => h) _))
        (fun _ h => by simp [Value.SoftNode] at h)
        (fun a => by rw [hhid]) hanc',
        Env.PromiseLandedOuter.update_same_m203A hk.promiseLandedOuter hget hwA hrA
        Value.walkHeadEq_mutBorrow_tuD Value.anchorHeadEq_mutBorrow_tuD
        Value.walkHeadEq_mutBorrow_tuD Value.anchorHeadEq_mutBorrow_tuD
        (fun _ _ _ _ _ _ he => by
          cases he
          exact ⟨α, rfl, .inr rfl⟩)
        (fun _ hl => absurd hl (Value.not_hardLoanAt_tuD
          (Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he)
            (fun _ _ _ _ _ he => by cases he)) (by exact fun h => h) _))
        (fun _ h => by simp [Value.SoftNode] at h)
        (fun a => by rw [hhid]) hanc'⟩
    obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    have hl := hmbL hwAll hrAll
    exact ⟨hl.1, hl.2, hss.1, hR.fksViewHidUnprot⟩
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk', P, a, τ_p, τ_c, β, τ_f, τ'_f,
      c, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, ⟨-, hout⟩, rfl⟩ := hAL
    have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk'
    have hss := Env.endKS_inContent_m216A (e₀ := .field k) (c' := f') hk.simKitKS hk.fksViewHidUnprot hV
      (by simp [Env.lookup, hget]) hrK hwK (by simp [Value.IsContentContainer])
      (by simp [Value.childAt, hk']) (by simp [Value.childAt, hk']) hrc
      (.fieldAdt rfl hget' rfl rfl hwP) (Value.SameFold.arlFuture a τ_p τ_c β τ_f τ'_f c) hhid
      hanc' (fun _ _ _ _ _ _ he => by cases he)
      fun ho S' S ℓ' α₀' a' τ0 τp w₀ w' hP hr₀ _ hW b ht =>
        (hout ho).1 S' S ℓ' α₀' (some a') τ0 τp w₀ w' hP hr₀ hW _ ht
    exact ⟨hR.loansLandedOuter, hR.promiseLandedOuter, hss.1, hR.fksViewHidUnprot⟩
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk', P, ℓ, α₀, β₀, α, β, τ_p, v_c,
      vis, τ_f, τs_f, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, hcr, -, -, -, rfl⟩ := hDm
    have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk'
    have hss := Env.endKS_inContent_m216A (e₀ := .field k) (c' := f') hk.simKitKS hk.fksViewHidUnprot hV
      (by simp [Env.lookup, hget]) hrK hwK (by simp [Value.IsContentContainer])
      (by simp [Value.childAt, hk']) (by simp [Value.childAt, hk']) hrc
      (.fieldAdt rfl hget' rfl rfl hwP)
      (Value.SameFold.demote ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_f) hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he)
      fun _ S' S ℓ' α₀' a' τ0 τp w₀ w' hP hr₀ _ hW b ht =>
        hcr S' S ℓ' α₀' (some a') τ0 τp w₀ w' hP hr₀ hW _ ht
    exact ⟨hR.loansLandedOuter, hR.promiseLandedOuter, hss.1,
      hss.2 fun S' S ℓ' α₀' a' τ0 τp w₀ w' hP hr₀ _ hW b ht =>
        hcr S' S ℓ' α₀' (some a') τ0 τp w₀ w' hP hr₀ hW _ ht⟩

/-- **The End kit across the live cascade** (any chain of `Env.ExitCascadeStep`): step by step,
    `Env.EndKit_m196C.cascadeStep_m216A` (its residues read at that step's target). -/
theorem Env.EndKit_m196C.exitCascade_m216A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    (hk : Env.EndKit_m196C D Δ Γ Ω)
    (hch : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁)
    (hcore : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω) :
    Env.EndKit_m196C D Δ Γ Ω₁ := by
  induction hch with
  | refl => exact hk
  | tail hch' hs ih =>
      obtain ⟨-, hcm, hpm⟩ := Env.exitCascade_pos hch' hcore hpre
      obtain ⟨-, hcore', -⟩ := Env.ExitCascadeStep.facts hcm hpm hs
      exact ih.cascadeStep_m216A hcm hpm hs hcore'

/-- **The End kit across WRAP-V** (`Env.ExitWrapVStep`). Residue (round m216A): all four halves are
    read at the target from the rows. -/
theorem Env.EndKit_m196C.exitWrapV_m216A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω' : Env}
    (hinv' : Env.SimInvariantPending D Δ Γ Ω') : Env.EndKit_m196C D Δ Γ Ω' :=
  hinv'.endKit_bridge_m200B

/-- The write of a W-DR step: a dead wrap of the node it reads. -/
theorem Env.ExitWrapDRStep.deadWrite_m216A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitWrapDRStep D Δ Γ Ω Ω') :
    ∃ (π : Path) (n d : Value), EnvRead Ω π n ∧ EnvWrite Ω π d Ω' ∧ d.DeadWrapOf n := by
  rcases h with ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, d, hget, -, hrK, hwK, hs, hc, -, -,
        hrM, hdw, hwP, -, -, -, -, -, -, -, rfl⟩ |
      ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, f', m, d, hget, -, hrK, hwK,
        -, -, hrM, hdw, hwP, -, -, -, -, -, -, rfl⟩
  · obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrM hwP
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact ⟨⟨i, Q ++ .loan :: P⟩, n, d, .base hl hrAll, .base hl hwAll rfl, hdw⟩
  · have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
    have hwK₁ : Write (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P) d
        (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
      .fieldAdt rfl hget' rfl rfl hwP
    have hrK₁ : Read (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P) m :=
      .fieldAdt rfl hget' rfl hrM
    exact ⟨⟨i, Q ++ .field k :: P⟩, m, d, .base hl (hrK.append hrK₁),
      .base hl (Write.append hrK hwK₁ hwK) rfl, hdw⟩

/-- **The End kit across a gated W-DR** (`Env.ExitWrapDRStepG`), all four halves, no row:
    landing and promise by `Env.landingOuter_deadWrap_m196C`; the kill-step half and F‴ₕ by
    `Env.endKS_wrapBack_m216A` on `EnvWrite.insertDW_back`, a crossed borrow whose BC view changed
    keeping its typings in every killed context by the step's gate (`Env.ExitWrapDRGate`,
    `Env.DrCrossGoodAt_wdr.hasType`). -/
theorem Env.EndKit_m196C.exitWrapDR_m216A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hk : Env.EndKit_m196C D Δ Γ Ω) (hcore : Env.SimInvariantCore D Δ Γ Ω)
    (hwd : Env.ExitWrapDRStepG D Δ Γ Ω Ω') (hhid : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) : Env.EndKit_m196C D Δ Γ Ω' := by
  have hD : D.WellFormed := hcore.core.wellFormedAndLive.declsWf
  obtain ⟨π, n, d, hr, hw, hdw⟩ := hwd.1.deadWrite_m216A
  have hl := Env.landingOuter_deadWrap_m196C hdw hk.loansLandedOuter hk.promiseLandedOuter hr hw
    (fun a => by rw [hhid]) (fun p => by rw [hanc])
  have hcross : ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₀ w : Value)
      (S : PathElems), EnvRead Ω' q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
      π = q ++ (.deref :: S) → Write w₀ S d w →
      ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
        HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p := by
    intro q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ hW b ht
    by_cases hkept : ∃ w₁, EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ0 τp w₁) ∧ w.toBC = w₁.toBC
    · obtain ⟨w₁, h₁, he⟩ := hkept
      obtain ⟨p, Q⟩ := q
      cases EnvRead.det h₀ h₁
      unfold HasType at ht ⊢
      rw [he]
      exact ht
    · exact (hwd.2 π n d hr hw hdw q ℓ α₀ (some a) τ0 τp w w₀ S hq h₀ hπ hW hkept b ht).hasType hD
  have hs := Env.endKS_wrapBack_m216A hk.simKitKS hk.fksViewHidUnprot hcore.visNS_m216A hw hhid
    (fun p => by rw [hanc])
    (fun q ℓ α₀ α τ0 τp w' hq => (EnvWrite.insertDW_back hdw hr hw hq).imp
      (fun ⟨T', h1, h2, h3, _⟩ => ⟨T', h1, h2, h3⟩) id)
    (fun q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ hW _ => hcross q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ hW)
  exact ⟨hl.1, hl.2, hs.1,
    hs.2 fun q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ hW _ => hcross q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ hW⟩

end BorrowCheck.LLBCA

end
