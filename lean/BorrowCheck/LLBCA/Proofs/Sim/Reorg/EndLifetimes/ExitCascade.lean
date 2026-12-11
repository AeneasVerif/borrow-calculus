module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.OuterProt
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActNorm
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitDemote
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitNRaise335
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActLowerBA552
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActDemote339
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.HideShr356
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitSyncA424
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitNUnfold468
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ActMat475
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActNUnfold477
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActNRaise483

/-!
# The LOWER/NORM cascade and the PIN of the live pass at the End exit

One live step of P-NP at the End exit (design v17 R16.5, R17.1–R17.2) runs LOWERs and NORMs at
depth below folded values (`Env.LowerStepAtDepthF`, `Env.NormStepAtDepthF`), then PINs the borrow
it left dead and invisible. Each LOWER or NORM writes, inside the field of a folded value, a node
with the same children (`Env.ExitCascadeStep`); it keeps the FKS-free part of `sim_inv`, the pin
premises, the BC view, the outer frames up to `Call.FrameTransport`, the hidden lifetimes, the
anchor pairs, the variable payloads and the measure (`Env.ExitCascadeStep.facts`,
`Env.exitCascade_chain`). The PIN of an invisible dead borrow takes its premise from FKS v1's
dead clause (`Env.exitLivePin`). Proof-side.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The spine of a write below folded values enters no `⊥`. -/
theorem Value.FoldedSpineAlong.bot_not_mem : ∀ {v : Value} {P : PathElems},
    v.FoldedSpineAlong P → PathElem.bot ∉ P
  | _, [], _ => by simp
  | .box _, .deref :: _, h | .mutBorrow _ _ _ _ _ _, .deref :: _, h
  | .fakeMutLoan _ _, .loan :: _, h | .shrLoan _ _ _ _, .loan :: _, h
  | .resLoan true _ _ _ _ _ _ _ _ _ _, .loan :: _, h
  | .activatedResLoan _ _ _ _ _ _, .loan :: _, h
  | .activatedResBorrow _ _ _ _ _, .loan :: _, h
  | .ifThenElse _ _ _ _ _, .ifThenElse :: _, h => by
      simp only [List.mem_cons, reduceCtorEq, false_or]
      exact Value.FoldedSpineAlong.bot_not_mem (v := _) h
  | .tuple _, .field _ :: _, h | .adt _ _ _ _ _ _ _ _ _, .field _ :: _, h
  | .variants _ _ _ _ _, .field _ :: _, h => by
      obtain ⟨w, -, hw⟩ := h
      simp only [List.mem_cons, reduceCtorEq, false_or]
      exact Value.FoldedSpineAlong.bot_not_mem hw

/-- A write producing a variable value below its root crosses that variable value. -/
theorem Write.var_head {u n : Value} {e : PathElem} {S : PathElems} {name : String} {w : Value}
    (h : Write u (e :: S) n (.var name w)) : e = .var := by
  cases h with
  | var _ hP _ _ =>
      injection hP
  | _ => simp_all

/-- **The write of a LOWER or a NORM at depth**: in the named binding `i`, inside the field `k`
    of the folded value read at `Q` along a folded spine, the node `old` at the loan spine `P` is
    replaced by a non-variable node `new` with the same children and the same measure. It keeps
    the outer frames up to `Call.FrameTransport` (the binding keeps its BC view and its initial
    lifetimes), the variable payloads and the number of mutable borrows. -/
theorem Env.exitCascade_writeAt {Ω : Env} {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {K K' : Value} {e₀ : PathElem} {act : Bool} {P : PathElems}
    {c old new f' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q K) (hwK : Write root Q K' out) (hctK : K.IsContentContainer)
    (hctK' : K'.IsContentContainer) (he₀ : e₀ ≠ .var ∧ e₀ ≠ .bot)
    (hKc : K.childAt e₀ = some c) (hwK₁ : Write K (e₀ :: P) new K') (hwK₀ : Write K [e₀] f' K')
    (hP : c.LoanSpineAlong act P) (hrc : Read c P old)
    (hc : ∀ e, old.childAt e = new.childAt e) (hnv : ∀ name u, new ≠ .var name u)
    (hom : new.openMbCount = old.openMbCount) :
    Call.FrameTransport Ω.outFrames (Ω.update i out).outFrames ∧
      (∀ {ρ : Path} {name : String} {w : Value},
        EnvRead (Ω.update i out) ρ (.var name w) → EnvRead Ω ρ (.var name w)) ∧
      (Ω.update i out).openMbCount = Ω.openMbCount := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwAll : Write root (Q ++ e₀ :: P) new out := Write.append hrK hwK₁ hwK
  have hrAll : Read root (Q ++ e₀ :: P) old :=
    hrK.append (Read.cons_iff.mpr ⟨c, hKc, hrc⟩)
  have hPf : c.FoldedSpineAlong P := Value.LoanSpineAlong.foldedSpine P hP
  have hvar : PathElem.var ∉ Q ++ e₀ :: P := by
    simp only [List.mem_append, List.mem_cons, not_or]
    exact ⟨hQ.var_not_mem, Ne.symm he₀.1, hPf.var_not_mem⟩
  have hbot : PathElem.bot ∉ Q ++ e₀ :: P := by
    simp only [List.mem_append, List.mem_cons, not_or]
    exact ⟨hQ.bot_not_mem, Ne.symm he₀.2, hPf.bot_not_mem⟩
  have hwe : Write root (Q ++ [e₀]) f' out := Write.append hrK hwK₀ hwK
  have hto : out.toBC = root.toBC := Write.toBC_through hwe hrK hctK
  have hin : out.initLfts = root.initLfts :=
    Write.initLfts_congr hwK hrK (by rw [Value.IsContentContainer.initLfts_eq hctK,
      Value.IsContentContainer.initLfts_eq hctK'])
  refine ⟨(Call.FrameTransport.of_update hl hto hin).outFrames, fun {ρ name w} hx => ?_, ?_⟩
  · have hew : EnvWrite Ω ⟨i, Q ++ e₀ :: P⟩ new (Ω.update i out) := .base hl hwAll rfl
    rcases hew.read_cases hx with ⟨-, hx₀⟩ | ⟨S, rfl, hn⟩ | ⟨S, hS, hSne, u, -, hwu⟩
    · exact hx₀
    · cases S with
      | nil => exact absurd (hn.det (.base rfl rfl)).symm (hnv name w)
      | cons e S =>
          obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hn
          exact .base hl (hrAll.append (Read.cons_iff.mpr ⟨c, (hc e).trans hce, hcs⟩))
    · exfalso
      cases S with
      | nil => exact hSne rfl
      | cons e S =>
          have he := Write.var_head hwu
          subst he
          apply hvar
          have hp := congrArg Path.projs hS
          simp only [Path.append_projs] at hp
          rw [hp]
          simp
  · have h := hwAll.openMbCount_add hrAll hbot
      ((Value.FoldedSpineAlong.noVml hQ).append hrK
        (Value.NoVmlAlong.cons (fun _ _ _ _ _ he => by subst he; exact (show False from hctK)) hKc
          (Value.FoldedSpineAlong.noVml hPf)))
    exact Env.openMbCount_update_eq hget (by omega)

/-- **The write of a LOWER or a NORM at depth**: in the named binding `i`, inside the field `k`
    of the folded value read at `Q` along a folded spine, the node `old` at the loan spine `P` is
    replaced by a non-variable node `new` with the same children and the same measure
    (`Env.exitCascade_writeAt`, the folded value as the container). -/
theorem Env.exitCascade_write {Ω : Env} {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) {act : Bool} {P : PathElems} {old new f' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false h τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false h τs (vs.set k f') ηs ζ φ) out)
    (hP : vs[k].LoanSpineAlong act P) (hrc : Read vs[k] P old) (hwP : Write vs[k] P new f')
    (hc : ∀ e, old.childAt e = new.childAt e) (hnv : ∀ name u, new ≠ .var name u)
    (hom : new.openMbCount = old.openMbCount) :
    Call.FrameTransport Ω.outFrames (Ω.update i out).outFrames ∧
      (∀ {ρ : Path} {name : String} {w : Value},
        EnvRead (Ω.update i out) ρ (.var name w) → EnvRead Ω ρ (.var name w)) ∧
      (Ω.update i out).openMbCount = Ω.openMbCount :=
  Env.exitCascade_writeAt hget hQ hrK hwK (by simp [Value.IsContentContainer])
    (by simp [Value.IsContentContainer]) ⟨by simp, by simp⟩ (by simp [Value.childAt, hk])
    (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP)
    (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)) hP hrc hc hnv hom

/-- **A write of a container with no visible child keeps the pin premises** when it keeps its
    BC view, the hidden lifetimes and the anchor pairs: below the container nothing is visible,
    and a mutable borrow above it keeps the BC view of its content. -/
theorem Env.EndPinPremises.containerWrite {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {x : String} {root out : Value} {Q : PathElems} {K K' : Value}
    (hpre : Env.EndPinPremises D Δ Γ Ω) (hget : Ω.bindings[i]? = some (.named x, root))
    (hrK : Read root Q K) (hwK : Write root Q K' out) (hKto : K'.toBC = K.toBC)
    (hKv : ∀ e, K'.visibleChildAt e = none)
    (hhid : (Ω.update i out).hidden = Ω.hidden) (hanc : (Ω.update i out).anchors = Ω.anchors) :
    Env.EndPinPremises D Δ Γ (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hew : EnvWrite Ω ⟨i, Q⟩ K' (Ω.update i out) := .base hl hwK rfl
  have hW : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun a => by rw [hhid]) (fun q => by rw [hanc])
  have hprot : Env.prot Γ (Ω.update i out) = Env.prot Γ Ω :=
    Env.prot_congr_perm rfl (fun q => by rw [hanc])
  have hout' : ∀ ρ : Path, ((Ω.update i out).OutsideCurFrame ρ ↔ Ω.OutsideCurFrame ρ) := by
    intro ρ
    unfold Env.OutsideCurFrame
    rw [Env.curFrame_bindings_length_update]
  intro ρ ℓ' a₀ p₀ p w hx hvisρ hcurρ ha hnp
  rw [hhid] at ha
  rw [hprot] at hnp
  rw [hW]
  have hcur₀ : ¬ Ω.OutsideCurFrame ρ := fun h => hcurρ ((hout' ρ).mpr h)
  by_cases hbelow : ∃ (e : PathElem) (S : PathElems), ρ = (⟨i, Q⟩ : Path) ++ (e :: S)
  · exfalso
    obtain ⟨e, S, rfl⟩ := hbelow
    have hva := ((hew.visiblePath_append (e :: S)).mp hvisρ).2
    obtain ⟨c, hce, -⟩ := Value.visibleAlong_cons.mp hva
    rw [hKv] at hce
    cases hce
  simp only [not_exists] at hbelow
  have hvis₀ : Ω.VisiblePath ρ := (hew.visiblePath_iff ρ hbelow).mp hvisρ
  rcases hew.read_cases hx with ⟨-, hx₀⟩ | ⟨S, rfl, hn⟩ | ⟨S, hS, hSne, y, hy, hwy⟩
  · exact hpre hx₀ hvis₀ hcur₀ ha hnp
  · cases S with
    | nil =>
        have h0 := hKv .deref
        rw [← hn.det (.base rfl rfl)] at h0
        simp [Value.visibleChildAt] at h0
    | cons e S => exact absurd rfl (hbelow e S)
  · cases S with
    | nil => exact absurd rfl hSne
    | cons e S =>
        obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
        have hpos : ρ.pos = i := (congrArg Path.pos hS).symm
        have hproj : Q = ρ.projs ++ .deref :: S := by
          have hp := congrArg Path.projs hS
          simpa only [Path.append_projs] using hp
        have hread₀ : Read w₀ S K := by
          cases hy with
          | base hly hry =>
              rw [hpos, hl] at hly
              cases hly
              have hm := hrK
              rw [hproj] at hm
              obtain ⟨m, hm₁, hm₂⟩ := hm.split
              have := hm₁.det hry
              subst this
              obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hm₂
              simp only [Value.childAt, Option.some.injEq] at hce
              subst hce
              exact hcs
        have hto₀ : w.toBC = w₀.toBC := hw₀.toBC_congr hread₀ hKto
        rw [hto₀]
        exact hpre hy hvis₀ hcur₀ ha hnp

/-- **A write of a folded value at a folded spine keeps the pin premises** when it keeps the
    hidden lifetimes and the anchor pairs (`Env.EndPinPremises.containerWrite`). -/
theorem Env.EndPinPremises.foldedWrite {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {x : String} {root out : Value} {Q : PathElems} {T : String} {n : Nat}
    {h : Option AdtHeader} {τs : List BC.Ty} {vs vs' : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool}
    (hpre : Env.EndPinPremises D Δ Γ Ω) (hget : Ω.bindings[i]? = some (.named x, root))
    (hrK : Read root Q (.adt T n false h τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false h τs vs' ηs ζ φ) out)
    (hhid : (Ω.update i out).hidden = Ω.hidden) (hanc : (Ω.update i out).anchors = Ω.anchors) :
    Env.EndPinPremises D Δ Γ (Ω.update i out) := by
  have hKto : (Value.adt T n false h τs vs' ηs ζ φ).toBC =
      (Value.adt T n false h τs vs ηs ζ φ).toBC := by
    rcases h with _ | ⟨αs, θ₀⟩
    · simp only [Value.toBC]
    · simp only [Value.toBC]
  exact hpre.containerWrite hget hrK hwK hKto (fun e => by simp [Value.visibleChildAt]) hhid hanc

/-- Proof-only (round m100A, plan R3a of `reports/bc3-wC-m96.md` item 2): **the NORM at depth of
    the live cascade**, `Env.NormStepAtDepthF` with the clause F-N in an outer frame: no mutable
    borrow is crossed strictly above the normed one in the folded value's field (the field arm of
    the terminal WRAP records the same, `Env.ExitWrapStepField`). The clause is not added to
    `Env.NormStepAtDepthF` itself, whose fold-pass producer (`FoldPass.lean`, the outer NORM of the
    fold pass) norms at a general loan spine; the cascade's only producer norms at the field
    itself (`P = []`). Round m105A (`reports/bc3-wA-m105.md`): the outer-frame clause also
    records that `P` crosses no activated node, `M`'s full form and that no node strictly above
    `M` on `P` has a hard initial lifetime (read by `Call.Env.KillCarry.of_norm_m105A`). Round m233A
    (round C5 of `reports/bc3-wI-m230.md`): in the current frame the step records (CF) at the
    written position (`Env.CrossNonSubj_m230I`; the producer writes the walk's violator itself),
    read by the End kit for F‴ₕ. -/
def Env.NormStepAtDepthFN (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w f' : Value) (act : Bool),
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].LoanSpineAlong act P ∧ (act = true → BC.LftDead (Env.hctx Γ Ω) α) ∧
    Read vs[k] P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
    Write vs[k] P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) f' ∧
    (Ω.curFrame.bindings.length ≤ i → ∀ P' S x, P = P' ++ S → Read vs[k] P' x →
      vs[k].ForgetFreeAlong P' → ∀ a ∈ x.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) ∧
    (.mutBorrow ℓ α₀ α τ_p_0 τ_p w : Value).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    ((Ω.curFrame.bindings.length ≤ i →
        (∀ (P₁ P₂ : PathElems) (ℓ' : LoanId) (β₀ : Lifetime) (β' : Option Lifetime)
          (σ_0 σ : BC.Ty) (u : Value), P = P₁ ++ .deref :: P₂ →
          ¬ Read vs[k] P₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)) ∧
        vs[k].LoanSpineAlong false P ∧ HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p ∧
        ∀ P' S y, P = P' ++ S → S ≠ [] → Read vs[k] P' y → y.hardInitLfts = ∅) ∧
      (¬ Ω.curFrame.bindings.length ≤ i →
        Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .field k :: P⟩)) ∧
    Ω' = Ω.update i out

/-- The cascade's NORM at depth is a NORM at depth. -/
theorem Env.NormStepAtDepthFN.toF {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} (h : Env.NormStepAtDepthFN D Δ Γ i Ω Ω') : Env.NormStepAtDepthF D Δ Γ i Ω Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
    f', act, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, -, h₁₃⟩ := h
  exact ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
    f', act, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩

/-- **One step of the live cascade** (design v17 R16.5, R17.2, R24.3; KI-d, R27.14,
    `reports/bc3-inv-exitlive-outer.md` §5.1): a LOWER (dead ↦ `∅`) or a NORM at depth below a
    folded value, a NORM through an activated reserved node (`Env.ActNormStep`), a re-choice of
    the future type of an activated reserved loan below a folded value (`Env.ActLowerStep`), or a
    demotion of a reserved loan below a folded value (P-DEMOTE, `Env.DemoteStepAtDepthFC`: round
    m110A, with the outer-frame covers clause), in any named binding; or (round m335A, R2⁺ of
    `reports/bc3-wI-m334.md`) a re-choice of the type arguments of a stale folded header nested in
    a fold field, in the current frame (NRAISE, `Env.NestedRaiseStep_m334I`); or (round m339A, R8a
    of `reports/bc3-wI-m334.md`) the de-reservation, content kept, of a live reservation held by an
    activated reserved node, in the current frame (ActDEMOTE, `Env.ActDemoteStep_m334I`); or (round
    m356B, R8a′ of `reports/bc3-wI-m336.md`) the hiding of a subsumed shared loan below an
    activated reserved node, in any frame (ActHIDE, `Env.ActHideStep_m356B`; ActHIDE then ActDEMOTE
    is m336I's ActDEMOTE-H); or (round m424A, R5 of `reports/bc3-wI-m406.md` as corrected by
    `reports/bc3-wC-m408.md`) the re-choice of the future type of an activated reserved loan in
    the content of an activated reserved node, in the current frame (SYNC-A,
    `Env.ActLowerAStep_m424A`); or (round m468A, R7a of `reports/bc3-wI-m464.md` as corrected by
    `reports/bc3-wC-m467.md`) the unfolding in place of an existential-free nested fold in a fold
    field, in the current frame (NUNFOLD, `Env.NestedUnfoldStep_m468A`); or (round m475B, the
    X2S fix of `reports/bc3-wC-m474.md`) the materialization of a fresh visible shared loan
    around the whole content of a visible activated reserved loan, in the current frame (ActMAT,
    `Env.ActMatStep_m475B`; ActMAT then ActHIDE then ActDEMOTE is m474C's D-RES-W); or (round
    m477A, `reports/bc3-wA-m477.md`) the unfolding in place of an existential-free nested fold in
    an activated node's content, in the current frame (ActNUNFOLD, `Env.ActNestedUnfoldStep_m477A`);
    or (round m483A, `reports/bc3-wA-m483.md`) the re-choice of the header of an unanchored fold
    directly in an activated node's content, in the current frame (ActNRAISE,
    `Env.ActNestedRaiseStep_m483A`: SYNC-A's container, NRAISE's node); or (round m512A,
    `reports/bc3-wA-m512.md`, crate HG-X) the re-choice of the stored types of an activated reserved
    BORROW in a fold field, in the current frame (ActLOWER-B, `Env.ActLowerBStep_m512A`); round
    m552A (`reports/bc3-wA-m552.md`, crate HG-A′ of `reports/bc3-wC-m550.md`): the 14th kind is
    generalized to `Env.ActLowerBStepG_m552A`, ActLOWER-B OR the same re-choice of an activated
    reserved borrow in an ACTIVATED node's content (ActLOWER-BA, `Env.ActLowerBAStep_m552A`:
    SYNC-A's container, ActLOWER-B's node).
    Every step keeps the measure (ActDEMOTE lowers it); the terminal WRAP is `Env.ExitWrapStep`. -/
def Env.ExitCascadeStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∃ i, Env.LowerStepAtDepthF D Δ Γ i Ω Ω' ∨ Env.NormStepAtDepthFN D Δ Γ i Ω Ω' ∨
    Env.ActNormStep D Δ Γ i Ω Ω' ∨ Env.ActLowerStep D Δ Γ i Ω Ω' ∨
    Env.DemoteStepAtDepthFC D Δ Γ i Ω Ω' ∨ Env.NestedRaiseStep_m334I D Δ Γ i Ω Ω' ∨
    Env.ActDemoteStep_m334I D Δ Γ i Ω Ω' ∨ Env.ActHideStep_m356B D Δ Γ i Ω Ω' ∨
    Env.ActLowerAStep_m424A D Δ Γ i Ω Ω' ∨ Env.NestedUnfoldStep_m468A D Δ Γ i Ω Ω' ∨
    Env.ActMatStep_m475B D Δ Γ i Ω Ω' ∨
    Env.ActNestedUnfoldStep_m477A D Δ Γ i Ω Ω' ∨
    Env.ActNestedRaiseStep_m483A D Δ Γ i Ω Ω' ∨
    Env.ActLowerBStepG_m552A D Δ Γ i Ω Ω'

/-- (round m475B) **The write of an ActMAT** (the twin of `Env.exitCascade_writeAt` for a node
    INSERTED above the content of an activated node): it keeps the outer frames up to
    `Call.FrameTransport`, the variable payloads (the content holds none, `Value.MatInert_m475B`)
    and the number of mutable borrows. -/
theorem Env.exitCascade_writeMat_m475B {Ω : Env} {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {u c : Value} {τ_s : BC.Ty} {ℓ : LoanId} {ρ : Option Lifetime}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q u) (hwK : Write root Q (u.actSet (.shrLoan true ℓ ρ c)) out)
    (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c) (hin : c.MatInert_m475B) :
    Call.FrameTransport Ω.outFrames (Ω.update i out).outFrames ∧
      (∀ {ρ' : Path} {name : String} {w : Value},
        EnvRead (Ω.update i out) ρ' (.var name w) → EnvRead Ω ρ' (.var name w)) ∧
      (Ω.update i out).openMbCount = Ω.openMbCount := by
  obtain ⟨hrAll, hwAll, -, -, hwe⟩ := Env.ActNormStep.readWrite (P := []) hrK hwK hs hc
    (.base rfl rfl) (.base rfl rfl)
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs (Value.shrLoan true ℓ ρ c)
  have hto : out.toBC = root.toBC := Write.toBC_through hwe hrK hctK
  have hinit : out.initLfts = root.initLfts :=
    Write.initLfts_congr hwK hrK (by rw [Value.IsContentContainer.initLfts_eq hctK,
      Value.IsContentContainer.initLfts_eq hctK'])
  have hvar : PathElem.var ∉ Q ++ [PathElem.loan] := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hQ.var_not_mem, by simp⟩
  have hbot : PathElem.bot ∉ Q ++ [PathElem.loan] := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hQ.bot_not_mem, by simp⟩
  refine ⟨(Call.FrameTransport.of_update hl hto hinit).outFrames, fun {ρ' name w} hx => ?_, ?_⟩
  · have hew : EnvWrite Ω ⟨i, Q ++ [.loan]⟩ (.shrLoan true ℓ ρ c) (Ω.update i out) :=
      .base hl hwAll rfl
    rcases hew.read_cases hx with ⟨-, hx₀⟩ | ⟨S, rfl, hn⟩ | ⟨S, hS, hSne, u', -, hwu⟩
    · exact hx₀
    · exfalso
      cases S with
      | nil => cases hn.det (.base rfl rfl)
      | cons e S =>
          obtain ⟨d, hd, hdS⟩ := Read.cons_iff.mp hn
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hd
              subst hd
              exact (hin S _ hdS).2.1 name w rfl
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd
    · exfalso
      cases S with
      | nil => exact hSne rfl
      | cons e S =>
          have he := Write.var_head hwu
          subst he
          apply hvar
          have hp := congrArg Path.projs hS
          simp only [Path.append_projs] at hp
          rw [hp]
          simp
  · have h := hwAll.openMbCount_add hrAll hbot
      ((Value.FoldedSpineAlong.noVml hQ).append hrK
        (Value.NoVmlAlong.cons (fun _ _ _ _ _ he => by subst he; exact (show False from hctK)) hc
          (Value.FoldedSpineAlong.noVml (P := []) trivial)))
    simp only [Value.openMbCount] at h
    exact Env.openMbCount_update_eq hget (by omega)

/-- **A step of the live cascade keeps everything but `frozen_kill_steps`**: the FKS-free part of
    `sim_inv` (`Env.LowerStepAtDepthF.simInvariantCore_outer`,
    `Env.NormStepAtDepthF.simInvariantCore_outer`), the pin premises, the BC view, the outer frames
    up to `Call.FrameTransport`, the hidden lifetimes, the anchor pairs, the variable payloads and
    the number of mutable borrows. -/
theorem Env.ExitCascadeStep.facts {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitCascadeStep D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantCore D Δ Γ Ω' ∧ Env.EndPinPremises D Δ Γ Ω' ∧
      Ω'.toBC = Ω.toBC ∧ Call.FrameTransport Ω.outFrames Ω'.outFrames ∧ Ω'.hidden = Ω.hidden ∧
      Ω'.anchors = Ω.anchors ∧
      (∀ {ρ : Path} {name : String} {w : Value},
        EnvRead Ω' ρ (.var name w) → EnvRead Ω ρ (.var name w)) ∧
      Ω'.openMbCount = Ω.openMbCount := by
  obtain ⟨i, hL | hN | hA | hAL | hDm | hNR | hAD | hAH | hSA | hNU | hAM | hAU | hAR | hAB⟩ := h
  rotate_right 1
  · rcases hAB with hAB | hAB
    rotate_right 1
    · /- round m552A: ActLOWER-BA (SYNC-A's container, ActLOWER-B's node) -/
      obtain ⟨hr, hcore, hto, hhid, hanc⟩ := hAB.simInvariantCore hinv
      obtain ⟨x, root, out, Q, u, c, c', τ_s, S, a, β, τ_p, τ_f, τ'_p, τ'_f, c₁, hget, hQ, hrK,
        hwK, hs, hc, -, hS, hrc, hwP, -, -, -, -, -, -, -, -, rfl⟩ := hAB
      obtain ⟨-, -, -, hwu, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
      obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
      obtain ⟨hft, hvar, hom⟩ := Env.exitCascade_writeAt hget hQ hrK hwK hctK hctK'
        ⟨by simp, by simp⟩ hc hwu (Value.actStored_write hs c') hS hrc
        (fun e => (Value.childAt_arbStored_m512A a β τ_p τ_f τ'_p τ'_f c₁ e).symm)
        (fun _ _ he => by cases he) rfl
      have hKv : ∀ e, (u.actSet c').visibleChildAt e = none := fun e => by
        cases u with
        | activatedResBorrow => simp [Value.actSet, Value.visibleChildAt]
        | activatedResLoan => simp [Value.actSet, Value.visibleChildAt]
        | _ => simp [Value.actStored] at hs
      exact ⟨hr, hcore, hpre.containerWrite hget hrK hwK (Value.actStored_toBC hs c') hKv hhid
        hanc, hto, hft, hhid, hanc, hvar, hom⟩
    /- round m512A: ActLOWER-B (an activated reserved borrow's stored types, fold field) -/
    obtain ⟨hr, hcore, hto, hhid, hanc⟩ := hAB.simInvariantCore hinv
    obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, β, τ_p, τ_f, τ'_p, τ'_f,
        c, f', hget, -, hQ, hrK, hwK, -, hP, hrc, hwP, -, -, -, -, -, -, rfl⟩ := hAB
    obtain ⟨hft, hvar, hom⟩ := Env.exitCascade_write hk hget hQ hrK hwK hP hrc hwP
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun _ _ he => by cases he) rfl
    exact ⟨hr, hcore, hpre.foldedWrite hget hrK hwK hhid hanc, hto, hft, hhid, hanc, hvar, hom⟩
  rotate_right 1
  · /- round m483A: ActNRAISE (SYNC-A's container, NRAISE's node) -/
    obtain ⟨hr, hcore, hto, hhid, hanc⟩ := hAR.simInvariantCore hinv
    obtain ⟨x, root, out, Q, u, c, c', τ_s, S, T, n, αs, αs', θ, τs, τs', vs, ηs, φ, T_d, hget, hQ,
      hrK, hwK, hs, hc, -, hS, hrc, hwP, -, -, -, -, -, -, -, rfl⟩ := hAR
    obtain ⟨-, -, -, hwu, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
    obtain ⟨hft, hvar, hom⟩ := Env.exitCascade_writeAt hget hQ hrK hwK hctK hctK'
      ⟨by simp, by simp⟩ hc hwu (Value.actStored_write hs c') hS hrc
      (fun e => (Value.childAt_adt_headerTy_m335A e).symm) (fun _ _ he => by cases he) rfl
    have hKv : ∀ e, (u.actSet c').visibleChildAt e = none := fun e => by
      cases u with
      | activatedResBorrow => simp [Value.actSet, Value.visibleChildAt]
      | activatedResLoan => simp [Value.actSet, Value.visibleChildAt]
      | _ => simp [Value.actStored] at hs
    exact ⟨hr, hcore, hpre.containerWrite hget hrK hwK (Value.actStored_toBC hs c') hKv hhid hanc,
      hto, hft, hhid, hanc, hvar, hom⟩
  rotate_right 2
  · obtain ⟨hr, hcore, hto, hhid, hanc⟩ := hAM.simInvariantCore hinv
    obtain ⟨x, root, out, Q, u, c, τ_s, ℓ, ρ, hget, -, hQ, -, hrK, hwK, hs, hc, -, -, -, -, hin, -,
      -, rfl⟩ := hAM
    obtain ⟨hft, hvar, hom⟩ := Env.exitCascade_writeMat_m475B hget hQ hrK hwK hs hc hin
    have hKv : ∀ e, (u.actSet (.shrLoan true ℓ ρ c)).visibleChildAt e = none := fun e => by
      cases u with
      | activatedResBorrow => simp [Value.actSet, Value.visibleChildAt]
      | activatedResLoan => simp [Value.actSet, Value.visibleChildAt]
      | _ => simp [Value.actStored] at hs
    exact ⟨hr, hcore, hpre.containerWrite hget hrK hwK (Value.actStored_toBC hs _) hKv hhid hanc,
      hto, hft, hhid, hanc, hvar, hom⟩
  rotate_left 1
  · obtain ⟨hr, hcore, hto, hhid, hanc⟩ := hL.simInvariantCore_outer hinv
    obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
      vs₁, ηs₁, φ₁, T_d₁, hlen₁, f', hget, hQ, hrK, hwK, -, hP, hrc, hwP, -, -, -, -, -, -,
      rfl⟩ := hL
    obtain ⟨hft, hvar, hom⟩ := Env.exitCascade_write hk hget hQ hrK hwK hP hrc hwP
      (fun e => (Value.childAt_adt_header e).symm) (fun _ _ he => by cases he) rfl
    exact ⟨hr, hcore, hpre.foldedWrite hget hrK hwK hhid hanc, hto, hft, hhid, hanc, hvar, hom⟩
  · obtain ⟨hr, hcore, hto, hhid, hanc⟩ := hN.toF.simInvariantCore_outer hinv
    obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
      f', act, hget, hQ, hrK, hwK, -, hP, -, hrc, hwP, -, -, -, rfl⟩ := hN.toF
    obtain ⟨hft, hvar, hom⟩ := Env.exitCascade_write hk hget hQ hrK hwK hP hrc hwP
      (fun e => (Value.childAt_mutBorrow_view e).symm) (fun _ _ he => by cases he) rfl
    exact ⟨hr, hcore, hpre.foldedWrite hget hrK hwK hhid hanc, hto, hft, hhid, hanc, hvar, hom⟩
  · obtain ⟨hr, hcore, hto, hhid, hanc⟩ := hA.simInvariantCore_outer hinv
    obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, hQ, hrK, hwK, hs,
      hc, -, hP, hrc, hwP, -, -, -, -, rfl⟩ := hA
    obtain ⟨-, -, -, hwu, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
    obtain ⟨hft, hvar, hom⟩ := Env.exitCascade_writeAt hget hQ hrK hwK hctK hctK'
      ⟨by simp, by simp⟩ hc hwu (Value.actStored_write hs c') hP hrc
      (fun e => (Value.childAt_mutBorrow_view e).symm) (fun _ _ he => by cases he) rfl
    have hKv : ∀ e, (u.actSet c').visibleChildAt e = none := fun e => by
      cases u with
      | activatedResBorrow => simp [Value.actSet, Value.visibleChildAt]
      | activatedResLoan => simp [Value.actSet, Value.visibleChildAt]
      | _ => simp [Value.actStored] at hs
    exact ⟨hr, hcore, hpre.containerWrite hget hrK hwK (Value.actStored_toBC hs c') hKv hhid hanc,
      hto, hft, hhid, hanc, hvar, hom⟩
  · obtain ⟨hr, hcore, hto, hhid, hanc⟩ := hAL.simInvariantCore_outer hinv
    obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, τ_p, τ_c, β, τ_f, τ'_f,
      c, f', hget, hQ, hrK, hwK, -, hP, hrc, hwP, -, -, -, -, -, -, -, -, rfl⟩ := hAL
    obtain ⟨hft, hvar, hom⟩ := Env.exitCascade_write hk hget hQ hrK hwK hP hrc hwP
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ he => by cases he) rfl
    exact ⟨hr, hcore, hpre.foldedWrite hget hrK hwK hhid hanc, hto, hft, hhid, hanc, hvar, hom⟩
  · obtain ⟨hr, hcore, hto, hhid, hanc⟩ := hDm.toF.simInvariantCore_outer hinv
    obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
      vis, τ_f, τs_f, f', hget, hQ, hrK, hwK, -, hP, hrc, hwP, -, -, -, -, -, rfl⟩ := hDm.toF
    obtain ⟨hft, hvar, hom⟩ := Env.exitCascade_write hk hget hQ hrK hwK hP hrc hwP
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ he => by cases he) rfl
    exact ⟨hr, hcore, hpre.foldedWrite hget hrK hwK hhid hanc, hto, hft, hhid, hanc, hvar, hom⟩
  · obtain ⟨hr, hcore, hto, hhid, hanc⟩ := hNR.simInvariantCore hinv
    obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
      τs'₁, vs₁, ηs₁, φ₁, f', hget, hQ, hrK, hwK, -, hP, hrc, hwP, -, -, -, -, -, -, -, -,
      rfl⟩ := hNR
    obtain ⟨hft, hvar, hom⟩ := Env.exitCascade_write hk hget hQ hrK hwK hP hrc hwP
      (fun e => (Value.childAt_adt_headerTy_m335A e).symm) (fun _ _ he => by cases he) rfl
    exact ⟨hr, hcore, hpre.foldedWrite hget hrK hwK hhid hanc, hto, hft, hhid, hanc, hvar, hom⟩
  · obtain ⟨hr, hcore, hto, hhid, hanc⟩ := hAD.simInvariantCore hinv
    obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hget, hQ,
      hrK, hwK, hs, hc, -, hP, hrc, hwP, -, -, -, -, -, rfl⟩ := hAD
    obtain ⟨-, -, -, hwu, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
    obtain ⟨hft, hvar, hom⟩ := Env.exitCascade_writeAt hget hQ hrK hwK hctK hctK'
      ⟨by simp, by simp⟩ hc hwu (Value.actStored_write hs c')
      (Value.HoldChainTo_m334I.loanSpine P hP) hrc
      (fun e => (Value.childAt_dresKept_m339A e).symm) (fun _ _ he => by cases he) rfl
    have hKv : ∀ e, (u.actSet c').visibleChildAt e = none := fun e => by
      cases u with
      | activatedResBorrow => simp [Value.actSet, Value.visibleChildAt]
      | activatedResLoan => simp [Value.actSet, Value.visibleChildAt]
      | _ => simp [Value.actStored] at hs
    exact ⟨hr, hcore, hpre.containerWrite hget hrK hwK (Value.actStored_toBC hs c') hKv hhid hanc,
      hto, hft, hhid, hanc, hvar, hom⟩
  · obtain ⟨hr, hcore, hto, hhid, hanc⟩ := hAH.simInvariantCore hinv
    obtain ⟨x, root, out, Q, u, c, c', τ_s, S, ℓ, γ, w, hget, hQ, hrK, hwK, hs, hc, -, hS,
      hrc, hwP, -, -, -, rfl⟩ := hAH
    obtain ⟨-, -, -, hwu, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
    obtain ⟨hft, hvar, hom⟩ := Env.exitCascade_writeAt hget hQ hrK hwK hctK hctK'
      ⟨by simp, by simp⟩ hc hwu (Value.actStored_write hs c') hS hrc
      (fun e => (Value.childAt_shrHide_m356B e).symm) (fun _ _ he => by cases he) rfl
    have hKv : ∀ e, (u.actSet c').visibleChildAt e = none := fun e => by
      cases u with
      | activatedResBorrow => simp [Value.actSet, Value.visibleChildAt]
      | activatedResLoan => simp [Value.actSet, Value.visibleChildAt]
      | _ => simp [Value.actStored] at hs
    exact ⟨hr, hcore, hpre.containerWrite hget hrK hwK (Value.actStored_toBC hs c') hKv hhid hanc,
      hto, hft, hhid, hanc, hvar, hom⟩
  · obtain ⟨hr, hcore, hto, hhid, hanc⟩ := hSA.simInvariantCore hinv
    obtain ⟨x, root, out, Q, u, c, c', τ_s, S, a, τ_p, τ_c, β, τ_f, τ'_f, c₁, hget, hQ, hrK, hwK,
      hs, hc, -, hS, hrc, hwP, -, -, -, -, -, -, -, -, rfl⟩ := hSA
    obtain ⟨-, -, -, hwu, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
    obtain ⟨hft, hvar, hom⟩ := Env.exitCascade_writeAt hget hQ hrK hwK hctK hctK'
      ⟨by simp, by simp⟩ hc hwu (Value.actStored_write hs c') hS hrc
      (fun e => (Value.childAt_arlFuture_m424A a τ_p τ_c β τ_f τ'_f c₁ e).symm)
      (fun _ _ he => by cases he) rfl
    have hKv : ∀ e, (u.actSet c').visibleChildAt e = none := fun e => by
      cases u with
      | activatedResBorrow => simp [Value.actSet, Value.visibleChildAt]
      | activatedResLoan => simp [Value.actSet, Value.visibleChildAt]
      | _ => simp [Value.actStored] at hs
    exact ⟨hr, hcore, hpre.containerWrite hget hrK hwK (Value.actStored_toBC hs c') hKv hhid hanc,
      hto, hft, hhid, hanc, hvar, hom⟩
  · obtain ⟨hr, hcore, hto, hhid, hanc⟩ := hNU.simInvariantCore hinv
    obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, h₁, τs₁, vs₁, φ₁,
      T_d₁, f', hget, hQ, hrK, hwK, -, hP, hrc, hwP, -, -, -, -, -, -, rfl⟩ := hNU
    obtain ⟨hft, hvar, hom⟩ := Env.exitCascade_write hk hget hQ hrK hwK hP hrc hwP
      (fun e => (Value.childAt_adt_any_m468A e).symm) (fun _ _ he => by cases he) rfl
    exact ⟨hr, hcore, hpre.foldedWrite hget hrK hwK hhid hanc, hto, hft, hhid, hanc, hvar, hom⟩
  · /- round m477A: ActNUNFOLD (SYNC-A's container, NUNFOLD's node) -/
    obtain ⟨hr, hcore, hto, hhid, hanc⟩ := hAU.simInvariantCore hinv
    obtain ⟨x, root, out, Q, u, c, c', τ_s, S, T, n, hd, τs, vs, φ, T_d, hget, hQ, hrK, hwK,
      hs, hc, -, hS, hrc, hwP, -, -, -, -, -, -, rfl⟩ := hAU
    obtain ⟨-, -, -, hwu, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
    obtain ⟨hft, hvar, hom⟩ := Env.exitCascade_writeAt hget hQ hrK hwK hctK hctK'
      ⟨by simp, by simp⟩ hc hwu (Value.actStored_write hs c') hS hrc
      (fun e => (Value.childAt_adt_any_m468A e).symm) (fun _ _ he => by cases he) rfl
    have hKv : ∀ e, (u.actSet c').visibleChildAt e = none := fun e => by
      cases u with
      | activatedResBorrow => simp [Value.actSet, Value.visibleChildAt]
      | activatedResLoan => simp [Value.actSet, Value.visibleChildAt]
      | _ => simp [Value.actStored] at hs
    exact ⟨hr, hcore, hpre.containerWrite hget hrK hwK (Value.actStored_toBC hs c') hKv hhid hanc,
      hto, hft, hhid, hanc, hvar, hom⟩

/-- **The live cascade keeps everything but `frozen_kill_steps`** (`Env.ExitCascadeStep.facts`,
    along a sequence of steps). -/
theorem Env.exitCascade_chain {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    (h : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁)
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω) :
    Reorg D Δ Γ Ω Γ Ω₁ ∧ Env.SimInvariantCore D Δ Γ Ω₁ ∧ Env.EndPinPremises D Δ Γ Ω₁ ∧
      Ω₁.toBC = Ω.toBC ∧ Call.FrameTransport Ω.outFrames Ω₁.outFrames ∧ Ω₁.hidden = Ω.hidden ∧
      Ω₁.anchors = Ω.anchors ∧
      (∀ {ρ : Path} {name : String} {w : Value},
        EnvRead Ω₁ ρ (.var name w) → EnvRead Ω ρ (.var name w)) ∧
      Ω₁.openMbCount = Ω.openMbCount := by
  induction h with
  | refl => exact ⟨.refl, hinv, hpre, rfl, Call.FrameTransport.refl _, rfl, rfl, id, rfl⟩
  | tail _ hs ih =>
      obtain ⟨hr, hcore, hpre', hto, hft, hhid, hanc, hvar, hom⟩ := ih
      obtain ⟨hr', hcore', hpre'', hto', hft', hhid', hanc', hvar', hom'⟩ :=
        Env.ExitCascadeStep.facts hcore hpre' hs
      exact ⟨hr.trans hr', hcore', hpre'', hto'.trans hto, hft.trans hft', hhid'.trans hhid,
        hanc'.trans hanc, fun hx => hvar (hvar' hx), hom'.trans hom⟩

/-- **PIN of the live step** (design v17 R17.2): an invisible dead mutable borrow at a pin path of
    a named binding, in any frame, with a hidden, unprotected initial lifetime, is pinned with the
    premise from FKS v1's dead clause, outside folded values hiding its chain (R27.16 §1: the
    pinned borrows are the cascade's targets, which are pinnable;
    `Env.SimInvariantPending.pinPremise_invisibleDead`; after NORM this is R17.4's full form). The pin keeps `sim_inv` with pins pending, the pin premises,
    the BC view, the outer frames up to `Call.FrameTransport`, the hidden lifetimes, the anchor
    pairs and the variable payloads, removes a mutable borrow, and carries the caller kill-steps
    (`Call.Env.KillCarry.pin`). Round 41 (PIN-E of `reports/bc3-inv-d2pp.md` §2): or with the
    pin premise given (`hpin`'s right disjunct). -/
theorem Env.exitLivePin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantPending D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    {π : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {v_c : Value} (hget : Ω.bindings[π.pos]? = some (.named x, root))
    (hrr : Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c)) (hpa : root.PinAlong π.projs)
    (hnv : ¬ root.VisibleAlong π.projs)
    (hpin : (α₀ ∈ Ω.hidden ∧ α₀ ∉ Env.prot Γ Ω ∧ ¬ Ω.InsideFoldedHidingChain π α₀) ∨
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC τ_p) :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantPending D Δ Γ Ω' ∧
      Env.EndPinPremises D Δ Γ Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Call.FrameTransport Ω.outFrames Ω'.outFrames ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors.Perm Ω.anchors ∧
      (∀ {ρ : Path} {name : String} {w : Value},
        EnvRead Ω' ρ (.var name w) → EnvRead Ω ρ (.var name w)) ∧
      Ω'.openMbCount < Ω.openMbCount ∧ (∀ K : Env → Prop, Env.PinStable Γ K → K Ω → K Ω') ∧
      ∀ (L Φ : Nat → Finset Lifetime) (Ξ : BC.LftCtx), Call.Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω' := by
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := .base hl hrr
  have hnvis : ¬ Ω.VisiblePath π := by
    rintro ⟨x', root', hget', hva⟩
    rw [hget] at hget'
    cases hget'
    exact hnv hva
  have hsub : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC τ_p := by
    rcases hpin with ⟨hα₀, hnp, hx⟩ | hsub
    · exact hinv.pinPremise_invisibleDead hr hnvis hα₀ hnp hx
    · exact hsub
  obtain ⟨out, hwv⟩ := read_write_exists hrr (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c)
  have hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c)
      (Ω.update π.pos out) := .base hl hwv rfl
  obtain ⟨hr₁, hinv₁, hto₁⟩ :=
    hinv.pinDeadMutBorrow hget hrr hpa hsub hw (.inr hnv)
      (fun π_b ℓ' a₀ p₀ p w hrb hvb ha hnp => by
        obtain ⟨hcb, -⟩ := hinv.hiddenPinnedPending π_b _ hrb hvb a₀
          (by simp [Value.ownInitLfts]) ha hnp
        exact hpre hrb hvb hcb ha hnp)
  have hhid₁ : (Ω.update π.pos out).hidden = Ω.hidden :=
    EnvWrite.hidden_eq hw hr (by simp only [Value.hidden])
  have hanc₁ : (Ω.update π.pos out).anchors.Perm Ω.anchors :=
    EnvWrite.anchors_perm_of_anchorList_eq hw hr
      (by simp only [Value.anchorList, Value.folds])
  refine ⟨Ω.update π.pos out, hr₁, hinv₁, hpre.pin hget hrr hpa hw, hto₁,
    (Call.FrameTransport.of_envWrite_invisible hw hnvis).outFrames, hhid₁, hanc₁,
    fun hx => ?_, EnvWrite.openMbCount_pin hget hrr hpa hw,
    fun K hK hk => hK hinv.hiddenWf hget hrr hpa hw hk,
    fun L Φ Ξ => Call.Env.KillCarry.pin hr hw (fun b r hg => by
      rw [hget] at hg
      cases hg
      exact hnv) hhid₁ (fun q => hanc₁.mem_iff)⟩
  rcases EnvWrite.keepPin_read_back hl hrr hpa hw pin_childAt hx with ⟨_, he⟩ | hx₀ |
    ⟨e, S, y, -, -, -, hwy, hy⟩
  · cases he
  · exact hx₀
  · rw [hwy.pinSpineHead_eq (by simp)] at hy
    simp [Value.pinSpineHead] at hy

end BorrowCheck.LLBCA

end
