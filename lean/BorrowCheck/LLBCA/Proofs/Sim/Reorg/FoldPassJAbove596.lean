module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassDrJ592
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassHideNorm580
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassWrapK588
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFFNormAct574
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassResDesc518

/-!
# The judged-above-`V` dispatch through reservations, both containers (round m596B)

`reports/bc3-wB-m596.md`. Round m593B's `fold_pass_jAboveA_m593B` ran the tracked descent of an
activated container's stored typing towards the first opaque node `V` only along an `SLPathFP`
segment, and left the struct `V`, the ARL `V` with `β = none`, the segment through a live reservation
and the whole fold-field container. Here:

* **RES-DESC-F instead of the `SLPathFP` descent** (`Value.resDescF_m584A`, loan spines through live
  reservations `RL(true)`): the descent reaches `V`, or judges a node `N` at a loan-spine prefix, or
  stops at an X2 reservation (ACT-LIFT in activated content, `Env.PassActSlrCand_m514B`; WRAP-V-RES or
  SLR-W in a fold field, `Env.resX2WrapV_m518B` / `Env.PassSlrWCand_m570B`).
* **Judged above `V`, activated container** (`Env.actJAboveV_m596B`): WRAP-V / the first mutable
  borrow (`Env.actNodeJCandW_m556A`), WRAP-BOX through reservations (`Env.actWrapBoxCandW_m582A`: a
  live reservation below no box is not forgettable), the `⊥`-wrap of an ARB `V` (index-free) or of an
  ARL `V` with a live loan lifetime (`M592I.arlIF`) by `Env.actWrapIdxCoreW_m556A`, WRAP-K
  (`Env.actWrapKCandW_m582A`); the one-constructor existential-free struct `V` is an ActNUNFOLD
  candidate (`Env.ActUnfoldCand_m574B`: its hidden list is empty by well-formedness).
* **Judged above `V`, fold-field container** (`Env.foldJAboveV_m596B`, the activated-`V` twin of
  m593B's "not done"): the same with `Env.nodeJCandW_m518B`, the fold-field WRAP-BOX through
  reservations (`Env.foldWrapBoxCandW_m596B`, NEW), `Env.wrapIdxCoreW_m518B`, `Env.foldWrapKCandW_m588A`;
  the struct `V` is a NUNFOLD candidate (`Env.UnfoldCand_m533B`). Every wrap there is a fold-field X6
  `⊥`-wrap (`Env.FoldCurBotWrap_m326A`).
* Left (`Env.JAboveLeftR_m596B`, `Env.JAboveLeftF_m596B`): RES-DESC-F REACHES `V` (its image `t`, the
  index, the `Write` rebuild — m592I's dispatcher step 3, into `V`'s header image), or it judges a
  node above `V` and `V` is an ARL with loan lifetime `β = none` reached from the judged node along a
  box-free `SLPathFP` path.
* **Round m598B** (`reports/bc3-wB-m598.md`): the wrap of a node needs its LLBCα forgettability at
  its OWN LLBCα index only (the container's re-check reads the judged node's forgettability at the
  judged index), so the ARL with `β = none` is wrapped whenever its view is BC-forgettable at its own
  index (`Env.actWrapAtW_m598B`, `Env.wrapAtW_m598B`); the ARL clause of the leftover is the INDEX
  GAP: the view is forgettable at the descended judged index but not at its own index.
* **Round m602A** (`reports/bc3-wA-m602.md`, after attacker m601C): the wrap takes the ARL's LLBCα
  forgettability itself (`Forgettable.activatedResLoan` reads the CONTENT); the ARL clause of the
  leftover negates THAT (smaller: BC-view forgettability implies it, `Forgettable.of_toBC`).

Proof-only; no rule, invariant or top-level statement changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **The judged node's forgettability and leaf** (the block shared by every wrap producer): a node
    `N` judged by Subtype-Bot or a Dead-Right borrow rule is forgettable at the judged index, and every
    forgettable compatible replacement is below the target. -/
theorem M596B.forgJ {Δ : BC.TyVarCtx} {Γh : BC.LftCtx} {Α' : BC.LftSet} {N t : BC.Ty}
    (hD : D.WellFormed) (hwN : N.WellFormed D Δ) (hj : BC.SubtypeTF.ArlPreJ D Δ Γh Α' N t)
    (hsh : (∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p) :
    BC.Forgettable D Δ Γh Α' false N ∧
      ∀ N', N'.WellFormed D Δ → BC.Forgettable D Δ Γh Α' false N' →
        BC.Compat D N N' → BC.SubtypeTF D Δ Γh Α' N' t := by
  rcases hj with ⟨A, rfl, hjb⟩ | ⟨ρ, τ', rfl, -⟩ | ⟨hdead, hfB, hcomp⟩
  · obtain ⟨hfBC, hcA, hwA⟩ := BC.SubtypeTF.bot_premises hD hwN hjb
    exact ⟨hfBC, fun N' _ hf' hc' => .bot rfl rfl hf' (hcA.trans hc') hwA⟩
  · exfalso
    rcases hsh with ⟨A, hA⟩ | ⟨β, τ'_p, τ'_c, hb | hb⟩
    · cases hA
    · cases hb
    · cases hb
  · exact ⟨hfB, fun N' _ hf' hc' =>
      BC.SubtypeTF.drLeaf_m410I (hcomp.wf_fwd hD hwN) hdead hcomp N' hf' hc'⟩

/-! ### The `⊥`-wrap of a node at its own LLBCα index (round m598B) -/

/-- **WRAP of a node below a descent node in activated content, at the node's OWN index**
    (round m598B; `Env.actWrapIdxCoreW_m556A` with the index-freeness callback replaced by the
    node's forgettability at its LLBCα index): the wrap of `C` needs `C`'s LLBCα forgettability at
    `C`'s LLBCα index only (round m602A, after attacker m601C: the LLBCα judgement itself — for an
    ARL `Forgettable.activatedResLoan` reads its CONTENT, not its BC view; m598B took the BC view's
    forgettability, which implies it by `Forgettable.of_toBC`), and the container's re-check only the
    judged node's forgettability at the judged index (`BC.Forgettable.replace_m361I`). So an index-bound
    node — an ARL whose future names a live shared loan — is wrappable whenever its view is
    forgettable at its own index, whatever the judged index. -/
theorem Env.actWrapAtW_m598B {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q R₁ Rm : PathElems}
    {u c N C : Value} {τ_s : BC.Ty} {Pm : BC.PathElems} {t : BC.Ty} {Α' : BC.LftSet}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q u) (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c)
    (hls₁ : c.LoanSpineAlong false R₁) (hrN : Read c R₁ N)
    (hsm : N.SLPathFP Rm Pm) (hrC : Read N Rm C) (hnd : BC.PathElem.deref ∉ Pm)
    (hforg : Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c (R₁ ++ Rm)) false C)
    (hfN : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false N.toBC)
    (hJ : ∀ N', N'.WellFormed D Δ.toBC → BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false N' →
      BC.Compat D N.toBC N' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N' t)
    (hreb : ∀ N'' c'', Write c R₁ N'' c'' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N''.toBC t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c''.toBC τ_s) :
    ∃ c' : Value, Env.ActWrapCandR_m230I D Δ Γ Ω root Q c τ_s (R₁ ++ Rm) C C.toBC c' := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  have hwfu := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfc := Value.actStored_wellFormed hs hc hwfu
  have hlsC : c.LoanSpineAlong false (R₁ ++ Rm) :=
    Value.LoanSpineAlong.append_m518B R₁ hls₁ hrN hsm.loanSpine
  have hrCf : Read c (R₁ ++ Rm) C := hrN.append hrC
  have hnwfN := Value.WellFormed.read_at_spine hrN hwfc (Value.LoanSpineAlong.foldedSpine R₁ hls₁)
  have hwN : N.toBC.WellFormed D Δ.toBC := (hnwfN.weak hD).toBCWF
  have hwC : C.toBC.WellFormed D Δ.toBC := (hsm.read_toBC hrC).wellFormed hwN
  have hcompT : CompatType D C C.toBC := by
    unfold CompatType
    exact .refl
  obtain ⟨c', hwP⟩ := read_write_exists hrCf (.bot (some C) C.toBC)
  refine ⟨c', hlsC, hrCf, hwP, hforg, hcompT, hwC, ?_⟩
  -- the re-check: the write splits at `N`; `N`'s new view is `N.toBC[Pm ↦ ⊥ C.toBC]`
  obtain ⟨m, m', hm, hwm, hw₀⟩ := Write.split hwP
  cases Read.det hm hrN
  have hrN' := hsm.write_toBC hrC hwm
  have hbto : (Value.bot (some C) C.toBC).toBC = .bot C.toBC := by simp only [Value.toBC]
  rw [hbto] at hrN'
  have hbw : (BC.Ty.bot C.toBC).WellFormed D Δ.toBC := BC.Ty.WellFormed.bot_iff.mpr hwC
  obtain ⟨hwN', hcN'⟩ := BC.Ty.LoanReplaceFP.wf_m348A hrN' hwN hbw
    (.symm (.bot rfl .refl))
  have hnmb : ∀ (R₁' R₂' : BC.PathElems) (a : Option BC.LftVar) (p c : BC.Ty),
      Pm = R₁' ++ .deref :: R₂' → ¬ BC.Ty.LoanAtFP N.toBC R₁' (.mutBorrow a p c) := by
    intro R₁' R₂' a p c hP _
    exact hnd (by rw [hP]; simp)
  have hfN' : BC.Forgettable D Δ.toBC Γh Α' false m'.toBC :=
    BC.Forgettable.replace_m361I hD (fun _ _ => .bot rfl) hrN' hwN hnmb hfN
  exact (hreb m' c' hw₀ (hJ _ hwN' hfN' hcN')).toSubtype

/-- **WRAP of a node below a descent node in a fold field, at the node's OWN index** (round m598B;
    `Env.wrapIdxCoreW_m518B` with the index-freeness callback replaced by the node's BC
    forgettability at its LLBCα index, as `Env.actWrapAtW_m598B`). -/
theorem Env.wrapAtW_m598B {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ R₁ Rm : PathElems}
    {k : Nat} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {f N C : Value}
    {Pm : BC.PathElems} {T_d : BC.TypeDecl} {t : BC.Ty} {Α' : BC.LftSet}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hf : vs[k]? = some f) (hls₁ : f.LoanSpineAlong false R₁) (hrN : Read f R₁ N)
    (hsm : N.SLPathFP Rm Pm) (hrC : Read N Rm C) (hnd : BC.PathElem.deref ∉ Pm)
    (hforg : Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f (R₁ ++ Rm)) false C)
    (hT : D.HasTypeDecl T T_d) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hfN : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false N.toBC)
    (hJ : ∀ N', N'.WellFormed D Δ.toBC → BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false N' →
      BC.Compat D N.toBC N' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N' t)
    (hreb : ∀ N'' f'', Write f R₁ N'' f'' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N''.toBC t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f''.toBC
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ f' : Value,
      Env.FoldWrapCandR_m230I D Δ Γ Ω root Q₀ T n αs τs ηs none k f (R₁ ++ Rm) C C.toBC f' := by
  obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  have hlsC : vs[k].LoanSpineAlong false (R₁ ++ Rm) :=
    Value.LoanSpineAlong.append_m518B R₁ hls₁ hrN hsm.loanSpine
  have hrCf : Read vs[k] (R₁ ++ Rm) C := hrN.append hrC
  have hKspineN : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: R₁) :=
    ⟨vs[k], List.getElem?_eq_getElem hkv, Value.LoanSpineAlong.foldedSpine R₁ hls₁⟩
  have hnwfN := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hkv], hrN⟩) hwfK hKspineN
  have hwN : N.toBC.WellFormed D Δ.toBC := (hnwfN.weak hD).toBCWF
  have hwC : C.toBC.WellFormed D Δ.toBC := (hsm.read_toBC hrC).wellFormed hwN
  have hcompT : CompatType D C C.toBC := by
    unfold CompatType
    exact .refl
  obtain ⟨f', hwP⟩ := read_write_exists hrCf (.bot (some C) C.toBC)
  refine ⟨f', hlsC, hrCf, hwP, hforg, hcompT, hwC, fun T_d' hT' _ => ?_⟩
  cases hT.unique hT'
  -- the re-check: the write splits at `N`; `N`'s new view is `N.toBC[Pm ↦ ⊥ C.toBC]`
  obtain ⟨m, m', hm, hwm, hw₀⟩ := Write.split hwP
  cases Read.det hm hrN
  have hrN' := hsm.write_toBC hrC hwm
  have hbto : (Value.bot (some C) C.toBC).toBC = .bot C.toBC := by simp only [Value.toBC]
  rw [hbto] at hrN'
  have hbw : (BC.Ty.bot C.toBC).WellFormed D Δ.toBC := BC.Ty.WellFormed.bot_iff.mpr hwC
  obtain ⟨hwN', hcN'⟩ := BC.Ty.LoanReplaceFP.wf_m348A hrN' hwN hbw
    (.symm (.bot rfl .refl))
  have hnmb : ∀ (R₁' R₂' : BC.PathElems) (a : Option BC.LftVar) (p c : BC.Ty),
      Pm = R₁' ++ .deref :: R₂' → ¬ BC.Ty.LoanAtFP N.toBC R₁' (.mutBorrow a p c) := by
    intro R₁' R₂' a p c hP _
    exact hnd (by rw [hP]; simp)
  have hfN' : BC.Forgettable D Δ.toBC Γh Α' false m'.toBC :=
    BC.Forgettable.replace_m361I hD (fun _ _ => .bot rfl) hrN' hwN hnmb hfN
  simpa [BC.LftCtx.killOpt] using (hreb m' f' hw₀ (hJ _ hwN' hfN' hcN')).toSubtype

/-! ### Activated container -/

/-- **Judged above an opaque node `V`, in activated content, through reservations** (round m596B; the
    loan-spine twin of `Env.r4bCandR_m589A` and of the `V` cases of `fold_pass_jAboveA_m593B`): the
    node `N` at the loan-spine prefix `R₁` of the content `c` of the activated node `u` (current-frame
    binding) is judged by Subtype-Bot / Dead-Right (`Write` rebuild), no mutable borrow lies on its
    `SLPathFP` continuation along `R₂ ++ U`, and the node `X` at the loan spine `R₂` below `N` is an
    activated node or an unanchored headed fold. Then an (R) candidate of `u` exists (WRAP-BOX through
    reservations, the `⊥`-wrap of an ARB or of an ARL with a live loan lifetime, WRAP-K; round
    m598B: the `⊥`-wrap of an ARL with `β = none` whose view is forgettable at its own LLBCα index),
    or `X` is a one-constructor existential-free struct — an ActNUNFOLD candidate —, or `X` is an
    ARL with `β = none` reached along a box-free `SLPathFP` path whose view is forgettable at some
    index (the descended judged one) but NOT at its own LLBCα index (the index gap). -/
theorem Env.actJAboveV_m596B {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String} {root : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    {Q R₁ R₂ U : PathElems} {u c N X : Value} {τ_s : BC.Ty} {t : BC.Ty} {Α' : BC.LftSet}
    (hQ : root.FoldedSpineAlong Q) (hrK : Read root Q u) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c) (hls₁ : c.LoanSpineAlong false R₁) (hrN : Read c R₁ N)
    (hls₂ : N.LoanSpineAlong false R₂) (hrX : Read N R₂ X)
    (hX : (∃ τ, X.actStored = some τ) ∨
      ∃ (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ : BC.Ty) (τs : List BC.Ty)
        (vs : List Value) (ηs : List Lifetime) (φ : Bool),
        X = .adt T n false (some (αs, θ)) τs vs ηs none φ)
    (hj : BC.SubtypeTF.ArlPreJ D Δ.toBC (Env.hctx Γ Ω) Α' N.toBC t)
    (hsh : (∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p)
    (hreb : ∀ N'' c'', Write c R₁ N'' c'' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N''.toBC t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c''.toBC τ_s)
    (hno : ¬ ∃ (Rm R₃ : PathElems) (Pm : BC.PathElems) (ℓc : LoanId) (αc₀ : Lifetime)
      (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value),
      R₂ ++ U = Rm ++ R₃ ∧ N.SLPathFP Rm Pm ∧ Read N Rm (.mutBorrow ℓc αc₀ αc τc_0 τc wc)) :
    Env.ActHasCandRAt_m230I D Δ Γ Ω root Q u c ((R₁ ++ R₂) ++ U) ∨ Env.ActUnfoldCand_m574B D Ω ∨
      ((∃ (α : Option Lifetime) (τp τc τf : BC.Ty) (v : Value),
          X = .activatedResLoan α τp τc none τf v) ∧
        ∃ P₂, N.SLPathFP R₂ P₂ ∧ BC.PathElem.deref ∉ P₂ ∧
          (∃ Α'' : BC.LftSet, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' false X.toBC) ∧
          ¬ Forgettable D Δ (Env.hctx Γ Ω)
            (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c (R₁ ++ R₂))
            false X) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfu := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfc := Value.actStored_wellFormed hs hc hwfu
  have hnwfN := Value.WellFormed.read_at_spine hrN hwfc (Value.LoanSpineAlong.foldedSpine R₁ hls₁)
  have hwN : N.toBC.WellFormed D Δ.toBC := (hnwfN.weak hD).toBCWF
  have hlsX : c.LoanSpineAlong false (R₁ ++ R₂) :=
    Value.LoanSpineAlong.append_m518B R₁ hls₁ hrN hls₂
  have hrcX : Read c (R₁ ++ R₂) X := hrN.append hrX
  rcases hX with ⟨τ_X, hsX⟩ | ⟨T, n, αs, θ, τs, vs, ηs, φ, rfl⟩
  · /- `X` activated: WRAP-BOX through reservations, else the `⊥`-wrap of `X` -/
    rcases Env.actWrapBoxCandW_m582A hwf hhw hget hQ hrK hs hc hls₁ hrN hls₂ hj hsh hreb hno with
      ⟨Rm, R₃, C, c', hR₂, hcand⟩ | ⟨P₂, hsp, hnd⟩
    · exact .inl ⟨R₁ ++ Rm, R₃ ++ U, τ_s, C, C.toBC, c', by rw [hR₂]; simp, hs, hcand⟩
    obtain ⟨hfN, hJ⟩ := M596B.forgJ hD hwN hj hsh
    cases X with
    | activatedResBorrow α τp β τf v =>
        obtain ⟨c', hcand⟩ := Env.actWrapIdxCoreW_m556A hwf hhw hget hQ hrK hs hc hls₁ hrN hsp
          hrX hnd
          (fun hwC Α'' hf Α => by
            simp only [Value.toBC] at hwC hf ⊢
            exact BC.Forgettable.resBorrow_anyIndex_m382B hD hwC hf Α false)
          hfN hJ hreb
        exact .inl ⟨R₁ ++ R₂, U, τ_s, _, _, c', rfl, hs, hcand⟩
    | activatedResLoan α τp τc β τf v =>
        cases β with
        | none =>
            /- round m598B / m602A: the `⊥`-wrap at the ARL's own index, when it is (LLBCα)
               forgettable there; else the index gap is left -/
            by_cases hFV : Forgettable D Δ (Env.hctx Γ Ω)
                (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c (R₁ ++ R₂))
                false (Value.activatedResLoan α τp τc none τf v)
            · obtain ⟨c', hcand⟩ := Env.actWrapAtW_m598B hwf hget hQ hrK hs hc hls₁ hrN hsp
                hrX hnd hFV hfN hJ hreb
              exact .inl ⟨R₁ ++ R₂, U, τ_s, _, _, c', rfl, hs, hcand⟩
            · obtain ⟨Α'', hf''⟩ := (hsp.read_toBC hrX).forgettableND_m476A hD hnd hwN hfN
              exact .inr (.inr ⟨⟨α, τp, τc, τf, v, rfl⟩, P₂, hsp, hnd, ⟨Α'', hf''⟩, hFV⟩)
        | some b =>
            have hrAll : Read root (Q ++ .loan :: (R₁ ++ R₂))
                (.activatedResLoan α τp τc (some b) τf v) :=
              hrK.append (Read.cons_iff.mpr ⟨c, hc, hrcX⟩)
            have hval : (Value.activatedResLoan α τp τc (some b) τf v).AllValidLifetimes
                (Env.hctx Γ Ω) :=
              (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
            obtain ⟨-, hβv, -⟩ := hval
            have hb : BC.LftLive (Env.hctx Γ Ω) b := by
              rcases hβv with hβ | hβ
              · cases hβ
              · exact hβ
            obtain ⟨c', hcand⟩ := Env.actWrapIdxCoreW_m556A hwf hhw hget hQ hrK hs hc hls₁ hrN hsp
              hrX hnd (M592I.arlIF hD hb) hfN hJ hreb
            exact .inl ⟨R₁ ++ R₂, U, τ_s, _, _, c', rfl, hs, hcand⟩
    | lit | var | tuple | variants | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
    | virtualMutLoan | cyclicResBorrow | resLoan | cyclicResLoan | box | adt | bot | fnPtr
    | ifThenElse => simp [Value.actStored] at hsX
  · /- `X` a fold: WRAP-K / WRAP-BOX, else the struct, an ActNUNFOLD candidate -/
    have hwfX := Value.WellFormed.read_at_spine hrcX hwfc (Value.LoanSpineAlong.foldedSpine _ hlsX)
    obtain ⟨T_d, hT, -, -, -, hn, -, hηs, -⟩ := hwfX
    rcases Env.actWrapKCandW_m582A hwf hhw hget hQ hrK hs hc hls₁ hrN hls₂ hrX hT hj hsh hreb hno
      with ⟨Rm, R₃, C, c', hR₂, hcand⟩ | ⟨h1, h0, -⟩
    · exact .inl ⟨R₁ ++ Rm, R₃ ++ U, τ_s, C, C.toBC, c', by rw [hR₂]; simp, hs, hcand⟩
    · have hn0 : n = 0 := by omega
      subst hn0
      obtain ⟨hlen, -⟩ := hηs rfl
      rw [h0] at hlen
      obtain rfl : ηs = [] := List.eq_nil_of_length_eq_zero hlen
      exact .inr (.inl ⟨i, x, root, u, c, Q, R₁ ++ R₂, τ_s, T, 0, αs, θ, τs, vs, φ, T_d, hcur,
        hget, hQ, hrK, hs, hc, hlsX, hrcX, hT, h0⟩)

/-- Proof-only (round m596B): **what the judged-above-`V` dispatch through reservations leaves at an
    activated container** `u` (read at `Q`, stored type `τ_s`, content `c`) above the first opaque
    node `V` at the loan spine `S` of `c`:
    * RES-DESC-F of `c ≤ τ_s` REACHES `V`: its image `t` at the index `Α'` (filter-tracked, bounded by
      `u`'s index), with the `Write` rebuild, and `V ≤ t` is NOT a node judgement at `V` (no
      Subtype-Bot / RightForget / Dead-Right at `V`: congruence, activation, a peel) — the start of
      m592I's dispatcher step 3 (into `V`'s header image); or
    * it JUDGES a node `N` (loan-spine prefix `R₁`, `Write` rebuild) above `V`, no mutable borrow on
      `N`'s continuation, and `V` is an activated reserved loan with loan lifetime `β = none` reached
      from `N` along a box-free `SLPathFP` path; round m598B: its view is forgettable outside an
      indirection at some index (the judged index descended to `V`) but (round m602A) `V` is NOT
      LLBCα-forgettable at its own LLBCα index
      `Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) c S` (else its `⊥`-wrap is a step,
      `Env.actWrapAtW_m598B`): the index gap — the future `τ_f` names a live shared loan, outside an
      indirection, covered by a member of the judged index only. -/
def Env.JAboveLeftR_m596B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (root : Value)
    (Q : PathElems) (c : Value) (τ_s : BC.Ty) (S : PathElems) (V : Value) : Prop :=
  (∃ (t : BC.Ty) (Α' : BC.LftSet), BC.SubtypeTF D Δ.toBC Γh Α' V.toBC t ∧
    BC.SubtypeTF.DescTgt_m186B D Δ.toBC τ_s t ∧ t.lifetimes ⊆ τ_s.lifetimes ∧
    BC.LftSet.ArlBound Γh (Value.alphaAt Γh ∅ root Q) τ_s Α' ∧
    Value.SrcFiltV_m584A Γh τ_s c S Α' ∧
    (∀ N' c', Write c S N' c' → BC.SubtypeTF D Δ.toBC Γh Α' N'.toBC t →
      BC.SubtypeTF D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q) c'.toBC τ_s) ∧
    ¬ BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' V.toBC t) ∨
  (∃ (R₁ R₂ : PathElems) (N : Value) (P₂ : BC.PathElems) (t : BC.Ty) (Α' : BC.LftSet),
    S = R₁ ++ R₂ ∧ c.LoanSpineAlong false R₁ ∧ Read c R₁ N ∧ N.SLPathFP R₂ P₂ ∧
    BC.PathElem.deref ∉ P₂ ∧ BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' N.toBC t ∧
    ((∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p) ∧
    (∀ N'' c'', Write c R₁ N'' c'' → BC.SubtypeTF D Δ.toBC Γh Α' N''.toBC t →
      BC.SubtypeTF D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q) c''.toBC τ_s) ∧
    (∃ Α'' : BC.LftSet, BC.Forgettable D Δ.toBC Γh Α'' false V.toBC) ∧
    ¬ Forgettable D Δ Γh (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) c S) false V ∧
    ∃ (α : Option Lifetime) (τp τc τf : BC.Ty) (v : Value), V = .activatedResLoan α τp τc none τf v)

/-- **The judged-above-`V` dispatch at an activated container, through reservations** (round m596B;
    replaces `fold_pass_jAboveA_m593B`): RES-DESC-F of the container's stored typing along the loan
    spine `S` to the opaque node `V` (`Value.resDescF_m584A`):
    * a node judgement at a prefix: WRAP-V or an (R) candidate (`Env.actNodeJCandW_m556A`), else
      `Env.actJAboveV_m596B` — an (R) candidate, or the struct `V` (an ActNUNFOLD candidate, refuted
      by `hnUA`), or the ARL `V` with `β = none` (left);
    * X2 at a crossed reservation: ACT-LIFT (`fold_pass_actSlr_m514B`, `rlTrueCount ↓`);
    * `V` reached: left.
    Every step ends in `Env.PassProgressB_m582A` (`rl ↓`, or `rl =` and `mb ↓`). -/
theorem fold_pass_jAboveAR_m596B {Γ₀ : BC.LftCtx} {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path}
    {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    {Q S PV : PathElems} {u c V : Value} {τ_s : BC.Ty}
    (hπ : π_b.projs = Q ++ .loan :: (S ++ PV)) (hrK : Read root Q u)
    (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c)
    (hS : c.LoanSpineAlong false S) (hrV : Read c S V)
    (hV : (∃ τ, V.actStored = some τ) ∨
      ∃ (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ : BC.Ty) (τs : List BC.Ty)
        (vs : List Value) (ηs : List Lifetime) (φ : Bool),
        V = .adt T n false (some (αs, θ)) τs vs ηs none φ)
    (hnUA : ¬ Env.ActUnfoldCand_m574B D Ω) :
    (∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Env.PassProgressB_m582A Ω Ω' π_b ℓ α₀ τ_p_0) ∨
      Env.JAboveLeftR_m596B D Δ (Env.hctx Γ₀ Ω) root Q c τ_s S V := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hpQ : root.PinAlong Q := Value.PinAlong.prefix (B := .loan :: (S ++ PV)) (hπ ▸ hpa)
  have hQs : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
  have hwfu := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQs
  have hwfc := Value.actStored_wellFormed hs hc hwfu
  have hfty : τ_s.WellFormed D Δ.toBC := Value.actStored_tyWf_m473A hs hwfu
  have hcwf : c.toBC.WellFormed D Δ.toBC := (hwfc.weak hD).toBCWF
  have hty : BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q)
      c.toBC τ_s := Value.actStored_hasType_m556A hs hc hwfu
  rcases Value.resDescF_m584A hD _ S (Nat.lt_succ_self _) c V _ τ_s hS hwfc.variantsGuarded_m638 hrV
      hcwf
      (hty.toTransFree hD hcwf) with
    ⟨N, t, Α', hrN, hst, htg, hT', hB, hFv, hrb⟩ |
    ⟨R₁, R₂, N, t, Α', hR, hrN, hj, htg, hT', hB, hrb⟩ |
    ⟨P₁, P₂, ℓ', a₀', a', σ_p, w', vis, b₀, b, σ_f, σs, t, Α', hR, hrRL, hx2, htg, hT', hB, hrb⟩
  · /- `V` reached -/
    cases Read.det hrN hrV
    by_cases hjV : BC.SubtypeTF.ArlPreJ D Δ.toBC (Env.hctx Γ₀ Ω) Α' V.toBC t
    swap
    · exact .inr (.inl ⟨t, Α', hst, htg, hT', hB, hFv, hrb, hjV⟩)
    /- a node judgement AT `V`: the same dispatch with an empty segment -/
    rcases Env.actNodeJCandW_m556A (R₂ := PV) hwf hhw hget hQs hrK hs hc hS hrN
        (fun _ _ _ => hT') (fun _ => htg.1 hD hfty) hjV hrb with
      hW | ⟨Rm, R₃, C, c', hR₂, hcand⟩ | ⟨hsh, hnm⟩
    · obtain ⟨Ω', hstep, hrl, hlt⟩ := fold_pass_wrapVAnyCand_m435A hinv hdvp hcur hget hrr hpa
        (by rw [hπ]; exact hW)
      exact .inl ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
    · obtain ⟨Ω', hstep, hrl, hlt⟩ := fold_pass_actCandR_m481A hinv hdvp hcur hget hrr hpa hπ hrK
        hc ⟨S ++ Rm, R₃, τ_s, C, C.toBC, c', by rw [hR₂, List.append_assoc], hs, hcand⟩
      exact .inl ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
    rcases Env.actJAboveV_m596B (R₂ := []) (U := PV) hwf hhw hget hcur hQs hrK hs hc hS hrN
        trivial (.base rfl rfl) hV hjV hsh hrb hnm with
      hcand | hua | ⟨hX, P₂', hsp, hnd, hfA, hnF⟩
    · obtain ⟨Ω', hstep, hrl, hlt⟩ := fold_pass_actCandR_m481A hinv hdvp hcur hget hrr hpa
        (by rw [hπ, List.append_nil]) hrK hc hcand
      exact .inl ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
    · exact (hnUA hua).elim
    · rw [List.append_nil] at hnF
      exact .inr (.inr ⟨S, [], V, P₂', t, Α', by rw [List.append_nil], hS, hrN, hsp, hnd, hjV, hsh,
        hrb, hfA, hnF, hX⟩)
  · /- a node judgement at a loan-spine prefix -/
    subst hR
    have hls₁ : c.LoanSpineAlong false R₁ := Value.LoanSpineAlong.prefix_m518B hS
    have hls₂ : N.LoanSpineAlong false R₂ := Value.LoanSpineAlong.suffix_m518B R₁ hS hrN
    have hrNV : Read N R₂ V := by
      obtain ⟨N₁, hN₁, hN₁V⟩ := hrV.split
      cases Read.det hN₁ hrN
      exact hN₁V
    have hπ' : π_b.projs = Q ++ .loan :: (R₁ ++ (R₂ ++ PV)) := by
      rw [hπ]
      simp
    have hπ'' : π_b.projs = Q ++ .loan :: ((R₁ ++ R₂) ++ PV) := hπ
    rcases Env.actNodeJCandW_m556A (R₂ := R₂ ++ PV) hwf hhw hget hQs hrK hs hc hls₁ hrN
        (fun _ _ _ => hT') (fun _ => htg.1 hD hfty) hj hrb with
      hW | ⟨Rm, R₃, C, c', hR₂, hcand⟩ | ⟨hsh, hnm⟩
    · obtain ⟨Ω', hstep, hrl, hlt⟩ := fold_pass_wrapVAnyCand_m435A hinv hdvp hcur hget hrr hpa
        (by rw [hπ']; exact hW)
      exact .inl ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
    · obtain ⟨Ω', hstep, hrl, hlt⟩ := fold_pass_actCandR_m481A hinv hdvp hcur hget hrr hpa hπ' hrK
        hc ⟨R₁ ++ Rm, R₃, τ_s, C, C.toBC, c', by rw [hR₂, List.append_assoc], hs, hcand⟩
      exact .inl ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
    rcases Env.actJAboveV_m596B (U := PV) hwf hhw hget hcur hQs hrK hs hc hls₁ hrN hls₂ hrNV hV hj
        hsh hrb hnm with hcand | hua | ⟨hX, P₂', hsp, hnd, hfA, hnF⟩
    · obtain ⟨Ω', hstep, hrl, hlt⟩ := fold_pass_actCandR_m481A hinv hdvp hcur hget hrr hpa hπ'' hrK
        hc hcand
      exact .inl ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
    · exact (hnUA hua).elim
    · exact .inr (.inr ⟨R₁, R₂, N, P₂', t, Α', rfl, hls₁, hrN, hsp, hnd, hj, hsh, hrb, hfA, hnF,
        hX⟩)
  · /- X2 at a crossed reservation: ACT-LIFT -/
    have hls₁ : c.LoanSpineAlong false P₁ := by
      rw [hR] at hS
      exact Value.LoanSpineAlong.prefix_m518B hS
    obtain ⟨e, t', -, -, hcore, hce, hg, hcont, -, hcl⟩ := hx2
    obtain ⟨Ω', hstep, hrl⟩ := fold_pass_actSlr_m514B hinv hdvp ⟨π_b.pos, x, root, Q, u, c, τ_s, P₁,
      ℓ', a₀', a', σ_p, w', vis, b₀, b, σ_f, σs, Α', e, t', hcur, hget, hQs, hrK, hs, hc, hls₁, hrRL,
      hcore, hce, hg, hcont, fun n' c' hw hn' => (hrb n' c' hw (hcl _ hn')).toSubtype⟩
    exact .inl ⟨Ω', hstep, .inl hrl⟩

/-! ### Fold-field container -/

/-- **WRAP-BOX in a fold field through live reservations, any end node** (round m596B; the fold-field
    twin of `Env.actWrapBoxCandW_m582A`, `Env.foldWrapKCandW_m588A` without the WRAP-K case): the node
    `N` at the loan-spine prefix `R₁` of the field `k` judged by Subtype-Bot / Dead-Right, no mutable
    borrow on its `SLPathFP` continuation along `R₂ ++ U`, its segment `R₂` a loan spine: a live
    reservation on the segment forces a box above it (WRAP-BOX), else WRAP-BOX at the first box of the
    `SLPathFP` segment; left: an `SLPathFP` segment with no box. -/
theorem Env.foldWrapBoxCandW_m596B {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String}
    {root : Value} {Q₀ R₁ R₂ U : PathElems} {k : Nat} {T₀ : String} {n₀ : Nat}
    {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty} {τs₀ : List BC.Ty} {vs₀ : List Value}
    {ηs₀ : List Lifetime} {φ₀ : Bool} {f N : Value} {T_d₀ : BC.TypeDecl} {t : BC.Ty}
    {Α' : BC.LftSet}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK₀ : Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀))
    (hf : vs₀[k]? = some f) (hls₁ : f.LoanSpineAlong false R₁) (hrN : Read f R₁ N)
    (hls₂ : N.LoanSpineAlong false R₂) (hT₀ : D.HasTypeDecl T₀ T_d₀)
    (hk' : k < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length)
    (hj : BC.SubtypeTF.ArlPreJ D Δ.toBC (Env.hctx Γ Ω) Α' N.toBC t)
    (hsh : (∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p)
    (hreb : ∀ N'' f'', Write f R₁ N'' f'' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N''.toBC t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f''.toBC
        (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k])
    (hno : ¬ ∃ (Rm R₃ : PathElems) (Pm : BC.PathElems) (ℓc : LoanId) (αc₀ : Lifetime)
      (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value),
      R₂ ++ U = Rm ++ R₃ ∧ N.SLPathFP Rm Pm ∧ Read N Rm (.mutBorrow ℓc αc₀ αc τc_0 τc wc)) :
    (∃ (Rm R₃ : PathElems) (c₀ : Value) (τ_b : BC.Ty) (f' : Value), R₂ = Rm ++ R₃ ∧
      Env.FoldWrapCandR_m230I D Δ Γ Ω root Q₀ T₀ n₀ αs₀ τs₀ ηs₀ none k f (R₁ ++ Rm) c₀ τ_b f') ∨
    ∃ P₂, N.SLPathFP R₂ P₂ ∧ BC.PathElem.deref ∉ P₂ := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have hwfK₀ := Value.WellFormed.read_at_spine hrK₀ (hwf.bindingsWf _ hmem) hQ₀
  have hKspineN : (Value.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀).FoldedSpineAlong
      (.field k :: R₁) :=
    ⟨vs₀[k], List.getElem?_eq_getElem hkv, Value.LoanSpineAlong.foldedSpine R₁ hls₁⟩
  have hnwfN := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs₀[k], by simp [Value.childAt, hkv], hrN⟩) hwfK₀ hKspineN
  have hwN : N.toBC.WellFormed D Δ.toBC := (hnwfN.weak hD).toBCWF
  obtain ⟨hfN, hJ⟩ := M596B.forgJ hD hwN hj hsh
  have hkv' : vs₀[k]? = some vs₀[k] := List.getElem?_eq_getElem hkv
  rcases Value.LoanSpineAlong.splitRes_m515I R₂ N hls₂ hnwfN.variantsGuarded_m638 with ⟨P₂, hsp⟩ |
    ⟨Rr, Rrest, Pr, ℓ', a₀, a, σ_p, v_c, vis, b₀, b, σ_f, σs, rfl, hsr, hru, -⟩
  · rcases hsp.firstDeref_m476A with hnd | ⟨Rb, Rr', Pb, Pr', d, hRb, -, hnd, hsb, hrb, hdk⟩
    · exact .inr ⟨P₂, hsp, hnd⟩
    · rcases hdk with ⟨v, rfl⟩ | ⟨ℓc, αc₀, αc, τc_0, τc, wc, rfl⟩
      · obtain ⟨f', hcand⟩ := Env.wrapIdxCoreW_m518B hwf hhw hget hQ₀ hrK₀ hkv' hls₁ hrN hsb hrb
          hnd
          (fun hwC Α'' hfC Α => by
            simp only [Value.toBC] at hwC hfC ⊢
            exact BC.Forgettable.box_anyIndex_m476A hD hwC hfC Α)
          hT₀ hk' hfN hJ hreb
        exact .inl ⟨Rb, .deref :: Rr', _, _, f', hRb, hcand⟩
      · exact absurd ⟨Rb, .deref :: Rr' ++ U, Pb, ℓc, αc₀, αc, τc_0, τc, wc, by rw [hRb]; simp,
          hsb, hrb⟩ hno
  · rcases hsr.firstDeref_m476A with hnd | ⟨Rb, Rr', Pb, Pr', d, rfl, -, hnd, hsb, hrb, hdk⟩
    · exfalso
      obtain ⟨Α'', hfu⟩ := (hsr.read_toBC hru).forgettableND_m476A hD hnd hwN hfN
      have hwu := (hsr.read_toBC hru).wellFormed hwN
      rw [Value.toBC_resLoanTrue_m515I] at hfu hwu
      obtain ⟨b', rfl, hb'⟩ := Env.resLive_m518B hwf hget hQ₀ hrK₀ hkv'
        (Value.LoanSpineAlong.append_m518B R₁ hls₁ hrN hsr.loanSpine) (hrN.append hru)
      exact BC.resLoan_not_forg_out_m515I hD hwu (BC.LftLive.not_dead_m518B hb') hfu
    · rcases hdk with ⟨v, rfl⟩ | ⟨ℓc, αc₀, αc, τc_0, τc, wc, rfl⟩
      · obtain ⟨f', hcand⟩ := Env.wrapIdxCoreW_m518B hwf hhw hget hQ₀ hrK₀ hkv' hls₁ hrN hsb hrb
          hnd
          (fun hwC Α'' hfC Α => by
            simp only [Value.toBC] at hwC hfC ⊢
            exact BC.Forgettable.box_anyIndex_m476A hD hwC hfC Α)
          hT₀ hk' hfN hJ hreb
        exact .inl ⟨Rb, .deref :: Rr' ++ .loan :: Rrest, _, _, f', by simp, hcand⟩
      · exact absurd ⟨Rb, .deref :: Rr' ++ .loan :: Rrest ++ U, Pb, ℓc, αc₀, αc, τc_0, τc, wc,
          by simp, hsb, hrb⟩ hno

/-- **Judged above an opaque node `V`, in a fold field, through reservations** (round m596B; the
    fold-field twin of `Env.actJAboveV_m596B`, with the activated-`V` producers of m593B's "not done"):
    in the field `k` of the unanchored fold read at `Q₀` (current-frame binding), the node `N` at the
    loan-spine prefix `R₁` is judged by Subtype-Bot / Dead-Right, no mutable borrow on its `SLPathFP`
    continuation along `R₂ ++ U`, the node `X` at the loan spine `R₂` below `N` activated or an
    unanchored headed fold. Then a fold-field (R) candidate exists (WRAP-BOX through reservations, the
    `⊥`-wrap of an ARB or of an ARL with a live loan lifetime by `Env.wrapIdxCoreW_m518B`, WRAP-K /
    WRAP-BOX by `Env.foldWrapKCandW_m588A`), or `X` is a one-constructor existential-free struct — a
    NUNFOLD candidate —, or `X` is an ARL with `β = none` reached along a box-free `SLPathFP` path
    whose view is not forgettable at its own LLBCα index (round m598B: else its `⊥`-wrap at that
    index, `Env.wrapAtW_m598B`, is a candidate). -/
theorem Env.foldJAboveV_m596B {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String}
    {root : Value} (hget : Ω.bindings[i]? = some (.named x, root))
    (hcur : i < Ω.curFrame.bindings.length) {Q₀ R₁ R₂ U : PathElems} {k : Nat} {T₀ : String}
    {n₀ : Nat} {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty} {τs₀ : List BC.Ty} {vs₀ : List Value}
    {ηs₀ : List Lifetime} {φ₀ : Bool} {f N X : Value} {T_d₀ : BC.TypeDecl} {t : BC.Ty}
    {Α' : BC.LftSet}
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK₀ : Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀))
    (hf : vs₀[k]? = some f) (hls₁ : f.LoanSpineAlong false R₁) (hrN : Read f R₁ N)
    (hls₂ : N.LoanSpineAlong false R₂) (hrX : Read N R₂ X)
    (hX : (∃ τ, X.actStored = some τ) ∨
      ∃ (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ : BC.Ty) (τs : List BC.Ty)
        (vs : List Value) (ηs : List Lifetime) (φ : Bool),
        X = .adt T n false (some (αs, θ)) τs vs ηs none φ)
    (hT₀ : D.HasTypeDecl T₀ T_d₀)
    (hk' : k < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length)
    (hj : BC.SubtypeTF.ArlPreJ D Δ.toBC (Env.hctx Γ Ω) Α' N.toBC t)
    (hsh : (∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p)
    (hreb : ∀ N'' f'', Write f R₁ N'' f'' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N''.toBC t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f''.toBC
        (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k])
    (hno : ¬ ∃ (Rm R₃ : PathElems) (Pm : BC.PathElems) (ℓc : LoanId) (αc₀ : Lifetime)
      (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value),
      R₂ ++ U = Rm ++ R₃ ∧ N.SLPathFP Rm Pm ∧ Read N Rm (.mutBorrow ℓc αc₀ αc τc_0 τc wc)) :
    (∃ (Rm R₃ : PathElems) (c₀ : Value) (τ_b : BC.Ty) (f' : Value), R₂ = Rm ++ R₃ ∧
      Env.FoldWrapCandR_m230I D Δ Γ Ω root Q₀ T₀ n₀ αs₀ τs₀ ηs₀ none k f (R₁ ++ Rm) c₀ τ_b f') ∨
    Env.UnfoldCand_m533B D Ω ∨
      ((∃ (α : Option Lifetime) (τp τc τf : BC.Ty) (v : Value),
          X = .activatedResLoan α τp τc none τf v) ∧
        ∃ P₂, N.SLPathFP R₂ P₂ ∧ BC.PathElem.deref ∉ P₂ ∧
          (∃ Α'' : BC.LftSet, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' false X.toBC) ∧
          ¬ Forgettable D Δ (Env.hctx Γ Ω)
            (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f (R₁ ++ R₂))
            false X) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have hkv' : vs₀[k]? = some vs₀[k] := List.getElem?_eq_getElem hkv
  have hwfK₀ := Value.WellFormed.read_at_spine hrK₀ (hwf.bindingsWf _ hmem) hQ₀
  have hlsX : vs₀[k].LoanSpineAlong false (R₁ ++ R₂) :=
    Value.LoanSpineAlong.append_m518B R₁ hls₁ hrN hls₂
  have hrfX : Read vs₀[k] (R₁ ++ R₂) X := hrN.append hrX
  have hKspineX : (Value.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀).FoldedSpineAlong
      (.field k :: (R₁ ++ R₂)) :=
    ⟨vs₀[k], hkv', Value.LoanSpineAlong.foldedSpine _ hlsX⟩
  have hrKX : Read (Value.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀)
      (.field k :: (R₁ ++ R₂)) X :=
    Read.cons_iff.mpr ⟨vs₀[k], by simp [Value.childAt, hkv], hrfX⟩
  rcases hX with ⟨τ_X, hsX⟩ | ⟨T, n, αs, θ, τs, vs, ηs, φ, rfl⟩
  · /- `X` activated: WRAP-BOX through reservations, else the `⊥`-wrap of `X` -/
    rcases Env.foldWrapBoxCandW_m596B hwf hhw hget hQ₀ hrK₀ hkv' hls₁ hrN hls₂ hT₀ hk' hj hsh hreb
        hno with h | ⟨P₂, hsp, hnd⟩
    · exact .inl h
    have hKspineN : (Value.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀).FoldedSpineAlong
        (.field k :: R₁) :=
      ⟨vs₀[k], hkv', Value.LoanSpineAlong.foldedSpine R₁ hls₁⟩
    have hnwfN := Value.WellFormed.read_at_spine
      (Read.cons_iff.mpr ⟨vs₀[k], by simp [Value.childAt, hkv], hrN⟩) hwfK₀ hKspineN
    have hwN : N.toBC.WellFormed D Δ.toBC := (hnwfN.weak hD).toBCWF
    obtain ⟨hfN, hJ⟩ := M596B.forgJ hD hwN hj hsh
    cases X with
    | activatedResBorrow α τp β τf v =>
        obtain ⟨f', hcand⟩ := Env.wrapIdxCoreW_m518B hwf hhw hget hQ₀ hrK₀ hkv' hls₁ hrN hsp hrX
          hnd
          (fun hwC Α'' hfC Α => by
            simp only [Value.toBC] at hwC hfC ⊢
            exact BC.Forgettable.resBorrow_anyIndex_m382B hD hwC hfC Α false)
          hT₀ hk' hfN hJ hreb
        exact .inl ⟨R₂, [], _, _, f', by simp, hcand⟩
    | activatedResLoan α τp τc β τf v =>
        cases β with
        | none =>
            /- round m598B / m602A: the `⊥`-wrap at the ARL's own index, when it is (LLBCα)
               forgettable there; else the index gap is left -/
            by_cases hFV : Forgettable D Δ (Env.hctx Γ Ω)
                (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs₀[k]
                  (R₁ ++ R₂))
                false (Value.activatedResLoan α τp τc none τf v)
            · obtain ⟨f', hcand⟩ := Env.wrapAtW_m598B hwf hget hQ₀ hrK₀ hkv' hls₁ hrN hsp hrX
                hnd hFV hT₀ hk' hfN hJ hreb
              exact .inl ⟨R₂, [], _, _, f', by simp, hcand⟩
            · obtain ⟨Α'', hf''⟩ := (hsp.read_toBC hrX).forgettableND_m476A hD hnd hwN hfN
              exact .inr (.inr ⟨⟨α, τp, τc, τf, v, rfl⟩, P₂, hsp, hnd, ⟨Α'', hf''⟩, hFV⟩)
        | some b =>
            have hrAll : Read root (Q₀ ++ .field k :: (R₁ ++ R₂))
                (.activatedResLoan α τp τc (some b) τf v) := hrK₀.append hrKX
            have hval : (Value.activatedResLoan α τp τc (some b) τf v).AllValidLifetimes
                (Env.hctx Γ Ω) :=
              (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
            obtain ⟨-, hβv, -⟩ := hval
            have hb : BC.LftLive (Env.hctx Γ Ω) b := by
              rcases hβv with hβ | hβ
              · cases hβ
              · exact hβ
            obtain ⟨f', hcand⟩ := Env.wrapIdxCoreW_m518B hwf hhw hget hQ₀ hrK₀ hkv' hls₁ hrN hsp
              hrX hnd (M592I.arlIF hD hb) hT₀ hk' hfN hJ hreb
            exact .inl ⟨R₂, [], _, _, f', by simp, hcand⟩
    | lit | var | tuple | variants | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
    | virtualMutLoan | cyclicResBorrow | resLoan | cyclicResLoan | box | adt | bot | fnPtr
    | ifThenElse => simp [Value.actStored] at hsX
  · /- `X` a fold: WRAP-K / WRAP-BOX, else the struct, a NUNFOLD candidate -/
    have hwfX := Value.WellFormed.read_at_spine hrKX hwfK₀ hKspineX
    obtain ⟨T_d, hT, -, -, -, hn, -, hηs, -⟩ := hwfX
    rcases Env.foldWrapKCandW_m588A hwf hhw hget hQ₀ hrK₀ hkv' hls₁ hrN hls₂ hrX hT hT₀ hk' hj hsh
        hreb hno with h | ⟨h1, h0, -⟩
    · exact .inl h
    · have hn0 : n = 0 := by omega
      subst hn0
      obtain ⟨hlen, -⟩ := hηs rfl
      rw [h0] at hlen
      obtain rfl : ηs = [] := List.eq_nil_of_length_eq_zero hlen
      exact .inr (.inl ⟨i, x, root, Q₀, R₁ ++ R₂, k, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, φ₀, hkv, T, 0,
        αs, θ, τs, vs, φ, T_d, hcur, hget, hQ₀, hrK₀, hlsX, hrfX, hT, h0⟩)

/-- Proof-only (round m596B): **what the judged-above-`V` dispatch through reservations leaves at a
    fold-field container** — the field `k` (value `f`) of the good-headed unanchored fold read at
    `Q₀` (declaration `T_d`, field type `τ_k`), the first opaque node `V` at the loan spine `S` of `f`:
    * RES-DESC-F of `f ≤ τ_k` REACHES `V` (image `t`, index `Α'`, `Write` rebuild), `V ≤ t` not a
      node judgement at `V`; or
    * it JUDGES a node `N` above `V` and `V` is an ARL with `β = none` reached from `N` along a
      box-free `SLPathFP` path, its view forgettable at some index but not at its own LLBCα index
      (round m598B, the index gap). -/
def Env.JAboveLeftF_m596B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (root : Value)
    (Q₀ : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (τs : List BC.Ty)
    (ηs : List Lifetime) (k : Nat) (f : Value) (S : PathElems) (V : Value) : Prop :=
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
      ¬ BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' V.toBC t) ∨
    (∃ (R₁ R₂ : PathElems) (N : Value) (P₂ : BC.PathElems) (t : BC.Ty) (Α' : BC.LftSet),
      S = R₁ ++ R₂ ∧ f.LoanSpineAlong false R₁ ∧ Read f R₁ N ∧ N.SLPathFP R₂ P₂ ∧
      BC.PathElem.deref ∉ P₂ ∧ BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' N.toBC t ∧
      ((∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p) ∧
      (∀ N'' f'', Write f R₁ N'' f'' → BC.SubtypeTF D Δ.toBC Γh Α' N''.toBC t →
        BC.SubtypeTF D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q₀) f''.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
      (∃ Α'' : BC.LftSet, BC.Forgettable D Δ.toBC Γh Α'' false V.toBC) ∧
      ¬ Forgettable D Δ Γh (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) f S) false V ∧
      ∃ (α : Option Lifetime) (τp τc τf : BC.Ty) (v : Value),
        V = .activatedResLoan α τp τc none τf v)

/-- **The judged-above-`V` dispatch at a fold-field container, through reservations** (round m596B;
    m593B's "not done": the fold-field container's positive dispatch): RES-DESC-F of the field typing
    along the loan spine `S` to the opaque node `V` (`Value.resDescF_of_wf_m584A`):
    * a node judgement at a prefix: the fold-field WRAP-V (`Env.nodeJCandW_m518B`), a fold-field X6
      wrap (the first mutable borrow; then `Env.foldJAboveV_m596B`: WRAP-BOX, the ARB / live-ARL wrap,
      WRAP-K), the struct `V` (a NUNFOLD candidate, refuted by `hnUF`), or the ARL `V` with `β = none`
      (left);
    * X2 at a crossed reservation: WRAP-V-RES (`Env.resX2WrapV_m518B`) or SLR-W
      (`Env.PassSlrWCand_m570B`);
    * `V` reached: left. -/
theorem fold_pass_jAboveF_m596B {Γ₀ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) {π_b : Path} {x : String} {root : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root)) (hpa : root.PinAlong π_b.projs)
    {Q₀ S PV : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat} {f V : Value}
    (hπ : π_b.projs = Q₀ ++ .field k :: (S ++ PV))
    (hK : Read root Q₀ (.adt T n false (some (αs, θ)) τs vs ηs none φ)) (hf : vs[k]? = some f)
    (hS : f.LoanSpineAlong false S) (hrV : Read f S V)
    (hV : (∃ τ, V.actStored = some τ) ∨
      ∃ (T' : String) (n' : Nat) (αs' : List (Option Lifetime)) (θ' : BC.Ty) (τs' : List BC.Ty)
        (vs' : List Value) (ηs' : List Lifetime) (φ' : Bool),
        V = .adt T' n' false (some (αs', θ')) τs' vs' ηs' none φ')
    (hnUF : ¬ Env.UnfoldCand_m533B D Ω) :
    Env.FoldCurBotWrap_m326A D Δ Γ₀ Ω root π_b ∨
      Env.FoldWrapVAnyCand_m433A D Δ Γ₀ Ω root π_b.projs ∨ Env.PassSlrWCand_m570B D Δ Γ₀ Ω ∨
      Env.JAboveLeftF_m596B D Δ (Env.hctx Γ₀ Ω) root Q₀ T n αs τs ηs k f S V := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have hkv' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hkv
  have hpa₀ : root.PinAlong (Q₀ ++ .field k :: (S ++ PV)) := hπ ▸ hpa
  have hQ₀ : root.FoldedSpineAlong Q₀ :=
    Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
  have hwfK := Value.WellFormed.read_at_spine hK (hwf.bindingsWf _ hmem) hQ₀
  obtain ⟨T_d, hT, hk', hout⟩ := Value.resDescF_of_wf_m584A hD hwfK hkv hS hrV
  rcases hout with ⟨N, t, Α', hrN, hst, htg, hT', hB, hFv, hrb⟩ |
    ⟨R₁, R₂, N, t, Α', hR, hrN, hj, htg, hT', hB, hrb⟩ |
    ⟨P₁, P₂, ℓ', a₀', a', σ_p, w', vis, b₀, b, σ_f, σs, t, Α', hR, hrRL, hx2, htg, hT', hB, hrb⟩
  · /- `V` reached -/
    cases Read.det hrN hrV
    by_cases hjV : BC.SubtypeTF.ArlPreJ D Δ.toBC (Env.hctx Γ₀ Ω) Α' V.toBC t
    swap
    · exact .inr (.inr (.inr ⟨T_d, hT, hk', .inl ⟨t, Α', hst, htg, hT', hB, hFv, hrb, hjV⟩⟩))
    /- a node judgement AT `V`: the same dispatch with an empty segment -/
    rcases Env.nodeJCandW_m518B (R₂ := PV) hwf hhw hget hQ₀ hK hkv' hS hrN hT hk'
        (.inr (.inr htg)) hjV hrb with
      hfwv | ⟨Rm, R₃, c₀, τ_b, f', hR₂, hcand⟩ | ⟨hsh, hnm⟩
    · exact .inr (.inl (by rw [hπ]; exact hfwv))
    · refine .inl (Env.FoldWrapCandR_m230I.curBotWrap_m518B (S := R₃) hcur ?_ hK hkv' hcand)
      rw [hπ, hR₂, List.append_assoc]
    rcases Env.foldJAboveV_m596B (R₂ := []) (U := PV) hwf hhw hget hcur hQ₀ hK hkv' hS hrN trivial
        (.base rfl rfl) hV hT hk' hjV hsh hrb hnm with
      ⟨Rm, R₃, c₀, τ_b, f', hR₂, hcand⟩ | huf | ⟨hX, P₂', hsp, hnd, hfA, hnF⟩
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hR₂.symm
      refine .inl (Env.FoldWrapCandR_m230I.curBotWrap_m518B (S := PV) hcur ?_ hK hkv' hcand)
      rw [hπ, List.append_nil]
    · exact (hnUF huf).elim
    · rw [List.append_nil] at hnF
      exact .inr (.inr (.inr ⟨T_d, hT, hk', .inr ⟨S, [], V, P₂', t, Α', by rw [List.append_nil],
        hS, hrN, hsp, hnd, hjV, hsh, hrb, hfA, hnF, hX⟩⟩))
  · /- a node judgement at a loan-spine prefix -/
    subst hR
    have hls₁ : vs[k].LoanSpineAlong false R₁ := Value.LoanSpineAlong.prefix_m518B hS
    have hls₂ : N.LoanSpineAlong false R₂ := Value.LoanSpineAlong.suffix_m518B R₁ hS hrN
    have hrNV : Read N R₂ V := by
      obtain ⟨N₁, hN₁, hN₁V⟩ := hrV.split
      cases Read.det hN₁ hrN
      exact hN₁V
    rcases Env.nodeJCandW_m518B (R₂ := R₂ ++ PV) hwf hhw hget hQ₀ hK hkv' hls₁ hrN hT hk'
        (.inr (.inr htg)) hj hrb with
      hfwv | ⟨Rm, R₃, c₀, τ_b, f', hR₂, hcand⟩ | ⟨hsh, hnm⟩
    · refine .inr (.inl ?_)
      rw [hπ]
      simpa only [List.append_assoc] using hfwv
    · refine .inl (Env.FoldWrapCandR_m230I.curBotWrap_m518B (S := R₃) hcur ?_ hK hkv' hcand)
      rw [hπ, List.append_assoc, hR₂, List.append_assoc]
    rcases Env.foldJAboveV_m596B (U := PV) hwf hhw hget hcur hQ₀ hK hkv' hls₁ hrN hls₂ hrNV hV hT
        hk' hj hsh hrb hnm with
      ⟨Rm, R₃, c₀, τ_b, f', hR₂, hcand⟩ | huf | ⟨hX, P₂', hsp, hnd, hfA, hnF⟩
    · refine .inl (Env.FoldWrapCandR_m230I.curBotWrap_m518B (S := R₃ ++ PV) hcur ?_ hK hkv' hcand)
      rw [hπ, hR₂]
      simp only [List.append_assoc]
    · exact (hnUF huf).elim
    · exact .inr (.inr (.inr ⟨T_d, hT, hk', .inr ⟨R₁, R₂, N, P₂', t, Α', rfl, hls₁, hrN, hsp, hnd,
        hj, hsh, hrb, hfA, hnF, hX⟩⟩))
  · /- X2 at a crossed reservation: WRAP-V-RES when its side conditions hold, else SLR-W -/
    have hls₁ : vs[k].LoanSpineAlong false P₁ := by
      rw [hR] at hS
      exact Value.LoanSpineAlong.prefix_m518B hS
    obtain ⟨b', rfl, hb'⟩ := Env.resLive_m518B hwf hget hQ₀ hK hkv' hls₁ hrRL
    by_cases hff : BC.Forgettable D Δ.toBC (Env.hctx Γ₀ Ω) ∅ true (latestFuture σ_f σs)
    · refine .inr (.inl ?_)
      have hπ' : π_b.projs = Q₀ ++ .field k :: (P₁ ++ .loan :: (P₂ ++ PV)) := by
        rw [hπ, hR]
        simp
      rw [hπ']
      exact Env.resX2WrapV_m518B hwf hhw hget hQ₀ hK hkv' hls₁ hrRL hT hk' hx2 hrb hx2.recheck
        BC.LftLe.refl hb' hff
    · exact .inr (.inr (.inl ⟨π_b.pos, x, root, Q₀, P₁, T, n, αs, θ, τs, vs, ηs, φ, k, T_d,
        ℓ', a₀', a', σ_p, w', vis, b₀, some b', σ_f, σs, t, Α', hcur, hget, hQ₀, hK, hkv, hls₁,
        hrRL, hT, hk', hx2, hrb⟩))

end BorrowCheck.LLBCA

end
