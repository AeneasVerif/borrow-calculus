module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ResDesc515
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.WrapViaMB362
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ChainWrapK476
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FoldedFieldsAtEmpty

/-!
# `Write`-based wraps below a node of RES-DESC (round m518B, R-RES)

`reports/bc3-wB-m518.md`. The candidate-agnostic producers shared by the fold pass
(`FoldPassResDesc518.lean`) and the End exit (`ExitLive.lean`, round m518B block) when the field
descent goes through live reservations (`Value.resDesc_m515I`): the node of a judgement lies at a
LOAN-SPINE prefix of the field, possibly in the current of a crossed reservation, and the descent's
rebuild is stated by `Write`.

* `Env.wrapViaMB_coreJW_m518B` / `Env.wrapIdxCoreW_m518B` — WRAP-MB / WRAP-BOX cores
  (`Env.wrapViaMB_coreJ_m410I` / `Env.wrapIdxCore_m476A`, `Write`-based).
* `Env.resLive_m518B` — a crossed reservation's loan lifetime is live.
* `Env.s1Cand_m518B` — (S1) is empty: a Bot / Dead-Right node with no mutable borrow on its
  `SLPathFP` continuation has a box above the first live reservation below it (WRAP-BOX).

Proof-only; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-- One step of a loan spine with another continuation below the same child (round m518B; local
    copy of `Value.LoanSpineAlong.cons_m116C`, `HidingShapesAct116.lean`, which `ExitLive` cannot
    import). -/
theorem Value.LoanSpineAlong.cons_m518B {act : Bool} {v c : Value} {e : PathElem}
    {Q Q' : PathElems} (h : v.LoanSpineAlong act (e :: Q)) (hc : v.childAt e = some c)
    (h' : c.LoanSpineAlong act Q') : v.LoanSpineAlong act (e :: Q') := by
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          exact ⟨c, hc, h'⟩
      | _ => exact h.elim
  | variants T n τs vs V =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          exact ⟨c, hc, h'⟩
      | _ => exact h.elim
  | box w =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h'
      | _ => exact h.elim
  | mutBorrow _ _ _ _ _ w =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h'
      | _ => exact h.elim
  | adt T n cons hd τs vs ηs ζ φ =>
      cases cons with
      | true =>
          cases e with
          | field i =>
              simp only [Value.childAt] at hc
              exact ⟨c, hc, h'⟩
          | _ => exact h.elim
      | false => simp [Value.LoanSpineAlong] at h
  | fakeMutLoan _ w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h'
      | _ => exact h.elim
  | shrLoan _ _ _ w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h'
      | _ => exact h.elim
  | resLoan res _ _ _ _ w _ _ _ _ _ =>
      cases res with
      | true =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact h'
          | _ => exact h.elim
      | false => simp [Value.LoanSpineAlong] at h
  | ifThenElse _ _ w _ _ =>
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h'
      | _ => exact h.elim
  | activatedResBorrow _ _ _ _ w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨h.1, h'⟩
      | _ => exact h.elim
  | activatedResLoan _ _ _ _ _ w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨h.1, h'⟩
      | _ => exact h.elim
  | _ => simp [Value.LoanSpineAlong] at h

/-- **A loan spine to a node, then a loan spine below it, is a loan spine** (round m518B; local
    copy of `Value.LoanSpineAlong.append_m116C`). -/
theorem Value.LoanSpineAlong.append_m518B {act : Bool} :
    ∀ (R : PathElems) {v x : Value} {P : PathElems}, v.LoanSpineAlong act R → Read v R x →
      x.LoanSpineAlong act P → v.LoanSpineAlong act (R ++ P)
  | [], v, x, P, _, hr, hx => by
      cases Read.det hr (.base rfl rfl)
      exact hx
  | e :: R, _, _, _, h, hr, hx => by
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      exact h.cons_m518B hc (Value.LoanSpineAlong.append_m518B R (h.child hc).1 hcr hx)

/-- A loan spine through `R ++ P` continues through `P` from the node read at `R` (round m518B;
    local copy of `Value.LoanSpineAlong.suffix_m404B`). -/
theorem Value.LoanSpineAlong.suffix_m518B {act : Bool} :
    ∀ (R : PathElems) {v x : Value} {P : PathElems}, v.LoanSpineAlong act (R ++ P) →
      Read v R x → x.LoanSpineAlong act P
  | [], v, x, P, h, hr => by
      cases Read.det hr (.base rfl rfl)
      exact h
  | e :: R, v, x, P, h, hr => by
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      exact Value.LoanSpineAlong.suffix_m518B R (Value.LoanSpineAlong.child h hc).1 hcr


/-- **A crossed reservation's loan lifetime is live** (round m518B; m499I's remark): at a loan-spine
    position of a fold field, the reservation's well-formedness gives `β₀ ≤ β` and its validity gives
    `β₀` live, so `β` is a live lifetime. -/
theorem Env.resLive_m518B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q P₁ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {c : Value}
    {ℓ' : LoanId} {a₀ : Lifetime} {a : Option Lifetime} {σ_p : BC.Ty} {v_c : Value} {vis : Bool}
    {b₀ : Lifetime} {b : Option Lifetime} {σ_f : BC.Ty} {σs : List BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : vs[k]? = some c)
    (hls₁ : c.LoanSpineAlong false P₁)
    (hrN : Read c P₁ (.resLoan true ℓ' a₀ a σ_p v_c vis b₀ b σ_f σs)) :
    ∃ b' : Lifetime, b = some b' ∧ BC.LftLive (Env.hctx Γ Ω) b' := by
  obtain ⟨hkl, rfl⟩ := List.getElem?_eq_some_iff.mp hk
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: P₁) :=
    ⟨vs[k], List.getElem?_eq_getElem hkl, Value.LoanSpineAlong.foldedSpine P₁ hls₁⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hkl], hrN⟩) hwfK hKspine
  have hrAll : Read root (Q ++ .field k :: P₁) (.resLoan true ℓ' a₀ a σ_p v_c vis b₀ b σ_f σs) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkl) rfl hrN)
  have halN : (Value.resLoan true ℓ' a₀ a σ_p v_c vis b₀ b σ_f σs).AllValidLifetimes
      (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  obtain ⟨-, h2, -⟩ := hnwf
  obtain ⟨-, -, hb₀, -⟩ := halN
  have hb : BC.LftLiveOpt (Env.hctx Γ Ω) b :=
    BC.LftLiveOpt.of_le (show BC.LftLiveOpt (Env.hctx Γ Ω) (some b₀) from hb₀) h2
  cases b with
  | none => exact hb.elim
  | some b' => exact ⟨b', rfl, hb⟩


/-- `¬ dead` of a live lifetime. -/
theorem BC.LftLive.not_dead_m518B {Γ : BC.LftCtx} {b : Lifetime} (h : BC.LftLive Γ b) :
    ¬ BC.LftDead Γ (some b) := by
  intro hd
  cases hd with
  | dead he hn =>
      cases he
      exact hn h
  | emptyDead he => cases he


/-- **WRAP-MB core, `Write`-based** (round m518B; `Env.wrapViaMB_coreJ_m410I` with the node `N` at a
    LOAN-SPINE prefix `R₁` of the field — possibly inside the current of a crossed reservation — and
    the descent's rebuild at `N` stated by `Write`). -/
theorem Env.wrapViaMB_coreJW_m518B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q₀ R₁ Rm : PathElems} {k : Nat} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {f N : Value} {Pm : BC.PathElems} {T_d : BC.TypeDecl}
    {t : BC.Ty} {Α' : BC.LftSet} {ℓc : LoanId} {αc₀ : Lifetime} {αc : Option Lifetime}
    {τc_0 τc : BC.Ty} {wc : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hf : vs[k]? = some f) (hls₁ : f.LoanSpineAlong false R₁) (hrN : Read f R₁ N)
    (hsm : N.SLPathFP Rm Pm) (hrC : Read N Rm (.mutBorrow ℓc αc₀ αc τc_0 τc wc))
    (hnmb : ∀ (R₁' R₂' : BC.PathElems) (a : Option BC.LftVar) (p c : BC.Ty),
      Pm = R₁' ++ .deref :: R₂' → ¬ BC.Ty.LoanAtFP N.toBC R₁' (.mutBorrow a p c))
    (hT : D.HasTypeDecl T T_d) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hfN : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false N.toBC)
    (hJ : ∀ N', N'.WellFormed D Δ.toBC → BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false N' →
      BC.Compat D N.toBC N' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N' t)
    (hreb : ∀ N'' f'', Write f R₁ N'' f'' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N''.toBC t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f''.toBC
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ f' : Value, f.LoanSpineAlong false (R₁ ++ Rm) ∧
      Read f (R₁ ++ Rm) (.mutBorrow ℓc αc₀ αc τc_0 τc wc) ∧
      Write f (R₁ ++ Rm) (.bot (some (.mutBorrow ℓc αc₀ αc τc_0 τc wc))
        (Value.mutBorrow ℓc αc₀ αc τc_0 τc wc).toBC) f' ∧
      Forgettable D Δ (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f (R₁ ++ Rm)) false
        (.mutBorrow ℓc αc₀ αc τc_0 τc wc) ∧
      CompatType D (.mutBorrow ℓc αc₀ αc τc_0 τc wc)
        (Value.mutBorrow ℓc αc₀ αc τc_0 τc wc).toBC ∧
      BC.Ty.WellFormed D Δ.toBC (Value.mutBorrow ℓc αc₀ αc τc_0 τc wc).toBC ∧
      ∀ T_d', D.HasTypeDecl T T_d' →
        ∀ (_hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f'.toBC
            (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] := by
  obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  set C : Value := .mutBorrow ℓc αc₀ αc τc_0 τc wc
  have hCto : C.toBC = .mutBorrow αc τc wc.toBC := by simp only [C, Value.toBC]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  -- the path to `C`
  have hlsC : vs[k].LoanSpineAlong false (R₁ ++ Rm) :=
    Value.LoanSpineAlong.append_m518B R₁ hls₁ hrN hsm.loanSpine
  have hrCf : Read vs[k] (R₁ ++ Rm) C := hrN.append hrC
  -- `N`'s BC view is well formed (the LLBCα node is)
  have hKspineN : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: R₁) :=
    ⟨vs[k], List.getElem?_eq_getElem hkv, Value.LoanSpineAlong.foldedSpine R₁ hls₁⟩
  have hnwfN := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hkv], hrN⟩) hwfK hKspineN
  have hwN : N.toBC.WellFormed D Δ.toBC := (hnwfN.weak hD).toBCWF
  have hLC := hsm.read_toBC hrC
  have hwC : C.toBC.WellFormed D Δ.toBC := hLC.wellFormed hwN
  -- `C`'s forgettability, index-free
  obtain ⟨Α'', ins'', hfC⟩ := hLC.forgettable_m362B hD hwN hfN
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: (R₁ ++ Rm)) :=
    ⟨vs[k], List.getElem?_eq_getElem hkv, Value.LoanSpineAlong.foldedSpine _ hlsC⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hkv], hrCf⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hkv] at hnwf
  have hrAll : Read root (Q₀ ++ .field k :: (R₁ ++ Rm)) C :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkv) rfl hrCf)
  have hEN : EnvRead Ω ⟨i, Q₀ ++ .field k :: (R₁ ++ Rm)⟩ C := .base hl hrAll
  have halN : C.AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : C.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q₀ ++ .field k :: (R₁ ++ Rm) := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    have h2 := (Value.LoanSpineAlong.foldedSpine _ hlsC).var_bot_not_mem.2
    simp only [List.mem_append, not_or] at h2
    exact ⟨hQ₀.var_bot_not_mem.2, h2⟩
  have hancN : C.AnchorsDead Γh := Read.anchorsDead_of_binding hhw hmem hrAll hbot
  have hfC' : BC.Forgettable D Δ.toBC Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) vs[k] (R₁ ++ Rm)) false C.toBC := by
    rw [hCto] at hfC hwC ⊢
    exact BC.Forgettable.mutBorrow_anyIndex_m361I hD hwC hfC _ _
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfC' hHLN hancN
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
  have hfN' : BC.Forgettable D Δ.toBC Γh Α' false m'.toBC :=
    BC.Forgettable.replace_m361I hD (fun _ _ => .bot rfl) hrN' hwN hnmb hfN
  exact (hreb m' f' hw₀ (hJ _ hwN' hfN' hcN')).toSubtype



/-- **WRAP of an index-free node below a descent node, `Write`-based** (round m518B;
    `Env.wrapIdxCore_m476A` with the node `N` at a LOAN-SPINE prefix and a `Write`-based rebuild). -/
theorem Env.wrapIdxCoreW_m518B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q₀ R₁ Rm : PathElems} {k : Nat} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {f N C : Value} {Pm : BC.PathElems} {T_d : BC.TypeDecl}
    {t : BC.Ty} {Α' : BC.LftSet}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hf : vs[k]? = some f) (hls₁ : f.LoanSpineAlong false R₁) (hrN : Read f R₁ N)
    (hsm : N.SLPathFP Rm Pm) (hrC : Read N Rm C) (hnd : BC.PathElem.deref ∉ Pm)
    (hIF : C.toBC.WellFormed D Δ.toBC → ∀ Α'' : BC.LftSet,
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' false C.toBC →
      ∀ Α : BC.LftSet, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α false C.toBC)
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
  -- the path to `C`
  have hlsC : vs[k].LoanSpineAlong false (R₁ ++ Rm) :=
    Value.LoanSpineAlong.append_m518B R₁ hls₁ hrN hsm.loanSpine
  have hrCf : Read vs[k] (R₁ ++ Rm) C := hrN.append hrC
  have hKspineN : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: R₁) :=
    ⟨vs[k], List.getElem?_eq_getElem hkv, Value.LoanSpineAlong.foldedSpine R₁ hls₁⟩
  have hnwfN := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hkv], hrN⟩) hwfK hKspineN
  have hwN : N.toBC.WellFormed D Δ.toBC := (hnwfN.weak hD).toBCWF
  have hLC := hsm.read_toBC hrC
  have hwC : C.toBC.WellFormed D Δ.toBC := hLC.wellFormed hwN
  -- `C`'s forgettability outside an indirection, index-free
  obtain ⟨Α'', hfC⟩ := hLC.forgettableND_m476A hD hnd hwN hfN
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: (R₁ ++ Rm)) :=
    ⟨vs[k], List.getElem?_eq_getElem hkv, Value.LoanSpineAlong.foldedSpine _ hlsC⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hkv], hrCf⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hkv] at hnwf
  have hrAll : Read root (Q₀ ++ .field k :: (R₁ ++ Rm)) C :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkv) rfl hrCf)
  have hEN : EnvRead Ω ⟨i, Q₀ ++ .field k :: (R₁ ++ Rm)⟩ C := .base hl hrAll
  have halN : C.AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : C.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q₀ ++ .field k :: (R₁ ++ Rm) := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    have h2 := (Value.LoanSpineAlong.foldedSpine _ hlsC).var_bot_not_mem.2
    simp only [List.mem_append, not_or] at h2
    exact ⟨hQ₀.var_bot_not_mem.2, h2⟩
  have hancN : C.AnchorsDead Γh := Read.anchorsDead_of_binding hhw hmem hrAll hbot
  have hfC' : BC.Forgettable D Δ.toBC Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) vs[k] (R₁ ++ Rm)) false C.toBC :=
    hIF hwC Α'' hfC _
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfC' hHLN hancN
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


/-- **(S1) is empty through live reservations** (round m518B): a Subtype-Bot / Dead-Right node
    judgement at a node `N` of a loan-spine prefix `R₁` of the field (with its `Write`-based
    rebuild), above the subject `M` (a mutable borrow at `R₁ ++ R₂`), with no mutable borrow on
    `N`'s `SLPathFP` continuation along `R₂`: the continuation reaches a live reservation `u`
    before `M` (else `M` itself is such a borrow); `N` is forgettable OUTSIDE an indirection, so is
    every node below it until the first `deref` (`BC.Ty.LoanAtFP.forgettableND_m476A`), and a live
    reservation is not (`BC.resLoan_not_forg_out_m515I`, its loan lifetime live by
    `Env.resLive_m518B`): so a box lies between `N` and `u` — WRAP-BOX (`Env.wrapIdxCoreW_m518B`,
    `BC.Forgettable.box_anyIndex_m476A`) is an (R) candidate of the field. -/
theorem Env.s1Cand_m518B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q₀ R₁ R₂ : PathElems} {k : Nat} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {f N : Value} {T_d : BC.TypeDecl}
    {t : BC.Ty} {Α' : BC.LftSet} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hf : vs[k]? = some f) (hls : f.LoanSpineAlong false (R₁ ++ R₂))
    (hrM : Read f (R₁ ++ R₂) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hrN : Read f R₁ N)
    (hT : D.HasTypeDecl T T_d) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hj : BC.SubtypeTF.ArlPreJ D Δ.toBC (Env.hctx Γ Ω) Α' N.toBC t)
    (hsh : (∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p)
    (hreb : ∀ N'' f'', Write f R₁ N'' f'' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N''.toBC t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f''.toBC
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hno : ¬ ∃ (Rm R₃ : PathElems) (Pm : BC.PathElems) (ℓc : LoanId) (αc₀ : Lifetime)
      (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value),
      R₂ = Rm ++ R₃ ∧ N.SLPathFP Rm Pm ∧ Read N Rm (.mutBorrow ℓc αc₀ αc τc_0 τc wc)) :
    ∃ (Rm R₃ : PathElems) (c₀ : Value) (τ_b : BC.Ty) (f' : Value), R₂ = Rm ++ R₃ ∧
      Env.FoldWrapCandR_m230I D Δ Γ Ω root Q₀ T n αs τs ηs none k f (R₁ ++ Rm) c₀ τ_b f' := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  set Γh := Env.hctx Γ Ω
  obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  have hls₁ : vs[k].LoanSpineAlong false R₁ := Value.LoanSpineAlong.prefix_m518B hls
  have hKspineN : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: R₁) :=
    ⟨vs[k], List.getElem?_eq_getElem hkv, Value.LoanSpineAlong.foldedSpine R₁ hls₁⟩
  have hnwfN := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hkv], hrN⟩) hwfK hKspineN
  have hwN : N.toBC.WellFormed D Δ.toBC := (hnwfN.weak hD).toBCWF
  -- the node's forgettability at the descent's index and the leaf
  obtain ⟨hfN, hJ⟩ : BC.Forgettable D Δ.toBC Γh Α' false N.toBC ∧
      ∀ N', N'.WellFormed D Δ.toBC → BC.Forgettable D Δ.toBC Γh Α' false N' →
        BC.Compat D N.toBC N' → BC.SubtypeTF D Δ.toBC Γh Α' N' t := by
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
  have hlsN : N.LoanSpineAlong false R₂ := Value.LoanSpineAlong.suffix_m518B R₁ hls hrN
  have hrNM : Read N R₂ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    obtain ⟨N₁, hN₁, hN₁M⟩ := hrM.split
    cases Read.det hN₁ hrN
    exact hN₁M
  rcases Value.LoanSpineAlong.splitRes_m515I R₂ N hlsN hnwfN.variantsGuarded_m638 with ⟨P₂, hs⟩ |
    ⟨Rr, Rrest, Pr, ℓ', a₀, a, σ_p, v_c, vis, b₀, b, σ_f, σs, rfl, hsr, hru, -⟩
  · exact absurd ⟨R₂, [], P₂, ℓ, α₀, α, τ_p_0, τ_p, w, by simp, hs, hrNM⟩ hno
  · rcases hsr.firstDeref_m476A with hnd | ⟨Rb, Rr', Pb, Pr', d, rfl, -, hnd, hsb, hrb, hdk⟩
    · /- no indirection between `N` and the live reservation: impossible -/
      exfalso
      obtain ⟨Α'', hfu⟩ := (hsr.read_toBC hru).forgettableND_m476A hD hnd hwN hfN
      have hwu := (hsr.read_toBC hru).wellFormed hwN
      rw [Value.toBC_resLoanTrue_m515I] at hfu hwu
      obtain ⟨b', rfl, hb'⟩ := Env.resLive_m518B hwf hget hQ₀ hrK (List.getElem?_eq_getElem hkv)
        (Value.LoanSpineAlong.prefix_m518B (S := .loan :: Rrest)
          (by simpa only [List.append_assoc] using hls)) (hrN.append hru)
      exact BC.resLoan_not_forg_out_m515I hD hwu (BC.LftLive.not_dead_m518B hb') hfu
    · rcases hdk with ⟨v, rfl⟩ | ⟨ℓc, αc₀, αc, τc_0, τc, wc, rfl⟩
      · obtain ⟨f', hc⟩ := Env.wrapIdxCoreW_m518B hwf hhw hget hQ₀ hrK
          (List.getElem?_eq_getElem hkv) hls₁ hrN hsb hrb hnd
          (fun hwC Α'' hf Α => by
            simp only [Value.toBC] at hwC hf ⊢
            exact BC.Forgettable.box_anyIndex_m476A hD hwC hf Α)
          hT hk' hfN hJ hreb
        exact ⟨Rb, .deref :: Rr' ++ .loan :: Rrest, _, _, f', by simp, hc⟩
      · exact absurd ⟨Rb, .deref :: Rr' ++ .loan :: Rrest, Pb, ℓc, αc₀, αc, τc_0, τc, wc, by simp,
          hsb, hrb⟩ hno


end BorrowCheck.LLBCA
