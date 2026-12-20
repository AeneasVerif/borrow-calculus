/- Physical constructor unfolding at the enclosing-loan index. -/
module

public import BorrowCheck.LLBCA.Proofs.RetargetComplete
public import BorrowCheck.BC.Proofs.EndableSubst
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold
public import BorrowCheck.BC.Proofs.Basic
public import BorrowCheck.LLBCA.Proofs.Typing.FoldedFieldsRecRead

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

private theorem Values.AllValidLifetimes.of_get {Γ : LftCtx}
    {vs : List Value}
    (h : ∀ i (hi : i < vs.length), Value.AllValidLifetimes Γ vs[i]) :
    Values.AllValidLifetimes Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => by
        convert h (Nat.succ i) (by simpa using Nat.succ_lt_succ hi) using 1
        simp only [List.getElem_cons_succ])⟩

private theorem Values.WellFormed.of_get {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), Value.WellFormed D Δ Γ Α vs[i]) :
    Values.WellFormed D Δ Γ Α vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => by
        convert h (Nat.succ i) (by simpa using Nat.succ_lt_succ hi) using 1
        simp only [List.getElem_cons_succ])⟩

private theorem BC.Tys.ValidLifetimes.of_mem {Γ : LftCtx}
    {τs : List BC.Ty} (h : ∀ τ ∈ τs, BC.Ty.ValidLifetimes Γ τ) :
    BC.Tys.ValidLifetimes Γ τs := by
  induction τs with
  | nil => exact BC.Tys.ValidLifetimes.ofUnfoldStep trivial
  | cons τ τs ih =>
      exact (BC.Tys.ValidLifetimes.ofUnfoldStep ⟨h τ (by simp), ih (fun σ hσ => h σ (by simp [hσ]))⟩)

private theorem Values.strictView_eq_map' (vs : List Value) :
    Values.strictView vs = vs.map Value.strictView := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [Values.strictView, List.map_cons, ih]

mutual
/-- Strictification keeps `Value.FoldsOk`: it keeps every folded value's header and the
    forgettability of its fields (`Forgettable.strictView`). -/
theorem Value.FoldsOk.strictView {D : BC.DeclCtx} {Δ : TyVarCtx} :
    ∀ {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool} {v : Value},
      v.FoldsOk D Δ Γ Α inside → v.strictView.FoldsOk D Δ Γ Α inside
  | _, _, _, .tuple vs, h => by
      simp only [Value.strictView, Value.FoldsOk] at h ⊢
      exact Values.FoldsOk.strictView h
  | _, _, _, .mutBorrow _ _ _ _ _ v, h => by
      simp only [Value.strictView, Value.FoldsOk] at h ⊢
      exact Value.FoldsOk.strictView (v := v) h
  | _, _, _, .virtualMutLoan _ _ v _ _, h => by
      simp only [Value.strictView, Value.FoldsOk] at h ⊢
      exact Value.FoldsOk.strictView (v := v) h
  | _, _, _, .fakeMutLoan _ v, h => by
      simp only [Value.strictView, Value.FoldsOk] at h ⊢
      exact Value.FoldsOk.strictView (v := v) h
  | _, _, _, .shrLoan vis _ β v, h => by
      cases vis with
      | false =>
          cases β with
          | none =>
              simp only [Value.strictView, Value.FoldsOk, Bool.false_eq_true, ↓reduceIte] at h ⊢
              exact Value.FoldsOk.strictView (v := v) h
          | some _ =>
              simp only [Value.strictView, Value.FoldsOk] at h ⊢
              exact Value.FoldsOk.strictView (v := v) h
      | true =>
          simp only [Value.strictView, Value.FoldsOk] at h ⊢
          exact Value.FoldsOk.strictView (v := v) h
  | _, _, _, .resLoan _ _ _ _ _ v _ _ _ _ _, h => by
      simp only [Value.strictView, Value.FoldsOk] at h ⊢
      exact fun hr => Value.FoldsOk.strictView (v := v) (h hr)
  | _, _, _, .activatedResLoan _ _ _ _ _ v, h => by
      simp only [Value.strictView, Value.FoldsOk] at h ⊢
      exact Value.FoldsOk.strictView (v := v) h
  | _, _, _, .activatedResBorrow _ _ _ _ v, h => by
      simp only [Value.strictView, Value.FoldsOk] at h ⊢
      exact Value.FoldsOk.strictView (v := v) h
  | _, _, _, .box v, h => by
      simp only [Value.strictView, Value.FoldsOk] at h ⊢
      exact Value.FoldsOk.strictView (v := v) h
  | _, _, _, .variants _ _ _ vs _, h => by
      simp only [Value.strictView, Value.FoldsOk] at h ⊢
      exact Values.FoldsOk.strictView h
  | _, _, _, .adt _ _ _ _ _ vs _ _ _, h => by
      simp only [Value.strictView, Value.FoldsOk] at h ⊢
      refine ⟨h.1.imp_right fun hf k hk => ?_, Values.FoldsOk.strictView h.2⟩
      have hk' : k < vs.length := by simpa [Values.strictView_eq_map'] using hk
      have he : (Values.strictView vs)[k] = vs[k].strictView := by
        simp [Values.strictView_eq_map']
      rw [he]
      exact (hf k hk').strictView
  | _, _, _, .bot (some _) _, _ => by simp only [Value.strictView, Value.FoldsOk]
  | _, _, _, .ifThenElse _ _ v _ _, h => by
      simp only [Value.strictView, Value.FoldsOk] at h ⊢
      exact Value.FoldsOk.strictView (v := v) h
  | _, _, _, .bot none _, h => h
  | _, _, _, .lit .., h => h
  | _, _, _, .var .., h => h
  | _, _, _, .mutLoan .., h => h
  | _, _, _, .deadMutBorrow _ _ _ _ _ none, h => h
  | _, _, _, .deadMutBorrow _ _ _ _ _ (some _), _ => by simp only [Value.strictView, Value.FoldsOk]
  | _, _, _, .cyclicMutLoan .., h => h
  | _, _, _, .cyclicMutBorrow .., h => h
  | _, _, _, .pinnedMutBorrow .., h => h
  | _, _, _, .shrBorrow .., h => h
  | _, _, _, .deadShrBorrow _ _ _ none, h => h
  | _, _, _, .deadShrBorrow _ _ _ (some _), _ => by simp only [Value.strictView, Value.FoldsOk]
  | _, _, _, .resBorrow .., h => h
  | _, _, _, .cyclicResBorrow .., h => h
  | _, _, _, .cyclicResLoan .., h => h
  | _, _, _, .fnPtr .., h => h

theorem Values.FoldsOk.strictView {D : BC.DeclCtx} {Δ : TyVarCtx} :
    ∀ {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool} {vs : List Value},
      Values.FoldsOk D Δ Γ Α inside vs → Values.FoldsOk D Δ Γ Α inside (Values.strictView vs)
  | _, _, _, [], _ => trivial
  | _, _, _, _ :: _, h => ⟨Value.FoldsOk.strictView h.1, Values.FoldsOk.strictView h.2⟩
end

open InvisibleBorrowsAt in
/-- An ADT value hiding no lifetime keeps the fold fields of its fields' targets. -/
theorem Value.FoldFieldsKept.adt_of_fields {T T' : String} {n n' : Nat} {c c' : Bool}
    {αs αs' : Option AdtHeader} {τs τs' : List BC.Ty} {ζ ζ' : Option Lifetime} {φ φ' : Bool}
    {vs outs : List Value} (hlen : outs.length ≤ vs.length)
    (hf : ∀ i (h : i < vs.length) (h' : i < outs.length), vs[i].FoldFieldsKept outs[i]) :
    (Value.adt T n c αs τs vs [] ζ φ).FoldFieldsKept (.adt T' n' c' αs' τs' outs [] ζ' φ') := by
  intro Q' Tau m βs σs υs ηs ξ ψ hr hη
  cases Q' with
  | nil =>
      cases Read.det hr (.base rfl rfl)
      exact absurd rfl hη
  | cons e R =>
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
      cases e with
      | field i =>
          simp only [Value.childAt] at hd
          obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hd
          have hi : i < vs.length := by omega
          obtain ⟨Q, αs₀, τs₀, υs₀, ζ₀, φ₀, hrQ, hυ, hH⟩ :=
            hf i hi hi' R Tau m βs σs υs ηs ξ ψ hrd hη
          have hc : (Value.adt T n c αs τs vs [] ζ φ).childAt (.field i) = some vs[i] := by
            simp [Value.childAt]
          have hc' : (Value.adt T' n' c' αs' τs' outs [] ζ' φ').childAt (.field i) =
              some outs[i] := by
            simp [Value.childAt]
          refine ⟨.field i :: Q, αs₀, τs₀, υs₀, ζ₀, φ₀, Read.cons_iff.mpr ⟨_, hc, hrQ⟩, hυ,
            fun b hb => ?_⟩
          rcases (hiding_cons hc).mp hb with ⟨_, _, _, _, _, _, _, _, he, hb'⟩ | hb
          · cases he
            simp at hb'
          · exact (hiding_cons hc').mpr (.inr (hH b hb))
      | _ => simp [Value.childAt] at hd

/-- `BC.Subtype.retargetValue` at the strict mode, keeping `Value.FoldsOk`
    (`transportNoHardSubtypeSequenceBackwardKept`, then `Value.FoldsOk.strictView`), and the
    fields of the folded values hiding a lifetime up to their strict view
    (`Value.FoldFieldsKept`, `reports/bc3-hcs-design-v17.md` R24.2 consumer (iii-c)), and R10.3
    (`Value.FFAR`, `reports/bc3-wC-m485.md` C1: the transport realizes the fields of the folds it
    re-heads or creates exactly). -/
theorem BC.Subtype.retargetValueKept {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {τ τ' : BC.Ty}
    (hsub : BC.Subtype D Δ.toBC Γ Α τ τ') {Ω : Env} {Λ : Finset LoanId} {v : Value}
    (hto : v.toBC = τ) (hal : Value.AllValidLifetimes Γ v)
    (hwt : Value.WellFormed D Δ Γ Α v)
    (hmutb : v.MutBorrowLinked D Δ Γ Ω) (hshared : v.SharedBorrowLinked D Δ Γ Ω)
    (hvalid : v.loanSet ⊆ Λ) (hal' : BC.Ty.ValidLifetimes Γ τ')
    (hD : D.WellFormed) (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) :
    ∃ target : Value,
      (Subtype D Δ Γ Α Λ v target ∧ target.toBC = τ' ∧ Value.AllValidLifetimes Γ target ∧
        Value.WellFormed D Δ Γ Α target ∧ target.MutLoanLinked D Δ Γ ∧
        target.MutBorrowLinked D Δ Γ Ω ∧ target.SharedBorrowLinked D Δ Γ Ω) ∧
      v.FoldsKept D Δ Γ Α target ∧ v.ResKept target ∧ v.ACKept target ∧
      v.FoldFieldsKept target ∧ (v.FFAR D Δ Γ → target.FFAR D Δ Γ) ∧ v.ViewKept Γ target := by
  have hseq : subtypeSequence D Δ Γ Α τ [τ'] := ⟨hsub, trivial⟩
  have htargets : ∀ σ ∈ [τ'], BC.Ty.ValidLifetimes Γ σ := by
    intro σ hσ
    simp only [List.mem_singleton] at hσ
    exact hσ ▸ hal'
  obtain ⟨w, hsteps, he, hw, hlH, -, hkk⟩ := (transportSubtypeBackwardCoreHKeptF (Γh := Γ) hD
    hvalid hwt (Value.AllValidLifetimesH.of_valid hal) (fun _ h => h) hto
    (toBC_allLive (hwt.weak hD) hal hto) (BC.Subtype.refl' τ) hHL hAD).2 (Finset.Subset.refl Λ)
    htargets hseq
  have hl := hlH.valid
  have hkept := hkk.1
  obtain ⟨u, hsu, heu, -, htail⟩ := hsteps
  change u = w at htail
  subst u
  have hislands := hsu.strictIslands hwt.strictIslands
  obtain ⟨hstrict, hcleanup⟩ := w.strictify hD hw hl hislands
  have hcombined : Subtype D Δ Γ Α Λ v w.strictView :=
    .transRule hsu (hcleanup (Λ ∪ v.loanSet))
  obtain ⟨hmb, hsb⟩ := hcombined.linked hmutb hshared
  exact ⟨w.strictView, ⟨hcombined, w.strictView_toBC.trans heu, Value.strictView_allLive hl,
    hstrict, hstrict.mutLoanLinked, hmb, hsb⟩,
    fun _ _ _ hle hlv hcov h => (hkept hle hlv hcov h).strictView,
    Value.ResKept.trans hkk.2.1 (Value.resKept_strictView w),
    Value.ACKept.trans hkk.2.2.1 (Value.acKept_strictView w), hkk.2.2.2.1.strictView,
    fun hv => (hkk.2.2.2.2.1.2 hv).strictView,
    hkk.2.2.2.2.2.trans (fun hvl => (hsu.pinOriginW (fun _ => False) hvl).1)
      (w.viewKept_strictView Γ)⟩

/-- A physically reached folded ADT can be unfolded to its declared constructor
    at exactly the index supplied by its local well-formedness proof.

    Each field is retargeted from its ordinary `HasType` witness. Freshness
    includes the whole source environment and all previously produced fields.
    The result retains local well-formedness, lifetime validity, and linkage
    to the original environment; no shared-typing-to-ordinary-subtyping
    implication is assumed. -/
theorem Value.retargetFoldedAdt {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : LftCtx} {Ω : Env} {Α : BC.LftSet} {π : Path}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    (hD : D.WellFormed) (hΩ : Env.WellFormedAndLive D Δ Γ₀ Ω)
    (hcl : BC.Ctx.Le (Env.hctx Γ₀ Ω) Γ)
    (hT : D.HasTypeDecl T T_d)
    (hr : EnvRead Ω π (.adt T c false (some (αs, θ₀)) τs vs [] none φ))
    (hwf : Value.WellFormed D Δ Γ Α (.adt T c false (some (αs, θ₀)) τs vs [] none φ))
    (hal : Value.AllValidLifetimes Γ (.adt T c false (some (αs, θ₀)) τs vs [] none φ))
    (hHL : (Value.adt T c false (some (αs, θ₀)) τs vs [] none φ).HiddenLive Γ)
    (hAD : (Value.adt T c false (some (αs, θ₀)) τs vs [] none φ).AnchorsDead Γ) :
    ∃ target : Value,
      (Subtype D Δ Γ Α Ω.loanSet (.adt T c false (some (αs, θ₀)) τs vs [] none φ) target ∧
        target.toBC = .cons T c τs (T_d.fieldTypes c αs τs) ∧
        Value.AllValidLifetimes Γ target ∧ Value.WellFormed D Δ Γ Α target ∧
        target.MutLoanLinked D Δ Γ ∧ target.MutBorrowLinked D Δ Γ Ω ∧
        target.SharedBorrowLinked D Δ Γ Ω) ∧
      (Value.adt T c false (some (αs, θ₀)) τs vs [] none φ).FoldsKept D Δ Γ Α target ∧
      (Value.adt T c false (some (αs, θ₀)) τs vs [] none φ).ResKept target ∧
      (Value.adt T c false (some (αs, θ₀)) τs vs [] none φ).ACKept target ∧
      (Value.adt T c false (some (αs, θ₀)) τs vs [] none φ).FoldFieldsKept target ∧
      ((Value.adt T c false (some (αs, θ₀)) τs vs [] none φ).FFAR D Δ Γ → target.FFAR D Δ Γ) ∧
      (Value.adt T c false (some (αs, θ₀)) τs vs [] none φ).ViewKept Γ target := by
  have hex := hwf.adt_ctorExists_nil hT
  obtain ⟨T_d', hT', hshape, hαs, hτs, hclt, -, -, hlen, hcompat, htyped, hwfs, hhead⟩ := hwf
  have hdecl : T_d' = T_d := Option.some.inj (hT'.symm.trans hT)
  subst T_d'
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some, List.map_nil]
    at hlen hcompat htyped
  have e := BC.TypeDecl.fieldTypesExists_replicate_none T_d c αs τs 0
  simp only [List.replicate_zero] at e
  simp only [e] at hlen hcompat htyped
  let targetTypes := T_d.fieldTypes c αs τs
  have hlenT : vs.length = targetTypes.length := hlen
  let Good := fun (outs : List Value) (i : Nat)
      (hi : i < vs.length) (hiTarget : i < targetTypes.length)
      (hiOut : i < outs.length) =>
    Subtype D Δ Γ Α
        ((Ω.loanSet ∪ (Value.tuple (vs.take i ++ vs.drop (i + 1))).loanSet) ∪
          (Value.tuple (outs.take i)).loanSet) vs[i] outs[i] ∧
      outs[i].toBC = targetTypes[i] ∧
      Value.AllValidLifetimes Γ outs[i] ∧
      Value.WellFormed D Δ Γ Α outs[i] ∧
      outs[i].MutBorrowLinked D Δ Γ Ω ∧
      outs[i].SharedBorrowLinked D Δ Γ Ω ∧
      vs[i].FoldsKept D Δ Γ Α outs[i] ∧ vs[i].ResKept outs[i] ∧ vs[i].ACKept outs[i] ∧
      vs[i].FoldFieldsKept outs[i] ∧ (vs[i].FFAR D Δ Γ → outs[i].FFAR D Δ Γ) ∧
      vs[i].ViewKept Γ outs[i]
  have build : ∀ i (hi : i ≤ vs.length),
      ∃ outs : List Value, outs.length = i ∧
        ∀ j (hj : j < i) (hjSource : j < vs.length)
          (hjTarget : j < targetTypes.length) (hjOut : j < outs.length),
          Good outs j hjSource hjTarget hjOut := by
    intro i hi
    induction i with
    | zero => exact ⟨[], rfl, fun _ hj => by omega⟩
    | succ i ih =>
        have hiSource : i < vs.length := by omega
        have hiTarget : i < targetTypes.length := by omega
        obtain ⟨outs, hlenOut, hgood⟩ := ih (by omega)
        have hr_i := hr.append
          (Read.fieldAdt rfl (List.getElem?_eq_getElem hiSource) rfl
            (Read.base rfl rfl))
        have hvalid_i : vs[i].loanSet ⊆
            (Ω.loanSet ∪ (Value.tuple (vs.take i ++ vs.drop (i + 1))).loanSet) ∪
              (Value.tuple (outs.take i)).loanSet := by
          intro ℓ hℓ
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
            (Or.inl (hr_i.loanSet_subset hℓ))))
        have hal_i : BC.Ty.ValidLifetimes Γ targetTypes[i] :=
          BC.TypeDecl.fieldTypes_allLive (fun α hα => hal.1 α hα)
            (BC.Tys.ValidLifetimes.of_mem hal.2.1) c (List.getElem_mem hiTarget)
        obtain ⟨target, ⟨hsubTarget, htoTarget, halTarget,
            hwfTarget, -, hmutTarget, hsharedTarget⟩, hkTarget, hrTarget, haTarget, hfTarget,
            hffTarget, hvkTarget⟩ :=
          BC.Subtype.retargetValueKept (htyped trivial i hiSource hiTarget) (Ω := Ω) rfl
            (Values.AllValidLifetimes.get hal.2.2.2.2 i hiSource)
            (Values.WellFormed.get hwfs i hiSource)
            (hΩ.mutBorrowLinked_of_envRead_le hcl hr_i)
            (hΩ.sharedBorrowLinked_of_envRead_le hcl hr_i) hvalid_i hal_i hD
            (fun η hη => hHL η (by
              simp only [Value.hidden, List.nil_append]
              exact Values.mem_hidden_of_getElem hiSource hη))
            (hAD.2.get i hiSource)
        refine ⟨outs ++ [target], by simp [hlenOut], ?_⟩
        intro j hj hjSource hjTarget hjOut
        by_cases hji : j < i
        · have hold := hgood j hji hjSource hjTarget (by omega)
          simpa [Good,
            List.take_append_of_le_length (show j ≤ outs.length by omega),
            List.getElem_append_left (show j < outs.length by omega)] using hold
        · have hjiEq : j = i := by omega
          subst j
          have htakeOut : outs.take i = outs :=
            (List.take_eq_self_iff outs).mpr (by omega)
          simpa [Good, hlenOut, htakeOut,
            List.take_append_of_le_length (show i ≤ outs.length by omega)] using
            (show Subtype D Δ Γ Α
                ((Ω.loanSet ∪ (Value.tuple (vs.take i ++ vs.drop (i + 1))).loanSet) ∪
                  (Value.tuple (outs.take i)).loanSet) vs[i] target ∧
              target.toBC = targetTypes[i] ∧
              Value.AllValidLifetimes Γ target ∧
              Value.WellFormed D Δ Γ Α target ∧
              target.MutBorrowLinked D Δ Γ Ω ∧
              target.SharedBorrowLinked D Δ Γ Ω ∧
              vs[i].FoldsKept D Δ Γ Α target ∧ vs[i].ResKept target ∧ vs[i].ACKept target ∧
              vs[i].FoldFieldsKept target ∧ (vs[i].FFAR D Δ Γ → target.FFAR D Δ Γ) ∧
              vs[i].ViewKept Γ target from
              ⟨hsubTarget, htoTarget, halTarget, hwfTarget, hmutTarget, hsharedTarget, hkTarget,
                hrTarget, haTarget, hfTarget, hffTarget, hvkTarget⟩)
  obtain ⟨outs, hlenOut, hgood⟩ := build vs.length le_rfl
  have hlenTarget : outs.length = targetTypes.length := by omega
  have hto_out : (Value.adt T c true none τs outs [] none false).toBC =
      .cons T c τs targetTypes := by
    simp only [Value.toBC]
    exact congrArg (BC.Ty.cons T c τs)
      (Values.toBC_map_eq hlenTarget (fun i hi =>
        (hgood i (by omega) (by omega) (by omega) hi).2.1))
  have hheader : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormedL D Δ.toBC :=
    BC.Ty.WellFormedL.adt_iff.mpr ⟨⟨T_d, hT, by simp [(hαs αs θ₀ rfl).1], hτs.symm⟩,
      (fun _x _hx => (hhead _x _hx).toL)⟩
  have hlayout :
      (BC.Ty.adt T ((List.replicate T_d.lifetimes.length none).map BC.LftVar.ofOpt) τs).WellFormedL
        D Δ.toBC :=
    BC.Ty.WellFormedL.adt_iff.mpr ⟨⟨T_d, hT, by simp, hτs.symm⟩, (fun _x _hx => (hhead _x _hx).toL)⟩
  have hlenLayout : targetTypes.length =
      (T_d.fieldTypes c (List.replicate T_d.lifetimes.length none) τs).length := by
    simp only [targetTypes, BC.TypeDecl.fieldTypes, List.length_map]
  have hwf_out : Value.WellFormed D Δ Γ Α (.adt T c true none τs outs [] none false) := by
    refine ⟨T_d, hT, by simp, by simp, hτs, hclt, fun _ => ⟨rfl, rfl, rfl⟩, by simp, ?_, ?_,
      by simp, Values.WellFormed.of_get (fun i hi =>
        (hgood i (by omega) (by omega) (by omega) hi).2.2.2.1), hhead⟩
    · simp only [↓reduceIte, BC.TypeDecl.fieldTypesExists_replicate_none]
      exact hlenTarget.trans hlenLayout
    simp only [↓reduceIte, BC.TypeDecl.fieldTypesExists_replicate_none]
    intro k hk hk'
    show BC.Compat D outs[k].toBC
      (T_d.fieldTypes c (List.replicate T_d.lifetimes.length none) τs)[k]
    rw [(hgood k (by omega) (by omega) (by omega) hk).2.1]
    have hcl : ∀ τ ∈ τs, τ.Closed := fun τ hτ => (hhead τ hτ).closed _
    exact BC.TypeDecl.fieldTypes_compatRec hD hT hheader hlayout rfl hcl hcl k (by
      change k < targetTypes.length
      omega) hk'
  refine ⟨.adt T c true none τs outs [] none false, ⟨
    .adt rfl rfl (by simp) (by simp) rfl (fun _ _ => .refl)
      (by simp) (fun h => (h rfl).elim) (by simp) (by simp) (fun _ => ⟨T_d, hT, hex⟩)
      hlenOut.symm
      (fun i hi => (hgood i hi hi (by omega) (by omega)).1)
      (by simp), hto_out,
    ⟨by simp [BC.LftValid], Values.AllValidLifetimes.of_get (fun i hi =>
      (hgood i (by omega) (by omega) (by omega) hi).2.2.1)⟩,
    hwf_out, hwf_out.mutLoanLinked, ?_, ?_⟩, ?_, ?_, ?_,
    Value.FoldFieldsKept.adt_of_fields (by omega) (fun j hj hj' =>
      (hgood j hj hj (by omega) hj').2.2.2.2.2.2.2.2.2.1),
    fun hF => ⟨fun _ _ _ h => absurd h (by decide), Values.FFAR.of_get fun j hj =>
      (hgood j (by omega) (by omega) (by omega) hj).2.2.2.2.2.2.2.2.2.2.1
        (hF.2.get j (by omega))⟩,
    Value.ViewKept.of_adtFalse_to_adtTrue hlenOut.symm (fun j hj hj' =>
      (hgood j hj (by omega) (by omega) hj').2.2.2.2.2.2.2.2.2.2.2)⟩
  · intro Q ℓ α₀ α τ_p_0 τ_p v_c hread
    cases hread with
    | fieldAdt hv hlookup hQ hread =>
        injection hv
        subst_vars
        obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
        rw [← hget] at hread
        exact (hgood _ (by omega) (by omega) (by omega) hi).2.2.2.2.1 hread
    | _ => simp only [reduceCtorEq] at *
  · intro Q ℓ α₀ τ₀ α τ hread
    cases hread with
    | fieldAdt hv hlookup hQ hread =>
        injection hv
        subst_vars
        obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
        rw [← hget] at hread
        exact (hgood _ (by omega) (by omega) (by omega) hi).2.2.2.2.2.1 hread
    | _ => simp only [reduceCtorEq] at *
  · intro Γe Αe inside hle hl hcov hfo
    refine ⟨Or.inl (.emptyDead rfl), Values.FoldsOk.of_get fun k hk => ?_⟩
    have hk' : k < vs.length := by omega
    exact (hgood k hk' hk' (by omega) hk).2.2.2.2.2.2.1
      (BC.Ctx.Le.extend_anchor_of_live hle (fun _ h => by simp at h))
      (fun x hx => BC.LftCtx.live_extend_anchor (hl x hx))
      (BC.LftSet.allowed_extend_anchor hcov (fun _ h => by simp at h))
      (Values.FoldsOk.get hfo.2 k hk')
  · intro r hr
    simp only [Value.resFalseLoans] at hr ⊢
    exact Values.resKept_of_get hlenOut (fun j hj hj' =>
      (hgood j hj hj (by omega) hj').2.2.2.2.2.2.2.1) r hr
  · intro Γa hd
    have hk := Values.acKept_of_get hlenOut (fun j hj hj' =>
      (hgood j hj hj (by omega) hj').2.2.2.2.2.2.2.2.1) hd.2
    exact ⟨⟨hd.1, hk.1⟩, hk.2⟩

/-- A physically reached set of variants becomes its actual constructor
    application `.adt T c true none τs vs [] none false` (`Subtype-Variants-Cons`, dropping the
    other variants), with the same field values: the BC image `T.C_c⟨τs⟩ tobc(vs)` is the branch
    entry of `Eval-Match-Variants`. -/
theorem Value.retargetVariantsConsAt {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : LftCtx} {Ω : Env} {Α : BC.LftSet} {π : Path}
    {T : String} {c : Nat} {τs : List BC.Ty} {vs : List Value}
    {V : List (Option (List BC.Ty))}
    (hΩ : Env.WellFormedAndLive D Δ Γ₀ Ω) (hcl : BC.Ctx.Le (Env.hctx Γ₀ Ω) Γ)
    (hr : EnvRead Ω π (.variants T c τs vs V))
    (hwf : Value.WellFormed D Δ Γ Α (.variants T c τs vs V))
    (hal : Value.AllValidLifetimes Γ (.variants T c τs vs V)) :
    Subtype D Δ Γ Α Ω.loanSet (.variants T c τs vs V) (.adt T c true none τs vs [] none false) ∧
      (Value.adt T c true none τs vs [] none false).toBC = .cons T c τs (vs.map Value.toBC) ∧
      Value.AllValidLifetimes Γ (.adt T c true none τs vs [] none false) ∧
      Value.WellFormed D Δ Γ Α (.adt T c true none τs vs [] none false) ∧
      (Value.adt T c true none τs vs [] none false).MutLoanLinked D Δ Γ ∧
      (Value.adt T c true none τs vs [] none false).MutBorrowLinked D Δ Γ Ω ∧
      (Value.adt T c true none τs vs [] none false).SharedBorrowLinked D Δ Γ Ω := by
  obtain ⟨-, ⟨T_d, hd, hn, hVwf, hf⟩, hvsWf⟩ := hwf
  obtain ⟨-, ⟨T_d', hd', hτlen, hlenV, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hVwf.toL
  obtain rfl := hd.unique hd'
  rw [List.length_set] at hlenV
  have hwf_out : Value.WellFormed D Δ Γ Α (.adt T c true none τs vs [] none false) := by
    obtain ⟨hlenf, hcompat⟩ := hf _ rfl
    have hft : T_d.fieldTypesExists c (List.replicate T_d.lifetimes.length none) τs
        (List.replicate (T_d.ctorExists c).length none) = T_d.fieldTypes c T_d.emptyLftArgs τs :=
      BC.TypeDecl.fieldTypesExists_replicate_none T_d c _ τs _
    refine ⟨T_d, hd, by simp, by simp, hτlen.symm, hn, fun _ => ⟨rfl, rfl, rfl⟩, by simp, ?_, ?_,
      by simp, hvsWf, fun t ht => hVwf.variants_inv.1 t ht⟩
    · simp only [↓reduceIte, hft]
      exact hlenf
    · simp only [↓reduceIte, hft]
      exact hcompat
  have hD := hΩ.declsWf
  refine ⟨.variantsCons rfl rfl hd hn hlenV.symm rfl (fun _ _ => .refl rfl),
    by simp only [Value.toBC], ⟨by simp [BC.LftValid], hal.1⟩, hwf_out, hwf_out.mutLoanLinked,
    ?_, ?_⟩
  · intro Q ℓ α₀ α τ_p_0 τ_p v_c hread
    cases hread with
    | fieldAdt hv hlookup hQ hread =>
        injection hv
        subst_vars
        exact hΩ.mutBorrowLinked_of_envRead_le hcl hr (Read.fieldVariants rfl hlookup rfl hread)
    | _ => simp only [reduceCtorEq] at *
  · intro Q ℓ α₀ τ₀ α τ hread
    cases hread with
    | fieldAdt hv hlookup hQ hread =>
        injection hv
        subst_vars
        exact hΩ.sharedBorrowLinked_of_envRead_le hcl hr (Read.fieldVariants rfl hlookup rfl hread)
    | _ => simp only [reduceCtorEq] at *

/-- `Value.retargetVariantsConsAt` as a `Value.Retargets`. -/
theorem Value.retargetVariantsCons {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : LftCtx} {Ω : Env} {Α : BC.LftSet} {π : Path}
    {T : String} {c : Nat} {τs : List BC.Ty} {vs : List Value}
    {V : List (Option (List BC.Ty))}
    (hΩ : Env.WellFormedAndLive D Δ Γ₀ Ω) (hcl : BC.Ctx.Le (Env.hctx Γ₀ Ω) Γ)
    (hr : EnvRead Ω π (.variants T c τs vs V))
    (hwf : Value.WellFormed D Δ Γ Α (.variants T c τs vs V))
    (hal : Value.AllValidLifetimes Γ (.variants T c τs vs V)) :
    Value.Retargets D Δ Γ Α Ω Ω.loanSet (.variants T c τs vs V)
      (.cons T c τs (vs.map Value.toBC)) :=
  ⟨_, Value.retargetVariantsConsAt hΩ hcl hr hwf hal⟩

/-- Exposing a set of variants as its actual constructor keeps its fields, hence the
    `Value.FoldsOk` of the folded values below it: the constructor application hides no lifetime
    and has no fold anchor. -/
theorem Value.FoldsKept.variants_cons {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {T : String} {c : Nat} {τs : List BC.Ty} {vs : List Value}
    {V : List (Option (List BC.Ty))} :
    (Value.variants T c τs vs V).FoldsKept D Δ Γ Α (.adt T c true none τs vs [] none false) := by
  intro Γe Αe inside _ _ _ h
  change Values.FoldsOk D Δ Γe Αe inside vs at h
  change (BC.LftDead Γe none ∨ ∀ k (hk : k < vs.length),
      Forgettable D Δ (Γe.extend [] []) Αe inside vs[k]) ∧
    Values.FoldsOk D Δ (Γe.extend [] []) Αe inside vs
  rw [BC.LftCtx.extend_nil_of_live (X := []) (fun _ hx => nomatch hx)]
  exact ⟨Or.inl (.emptyDead rfl), h⟩

/-- Exposing a set of variants as its actual constructor keeps its unreserved loans. -/
theorem Value.ResKept.variants_cons {T : String} {c : Nat} {τs : List BC.Ty}
    {vs : List Value} {V : List (Option (List BC.Ty))} :
    (Value.variants T c τs vs V).ResKept (.adt T c true none τs vs [] none false) := by
  intro r hr
  simp only [Value.resFalseLoans] at hr ⊢
  exact hr

/-- Exposing a set of variants as its actual constructor keeps its fold anchors: the constructor
    application has none of its own. -/
theorem Value.ACKept.variants_cons {T : String} {c : Nat} {τs : List BC.Ty}
    {vs : List Value} {V : List (Option (List BC.Ty))} :
    (Value.variants T c τs vs V).ACKept (.adt T c true none τs vs [] none false) :=
  fun hd => ⟨⟨.emptyDead rfl, hd⟩, id⟩

open InvisibleBorrowsAt in
/-- Exposing a set of variants as its actual constructor keeps the fields of its folded values:
    they are read at the same paths, and neither node is a folded value. -/
theorem Value.FoldFieldsKept.variants_cons {T : String} {c : Nat} {τs : List BC.Ty}
    {vs : List Value} {V : List (Option (List BC.Ty))} :
    (Value.variants T c τs vs V).FoldFieldsKept (.adt T c true none τs vs [] none false) := by
  intro Q' Tau m βs σs υs ηs ξ ψ hr hη
  cases Q' with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e R =>
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
      cases e with
      | field i =>
          have hc : (Value.variants T c τs vs V).childAt (.field i) = some d := by
            simpa only [Value.childAt] using hd
          refine ⟨.field i :: R, βs, σs, υs, ξ, ψ, Read.cons_iff.mpr ⟨d, hc, hrd⟩, .inl rfl,
            fun b hb => ?_⟩
          rcases (hiding_cons hc).mp hb with ⟨_, _, _, _, _, _, _, _, he, -⟩ | hb
          · cases he
          · exact (hiding_cons hd).mpr (.inr hb)
      | _ => simp [Value.childAt] at hd

end BorrowCheck.LLBCA

end
