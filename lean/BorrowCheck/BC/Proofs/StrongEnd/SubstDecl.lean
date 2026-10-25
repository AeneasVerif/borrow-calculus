/-
  BorrowCheck.BC.Proofs.StrongEnd.SubstDecl — instantiation commutes with
  lifetime ending.

  Part of the strong-ending development (see `StrongEnd/Transport.lean`).
-/
module

public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.EndCongr
public import BorrowCheck.BC.Proofs.WFReopen
public import BorrowCheck.BC.Proofs.HR.DeclExtend
public import BorrowCheck.BC.Proofs.SubstDeclOpen

@[expose] public section

namespace BorrowCheck.BC

/-! ### Instantiation commutes with lifetime ending

`endLftArgs` is the pointwise `LftCtx.endLft`, and `TypeDecl.lftArg` is a total
lookup whose default is the empty lifetime, which `LftCtx.endLft` fixes. So
ending an instantiated declared type can reach the instantiation of the ended
arguments. Constructor layout arguments are compared
by compatibility rather than semantically ended. -/

/-- The side conditions on the *target* type arguments of an instantiation that make the
    instantiated layout annotations well formed (proof-only): the annotations are well
    formed in `Δ₁`, whose variables are binders of `T_d`. -/
structure AnnOk (D : DeclCtx) (T_d : TypeDecl) (Δ₁ Δ : TyVarCtx) (τs' : List Value) : Prop where
  len : T_d.typeVars.length ≤ τs'.length
  argsWF : ∀ v ∈ τs', v.WellFormed D Δ
  vars : ∀ a ∈ Δ₁.names, a ∈ T_d.boundTypeVars ∨ a ∈ Δ.names

/-- A type well formed in `Δ₁`, instantiated at arguments satisfying `AnnOk`, is well
    formed. -/
theorem AnnOk.wfInst {D : DeclCtx} {T_d : TypeDecl} {Δ₁ Δ : TyVarCtx} {τs' : List Value}
    (h : AnnOk D T_d Δ₁ Δ τs') (hD : D.WellFormed) {σ : Value} (hσ : σ.WellFormed D Δ₁)
    (αs : List (Option Lifetime)) :
    (σ.substDecl T_d (αs.map LftVar.ofOpt) τs').WellFormed D Δ :=
  (Value.WellFormed.substTy_of hD h.len h.argsWF h.vars σ hσ).of_eraseFree hD
    (Value.eraseFree_substDecl (fun v hv => (h.argsWF v hv).closed) σ _
      (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα))

/-- `AnnOk` from `SubstWfOkC`, at the context of the declaration. -/
theorem SubstWfOkC.annOk {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx} {τs τs' : List Value}
    (hok : SubstWfOkC D T_d Δ τs τs') : AnnOk D T_d T_d.tyVarCtx Δ τs' :=
  ⟨le_of_eq hok.len', hok.argsWF', fun a ha => Or.inl (by simpa [TypeDecl.tyVarCtx] using ha)⟩

/-- `AnnOk` at the context of a declared type, from the positional facts on its
    arguments. -/
theorem AnnOk.of_positional {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx} {τs' : List Value}
    (hlen : T_d.typeVars.length = τs'.length) (hwf : ∀ v ∈ τs', v.WellFormed D Δ) :
    AnnOk D T_d T_d.tyVarCtx Δ τs' :=
  ⟨le_of_eq hlen, hwf, fun a ha => Or.inl (by simpa [TypeDecl.tyVarCtx] using ha)⟩

private theorem TypeDecl.lftArg_endLftArgs {T_d : TypeDecl} {Γ : LftCtx}
    {αs : List (Option Lifetime)} {α : Lifetime} :
    LftCtx.endLft Γ (T_d.lftArg αs α) =
      T_d.lftArg (endLftArgs Γ αs) α :=
  TypeDecl.lftArg_map (f := LftCtx.endLft Γ) (LftCtx.endLft_none Γ)

/-- Instantiating an optional free lifetime at the ended arguments ends the
    instantiated lifetime. -/
private theorem TypeDecl.bind_lftArg_endLftArgs {T_d : TypeDecl} {Γ : LftCtx}
    {αs : List (Option Lifetime)} (b : Option Lifetime) :
    b.bind (T_d.lftArg (endLftArgs Γ αs)) = LftCtx.endLft Γ (b.bind (T_d.lftArg αs)) := by
  rcases b with _ | x
  · simp only [Option.bind_none, LftCtx.endLft_none]
  · exact TypeDecl.lftArg_endLftArgs.symm

/-- Entailment of an ADT's declared lifetime constraints survives normalization. -/
theorem AdtLftForgettable.endLifetimes {D : DeclCtx} {Γ Γ' : LftCtx}
    {Ξ : LftCtx} {T : String} {αs : List (Option Lifetime)}
    (h : AdtLftForgettable D Γ T αs) (hctx : EndCtx Γ Γ' Ξ) :
    AdtLftForgettable D Γ' T (endLftArgs Ξ αs) := by
  obtain ⟨T_d, hd, αs', _, hcomp, hcons⟩ := h
  refine ⟨T_d, hd, endLftArgs Ξ αs',
    by simpa only [endLftArgs_eq_map, List.length_map],
    fun i hi => ?_, fun c hc => ?_⟩
  · simp only [endLftArgs_eq_map, List.getElem_map]
    simp only [endLftArgs_eq_map, List.length_map] at hi
    exact hctx.lftComp (hcomp i hi)
  · rw [← TypeDecl.lftArg_endLftArgs, ← TypeDecl.lftArg_endLftArgs]
    exact hctx.lftLe (hcons c hc)

/-- Instantiating a declared type commutes with normalization in `Γ`, for every
    instantiation (`αs`, `τs`) and every ending `τs'` of the type arguments. The
    motive only needs the recursive part of well-formedness and closedness (the
    lifetimes the ending rules inspect are free), so it applies to the
    components of function pointers. -/
private theorem Value.substDecl_endLifetimesRec :
    ∀ τ : Value, ∀ {T_d : TypeDecl} {Γ : LftCtx},
      τ.WellFormedL D T_d.boundTyVarCtx → τ.Closed → ∀ {Δ₁ : TyVarCtx}, τ.WellFormed D Δ₁ →
      ∀ {Δ : TyVarCtx} {αs : List (Option Lifetime)} {τs τs' : List Value},
        SubstWfOk D T_d Δ τs τs' → AnnOk D T_d Δ₁ Δ τs' → (hlen : τs.length = τs'.length) →
        (∀ j (hj : j < τs.length), Value.EndLifetimes D Γ τs[j] (τs'[j]'(by omega))) →
        Value.EndLifetimes D Γ (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
          (τ.substDecl T_d ((endLftArgs Γ αs).map LftVar.ofOpt) τs') := by
  have hlist : ∀ vs : List Value,
      (∀ v ∈ vs, ∀ {T_d : TypeDecl} {Γ : LftCtx},
        v.WellFormedL D T_d.boundTyVarCtx → v.Closed → ∀ {Δ₁ : TyVarCtx}, v.WellFormed D Δ₁ →
        ∀ {Δ : TyVarCtx} {αs : List (Option Lifetime)} {τs τs' : List Value},
          SubstWfOk D T_d Δ τs τs' → AnnOk D T_d Δ₁ Δ τs' → (hlen : τs.length = τs'.length) →
          (∀ j (hj : j < τs.length), Value.EndLifetimes D Γ τs[j] (τs'[j]'(by omega))) →
          Value.EndLifetimes D Γ (v.substDecl T_d (αs.map LftVar.ofOpt) τs)
            (v.substDecl T_d ((endLftArgs Γ αs).map LftVar.ofOpt) τs')) →
      ∀ {T_d : TypeDecl} {Γ : LftCtx},
      (∀ v ∈ vs, v.WellFormedL D T_d.boundTyVarCtx) → (∀ v ∈ vs, v.Closed) →
      ∀ {Δ₁ : TyVarCtx}, (∀ v ∈ vs, v.WellFormed D Δ₁) →
      ∀ {Δ : TyVarCtx} {αs : List (Option Lifetime)} {τs τs' : List Value},
        SubstWfOk D T_d Δ τs τs' → AnnOk D T_d Δ₁ Δ τs' → (hlen : τs.length = τs'.length) →
        (∀ j (hj : j < τs.length), Value.EndLifetimes D Γ τs[j] (τs'[j]'(by omega))) →
        ∀ i (hi : i < (vs.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs)).length),
          Value.EndLifetimes D Γ (vs.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs))[i]
            ((vs.map (Value.substDecl T_d ((endLftArgs Γ αs).map LftVar.ofOpt) τs'))[i]'(by
              simpa using hi)) := by
    intro vs ih T_d Γ hwf hcl Δ₁ hW Δ αs τs τs' hok hann hlen hends i hi
    simp only [List.getElem_map]
    exact ih _ (List.getElem_mem (by simpa using hi))
      (hwf _ (List.getElem_mem (by simpa using hi)))
      (hcl _ (List.getElem_mem (by simpa using hi)))
      (hW _ (List.getElem_mem (by simpa using hi))) hok hann hlen hends
  have hargsCl : ∀ (αs : List (Option Lifetime)), ∀ α ∈ αs.map LftVar.ofOpt,
      LftVar.ClosedIn [] α := fun _ _ hα => LftVar.closed_of_mem_map_ofOpt hα
  have hcompat : ∀ {T_d : TypeDecl} {Δ : TyVarCtx} {αs αs' : List (Option Lifetime)}
      {τs τs' : List Value}, SubstWfOk D T_d Δ τs τs' → ∀ {τ : Value}, τ.WellFormedL D T_d.boundTyVarCtx → τ.Closed →
        Compat D (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
          (τ.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
    fun {_ _ αs αs' τs τs'} hok τ hw hc => Compat.ofShapeRec
      (Value.WellFormedL.substDecl hok.decls _ _ _ hok.len hok.args hw hok.closed hc)
      (Value.WellFormedL.substDecl hok.decls _ _ _ hok.len' hok.args' hw hok.closed' hc)
      (Value.LC_substDecl τ [] _ _ hc (hargsCl αs) (Values.LC_iff.mpr hok.closed))
      (Value.LC_substDecl τ [] _ _ hc (hargsCl αs') (Values.LC_iff.mpr hok.closed'))
      (Value.shape_substDecl hok.shape _)
  have hfree : ∀ {a : Option LftVar}, LftVar.ClosedIn [] a → ∃ b, a = LftVar.ofOpt b :=
    fun h => LftVar.closed_iff_exists_ofOpt.mp h
  refine Value.induct_open ?cLit ?cVar ?cTuple ?cMutBorrow ?cShrBorrow ?cMutLoan
    ?cShrLoan ?cResLoan ?cResBorrow ?cBox ?cAdt ?cCons ?cBot ?cFnPtr ?cSymbolic ?cIfThenElse
  case cSymbolic =>
      intro s l T_d Γ _ _ _ _ Δ αs τs τs' _ _ _ _
      simp only [Value.substDecl]
      exact .symbolic rfl rfl
  case cIfThenElse =>
      intro s τ₀ τ₁ ih₀ ih₁ T_d Γ hw hc Δ₁ hW Δ αs τs τs' hok hann hlen hends
      rw [Value.WellFormedL.ifThenElse_iff] at hw
      rw [Value.WellFormed.ifThenElse_iff] at hW
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.substDecl]
      exact .ifThenElse rfl rfl (ih₀ hw.2.1 hc.1 hW.2.1 hok hann hlen hends)
        (ih₁ hw.2.2 hc.2 hW.2.2 hok hann hlen hends)
  case cResLoan =>
      intro a _ _ b _ ihp ihc ihf T_d Γ hwf hc Δ₁ hW Δ αs τs τs' hok hann hlen hends
      have hw := Value.WellFormedL.resLoan_iff.mp hwf
      have hW' := Value.WellFormed.resLoan_iff.mp hW
      simp only [Value.Closed, Value.ClosedIn] at hc
      obtain ⟨a', rfl⟩ := hfree hc.1
      obtain ⟨b', rfl⟩ := hfree hc.2.2.2.1
      simp only [Value.substDecl, ← LftVar.monadLift_eq_ofOpt, TypeDecl.substLftVar_bind,
        TypeDecl.bind_lftArg_endLftArgs]
      exact .resLoan rfl rfl rfl rfl
        (ihp hw.2.2.1 hc.2.1 hW'.2.2.1 hok hann hlen hends)
        (ihc hw.2.2.2.1 hc.2.2.1 hW'.2.2.2.1 hok hann hlen hends)
        (ihf hw.2.2.2.2 hc.2.2.2.2 hW'.2.2.2.2.1 hok hann hlen hends)
  case cResBorrow =>
      intro a _ b _ ihp ihf T_d Γ hwf hc Δ₁ hW Δ αs τs τs' hok hann hlen hends
      have hw := Value.WellFormedL.resBorrow_iff.mp hwf
      have hW' := Value.WellFormed.resBorrow_iff.mp hW
      simp only [Value.Closed, Value.ClosedIn] at hc
      obtain ⟨a', rfl⟩ := hfree hc.1
      obtain ⟨b', rfl⟩ := hfree hc.2.2.1
      simp only [Value.substDecl, ← LftVar.monadLift_eq_ofOpt, TypeDecl.substLftVar_bind,
        TypeDecl.bind_lftArg_endLftArgs]
      exact .resBorrow rfl rfl rfl rfl (ihp hw.2.1 hc.2.1 hW'.2.1 hok hann hlen hends)
        (ihf hw.2.2 hc.2.2.2 hW'.2.2.1 hok hann hlen hends)
  case cLit =>
      intro _ T_d Γ _ _ _ _ Δ αs τs τs' _ _ _ _
      simp only [Value.substDecl]
      exact .lit rfl rfl
  case cBot =>
      -- `End-Bottom` accepts any compatible annotation, and the two
      -- instantiations of a well-formed closed declared type are compatible
      intro τ_b _ T_d Γ hwf hc Δ₁ hW Δ αs τs τs' hok hann _ _
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.substDecl]
      exact .bot rfl rfl (hcompat hok (Value.WellFormedL.bot_iff.mp hwf) hc)
  case cVar =>
      intro a T_d Γ _ _ _ _ Δ αs τs τs' _ _ hlen hends
      simp only [Value.substDecl, TypeDecl.tyArg]
      split
      · rename_i j _
        by_cases hj : j < τs.length
        · rw [List.getElem?_eq_getElem hj,
            List.getElem?_eq_getElem (show j < τs'.length by omega)]
          exact hends j hj
        · have hge : τs.length ≤ j := by omega
          rw [List.getElem?_eq_none hge,
            List.getElem?_eq_none (show τs'.length ≤ j by omega)]
          exact .var rfl rfl
      · exact .var rfl rfl
  case cTuple =>
      intro vs ih T_d Γ hwf hc Δ₁ hW Δ αs τs τs' hok hann hlen hends
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.substDecl]
      exact .tuple rfl rfl (by simp)
        (hlist vs ih (Value.WellFormedL.tuple_iff.mp hwf) (Values.LC_iff.mp hc)
          (Value.WellFormed.tuple_iff.mp hW) hok hann hlen hends)
  case cFnPtr =>
    intro n C υs υ _ _ ihopen T_d Γ hwf hc Δ₁ hW Δ αs τs τs' hok hann hlen hends
    have hD := hok.decls
    have hwfP : (Value.fnPtr n C υs υ).WellFormedLayout D T_d.boundTyVarCtx :=
      Value.WellFormedLayout.iff_closed_L.mpr ⟨hc, hwf⟩
    have hτsc : τs.map (Value.shiftLft 0) = τs := by
      conv_rhs => rw [← List.map_id τs]
      exact List.map_congr_left fun v hv => Value.shiftLft_of_LC v [] 0 (hok.closed v hv) (by simp)
    have hτsc' : τs'.map (Value.shiftLft 0) = τs' := by
      conv_rhs => rw [← List.map_id τs']
      exact List.map_congr_left fun v hv =>
        Value.shiftLft_of_LC v [] 0 (hok.closed' v hv) (by simp)
    let K : Finset Lifetime := αs.toFinset.biUnion (fun α => α.toList.toFinset)
    obtain ⟨βs, hβ⟩ := Fresh.exists (Γ.lifetimes ∪
      ((Value.fnPtr n C υs υ).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes ∪
      ((Value.fnPtr n C υs υ).substDecl T_d ((endLftArgs Γ αs).map LftVar.ofOpt) τs').allLifetimes ∪
      T_d.boundLifetimes ∪ (Value.fnPtr n C υs υ).allLifetimes ∪ Values.allLifetimes τs ∪
      Values.allLifetimes τs' ∪ K) n
    have hβT : ∀ β ∈ βs, β ∉ T_d.boundLifetimes := fun β hb hm =>
      hβ.not_mem hb (by simp only [Finset.mem_union]; tauto)
    have hβP : ∀ β ∈ βs, β ∉ (Value.fnPtr n C υs υ).allLifetimes := fun β hb hm =>
      hβ.not_mem hb (by simp only [Finset.mem_union]; tauto)
    have hβA : ∀ β ∈ βs, β ∉
        ((Value.fnPtr n C υs υ).substDecl T_d ((endLftArgs Γ αs).map LftVar.ofOpt) τs').allLifetimes :=
      fun β hb hm => hβ.not_mem hb (by simp only [Finset.mem_union]; tauto)
    have hβτs : ∀ β ∈ βs, ∀ j (hj : j < τs.length), β ∉ τs[j].allLifetimes := fun β hb j hj hm =>
      hβ.not_mem hb (by
        have : β ∈ Values.allLifetimes τs :=
          Values.mem_foldl_allLifetimes (List.getElem_mem hj) hm
        simp only [Finset.mem_union]; tauto)
    have hβK : ∀ β ∈ βs, β ∉ K := fun β hb hm =>
      hβ.not_mem hb (by simp only [Finset.mem_union]; tauto)
    obtain ⟨hCv, hυsv, hυv⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C)
      (τs := υs) (τ := υ)
    have hlenβ : βs.length = n := hβ.1
    obtain ⟨hCcl, hυswf, hυwf⟩ := Value.WellFormedLayout.fnPtr_at hD hwfP hlenβ
    -- the extended declaration and the context with the opening lifetimes live
    let T_d' := T_d.extendLfts βs
    let Γ' := Γ.addLives βs
    have hok' : SubstWfOk D T_d' Δ τs τs' :=
      ⟨hok.decls, hok.len, hok.len', hok.args, hok.args', hok.shape, hok.closed, hok.closed'⟩
    have hann' : AnnOk D T_d' Δ₁ Δ τs' := ⟨hann.len, hann.argsWF, hann.vars⟩
    obtain ⟨-, hWs, hWr⟩ := Value.WellFormed.fnPtr_at hD hW hlenβ
    have hends' : ∀ j (hj : j < τs.length), Value.EndLifetimes D Γ' τs[j] (τs'[j]'(by omega)) :=
      fun j hj => (hends j hj).addLives_fresh fun β hb => hβτs β hb j hj
    have hagree : Γ.AgreeOn Γ' K := fun x hx => by
      rw [LftCtx.addLives_live]
      simp only [Finset.mem_union, List.mem_toFinset]
      exact ⟨Or.inl, fun h' => h'.resolve_right fun hxβ => hβK x hxβ hx⟩
    have hext : endLftArgs Γ' (T_d.extendArgsOpt αs βs) =
        T_d.extendArgsOpt (endLftArgs Γ αs) βs := by
      simp only [endLftArgs_eq_map, TypeDecl.extendArgsOpt, List.map_append, List.map_map,
        Function.comp_def]
      congr 1
      · refine List.map_congr_left fun i _ => ?_
        cases hi : αs[i]? with
        | none => simp [hi, LftCtx.endLft_none]
        | some a =>
            simp only [Option.getD_some, List.getElem?_map, hi, Option.map_some]
            refine (hagree.endLft fun x hx => ?_).symm
            subst hx
            exact Finset.mem_biUnion.mpr ⟨some x, List.mem_toFinset.mpr (List.mem_of_getElem? hi),
              by simp⟩
      · refine List.map_congr_left fun β hb => ?_
        rw [LftCtx.endLft, if_neg]
        intro hd
        cases hd with
        | mem hn => exact hn (by rw [LftCtx.addLives_live]; simp [hb])
    -- opening commutes with instantiation, at the extended declaration
    have hopen : ∀ (γs : List (Option Lifetime)) (ρs : List Value) (w : Value),
        (∀ x ∈ w.allLifetimes, x ∈ (Value.fnPtr n C υs υ).allLifetimes) →
        (∀ v ∈ ρs, v.Closed) →
        (w.substDecl T_d ((γs.map LftVar.ofOpt).map (·.map (LftVar.shift 0)))
          (ρs.map (Value.shiftLft 0))).openBody (βs.map some) =
        (w.openBody (βs.map some)).substDecl T_d' ((T_d.extendArgsOpt γs βs).map LftVar.ofOpt)
          ρs := by
      intro γs ρs w hw hρ
      have hρs : ρs.map (Value.shiftLft 0) = ρs := by
        conv_rhs => rw [← List.map_id ρs]
        exact List.map_congr_left fun v hv => Value.shiftLft_of_LC v [] 0 (hρ v hv) (by simp)
      have := Value.substDecl_openLft_extend hβT w 0 (γs.map LftVar.ofOpt) ρs
        (fun β hb hm => hβP β hb (hw β hm))
      rw [Value.openBody, this, hρs, LftVar.map_map_ofOpt_shift,
        TypeDecl.extendArgs_map_ofOpt]
      rfl
    -- the opened instantiated constraints
    have hconstr : ∀ (γs : List (Option Lifetime)),
        LftVarConstraint.openBody (βs.map some)
            (T_d.substConstraints ((γs.map LftVar.ofOpt).map (·.map (LftVar.shift 0))) C) =
          T_d'.substConstraints ((T_d.extendArgsOpt γs βs).map LftVar.ofOpt)
            (LftVarConstraint.openBody (βs.map some) C) := by
      intro γs
      have := TypeDecl.substConstraints_openLft_extend hβT 0 (γs.map LftVar.ofOpt) (C := C)
        (fun β hb hm => hβP β hb (hCv β hm))
      rw [LftVarConstraint.openBody, this, LftVar.map_map_ofOpt_shift,
        TypeDecl.extendArgs_map_ofOpt]
      rfl
    have hsubC : ∀ (γs : List (Option Lifetime)) (c : LftVarConstraint),
        c ∈ LftVarConstraint.openBody (βs.map some) C →
        ∃ a b : Option Lifetime, c = ⟨LftVar.ofOpt a, LftVar.ofOpt b⟩ ∧
          (⟨T_d'.substLftVar ((T_d.extendArgsOpt γs βs).map LftVar.ofOpt) c.shorter,
            T_d'.substLftVar ((T_d.extendArgsOpt γs βs).map LftVar.ofOpt) c.longer⟩ :
              LftVarConstraint) =
            ⟨LftVar.ofOpt (a.bind (T_d'.lftArg (T_d.extendArgsOpt γs βs))),
              LftVar.ofOpt (b.bind (T_d'.lftArg (T_d.extendArgsOpt γs βs)))⟩ := by
      intro γs c hc
      obtain ⟨a, ha⟩ := LftVar.closed_iff_exists_ofOpt.mp (hCcl c hc).1
      obtain ⟨b, hb⟩ := LftVar.closed_iff_exists_ofOpt.mp (hCcl c hc).2
      refine ⟨a, b, by cases c; simp_all, ?_⟩
      rw [ha, hb, TypeDecl.substLftVar_ofOpt, TypeDecl.substLftVar_ofOpt]
    have hfrA : Fresh n βs (Γ.lifetimes ∪
        ((Value.fnPtr n C υs υ).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes) :=
      hβ.mono fun x hx => by
        clear hann hann' hWs hWr hW
        simp only [Finset.mem_union] at hx ⊢
        tauto
    simp only [Value.substDecl] at hfrA ⊢
    refine .fnPtr rfl rfl hfrA rfl
      (τs'' := υs.map fun w => (w.substDecl T_d
        (((endLftArgs Γ αs).map LftVar.ofOpt).map (·.map (LftVar.shift 0)))
        (τs'.map (Value.shiftLft 0))).openBody (βs.map some))
      (τ''₀ := (υ.substDecl T_d
        (((endLftArgs Γ αs).map LftVar.ofOpt).map (·.map (LftVar.shift 0)))
        (τs'.map (Value.shiftLft 0))).openBody (βs.map some))
      (by simp) (by simp) (fun k hk => ?_) (fun k hk => ?_) ?_ ?_ ?_ ?_
    · -- the components
      have hk' : k < υs.length := by simpa using hk
      simp only [List.getElem_map]
      have hυk := hυsv _ (List.getElem_mem hk')
      rw [hopen αs τs _ hυk hok.closed, hopen (endLftArgs Γ αs) τs' _ hυk hok.closed', ← hext]
      have hw := hυswf _ (List.getElem_mem hk')
      exact (ihopen 0 (βs.map some)).1 _ (List.getElem_mem hk')
        (show (υs[k].openBody (βs.map some)).WellFormedL D T_d'.boundTyVarCtx from hw.toL)
        hw.closed (hWs _ (List.getElem_mem hk')) hok' hann' hlen hends'
    · simp only [List.getElem_map]
      refine (Value.closeBody_openBody hβ.2.1 fun β hb hm => hβA β hb ?_).symm
      simp only [Value.substDecl, Value.allLifetimes, Finset.mem_union]
      exact Or.inl (Or.inr (Values.mem_foldl_allLifetimes (List.getElem_mem (by simpa using hk))
        (by simpa only [List.getElem_map] using hm)))
    · rw [hopen αs τs _ hυv hok.closed, hopen (endLftArgs Γ αs) τs' _ hυv hok.closed', ← hext]
      exact (ihopen 0 (βs.map some)).2
        (show (υ.openBody (βs.map some)).WellFormedL D T_d'.boundTyVarCtx from hυwf.toL)
        hυwf.closed hWr hok' hann' hlen hends'
    · refine (Value.closeBody_openBody hβ.2.1 fun β hb hm => hβA β hb ?_).symm
      simp only [Value.substDecl, Value.allLifetimes, Finset.mem_union]
      exact Or.inr hm
    · rw [hconstr αs]
      intro c hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      obtain ⟨a, b, -, he⟩ := hsubC αs c₀ hc₀
      rw [he]
      exact ⟨LftVar.closedIn_ofOpt [] _, LftVar.closedIn_ofOpt [] _⟩
    · -- the constraints: ending the opened instantiated constraints instantiates
      -- them at the ended arguments
      have hcl' : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
          (T_d.substConstraints
            (((endLftArgs Γ αs).map LftVar.ofOpt).map (·.map (LftVar.shift 0))) C)) := by
        rw [hconstr (endLftArgs Γ αs)]
        intro c hc
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        obtain ⟨a, b, -, he⟩ := hsubC (endLftArgs Γ αs) c₀ hc₀
        rw [he]
        exact ⟨LftVar.closedIn_ofOpt [] _, LftVar.closedIn_ofOpt [] _⟩
      have hfrC : ∀ β ∈ βs, β ∉ LftVarConstraint.lifetimes (T_d.substConstraints
          (((endLftArgs Γ αs).map LftVar.ofOpt).map (·.map (LftVar.shift 0))) C) :=
        fun β hb hm => hβA β hb (by
          simp only [Value.substDecl, Value.allLifetimes, Finset.mem_union]
          exact Or.inl (Or.inl hm))
      rw [← LftOptConstraint.closeBody_openFree hβ.2.1 hfrC hcl']
      congr 1
      rw [LftVarConstraint.openFree, LftVarConstraint.openFree, hconstr, hconstr, ← hext]
      simp only [endConstraints, TypeDecl.substConstraints, List.map_map]
      refine List.map_congr_left fun c₀ hc₀ => ?_
      obtain ⟨a, ha⟩ := LftVar.closed_iff_exists_ofOpt.mp (hCcl c₀ hc₀).1
      obtain ⟨b, hb⟩ := LftVar.closed_iff_exists_ofOpt.mp (hCcl c₀ hc₀).2
      simp only [Function.comp_apply, LftVarConstraint.toFree, ha, hb,
        TypeDecl.substLftVar_ofOpt, LftVar.toFree?_ofOpt, TypeDecl.bind_lftArg_endLftArgs]
      rfl
  case cMutBorrow =>
      intro a τ_p τ_c ihp ihc T_d Γ hwf hc Δ₁ hW Δ αs τs τs' hok hann hlen hends
      have hw := Value.WellFormedL.mutBorrow_iff.mp hwf
      have hW' := Value.WellFormed.mutBorrow_iff.mp hW
      simp only [Value.Closed, Value.ClosedIn] at hc
      obtain ⟨a', rfl⟩ := hfree hc.1
      simp only [Value.substDecl, TypeDecl.substLftVar_ofOpt, TypeDecl.bind_lftArg_endLftArgs]
      by_cases hmem : LftDead Γ (a'.bind (T_d.lftArg αs))
      · rw [LftCtx.endLft, if_pos hmem]
        exact .mutBorrowDead (by rw [← LftVar.monadLift_eq_ofOpt]) rfl hmem
          (ihp hw.2.1 hc.2.1 hW'.2.1 hok hann hlen hends) (ihc hw.2.2 hc.2.2 hW'.2.2.1 hok hann hlen hends)
      · rw [LftCtx.endLft, if_neg hmem, ← LftVar.monadLift_eq_ofOpt]
        exact .mutBorrowLive rfl rfl
          ((LftLiveOpt.of_not_dead hmem).liveNonempty_of_not_dead hmem)
          (ihp hw.2.1 hc.2.1 hW'.2.1 hok hann hlen hends) (ihc hw.2.2 hc.2.2 hW'.2.2.1 hok hann hlen hends)
  case cShrBorrow =>
      intro a τ ih T_d Γ hwf hc Δ₁ hW Δ αs τs τs' hok hann hlen hends
      have hw := Value.WellFormedL.shrBorrow_iff.mp hwf
      have hW' := Value.WellFormed.shrBorrow_iff.mp hW
      simp only [Value.Closed, Value.ClosedIn] at hc
      obtain ⟨a', rfl⟩ := hfree hc.1
      simp only [Value.substDecl, TypeDecl.substLftVar_ofOpt, TypeDecl.bind_lftArg_endLftArgs]
      by_cases hmem : LftDead Γ (a'.bind (T_d.lftArg αs))
      · rw [LftCtx.endLft, if_pos hmem]
        exact .shrBorrowDead (by rw [← LftVar.monadLift_eq_ofOpt]) rfl hmem
          (ih hw hc.2 hW'.1 hok hann hlen hends)
      · rw [LftCtx.endLft, if_neg hmem, ← LftVar.monadLift_eq_ofOpt]
        exact .shrBorrowLive rfl rfl
          ((LftLiveOpt.of_not_dead hmem).liveNonempty_of_not_dead hmem)
          (ih hw hc.2 hW'.1 hok hann hlen hends)
  case cMutLoan =>
      intro a τ ih T_d Γ hwf hc Δ₁ hW Δ αs τs τs' hok hann hlen hends
      have hw := Value.WellFormedL.mutLoan_iff.mp hwf
      have hW' := Value.WellFormed.mutLoan_iff.mp hW
      simp only [Value.Closed, Value.ClosedIn] at hc
      obtain ⟨a', rfl⟩ := hfree hc.1
      simp only [Value.substDecl, TypeDecl.substLftVar_ofOpt, TypeDecl.bind_lftArg_endLftArgs]
      by_cases hmem : LftDead Γ (a'.bind (T_d.lftArg αs))
      · rw [LftCtx.endLft, if_pos hmem]
        exact .mutLoanDead (by rw [← LftVar.monadLift_eq_ofOpt]) rfl hmem
          (ih hw hc.2 hW'.1 hok hann hlen hends)
      · rw [LftCtx.endLft, if_neg hmem, ← LftVar.monadLift_eq_ofOpt]
        exact .mutLoanLive rfl rfl
          ((LftLiveOpt.of_not_dead hmem).liveNonempty_of_not_dead hmem)
          (ih hw hc.2 hW'.1 hok hann hlen hends)
  case cShrLoan =>
      intro a τ ih T_d Γ hwf hc Δ₁ hW Δ αs τs τs' hok hann hlen hends
      have hw := Value.WellFormedL.shrLoan_iff.mp hwf
      have hW' := Value.WellFormed.shrLoan_iff.mp hW
      simp only [Value.Closed, Value.ClosedIn] at hc
      obtain ⟨a', rfl⟩ := hfree hc.1
      simp only [Value.substDecl, TypeDecl.substLftVar_ofOpt, TypeDecl.bind_lftArg_endLftArgs]
      by_cases hmem : LftDead Γ (a'.bind (T_d.lftArg αs))
      · rw [LftCtx.endLft, if_pos hmem]
        exact .shrLoanDead (by rw [← LftVar.monadLift_eq_ofOpt]) rfl hmem
          (ih hw hc.2 hW'.1 hok hann hlen hends)
      · rw [LftCtx.endLft, if_neg hmem, ← LftVar.monadLift_eq_ofOpt]
        exact .shrLoanLive rfl rfl
          ((LftLiveOpt.of_not_dead hmem).liveNonempty_of_not_dead hmem)
          (ih hw hc.2 hW'.1 hok hann hlen hends)
  case cBox =>
      intro τ ih T_d Γ hwf hc Δ₁ hW Δ αs τs τs' hok hann hlen hends
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.substDecl]
      exact .box rfl rfl (ih (Value.WellFormedL.box_iff.mp hwf) hc
        (Value.WellFormed.box_iff.mp hW) hok hann hlen hends)
  case cAdt =>
      intro U βs fs ih T_d Γ hwf hc Δ₁ hW Δ αs τs τs' hok hann hlen hends
      have hw := (Value.WellFormedL.adt_iff.mp hwf).2
      have hW' := (Value.WellFormed.adt_iff.mp hW).2.1
      simp only [Value.Closed, Value.ClosedIn] at hc
      have hβs := LftVar.map_ofOpt_toFree?_of_closed hc.1
      rw [← hβs]
      simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]
      refine .adt rfl rfl (by simp) (fun i hi => ?_) (by simp)
        (hlist fs ih hw (Values.LC_iff.mp hc.2) hW' hok hann hlen hends)
      simp only [List.getElem_map]
      exact TypeDecl.bind_lftArg_endLftArgs _
  case cCons =>
      intro T n vs υs ihτ ihυ T_d Γ hwf hc Δ₁ hW Δ αs τs τs' hok hann hlen hends
      have hw := Value.WellFormedL.cons_iff.mp hwf
      have hW' := Value.WellFormed.cons_iff.mp hW
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.substDecl]
      refine .cons rfl rfl (by simp) ?_ (by simp)
        (hlist υs ihυ hw.2.2 (Values.LC_iff.mp hc.2) hW'.2.2 hok hann hlen hends)
      intro j hj
      simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact hcompat hok (hw.1 _ (List.getElem_mem hj))
        (Values.LC_iff.mp hc.1 _ (List.getElem_mem hj))

/-- Instantiating a *declared* type commutes with normalization in `Γ`: the lifetime
    arguments are ended pointwise and the type arguments are ended by the
    hypothesis. -/
theorem Value.substDecl_endLifetimes {Δ : TyVarCtx} {T_d : TypeDecl}
    {Γ : LftCtx}
    {αs : List (Option Lifetime)} {τs τs' : List Value}
    (hok : SubstWfOk D T_d Δ τs τs') {Δ₁ : TyVarCtx} (hann : AnnOk D T_d Δ₁ Δ τs')
    (hlen : τs.length = τs'.length)
    (hends : ∀ j (hj : j < τs.length),
      Value.EndLifetimes D Γ τs[j] (τs'[j]'(by omega))) :
    ∀ τ : Value, τ.WellFormedLayout D T_d.boundTyVarCtx → τ.WellFormed D Δ₁ →
      Value.EndLifetimes D Γ (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
        (τ.substDecl T_d ((endLftArgs Γ αs).map LftVar.ofOpt) τs') :=
  fun τ hw hW => Value.substDecl_endLifetimesRec τ hw.toL (hw.closed _) hW hok hann hlen hends

/-- The instantiated field types of a constructor commute with lifetime
    ending. -/
theorem TypeDecl.fieldTypes_endLifetimes {Δ : TyVarCtx} {T_d : TypeDecl}
    {Γ : LftCtx} {n : Nat}
    {αs γs : List (Option Lifetime)} {τs τs' τf : List Value}
    (hctors : T_d.WellFormedCtors D) (hok : SubstWfOk D T_d Δ τs τs')
    (hann : AnnOk D T_d T_d.tyVarCtx Δ τs')
    (hlen : τs.length = τs'.length)
    (hends : ∀ j (hj : j < τs.length),
      Value.EndLifetimes D Γ τs[j] (τs'[j]'(by omega)))
    (h : T_d.fieldTypes n αs τs γs = τf) :
    ∃ _hlenf : τf.length =
        (T_d.fieldTypes n (endLftArgs Γ αs) τs' (endLftArgs Γ γs)).length,
      ∀ k (hk : k < τf.length),
        Value.EndLifetimes D Γ τf[k]
          ((T_d.fieldTypes n (endLftArgs Γ αs) τs' (endLftArgs Γ γs))[k]'(by omega)) := by
  subst h
  have hF : T_d.fieldTypes n (endLftArgs Γ αs) τs' (endLftArgs Γ γs) =
      (T_d.ctor n).fields.map (fun τ => τ.substDecl (T_d.ctorBinders n)
        ((endLftArgs Γ (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs)).map
          LftVar.ofOpt) τs') := by
    unfold TypeDecl.fieldTypes
    rw [endLftArgs_eq_map, endLftArgs_eq_map, endLftArgs_eq_map,
      TypeDecl.ctorArgs_map (by simp [LftCtx.endLft])]
  simp only [hF]
  simp only [TypeDecl.fieldTypes]
  refine ⟨by simp, fun k hk => ?_⟩
  have hk' : k < (T_d.ctor n).fields.length := by simpa using hk
  have hmemC : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hk' ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hk'; simp at hk'
    | some C => simpa using List.mem_of_getElem? hn
  simp only [List.getElem_map]
  exact Value.substDecl_endLifetimes (T_d := T_d.ctorBinders n)
    ⟨hok.decls, hok.len, hok.len', hok.args, hok.args', hok.shape, hok.closed, hok.closed'⟩
    ⟨hann.len, hann.argsWF, hann.vars⟩ hlen hends _
    (hctors _ hmemC k hk').toLayoutBound (hctors _ hmemC k hk')

/-- `TypeDecl.fieldTypes_endLifetimes` without existential argument. -/
theorem TypeDecl.fieldTypes_endLifetimes_nil {Δ : TyVarCtx} {T_d : TypeDecl}
    {Γ : LftCtx} {n : Nat}
    {αs : List (Option Lifetime)} {τs τs' τf : List Value}
    (hctors : T_d.WellFormedCtors D) (hok : SubstWfOk D T_d Δ τs τs')
    (hann : AnnOk D T_d T_d.tyVarCtx Δ τs')
    (hlen : τs.length = τs'.length)
    (hends : ∀ j (hj : j < τs.length),
      Value.EndLifetimes D Γ τs[j] (τs'[j]'(by omega)))
    (h : T_d.fieldTypes n αs τs [] = τf) :
    ∃ _hlenf : τf.length = (T_d.fieldTypes n (endLftArgs Γ αs) τs' []).length,
      ∀ k (hk : k < τf.length),
        Value.EndLifetimes D Γ τf[k]
          ((T_d.fieldTypes n (endLftArgs Γ αs) τs' [])[k]'(by omega)) :=
  TypeDecl.fieldTypes_endLifetimes hctors hok hann hlen hends h

end BorrowCheck.BC

end
