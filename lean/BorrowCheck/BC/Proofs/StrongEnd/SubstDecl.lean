/-
  BorrowCheck.BC.Proofs.StrongEnd.SubstDecl — instantiation commutes with
  lifetime ending.

  Part of the strong-ending development (see `StrongEnd/Transport.lean`).
-/
module

public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.EndReopen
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
structure AnnOk (D : DeclCtx) (T_d : TypeDecl) (Δ₁ Δ : TyVarCtx) (τs' : List Ty) : Prop where
  len : T_d.typeVars.length ≤ τs'.length
  argsWF : ∀ v ∈ τs', v.WellFormed D Δ
  vars : ∀ a ∈ Δ₁.names, a ∈ T_d.boundTypeVars ∨ a ∈ Δ.names

/-- A type well formed in `Δ₁`, instantiated at arguments satisfying `AnnOk`, is well
    formed. -/
theorem AnnOk.wfInst {D : DeclCtx} {T_d : TypeDecl} {Δ₁ Δ : TyVarCtx} {τs' : List Ty}
    (h : AnnOk D T_d Δ₁ Δ τs') (hD : D.WellFormed) {σ : Ty} (hσ : σ.WellFormed D Δ₁)
    (αs : List (Option Lifetime)) :
    (σ.substDecl T_d (αs.map LftVar.ofOpt) τs').WellFormed D Δ :=
  (Ty.WellFormed.substTy_of hD h.len h.argsWF h.vars σ hσ).of_eraseFree hD
    (Ty.eraseFree_substDecl (fun v hv => (h.argsWF v hv).closed) σ _
      (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα))

/-- `AnnOk` from `SubstWfOkC`, at the context of the declaration. -/
theorem SubstWfOkC.annOk {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx} {τs τs' : List Ty}
    (hok : SubstWfOkC D T_d Δ τs τs') : AnnOk D T_d T_d.tyVarCtx Δ τs' :=
  ⟨le_of_eq hok.len', hok.argsWF', fun a ha => Or.inl (by simpa [TypeDecl.tyVarCtx] using ha)⟩

/-- `AnnOk` at the context of a declared type, from the positional facts on its
    arguments. -/
theorem AnnOk.of_positional {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx} {τs' : List Ty}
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
  obtain ⟨T_d, hd, hcons⟩ := AdtLftForgettable.iff.mp h
  refine AdtLftForgettable.iff.mpr ⟨T_d, hd, fun c hc => ?_⟩
  rw [← TypeDecl.lftArg_endLftArgs, ← TypeDecl.lftArg_endLftArgs]
  exact hctx.lftLe (hcons c hc)

/-- Instantiating a declared type commutes with normalization in `Γ`, for every
    instantiation (`αs`, `τs`) and every ending `τs'` of the type arguments. The
    motive only needs the recursive part of well-formedness and closedness (the
    lifetimes the ending rules inspect are free), so it applies to the
    components of function pointers. -/
private theorem Ty.substDecl_endLifetimesRec :
    ∀ τ : Ty, ∀ {T_d : TypeDecl} {Γ : LftCtx},
      τ.WellFormedL D T_d.boundTyVarCtx → τ.Closed → ∀ {Δ₁ : TyVarCtx}, τ.WellFormed D Δ₁ →
      ∀ {Δ : TyVarCtx} {αs : List (Option Lifetime)} {τs τs' : List Ty},
        SubstWfOk D T_d Δ τs τs' → AnnOk D T_d Δ₁ Δ τs' → (hlen : τs.length = τs'.length) →
        (∀ j (hj : j < τs.length), Ty.EndLifetimes D Γ τs[j] (τs'[j]'(by omega))) →
        Ty.EndLifetimes D Γ (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
          (τ.substDecl T_d ((endLftArgs Γ αs).map LftVar.ofOpt) τs') := by
  have hlist : ∀ vs : List Ty,
      (∀ v ∈ vs, ∀ {T_d : TypeDecl} {Γ : LftCtx},
        v.WellFormedL D T_d.boundTyVarCtx → v.Closed → ∀ {Δ₁ : TyVarCtx}, v.WellFormed D Δ₁ →
        ∀ {Δ : TyVarCtx} {αs : List (Option Lifetime)} {τs τs' : List Ty},
          SubstWfOk D T_d Δ τs τs' → AnnOk D T_d Δ₁ Δ τs' → (hlen : τs.length = τs'.length) →
          (∀ j (hj : j < τs.length), Ty.EndLifetimes D Γ τs[j] (τs'[j]'(by omega))) →
          Ty.EndLifetimes D Γ (v.substDecl T_d (αs.map LftVar.ofOpt) τs)
            (v.substDecl T_d ((endLftArgs Γ αs).map LftVar.ofOpt) τs')) →
      ∀ {T_d : TypeDecl} {Γ : LftCtx},
      (∀ v ∈ vs, v.WellFormedL D T_d.boundTyVarCtx) → (∀ v ∈ vs, v.Closed) →
      ∀ {Δ₁ : TyVarCtx}, (∀ v ∈ vs, v.WellFormed D Δ₁) →
      ∀ {Δ : TyVarCtx} {αs : List (Option Lifetime)} {τs τs' : List Ty},
        SubstWfOk D T_d Δ τs τs' → AnnOk D T_d Δ₁ Δ τs' → (hlen : τs.length = τs'.length) →
        (∀ j (hj : j < τs.length), Ty.EndLifetimes D Γ τs[j] (τs'[j]'(by omega))) →
        ∀ i (hi : i < (vs.map (Ty.substDecl T_d (αs.map LftVar.ofOpt) τs)).length),
          Ty.EndLifetimes D Γ (vs.map (Ty.substDecl T_d (αs.map LftVar.ofOpt) τs))[i]
            ((vs.map (Ty.substDecl T_d ((endLftArgs Γ αs).map LftVar.ofOpt) τs'))[i]'(by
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
      {τs τs' : List Ty}, SubstWfOk D T_d Δ τs τs' → ∀ {τ : Ty}, τ.WellFormedL D T_d.boundTyVarCtx → τ.Closed →
        Compat D (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
          (τ.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
    fun {_ _ αs αs' τs τs'} hok τ hw hc => Compat.ofShapeRec
      (Ty.WellFormedL.substDecl hok.decls _ _ _ hok.len hok.args hw hok.closed hc)
      (Ty.WellFormedL.substDecl hok.decls _ _ _ hok.len' hok.args' hw hok.closed' hc)
      (Ty.LC_substDecl τ [] _ _ hc (hargsCl αs) (Tys.LC_iff.mpr hok.closed))
      (Ty.LC_substDecl τ [] _ _ hc (hargsCl αs') (Tys.LC_iff.mpr hok.closed'))
      (Ty.shape_substDecl hok.shape _)
  have hfree : ∀ {a : Option LftVar}, LftVar.ClosedIn [] a → ∃ b, a = LftVar.ofOpt b :=
    fun h => LftVar.closed_iff_exists_ofOpt.mp h
  refine Ty.induct_open ?cLit ?cVar ?cMutBorrow ?cMutLoan ?cShrBorrow ?cShrLoan
    ?cResBorrow ?cResLoan ?cBox ?cTuple ?cAdt ?cCons ?cBot ?cFnPtr ?cSymbolic ?cIfThenElse
        ?cVariants
  case cSymbolic =>
      intro s l T_d Γ _ _ _ _ Δ αs τs τs' _ _ _ _
      simp only [Ty.substDecl]
      exact .symbolic rfl rfl
  case cIfThenElse =>
      intro s τ₀ τ₁ ih₀ ih₁ T_d Γ hw hc Δ₁ hW Δ αs τs τs' hok hann hlen hends
      rw [Ty.WellFormedL.ifThenElse_iff] at hw
      rw [Ty.WellFormed.ifThenElse_iff] at hW
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      simp only [Ty.substDecl]
      exact .ifThenElse rfl rfl (ih₀ hw.2.1 hc.1 hW.2.1 hok hann hlen hends)
        (ih₁ hw.2.2 hc.2 hW.2.2 hok hann hlen hends)
  case cResLoan =>
      intro a _ _ b _ ihp ihc ihf T_d Γ hwf hc Δ₁ hW Δ αs τs τs' hok hann hlen hends
      have hw := Ty.WellFormedL.resLoan_iff.mp hwf
      have hW' := Ty.WellFormed.resLoan_iff.mp hW
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      obtain ⟨a', rfl⟩ := hfree hc.1
      obtain ⟨b', rfl⟩ := hfree hc.2.2.2.1
      simp only [Ty.substDecl, ← LftVar.monadLift_eq_ofOpt, TypeDecl.substLftVar_bind,
        TypeDecl.bind_lftArg_endLftArgs]
      exact .resLoan rfl rfl rfl rfl
        (ihp hw.2.2.1 hc.2.1 hW'.2.2.1 hok hann hlen hends)
        (ihc hw.2.2.2.1 hc.2.2.1 hW'.2.2.2.1 hok hann hlen hends)
        (ihf hw.2.2.2.2 hc.2.2.2.2 hW'.2.2.2.2.1 hok hann hlen hends)
  case cResBorrow =>
      intro a _ b _ ihp ihf T_d Γ hwf hc Δ₁ hW Δ αs τs τs' hok hann hlen hends
      have hw := Ty.WellFormedL.resBorrow_iff.mp hwf
      have hW' := Ty.WellFormed.resBorrow_iff.mp hW
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      obtain ⟨a', rfl⟩ := hfree hc.1
      obtain ⟨b', rfl⟩ := hfree hc.2.2.1
      simp only [Ty.substDecl, ← LftVar.monadLift_eq_ofOpt, TypeDecl.substLftVar_bind,
        TypeDecl.bind_lftArg_endLftArgs]
      exact .resBorrow rfl rfl rfl rfl (ihp hw.2.1 hc.2.1 hW'.2.1 hok hann hlen hends)
        (ihf hw.2.2 hc.2.2.2 hW'.2.2.1 hok hann hlen hends)
  case cLit =>
      intro _ T_d Γ _ _ _ _ Δ αs τs τs' _ _ _ _
      simp only [Ty.substDecl]
      exact .lit rfl rfl
  case cBot =>
      -- `End-Bottom` accepts any compatible annotation, and the two
      -- instantiations of a well-formed closed declared type are compatible
      intro τ_b _ T_d Γ hwf hc Δ₁ hW Δ αs τs τs' hok hann _ _
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      simp only [Ty.substDecl]
      exact .bot rfl rfl (hcompat hok (Ty.WellFormedL.bot_iff.mp hwf) hc)
  case cVar =>
      intro a T_d Γ _ _ _ _ Δ αs τs τs' _ _ hlen hends
      simp only [Ty.substDecl, TypeDecl.tyArg]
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
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      simp only [Ty.substDecl]
      exact .tuple rfl rfl (by simp)
        (hlist vs ih (Ty.WellFormedL.tuple_iff.mp hwf) (Tys.LC_iff.mp hc)
          (Ty.WellFormed.tuple_iff.mp hW) hok hann hlen hends)
  case cFnPtr =>
    intro n C υs υ _ _ ihopen T_d Γ hwf hc Δ₁ hW Δ αs τs τs' hok hann hlen hends
    have hD := hok.decls
    have hwfP : (Ty.fnPtr n C υs υ).WellFormedLayout D T_d.boundTyVarCtx :=
      Ty.WellFormedLayout.iff_closed_L.mpr ⟨hc, hwf⟩
    have hτsc : τs.map (Ty.shiftLft 0) = τs := by
      conv_rhs => rw [← List.map_id τs]
      exact List.map_congr_left fun v hv => Ty.shiftLft_of_LC v [] 0 (hok.closed v hv) (by simp)
    have hτsc' : τs'.map (Ty.shiftLft 0) = τs' := by
      conv_rhs => rw [← List.map_id τs']
      exact List.map_congr_left fun v hv =>
        Ty.shiftLft_of_LC v [] 0 (hok.closed' v hv) (by simp)
    let K : Finset Lifetime := αs.toFinset.biUnion (fun α => α.toList.toFinset)
    obtain ⟨βs, hβ⟩ := Fresh.exists (Γ.lifetimes ∪
      ((Ty.fnPtr n C υs υ).substDecl T_d (αs.map LftVar.ofOpt) τs).lifetimes ∪
      ((Ty.fnPtr n C υs υ).substDecl T_d ((endLftArgs Γ αs).map LftVar.ofOpt)
        τs').fullLifetimes ∪
      T_d.boundLifetimes ∪ (Ty.fnPtr n C υs υ).fullLifetimes ∪ Tys.lifetimes τs ∪
      Tys.lifetimes τs' ∪ K) n
    have hβT : ∀ β ∈ βs, β ∉ T_d.boundLifetimes := fun β hb hm =>
      hβ.not_mem hb (by simp only [Finset.mem_union]; tauto)
    have hβP : ∀ β ∈ βs, β ∉ (Ty.fnPtr n C υs υ).fullLifetimes := fun β hb hm =>
      hβ.not_mem hb (by simp only [Finset.mem_union]; tauto)
    have hβA : ∀ β ∈ βs, β ∉
        ((Ty.fnPtr n C υs υ).substDecl T_d ((endLftArgs Γ αs).map LftVar.ofOpt)
          τs').fullLifetimes :=
      fun β hb hm => hβ.not_mem hb (by simp only [Finset.mem_union]; tauto)
    have hβτs : ∀ β ∈ βs, ∀ j (hj : j < τs.length), β ∉ τs[j].lifetimes := fun β hb j hj hm =>
      hβ.not_mem hb (by
        have : β ∈ Tys.lifetimes τs :=
          Tys.mem_foldl_lifetimes (List.getElem_mem hj) hm
        simp only [Finset.mem_union]; tauto)
    have hβK : ∀ β ∈ βs, β ∉ K := fun β hb hm =>
      hβ.not_mem hb (by simp only [Finset.mem_union]; tauto)
    obtain ⟨hCv, hυsv, hυv⟩ := Ty.fullLifetimes_fnPtr_components (n := n) (C := C)
      (τs := υs) (τ := υ)
    have hlenβ : βs.length = n := hβ.1
    obtain ⟨hCcl, hυswf, hυwf⟩ := Ty.WellFormedLayout.fnPtr_at hD hwfP hlenβ
    -- the extended declaration and the context with the opening lifetimes live
    let T_d' := T_d.extendLfts βs
    let Γ' := Γ.addLives βs
    have hok' : SubstWfOk D T_d' Δ τs τs' :=
      ⟨hok.decls, hok.len, hok.len', hok.args, hok.args', hok.shape, hok.closed, hok.closed'⟩
    have hann' : AnnOk D T_d' Δ₁ Δ τs' := ⟨hann.len, hann.argsWF, hann.vars⟩
    obtain ⟨-, hWs, hWr⟩ := Ty.WellFormed.fnPtr_at hD hW hlenβ
    have hends' : ∀ j (hj : j < τs.length), Ty.EndLifetimes D Γ' τs[j] (τs'[j]'(by omega)) :=
      fun j hj => (hends j hj).addLives_fresh hD
        (Ty.WellFormedLayout.iff_closed_L.mpr
          ⟨hok.closed _ (List.getElem_mem hj), hok.args _ (List.getElem_mem hj)⟩)
        fun β hb => hβτs β hb j hj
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
        rw [LftCtx.endLft, ite_eq_right]
        intro hd
        cases hd with
        | emptyDead hdeq => cases hdeq
        | dead hdeq hn =>
            cases hdeq
            exact hn (by rw [LftCtx.addLives_live]; simp [hb])
    -- opening commutes with instantiation, at the extended declaration
    have hopen : ∀ (γs : List (Option Lifetime)) (ρs : List Ty) (w : Ty),
        (∀ x ∈ w.fullLifetimes, x ∈ (Ty.fnPtr n C υs υ).fullLifetimes) →
        (∀ v ∈ ρs, v.Closed) →
        (w.substDecl T_d ((γs.map LftVar.ofOpt).map (·.map (LftVar.shift 0)))
          (ρs.map (Ty.shiftLft 0))).open (βs.map some) =
        (w.open (βs.map some)).substDecl T_d' ((T_d.extendArgsOpt γs βs).map LftVar.ofOpt)
          ρs := by
      intro γs ρs w hw hρ
      have hρs : ρs.map (Ty.shiftLft 0) = ρs := by
        conv_rhs => rw [← List.map_id ρs]
        exact List.map_congr_left fun v hv => Ty.shiftLft_of_LC v [] 0 (hρ v hv) (by simp)
      have := Ty.substDecl_openLft_extend hβT w 0 (γs.map LftVar.ofOpt) ρs
        (fun β hb hm => hβP β hb (hw β hm))
      rw [this, hρs, LftVar.map_map_ofOpt_shift,
        TypeDecl.extendArgs_map_ofOpt]
    -- the opened instantiated constraints
    have hconstr : ∀ (γs : List (Option Lifetime)),
        LftVarConstraint.open (βs.map some) 0
            (T_d.substConstraints ((γs.map LftVar.ofOpt).map (·.map (LftVar.shift 0))) C) =
          T_d'.substConstraints ((T_d.extendArgsOpt γs βs).map LftVar.ofOpt)
            (LftVarConstraint.open (βs.map some) 0 C) := by
      intro γs
      have := TypeDecl.substConstraints_openLft_extend hβT 0 (γs.map LftVar.ofOpt) (C := C)
        (fun β hb hm => hβP β hb (hCv β hm))
      rw [this, LftVar.map_map_ofOpt_shift,
        TypeDecl.extendArgs_map_ofOpt]
    have hsubC : ∀ (γs : List (Option Lifetime)) (c : LftVarConstraint),
        c ∈ LftVarConstraint.open (βs.map some) 0 C →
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
        ((Ty.fnPtr n C υs υ).substDecl T_d (αs.map LftVar.ofOpt) τs).lifetimes) :=
      hβ.mono fun x hx => by
        clear hann hann' hWs hWr hW
        simp only [Finset.mem_union] at hx ⊢
        tauto
    simp only [Ty.substDecl] at hfrA ⊢
    refine .fnPtrOld rfl rfl hfrA rfl
      (τs'' := υs.map fun w => (w.substDecl T_d
        (((endLftArgs Γ αs).map LftVar.ofOpt).map (·.map (LftVar.shift 0)))
        (τs'.map (Ty.shiftLft 0))).open (βs.map some))
      (τ''₀ := (υ.substDecl T_d
        (((endLftArgs Γ αs).map LftVar.ofOpt).map (·.map (LftVar.shift 0)))
        (τs'.map (Ty.shiftLft 0))).open (βs.map some))
      (by simp) (by simp) (fun k hk => ?_) (fun k hk => ?_) ?_ ?_ ?_ ?_
    · -- the components
      have hk' : k < υs.length := by simpa using hk
      simp only [List.getElem_map]
      have hυk := hυsv _ (List.getElem_mem hk')
      rw [hopen αs τs _ hυk hok.closed, hopen (endLftArgs Γ αs) τs' _ hυk hok.closed', ← hext]
      have hw := hυswf _ (List.getElem_mem hk')
      exact (ihopen 0 (βs.map some)).1 _ (List.getElem_mem hk')
        (show (υs[k].open (βs.map some)).WellFormedL D T_d'.boundTyVarCtx from hw.toL)
        hw.closed (hWs _ (List.getElem_mem hk')) hok' hann' hlen hends'
    · simp only [List.getElem_map]
      refine (Ty.closeBody_openBody hβ.2.1 fun β hb hm => hβA β hb ?_).symm
      simp only [Ty.substDecl, Ty.fullLifetimes, Finset.mem_union]
      exact Or.inl (Or.inr (Tys.mem_foldl_fullLifetimes (List.getElem_mem (by simpa using hk))
        (by simpa only [List.getElem_map] using hm)))
    · rw [hopen αs τs _ hυv hok.closed, hopen (endLftArgs Γ αs) τs' _ hυv hok.closed', ← hext]
      exact (ihopen 0 (βs.map some)).2
        (show (υ.open (βs.map some)).WellFormedL D T_d'.boundTyVarCtx from hυwf.toL)
        hυwf.closed hWr hok' hann' hlen hends'
    · refine (Ty.closeBody_openBody hβ.2.1 fun β hb hm => hβA β hb ?_).symm
      simp only [Ty.substDecl, Ty.fullLifetimes, Finset.mem_union]
      exact Or.inr hm
    · rw [hconstr αs]
      intro c hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      obtain ⟨a, b, -, he⟩ := hsubC αs c₀ hc₀
      rw [he]
      exact ⟨LftVar.closedIn_ofOpt [] _, LftVar.closedIn_ofOpt [] _⟩
    · -- the constraints: ending the opened instantiated constraints instantiates
      -- them at the ended arguments
      have hcl' : LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0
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
          simp only [Ty.substDecl, Ty.fullLifetimes, Finset.mem_union]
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
      have hw := Ty.WellFormedL.mutBorrow_iff.mp hwf
      have hW' := Ty.WellFormed.mutBorrow_iff.mp hW
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      obtain ⟨a', rfl⟩ := hfree hc.1
      simp only [Ty.substDecl, TypeDecl.substLftVar_ofOpt, TypeDecl.bind_lftArg_endLftArgs]
      by_cases hmem : LftDead Γ (a'.bind (T_d.lftArg αs))
      · rw [LftCtx.endLft, ite_eq_left hmem]
        exact .mutBorrowDead (by rw [← LftVar.monadLift_eq_ofOpt]) rfl hmem
          (ihp hw.2.1 hc.2.1 hW'.2.1 hok hann hlen hends) (ihc hw.2.2 hc.2.2 hW'.2.2.1 hok hann hlen hends)
      · rw [LftCtx.endLft, ite_eq_right hmem, ← LftVar.monadLift_eq_ofOpt]
        exact .mutBorrowLive rfl rfl
          ((LftValid.of_not_dead hmem).liveNonempty_of_not_dead hmem)
          (ihp hw.2.1 hc.2.1 hW'.2.1 hok hann hlen hends) (ihc hw.2.2 hc.2.2 hW'.2.2.1 hok hann hlen hends)
  case cShrBorrow =>
      intro a τ ih T_d Γ hwf hc Δ₁ hW Δ αs τs τs' hok hann hlen hends
      have hw := Ty.WellFormedL.shrBorrow_iff.mp hwf
      have hW' := Ty.WellFormed.shrBorrow_iff.mp hW
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      obtain ⟨a', rfl⟩ := hfree hc.1
      simp only [Ty.substDecl, TypeDecl.substLftVar_ofOpt, TypeDecl.bind_lftArg_endLftArgs]
      by_cases hmem : LftDead Γ (a'.bind (T_d.lftArg αs))
      · rw [LftCtx.endLft, ite_eq_left hmem]
        exact .shrBorrowDead (by rw [← LftVar.monadLift_eq_ofOpt]) rfl hmem
          (ih hw hc.2 hW'.1 hok hann hlen hends)
      · rw [LftCtx.endLft, ite_eq_right hmem, ← LftVar.monadLift_eq_ofOpt]
        exact .shrBorrowLive rfl rfl
          ((LftValid.of_not_dead hmem).liveNonempty_of_not_dead hmem)
          (ih hw hc.2 hW'.1 hok hann hlen hends)
  case cMutLoan =>
      intro a τ ih T_d Γ hwf hc Δ₁ hW Δ αs τs τs' hok hann hlen hends
      have hw := Ty.WellFormedL.mutLoan_iff.mp hwf
      have hW' := Ty.WellFormed.mutLoan_iff.mp hW
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      obtain ⟨a', rfl⟩ := hfree hc.1
      simp only [Ty.substDecl, TypeDecl.substLftVar_ofOpt, TypeDecl.bind_lftArg_endLftArgs]
      by_cases hmem : LftDead Γ (a'.bind (T_d.lftArg αs))
      · rw [LftCtx.endLft, ite_eq_left hmem]
        exact .mutLoanDead (by rw [← LftVar.monadLift_eq_ofOpt]) rfl hmem
          (ih hw hc.2 hW'.1 hok hann hlen hends)
      · rw [LftCtx.endLft, ite_eq_right hmem, ← LftVar.monadLift_eq_ofOpt]
        exact .mutLoanLive rfl rfl
          ((LftValid.of_not_dead hmem).liveNonempty_of_not_dead hmem)
          (ih hw hc.2 hW'.1 hok hann hlen hends)
  case cShrLoan =>
      intro a τ ih T_d Γ hwf hc Δ₁ hW Δ αs τs τs' hok hann hlen hends
      have hw := Ty.WellFormedL.shrLoan_iff.mp hwf
      have hW' := Ty.WellFormed.shrLoan_iff.mp hW
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      obtain ⟨a', rfl⟩ := hfree hc.1
      simp only [Ty.substDecl, TypeDecl.substLftVar_ofOpt, TypeDecl.bind_lftArg_endLftArgs]
      by_cases hmem : LftDead Γ (a'.bind (T_d.lftArg αs))
      · rw [LftCtx.endLft, ite_eq_left hmem]
        exact .shrLoanDead (by rw [← LftVar.monadLift_eq_ofOpt]) rfl hmem
          (ih hw hc.2 hW'.1 hok hann hlen hends)
      · rw [LftCtx.endLft, ite_eq_right hmem, ← LftVar.monadLift_eq_ofOpt]
        exact .shrLoanLive rfl rfl
          ((LftValid.of_not_dead hmem).liveNonempty_of_not_dead hmem)
          (ih hw hc.2 hW'.1 hok hann hlen hends)
  case cBox =>
      intro τ ih T_d Γ hwf hc Δ₁ hW Δ αs τs τs' hok hann hlen hends
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      simp only [Ty.substDecl]
      exact .box rfl rfl (ih (Ty.WellFormedL.box_iff.mp hwf) hc
        (Ty.WellFormed.box_iff.mp hW) hok hann hlen hends)
  case cAdt =>
      intro U βs fs ih T_d Γ hwf hc Δ₁ hW Δ αs τs τs' hok hann hlen hends
      have hw := (Ty.WellFormedL.adt_iff.mp hwf).2
      have hW' := (Ty.WellFormed.adt_iff.mp hW).2.1
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      have hβs := LftVar.map_ofOpt_toFree?_of_closed hc.1
      rw [← hβs]
      simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt]
      refine .adt rfl rfl (by simp) (fun i hi => ?_) (by simp)
        (hlist fs ih hw (Tys.LC_iff.mp hc.2) hW' hok hann hlen hends)
      simp only [List.getElem_map]
      exact TypeDecl.bind_lftArg_endLftArgs _
  case cCons =>
      intro T n vs υs ihτ ihυ T_d Γ hwf hc Δ₁ hW Δ αs τs τs' hok hann hlen hends
      have hw := Ty.WellFormedL.cons_iff.mp hwf
      have hW' := Ty.WellFormed.cons_iff.mp hW
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      simp only [Ty.substDecl]
      refine .cons rfl rfl (by simp) ?_ (by simp)
        (hlist υs ihυ hw.2.2 (Tys.LC_iff.mp hc.2) hW'.2.2 hok hann hlen hends)
      intro j hj
      simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact hcompat hok (hw.1 _ (List.getElem_mem hj))
        (Tys.LC_iff.mp hc.1 _ (List.getElem_mem hj))
  case cVariants =>
      intro U vs V _ ihV T_d Γ hwf hc Δ₁ hW Δ αs τs τs' hok hann hlen hends
      have hw := Ty.WellFormedL.variants_iff.mp hwf
      have hW' := Ty.WellFormed.variants_inv hW
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      have hcV := Variants.LC_iff.mp hc.2
      rw [Ty.substDecl_variants, Ty.substDecl_variants]
      refine .variants rfl rfl (by simp) (fun j hj => ?_) (by simp)
        (fun n => by rw [Variants.lookup_map_optMap_eq_none, Variants.lookup_map_optMap_eq_none])
        (fun n υs υs' hn => ?_) (fun n υs υs' hn k hk hk' => ?_)
      · simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact hcompat hok (hw.1 _ (List.getElem_mem hj))
          (Tys.LC_iff.mp hc.1 _ (List.getElem_mem hj))
      · obtain ⟨υs₁, e₁, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hn.1
        obtain ⟨υs₂, e₂, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hn.2
        obtain rfl := Option.some.inj (e₁.symm.trans e₂)
        simp
      · obtain ⟨υs₁, e₁, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hn.1
        obtain ⟨υs₂, e₂, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hn.2
        obtain rfl := Option.some.inj (e₁.symm.trans e₂)
        have hk₁ : k < υs₁.length := by simpa using hk
        have hm := Variants.lookup_mem e₁
        simp only [List.getElem_map]
        exact ihV υs₁ hm _ (List.getElem_mem hk₁) (hw.2.2 υs₁ hm _ (List.getElem_mem hk₁))
          (hcV υs₁ hm _ (List.getElem_mem hk₁)) (hW'.2 n υs₁ e₁ k hk₁) hok hann hlen hends

/-- Instantiating a *declared* type commutes with normalization in `Γ`: the lifetime
    arguments are ended pointwise and the type arguments are ended by the
    hypothesis. -/
theorem Ty.substDecl_endLifetimes {Δ : TyVarCtx} {T_d : TypeDecl}
    {Γ : LftCtx}
    {αs : List (Option Lifetime)} {τs τs' : List Ty}
    (hok : SubstWfOk D T_d Δ τs τs') {Δ₁ : TyVarCtx} (hann : AnnOk D T_d Δ₁ Δ τs')
    (hlen : τs.length = τs'.length)
    (hends : ∀ j (hj : j < τs.length),
      Ty.EndLifetimes D Γ τs[j] (τs'[j]'(by omega))) :
    ∀ τ : Ty, τ.WellFormedLayout D T_d.boundTyVarCtx → τ.WellFormed D Δ₁ →
      Ty.EndLifetimes D Γ (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
        (τ.substDecl T_d ((endLftArgs Γ αs).map LftVar.ofOpt) τs') :=
  fun τ hw hW => Ty.substDecl_endLifetimesRec τ hw.toL (hw.closed _) hW hok hann hlen hends

/-- The instantiated field types of a constructor commute with lifetime
    ending. -/
theorem TypeDecl.fieldTypes_endLifetimes {Δ : TyVarCtx} {T_d : TypeDecl}
    {Γ : LftCtx} {n : Nat}
    {αs : List (Option Lifetime)} {τs τs' τf : List Ty}
    (hctors : T_d.WellFormedCtors D) (hok : SubstWfOk D T_d Δ τs τs')
    (hann : AnnOk D T_d T_d.tyVarCtx Δ τs')
    (hlen : τs.length = τs'.length)
    (hends : ∀ j (hj : j < τs.length),
      Ty.EndLifetimes D Γ τs[j] (τs'[j]'(by omega)))
    (h : T_d.fieldTypes n αs τs = τf) :
    ∃ _hlenf : τf.length = (T_d.fieldTypes n (endLftArgs Γ αs) τs').length,
      ∀ k (hk : k < τf.length),
        Ty.EndLifetimes D Γ τf[k]
          ((T_d.fieldTypes n (endLftArgs Γ αs) τs')[k]'(by omega)) := by
  subst h
  simp only [TypeDecl.fieldTypes_eq_substDecl]
  refine ⟨by simp, fun k hk => ?_⟩
  have hk' : k < (T_d.ctor n).types.length := by simpa using hk
  have hmemC : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hk' ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hk'; simp at hk'
    | some C => simpa using List.mem_of_getElem? hn
  simp only [List.getElem_map]
  exact Ty.substDecl_endLifetimes hok hann hlen hends _
    (hctors.types hmemC k hk').toLayoutBound (hctors.types hmemC k hk')

end BorrowCheck.BC

end
