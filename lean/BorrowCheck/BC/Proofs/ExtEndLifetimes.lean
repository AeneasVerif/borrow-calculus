module

public import BorrowCheck.BC.Proofs.ExtSubtyping
public import BorrowCheck.BC.Proofs.ExtModeChange
public import BorrowCheck.BC.Proofs.ExtLayout
public import BorrowCheck.BC.Proofs.ExtLftCtx
public import BorrowCheck.BC.Proofs.ExtModes
public import BorrowCheck.BC.Proofs.StrongEnd.Transport

@[expose] public section

/-!
# Extended subtyping and the ending of lifetimes

The counterpart, for extended subtyping in `ext(Γ)`, of
`SharedSubtype.endLifetimesSan`: ending lifetimes transports extended subtyping,
the lifetime of a mode `shared-exists(ρ^?)` being ended with the types.
-/

namespace BorrowCheck.BC

/-- The mode reached by ending the lifetimes of `Ξ`: the lifetime `ρ^?` of a mode
    `shared-exists(ρ^?)` is ended as the lifetimes of the types are. -/
noncomputable def ExtSubtypeMode.endLft (Ξ : LftCtx) : ExtSubtypeMode → ExtSubtypeMode
  | .sharedExists ρ => .sharedExists (Ξ.endLft ρ)
  | .regular => .regular
  | .fnptr => .fnptr
  | .sharedStrict => .sharedStrict

@[simp] theorem ExtSubtypeMode.endLft_strict (Ξ : LftCtx) (m : ExtSubtypeMode) :
    (m.endLft Ξ).strict = m.strict.endLft Ξ := by
  cases m with
  | regular => rfl
  | fnptr => rfl
  | sharedStrict => rfl
  | sharedExists ρ => rfl

@[simp] theorem ExtSubtypeMode.endLft_share (Ξ : LftCtx) (m : ExtSubtypeMode)
    (β : Option Lifetime) :
    (m.endLft Ξ).share (Ξ.endLft β) = (m.share β).endLft Ξ := by
  cases m with
  | regular => rfl
  | fnptr => rfl
  | sharedStrict => rfl
  | sharedExists ρ => rfl

theorem ExtSubtypeMode.IsShared.endLft {Ξ : LftCtx} {m : ExtSubtypeMode} (hm : m.IsShared) :
    (m.endLft Ξ).IsShared := by
  rcases hm with rfl | ⟨ρ, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl⟩

/-! ### Helpers -/

theorem ExtSubtypeMode.endLft_ne_fnptr {Ξ : LftCtx} {m : ExtSubtypeMode} (hm : m ≠ .fnptr) :
    m.endLft Ξ ≠ .fnptr := by
  cases m with
  | regular => exact nofun
  | fnptr => exact absurd rfl hm
  | sharedStrict => exact nofun
  | sharedExists ρ => exact nofun

theorem ExtSubtypeMode.endLft_fnptr_imp {Ξ : LftCtx} {m : ExtSubtypeMode} {P : Prop}
    (h : m = .fnptr → P) : m.endLft Ξ = .fnptr → P := by
  cases m with
  | regular => exact nofun
  | fnptr => exact fun _ => h rfl
  | sharedStrict => exact nofun
  | sharedExists ρ => exact nofun

/-- The mode of a type argument commutes with ending (`adt_mode` of a `strict` mode). -/
theorem TypeDecl.extAdtMode_strict_endLft (Ξ : LftCtx) (T_d : TypeDecl) (j : Nat)
    (m : ExtSubtypeMode) :
    (T_d.extAdtMode j m.strict).endLft Ξ = T_d.extAdtMode j (m.endLft Ξ).strict := by
  rw [ExtSubtypeMode.endLft_strict]
  unfold TypeDecl.extAdtMode
  split
  · rfl
  · rfl

namespace ExtLftCtx.Plain

variable {Γ : ExtLftCtx}

theorem kill (h : Γ.Plain) (α : Option Lifetime) : (Γ.kill α).Plain :=
  ⟨by simp [ExtLftCtx.kill, h.1], by simp [ExtLftCtx.kill, h.2]⟩

theorem extendC (h : Γ.Plain) (C : List LftOptConstraint) : (Γ.extendC C).Plain :=
  ⟨by simp [ExtLftCtx.extendC, ExtLftCtx.extend, h.1],
    by simp [ExtLftCtx.extendC, ExtLftCtx.extend, h.2]⟩

/-- The lifetimes bound by a rule of a `Plain` context: none. -/
theorem nil_of_subset (h : Γ.Plain) {γs : List Lifetime} (hγ : γs.toFinset ⊆ Γ.exists) :
    γs = [] := by
  rw [h.1] at hγ
  exact List.toFinset_eq_empty_iff _ |>.mp (Finset.subset_empty.mp hγ)

end ExtLftCtx.Plain

/-- The split of `ext(Γ₀)` used to rebuild the rules with field premises. -/
theorem ExtLftCtx.split_ext_replicate (Γ₀ : LftCtx) (n : Nat) :
    (ExtLftCtx.ext Γ₀).Split (List.replicate n (.ext Γ₀)) :=
  ExtLftCtx.split_replicate rfl n

/-- A derivation at `Α = ∅` in `ext(Γ₀)` holds at every `Α`. -/
theorem ExtSubtype.of_empty_alpha_ext {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx}
    {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
    (h : ExtSubtype D Δ (.ext Γ₀) ∅ m τ τ') : ExtSubtype D Δ (.ext Γ₀) Α m τ τ' :=
  h.retarget_alpha_ext (fun _ hβ => absurd hβ (Finset.notMem_empty _))

/-- Ending maps the filter of `Α` into the filter of the ended `Α` (`EndCtx.filterLe`). -/
theorem ExtSubtype.endFilterLe {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' Ξ : LftCtx}
    (hctx : EndCtx Γ Γ' Ξ) {μ : Option Lifetime} {Α : LftSet} {m : ExtSubtypeMode}
    {τ τ' : Value}
    (h : ExtSubtype D Δ (.ext Γ') ((LftSet.filterLe Γ μ Α).image (LftCtx.endLft Ξ)) m τ τ') :
    ExtSubtype D Δ (.ext Γ')
      (LftSet.filterLe Γ' (LftCtx.endLft Ξ μ) (Α.image (LftCtx.endLft Ξ))) m τ τ' :=
  h.retarget_alpha_ext (fun β hβ => (hctx.filterLe β hβ).elim
    (fun hm => Or.inr ⟨β, hm, .refl rfl⟩) Or.inl)

/-- **Two endings of a well-formed, locally closed value are related** by extended
    subtyping in every context `ext(Γ₀)`, at every `Α` and in every mode. -/
theorem Value.EndLifetimes.extRelated {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Ξ : LftCtx} {τ a b : Value} (ha : τ.EndLifetimes D Ξ a) (hb : τ.EndLifetimes D Ξ b)
    (hw : τ.WellFormedL D Δ) (hl : τ.ClosedIn []) (Γ₀ : LftCtx) (Α : LftSet)
    (m : ExtSubtypeMode) : ExtSubtype D Δ (.ext Γ₀) Α m a b :=
  (ExtSubtype.of_layout hD (ha.layoutEquivalentRec hD hw hl hb) (ha.closed hD hl)
    (hb.closed hD hl) ((ha.wellFormedL_compat hD).1.mp hw) ((hb.wellFormedL_compat hD).1.mp hw)
    Α m rfl (ExtLftCtx.noForbidden_ext Γ₀ a) (ExtLftCtx.noForbidden_ext Γ₀ b)).1

private theorem Value.EndLifetimes.symbolic_inv {D : DeclCtx} {Ξ : LftCtx}
    {s : SymbolId} {l : Literal.Ty} {out : Value}
    (h : (Value.symbolic s l).EndLifetimes D Ξ out) : out = .symbolic s l := by
  cases h with
  | symbolic he ho => cases he; exact ho
  | lit he | var he | tuple he | box he | bot he | adt he | cons he
  | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
  | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
  | resLoan he | resBorrow he | ifThenElse he | fnPtr he => cases he

private theorem Value.EndLifetimes.ifThenElse_inv {D : DeclCtx} {Ξ : LftCtx}
    {s : SymbolId} {τ₀ τ₁ out : Value}
    (h : (Value.ifThenElse s τ₀ τ₁).EndLifetimes D Ξ out) :
    ∃ τ'₀ τ'₁, out = .ifThenElse s τ'₀ τ'₁ ∧
      τ₀.EndLifetimes D Ξ τ'₀ ∧ τ₁.EndLifetimes D Ξ τ'₁ := by
  cases h with
  | ifThenElse he ho h₀ h₁ => cases he; exact ⟨_, _, ho, h₀, h₁⟩
  | lit he | var he | tuple he | box he | bot he | adt he | cons he
  | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
  | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
  | resLoan he | resBorrow he | symbolic he | fnPtr he => cases he

private theorem Value.EndLifetimes.resLoan_inv {D : DeclCtx} {Ξ : LftCtx}
    {α β : Option Lifetime} {τ_p τ_c τ_f out : Value}
    (h : (Value.resLoan α τ_p τ_c β τ_f).EndLifetimes D Ξ out) :
    ∃ p c f, out = .resLoan (LftCtx.endLft Ξ α) p c (LftCtx.endLft Ξ β) f ∧
      τ_p.EndLifetimes D Ξ p ∧ τ_c.EndLifetimes D Ξ c ∧ τ_f.EndLifetimes D Ξ f := by
  cases h with
  | resLoan hs ho hα hβ hp hc hf =>
      injection hs
      subst_free
      exact ⟨_, _, _, rfl, hp, hc, hf⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.resBorrow_inv {D : DeclCtx} {Ξ : LftCtx}
    {α β : Option Lifetime} {τ_p τ_f out : Value}
    (h : (Value.resBorrow α τ_p β τ_f).EndLifetimes D Ξ out) :
    ∃ p f, out = .resBorrow (LftCtx.endLft Ξ α) p (LftCtx.endLft Ξ β) f ∧
      τ_p.EndLifetimes D Ξ p ∧ τ_f.EndLifetimes D Ξ f := by
  cases h with
  | resBorrow hs ho hα hβ hp hf =>
      injection hs
      subst_free
      exact ⟨_, _, rfl, hp, hf⟩
  | _ => simp only [reduceCtorEq] at *

attribute [local simp] LftLiveNonempty.not_dead in
private theorem Value.EndLifetimes.mutBorrow_normalize {D : DeclCtx} {Ξ : LftCtx}
    {α : Option Lifetime} {p p' c c' : Value}
    (hp : p.EndLifetimes D Ξ p') (hc : c.EndLifetimes D Ξ c') :
    (Value.mutBorrow α p c).EndLifetimes D Ξ (.mutBorrow (LftCtx.endLft Ξ α) p' c') := by
  by_cases hd : LftDead Ξ α
  · exact .mutBorrowDead rfl (by simp [LftCtx.endLft, hd]) hd hp hc
  · exact .mutBorrowLive rfl (by simp [LftCtx.endLft, hd]) (LftLiveNonempty.of_not_dead hd) hp hc

attribute [local simp] LftLiveNonempty.not_dead in
private theorem Value.EndLifetimes.mutLoan_normalize {D : DeclCtx} {Ξ : LftCtx}
    {α : Option Lifetime} {τ τ' : Value} (h : τ.EndLifetimes D Ξ τ') :
    (Value.mutLoan α τ).EndLifetimes D Ξ (.mutLoan (LftCtx.endLft Ξ α) τ') := by
  by_cases hd : LftDead Ξ α
  · exact .mutLoanDead rfl (by simp [LftCtx.endLft, hd]) hd h
  · exact .mutLoanLive rfl (by simp [LftCtx.endLft, hd]) (LftLiveNonempty.of_not_dead hd) h

/-- **Ending and `cross`**: the mode reached by crossing after ending relaxes the ended mode
    reached by crossing. -/
theorem ExtSubtypeMode.relax_cross_endLft {Γ Γ' Ξ : LftCtx} (hctx : EndCtx Γ Γ' Ξ)
    (m : ExtSubtypeMode) (β : Option Lifetime) :
    ExtSubtypeMode.Relax Γ' ((m.cross Γ β).endLft Ξ) ((m.endLft Ξ).cross Γ' (Ξ.endLft β)) := by
  cases m with
  | regular => exact ExtSubtypeMode.Relax.refl _
  | fnptr => exact ExtSubtypeMode.Relax.refl _
  | sharedStrict => exact ExtSubtypeMode.Relax.refl _
  | sharedExists ρ =>
      by_cases h₁ : LftLe Γ ρ β
      · simp only [ExtSubtypeMode.cross, ExtSubtypeMode.endLft, if_pos h₁,
          if_pos (hctx.lftLe h₁)]
        exact ExtSubtypeMode.Relax.refl _
      · by_cases h₂ : LftLe Γ β ρ
        · by_cases h₃ : LftLe Γ' (Ξ.endLft ρ) (Ξ.endLft β)
          · simp only [ExtSubtypeMode.cross, ExtSubtypeMode.endLft, if_neg h₁, if_pos h₂,
              if_pos h₃]
            exact Or.inr (Or.inr ⟨_, _, rfl, rfl, hctx.lftLe h₂, h₃⟩)
          · simp only [ExtSubtypeMode.cross, ExtSubtypeMode.endLft, if_neg h₁, if_pos h₂,
              if_neg h₃, if_pos (hctx.lftLe h₂)]
            exact ExtSubtypeMode.Relax.refl _
        · have hs := (ExtSubtypeMode.isShared_sharedExists (Ξ.endLft ρ)).cross_isShared Γ'
            (Ξ.endLft β)
          simp only [ExtSubtypeMode.cross, ExtSubtypeMode.endLft, if_neg h₁, if_neg h₂] at hs ⊢
          exact Or.inr (Or.inl ⟨rfl, hs⟩)

/-- The existential arguments `ρ^?⃗` end to `(end ρ^?)⃗`. -/
theorem TypeDecl.endLftArgs_existsArgs (Ξ : LftCtx) (T_d : TypeDecl) (n : Nat)
    (ρ : Option Lifetime) :
    endLftArgs Ξ (T_d.existsArgs n ρ) = T_d.existsArgs n (Ξ.endLft ρ) := by
  simp [endLftArgs, TypeDecl.existsArgs, List.map_replicate]

/-- `ExtAdtLftForgettable` in `ext(Γ₀)` is transported along an ending. -/
theorem ExtAdtLftForgettable.endLifetimes_ext {D : DeclCtx} {Γ : ExtLftCtx} {Γ' Ξ : LftCtx}
    {T : String} {αs : List (Option Lifetime)} (h : ExtAdtLftForgettable D Γ T αs)
    (hctx : EndCtx Γ.ctx Γ' Ξ) :
    ExtAdtLftForgettable D (.ext Γ') T (endLftArgs Ξ αs) := by
  obtain ⟨T_d, hd, αs', hlen, hcomp, -, hcons⟩ := h
  refine ⟨T_d, hd, endLftArgs Ξ αs', by simpa only [endLftArgs_eq_map, List.length_map],
    fun i hi => ?_, fun i _ => ExtLftCtx.notForbidden_ext Γ' _, fun c hc => ?_⟩
  · simp only [endLftArgs_eq_map, List.getElem_map]
    simp only [endLftArgs_eq_map, List.length_map] at hi
    exact hctx.lftComp (hcomp i hi)
  · rw [endLftArgs_eq_map, ← TypeDecl.lftArg_map (f := LftCtx.endLft Ξ) (LftCtx.endLft_none Ξ),
      ← TypeDecl.lftArg_map (f := LftCtx.endLft Ξ) (LftCtx.endLft_none Ξ)]
    exact hctx.lftLe (hcons c hc)

/-- **Instantiating the field types of a well-formed, closed ADT commutes with ending**
    (`TypeDecl.fieldTypes_endLifetimes`, its side conditions discharged). -/
theorem TypeDecl.fieldTypes_endLifetimes_adt {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Ξ : LftCtx} {T : String} {T_d : TypeDecl} {n : Nat}
    {αs γs γs' : List (Option Lifetime)} {τs τe : List Value} (hd : D.HasTypeDecl T T_d)
    (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    (hl : (Value.adt T (αs.map LftVar.ofOpt) τs).Closed)
    (hlen : τs.length = τe.length)
    (hends : ∀ j (hj : j < τs.length), τs[j].EndLifetimes D Ξ (τe[j]'(by omega)))
    (hγ : endLftArgs Ξ γs = γs') :
    ∃ _hlenf : (T_d.fieldTypes n αs τs γs).length =
        (T_d.fieldTypes n (endLftArgs Ξ αs) τe γs').length,
      ∀ k (hk : k < (T_d.fieldTypes n αs τs γs).length),
        Value.EndLifetimes D Ξ (T_d.fieldTypes n αs τs γs)[k]
          ((T_d.fieldTypes n (endLftArgs Ξ αs) τe γs')[k]'(by omega)) := by
  subst hγ
  have hwa := Value.WellFormedL.adt_iff.mp hw
  obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
  obtain rfl := hda.unique hd
  have hc := hl
  simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
  have hokf : SubstWfOk D T_da Δ τs τe :=
    ⟨hD, hlena, hlena.trans hlen, hwa.2,
      (fun v hv => by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
        exact ((hends j (by omega)).wellFormedL_iff hD).mp
          (hwa.2 _ (List.getElem_mem (by omega)))),
      List.ext_getElem (by simpa using hlen) (fun j hj _ => by
        simp only [List.getElem_map]
        exact ((hends j (by simpa using hj)).shape).symm),
      hc.2,
      (fun v hv => by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
        exact Value.EndLifetimes.closed hD (hends j (by omega))
          (hc.2 _ (List.getElem_mem (by omega))))⟩
  exact TypeDecl.fieldTypes_endLifetimes (Δ := Δ) (hD.wellFormedCtors hd) hokf
    (AnnOk.of_ends hD hlena hlen
      (fun j hj => (hwa.2 _ (List.getElem_mem hj)).toWF (hc.2 _ (List.getElem_mem hj))) hends)
    hlen hends rfl

/-- The field types of a well-formed, closed ADT are well formed and closed. -/
theorem TypeDecl.fieldTypes_wfL_closed {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {T_d : TypeDecl} {n : Nat} {αs γs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    (hl : (Value.adt T (αs.map LftVar.ofOpt) τs).Closed) (k : Nat)
    (hk : k < (T_d.fieldTypes n αs τs γs).length) :
    (T_d.fieldTypes n αs τs γs)[k].WellFormedL D Δ ∧
      (T_d.fieldTypes n αs τs γs)[k].Closed :=
  ⟨TypeDecl.fieldTypes_wellFormedL hD hd hw k hk (by
      have hc := hl
      simp only [Value.Closed, Value.ClosedIn] at hc
      exact hc.2),
    (TypeDecl.fieldTypes_wellFormedLayout hD hd (hw.toLayout hl) k hk).closed⟩

set_option hygiene false in
/-- The well-formedness of the target-side component of a premise, read from
    the well-formedness `hwT` of the target. -/
local macro "wfr_close" : tactic => `(tactic| first
  | assumption
  | (simp only [Value.WellFormedL.tuple_iff, Value.WellFormedL.mutBorrow_iff,
      Value.WellFormedL.shrBorrow_iff, Value.WellFormedL.mutLoan_iff,
      Value.WellFormedL.shrLoan_iff, Value.WellFormedL.box_iff,
      Value.WellFormedL.resLoan_iff, Value.WellFormedL.resBorrow_iff,
      Value.WellFormedL.bot_iff, Value.WellFormedL.fnPtr_iff,
      Value.WellFormedL.ifThenElse_iff] at hwT ⊢
     first | assumption | simp_all))

/-- No lifetime is forbidden in `ext(Γ₀)` (implicit form). -/
private theorem nfE {Γ₀ : LftCtx} {α : Option Lifetime} : (ExtLftCtx.ext Γ₀).NotForbidden α :=
  ExtLftCtx.notForbidden_ext Γ₀ α

/-- No value has a forbidden lifetime in `ext(Γ₀)` (implicit form). -/
private theorem noE {Γ₀ : LftCtx} {τ : Value} : (ExtLftCtx.ext Γ₀).NoForbidden τ :=
  ExtLftCtx.noForbidden_ext Γ₀ τ

/-! ### The transport motives -/

/-- The transport of extended subtyping along an ending, in a context `ext(Γ.ctx)`.
    Proof-only. -/
private def EndT (D : DeclCtx) (Δ : TyVarCtx) (Γ : ExtLftCtx) (Α : LftSet)
    (m : ExtSubtypeMode) (v w : Value) : Prop :=
  Γ.Plain → v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
    ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ.ctx Γ' Ξ →
      v.EndLifetimes D Ξ σ₀ → w.EndLifetimes D Ξ σ₁ →
      ExtSubtype D Δ (.ext Γ') (Α.image (LftCtx.endLft Ξ)) (m.endLft Ξ) σ₀ σ₁

/-- The transport of variance-indexed extended subtyping along an ending. Proof-only. -/
private def EndTV (D : DeclCtx) (Δ : TyVarCtx) (Γ : ExtLftCtx) (m : ExtSubtypeMode)
    (p : Variance) (v w : Value) : Prop :=
  Γ.Plain → v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
    ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ.ctx Γ' Ξ →
      v.EndLifetimes D Ξ σ₀ → w.EndLifetimes D Ξ σ₁ →
      ExtSubtypeV D Δ (.ext Γ') (m.endLft Ξ) p σ₀ σ₁

/-- The transport of extended forgettability along an ending (the lifetime of the
    innermost borrow is irrelevant in `ext(Γ.ctx)`, where nothing is bound). Proof-only. -/
private def EndF (D : DeclCtx) (Δ : TyVarCtx) (Γ : ExtLftCtx) (Α : LftSet) (inside : Bool)
    (v : Value) : Prop :=
  Γ.Plain → v.WellFormedL D Δ → v.Closed →
    ∀ {Ξ Γ' : LftCtx} {σ : Value} (μ : Option Lifetime), EndCtx Γ.ctx Γ' Ξ →
      v.EndLifetimes D Ξ σ →
      ExtForgettable D Δ (.ext Γ') μ (Α.image (LftCtx.endLft Ξ)) inside σ

/-- **Transport of extended subtyping along an ending, in a context binding and consuming
    nothing**: induction on the extended subtyping block, as
    `subtypeBlock_endTransportSanitized`. -/
private theorem ExtSubtype.endTransport {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {v w : Value}
    (h : ExtSubtype D Δ Γ Α m v w) : EndT D Δ Γ Α m v w := by
  apply ExtSubtype.recAll (motive_1 := fun Γ Α m v w _ => EndT D Δ Γ Α m v w)
    (motive_2 := fun Γ m p v w _ => EndTV D Δ Γ m p v w)
    (motive_3 := fun Γ _ Α inside v _ => EndF D Δ Γ Α inside v) (t := h)
  case refl =>
    intro Γ Α m v₀ v₁ τ he₀ he₁ _ _ hw _ hl _ Ξ Γ' σ₀ σ₁ _ h₀ h₁
    subst he₀ he₁
    exact h₀.extRelated hD h₁ hw hl Γ' _ _
  case literalValue =>
    intro Γ Α m v₀ v₁ lit he₀ he₁ _ _ _ _ _ Ξ Γ' σ₀ σ₁ _ h₀ h₁
    subst he₀ he₁
    rw [h₀.lit_inv, h₁.lit_inv]
    exact .literalValue rfl rfl
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ d _ ih₀ ih₁ hP hw hw₂ hl hl₂ Ξ Γ' σ₀ σ₂ hctx e₀ e₂
    have hl₁ : v₁.Closed := (d.closed_iff hD).mp hl
    have hw₁ := (d.wellFormedL_iff hD hl).mp hw
    obtain ⟨σ₁, e₁⟩ := Value.exists_endLifetimes hD (Δ := Δ) Ξ v₁ (hw₁.toWF hl₁)
    exact ExtSubtype.trans_ext (ih₀ hP.sealed hw hw₁ hl hl₁ hctx e₀ e₁)
      (ih₁ hP.sealed hw₁ hw₂ hl₁ hl₂ hctx e₁ e₂)
  case mutBorrow =>
    intro Γ Α m v₀ v₁ α β τ_p τ'_p τ_c τ'_c he₀ he₁ hle _ _ _ ihp ihc hP hw hwT hlS hlT Ξ
      Γ' σ₀ σ₁ hctx h₀ h₁
    subst he₀ he₁
    obtain ⟨a_p, a_c, hout₀, ha_p, ha_c⟩ := h₀.mutBorrow_inv
    obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ := h₁.mutBorrow_inv
    subst hout₀ hout₁
    have hwb := Value.WellFormedL.mutBorrow_iff.mp hw
    have hwb' := Value.WellFormedL.mutBorrow_iff.mp hwT
    have hsp := ihp hP.sealed hwb'.2.1 hwb.2.1 (by lcv_close) (by lcv_close) hctx hb_p ha_p
    have hsc := ihc hP hwb.2.2 hwb'.2.2 (by lcv_close) (by lcv_close) hctx ha_c hb_c
    rw [Finset.image_empty, ← ExtSubtypeMode.endLft_strict] at hsp
    rw [← ExtSubtypeMode.endLft_strict] at hsc
    exact .mutBorrow rfl rfl (hctx.lftLe hle)
      ⟨nfE, nfE⟩
      (by rwa [ExtLftCtx.seal_ext]) (ExtSubtype.endFilterLe hctx hsc)
  case shrBorrow =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle _ _ ih hP hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
    subst he₀ he₁
    obtain ⟨a, hout₀, ha⟩ := h₀.shrBorrow_inv
    obtain ⟨b, hout₁, hb⟩ := h₁.shrBorrow_inv
    subst hout₀ hout₁
    have hs := ih hP.sealed (Value.WellFormedL.shrBorrow_iff.mp hw)
      (Value.WellFormedL.shrBorrow_iff.mp hwT) (by lcv_close) (by lcv_close) hctx ha hb
    rw [Finset.image_empty, ← ExtSubtypeMode.endLft_share] at hs
    exact .shrBorrow rfl rfl (hctx.lftLe hle)
      ⟨nfE, nfE⟩
      (by rwa [ExtLftCtx.seal_ext])
  case mutLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle _ _ ih hP hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
    subst he₀ he₁
    obtain ⟨a, hout₀, ha⟩ := h₀.mutLoan_inv
    obtain ⟨b, hout₁, hb⟩ := h₁.mutLoan_inv
    subst hout₀ hout₁
    have hs := ih hP.sealed (Value.WellFormedL.mutLoan_iff.mp hw)
      (Value.WellFormedL.mutLoan_iff.mp hwT) (by lcv_close) (by lcv_close) hctx ha hb
    rw [← ExtSubtypeMode.endLft_strict] at hs
    exact .mutLoan rfl rfl (hctx.lftLe hle)
      ⟨nfE, nfE⟩
      (by rwa [ExtLftCtx.seal_ext])
  case resBorrow =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_f τ'_f he₀ he₁ hα hβ _ _ _ ihp ihf hP hw hwT hlS
      hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
    subst he₀ he₁
    obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := h₀.resBorrow_inv
    obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := h₁.resBorrow_inv
    subst ho₀ ho₁
    have hr := Value.WellFormedL.resBorrow_iff.mp hw
    have hr' := Value.WellFormedL.resBorrow_iff.mp hwT
    have hsp := ihp hP.sealed hr.2.1 hr'.2.1 (by lcv_close) (by lcv_close) hctx hep₀ hep₁
    have hsf := ihf hP.sealed hr'.2.2 hr.2.2 (by lcv_close) (by lcv_close) hctx hef₁ hef₀
    rw [← ExtSubtypeMode.endLft_strict] at hsp
    rw [Finset.image_empty, ← ExtSubtypeMode.endLft_strict] at hsf
    exact .resBorrow rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ)
      ⟨nfE, nfE,
        nfE, nfE⟩
      (by rw [ExtLftCtx.seal_ext]; exact ExtSubtype.endFilterLe hctx hsp)
      (by rwa [ExtLftCtx.seal_ext])
  case resBorrowActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ hm hd _ hP hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
    subst he₀ he₁
    obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := h₀.resBorrow_inv
    obtain ⟨bf, bp, ho₁, hef₁, hep₁⟩ := h₁.mutBorrow_inv
    subst ho₀ ho₁
    have hr := Value.WellFormedL.resBorrow_iff.mp hw
    exact ExtSubtype.trans_ext
      (.resBorrowActivate rfl rfl (ExtSubtypeMode.endLft_ne_fnptr hm) (hctx.lftDead hd)
        (nfE))
      (.mutBorrow rfl rfl (.refl rfl)
        ⟨nfE, nfE⟩
        (by
          rw [ExtLftCtx.seal_ext]
          exact hef₁.extRelated hD hef₀ hr.2.2 (by lcv_close) Γ' _ _)
        (hep₀.extRelated hD hep₁ hr.2.1 (by lcv_close) Γ' _ _))
  case resBorrowRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ _ hP hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
    subst he₀ he₁
    obtain ⟨af, ap, ho₀, hef₀, hep₀⟩ := h₀.mutBorrow_inv
    obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := h₁.resBorrow_inv
    subst ho₀ ho₁
    have hr := Value.WellFormedL.mutBorrow_iff.mp hw
    exact ExtSubtype.trans_ext
      (.mutBorrow rfl rfl (.refl rfl)
        ⟨nfE, nfE⟩
        (by
          rw [ExtLftCtx.seal_ext]
          exact hef₁.extRelated hD hef₀ hr.2.1 (by lcv_close) Γ' _ _)
        (hep₀.extRelated hD hep₁ hr.2.2 (by lcv_close) Γ' _ _))
      (.resBorrowRight rfl rfl
        ⟨nfE, nfE⟩)
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ hα hβ _ _ _ _ ihp ihc ihf
      hP hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
    subst he₀ he₁
    obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := h₀.resLoan_inv
    obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := h₁.resLoan_inv
    subst ho₀ ho₁
    have hr := Value.WellFormedL.resLoan_iff.mp hw
    have hr' := Value.WellFormedL.resLoan_iff.mp hwT
    have hsp := ihp hP.sealed hr'.2.2.1 hr.2.2.1 (by lcv_close) (by lcv_close) hctx hep₁ hep₀
    have hsc := ihc hP hr.2.2.2.1 hr'.2.2.2.1 (by lcv_close) (by lcv_close) hctx hec₀ hec₁
    have hsf := ihf hP.sealed hr.2.2.2.2 hr'.2.2.2.2 (by lcv_close) (by lcv_close) hctx hef₀ hef₁
    rw [Finset.image_empty, ← ExtSubtypeMode.endLft_strict] at hsp
    rw [← ExtSubtypeMode.endLft_strict] at hsc hsf
    exact .resLoan rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ)
      ⟨nfE, nfE,
        nfE, nfE⟩
      (by rwa [ExtLftCtx.seal_ext]) (ExtSubtype.endFilterLe hctx hsc)
      (by rwa [ExtLftCtx.seal_ext])
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β β' τ_p τ_c τ_f τ'_f he₀ he₁ hm hd hle _ hcf _ _ ih ihf hP hw hwT hlS
      hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
    subst he₀ he₁
    obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := h₀.resLoan_inv
    obtain ⟨bf, ho₁, hef₁⟩ := h₁.mutLoan_inv
    subst ho₀ ho₁
    have hr := Value.WellFormedL.resLoan_iff.mp hw
    have hfg := ih hP (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1, hr.2.2.1, hr.2.2.2.1⟩)
      (by lcv_close) none hctx (Value.EndLifetimes.mutBorrow_normalize hep₀ hec₀)
    rw [Finset.image_empty] at hfg
    have hfut := ihf hP.sealed hr.2.2.2.2 (Value.WellFormedL.mutLoan_iff.mp hwT) (by lcv_close)
      (by lcv_close) hctx hef₀ hef₁
    rw [← ExtSubtypeMode.endLft_strict] at hfut
    exact .resLoanActivate rfl rfl (ExtSubtypeMode.endLft_ne_fnptr hm) (hctx.lftDead hd)
      (hctx.lftLe hle) ⟨nfE, nfE⟩ (hcf.endLifetimesRec hD hr.2.2.2.1 hec₀ hef₀) hfg
      (by rwa [ExtLftCtx.seal_ext])
  case resLoanDeadRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ hm hd _ _ _ hpc hcf hP hw hwT hlS hlT Ξ Γ' σ₀
      σ₁ hctx h₀ h₁
    subst he₀ he₁
    obtain ⟨af, ho₀, hef₀⟩ := h₀.mutLoan_inv
    obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := h₁.resLoan_inv
    subst ho₀ ho₁
    have hwf := Value.WellFormedL.mutLoan_iff.mp hw
    have hwc := (Compat.wellFormedL_iff hD hcf).mpr hwf
    have hwp := (Compat.wellFormedL_iff hD hpc).mpr hwc
    exact ExtSubtype.trans_ext
      (.mutLoan rfl rfl (.refl rfl)
        ⟨nfE, nfE⟩
        (by
          rw [ExtLftCtx.seal_ext]
          exact hef₀.extRelated hD hef₁ hwf (by lcv_close) Γ' _ _))
      (.resLoanDeadRight rfl rfl (ExtSubtypeMode.endLft_ne_fnptr hm) (hctx.lftDead hd)
        (nfE) (noE)
        (noE) (hpc.endLifetimesRec hD hwp hep₁ hec₁)
        (hcf.endLifetimesRec hD hwc hec₁ hef₁))
  case shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle _ _ ih hP hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
    subst he₀ he₁
    obtain ⟨a, hout₀, ha⟩ := h₀.shrLoan_inv
    obtain ⟨b, hout₁, hb⟩ := h₁.shrLoan_inv
    subst hout₀ hout₁
    have hin := ih (hP.restrict α) (Value.WellFormedL.shrLoan_iff.mp hw)
      (Value.WellFormedL.shrLoan_iff.mp hwT) (by lcv_close) (by lcv_close) hctx ha hb
    rw [Finset.image_insert] at hin
    exact .shrLoan rfl rfl (hctx.lftLe hle)
      ⟨nfE, nfE⟩
      (by rwa [ExtLftCtx.restrict_ext])
  case shrLoanSubsumed =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hm hmem hle _ _ ih hP hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx
      h₀ h₁
    subst he₀ he₁
    obtain ⟨a, hout₀, ha⟩ := h₀.shrLoan_inv
    subst hout₀
    exact .shrLoanSubsumed rfl rfl (ExtSubtypeMode.endLft_ne_fnptr hm)
      (Finset.mem_image_of_mem _ hmem) (hctx.lftLe hle)
      ⟨nfE, nfE⟩
      (by
        rw [ExtLftCtx.restrict_ext]
        exact ih (hP.restrict α) (Value.WellFormedL.shrLoan_iff.mp hw) hwT (by lcv_close) hlT
          hctx ha h₁)
  case box =>
    intro Γ Α m v₀ v₁ τ τ' he₀ he₁ _ ih hP hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
    subst he₀ he₁
    obtain ⟨a, hout₀, ha⟩ := h₀.box_inv
    obtain ⟨b, hout₁, hb⟩ := h₁.box_inv
    subst hout₀ hout₁
    exact .box rfl rfl (ih hP (Value.WellFormedL.box_iff.mp hw) (Value.WellFormedL.box_iff.mp hwT)
      (by lcv_close) (by lcv_close) hctx ha hb)
  case bot =>
    intro Γ Α m v₀ v₁ τ τ_b he₀ he₁ _ hc hfn ihforget hP hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
    subst he₀ he₁
    obtain ⟨b, hout₁, hcb⟩ := h₁.bot_inv
    subst hout₁
    refine .bot rfl rfl (ihforget hP hw hlS none hctx h₀)
      (Compat.trans hcb.symm (Compat.trans hc ((h₀.wellFormedL_compat hD (Δ := Δ)).2 hw)))
      (ExtSubtypeMode.endLft_fnptr_imp (fun hm => ?_))
    obtain ⟨τ'', rfl⟩ := hfn hm
    obtain ⟨c, rfl, _⟩ := h₀.bot_inv
    exact ⟨c, rfl⟩
  case mutLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hm hdead _ ih hP hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
    subst he₀ he₁
    obtain ⟨a, hout₀, ha⟩ := h₀.mutLoan_inv
    subst hout₀
    have hs := ih hP (Value.WellFormedL.mutLoan_iff.mp hw) hwT (by lcv_close) hlT hctx ha h₁
    rw [← ExtSubtypeMode.endLft_strict] at hs
    exact .mutLoanDeadLeft rfl rfl (ExtSubtypeMode.endLft_ne_fnptr hm) (hctx.lftDead hdead) hs
  case shrLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hm hdead _ ih hP hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
    subst he₀ he₁
    obtain ⟨a, hout₀, ha⟩ := h₀.shrLoan_inv
    subst hout₀
    exact .shrLoanDeadLeft rfl rfl (ExtSubtypeMode.endLft_ne_fnptr hm) (hctx.lftDead hdead)
      (by
        rw [ExtLftCtx.restrict_ext]
        exact ih (hP.restrict α) (Value.WellFormedL.shrLoan_iff.mp hw) hwT (by lcv_close) hlT
          hctx ha h₁)
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hm _ _ _ ih ihforget hP hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx
      h₀ h₁
    subst he₀ he₁
    obtain ⟨b, hout₁, hb⟩ := h₁.mutLoan_inv
    subst hout₁
    have hs := ih (hP.sealed.kill α) hw (Value.WellFormedL.mutLoan_iff.mp hwT) hlS (by lcv_close)
      (hctx.kill α) h₀ hb
    rw [← ExtSubtypeMode.endLft_strict] at hs
    exact .mutLoanRight rfl rfl (ExtSubtypeMode.endLft_ne_fnptr hm)
      (nfE) (by rwa [ExtLftCtx.seal_ext, ExtLftCtx.kill_ext])
      (ihforget hP hw hlS none hctx h₀)
  case mutLoanSame =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hP hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
    subst he₀ he₁
    obtain ⟨b, hout₁, hb⟩ := h₁.mutLoan_inv
    subst hout₁
    have hs := ih hP.sealed hw (Value.WellFormedL.mutLoan_iff.mp hwT) hlS (by lcv_close) hctx h₀ hb
    rw [← ExtSubtypeMode.endLft_strict] at hs
    exact .mutLoanSame rfl rfl (nfE) (by rwa [ExtLftCtx.seal_ext])
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hP hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
    subst he₀ he₁
    obtain ⟨b, hout₁, hb⟩ := h₁.shrLoan_inv
    subst hout₁
    have hin := ih (hP.restrict α) hw (Value.WellFormedL.shrLoan_iff.mp hwT) hlS (by lcv_close)
      hctx h₀ hb
    rw [Finset.image_insert] at hin
    exact .shrLoanRight rfl rfl (nfE)
      (by rwa [ExtLftCtx.restrict_ext])
  case tuple =>
    intro Γ Α m v₀ v₁ τs τs' Γs he₀ he₁ hlen hsplit hlenΓ _ ih hP hw hwT hlS hlT Ξ Γ' σ₀ σ₁
      hctx h₀ h₁
    subst he₀ he₁
    obtain ⟨a, hout₀, hlenA, ha⟩ := h₀.tuple_inv
    obtain ⟨b, hout₁, hlenB, hb⟩ := h₁.tuple_inv
    subst hout₀ hout₁
    refine .tuple rfl rfl (by omega) (ExtLftCtx.split_ext_replicate Γ' a.length) (by simp)
      (fun i hi => ?_)
    rw [List.getElem_replicate]
    exact ih i (by omega) (hP.split hsplit i (by omega))
      (Value.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem (by omega)))
      (Value.WellFormedL.tuple_iff.mp hwT _ (List.getElem_mem (by omega)))
      (by lcv_close) (by lcv_close) (by rw [hsplit.ctx_eq i (by omega)]; exact hctx)
      (ha i (by omega)) (hb i (by omega))
  case adt =>
    intro Γ Α m v₀ v₁ T T_d αs αs' τs τs' he₀ he₁ hd hlenα hlenτ hlft _ _ _ ih hP hw hwT hlS
      hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
    subst he₀ he₁
    obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ := h₀.adt_inv
    obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ := h₁.adt_inv
    subst hout₀ hout₁
    refine .adt rfl rfl hd (by simpa [endLftArgs] using hlenα) (by omega) (fun i hi => ?_)
      (fun _ _ => ⟨nfE, nfE⟩) (fun _ _ => ⟨noE, noE⟩) (fun j hj => ?_)
    · have hlft := hlft i (by simpa [endLftArgs] using hi)
      simpa only [endLftArgs_eq_map, List.getElem_map, ExtLftCtx.ext_ctx] using hctx.lftComp hlft
    · have hs := ih j (by omega) hP.sealed
        ((Value.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem (by omega)))
        ((Value.WellFormedL.adt_iff.mp hwT).2 _ (List.getElem_mem (by omega)))
        (by lcv_close) (by lcv_close) hctx (hend₀ j (by omega)) (hend₁ j (by omega))
      rw [TypeDecl.extAdtMode_strict_endLft] at hs
      rwa [ExtLftCtx.seal_ext]
  case cons =>
    intro Γ Α m v₀ v₁ T n τs τs' υs υs' Γs he₀ he₁ hlenτ hcompat hlenυ hsplit hlenΓ _ ih hP hw
      hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
    subst he₀ he₁
    obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ := h₀.cons_inv
    obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ := h₁.cons_inv
    subst hout₀ hout₁
    refine .cons rfl rfl (by omega) (fun j hj => (hendτ₀ j (by omega)).symm.trans
        ((hcompat j (by omega)).trans (hendτ₁ j (by omega)))) (by omega)
      (ExtLftCtx.split_ext_replicate Γ' υe₀.length) (by simp) (fun k hk => ?_)
    rw [List.getElem_replicate]
    exact ih k (by omega) (hP.split hsplit k (by omega))
      ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem (by omega)))
      ((Value.WellFormedL.cons_iff.mp hwT).2.2 _ (List.getElem_mem (by omega)))
      (by lcv_close) (by lcv_close) (by rw [hsplit.ctx_eq k (by omega)]; exact hctx)
      (hendυ₀ k (by omega)) (hendυ₁ k (by omega))
  case consAdt =>
    intro Γ Α m v₀ v₁ T T_d n αs' τs τs' υs τf γs Γs he₀ he₁ hd hlenα hlenτ hcompat hn hex
      hγ _ _ _ hf hlenυ hsplit hlenΓ _ ih hP hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
    subst he₀ he₁ hf
    obtain rfl := hP.nil_of_subset hγ
    obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ := h₀.cons_inv
    obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ := h₁.adt_inv
    subst hout₀ hout₁
    obtain ⟨hlenf, hendf⟩ := TypeDecl.fieldTypes_endLifetimes_adt (n := n)
      (γs := ([] : List Lifetime).map some)
      (γs' := ([] : List Lifetime).map some) hD hd hwT hlT hlen₁ hend₁
      (by simp [endLftArgs])
    have hwa := Value.WellFormedL.adt_iff.mp hwT
    refine .consAdt (γs := []) rfl rfl hd (by simpa [endLftArgs] using hlenα) (by omega)
      (fun j hj => (hendτ₀ j (by omega)).symm.trans ((hcompat j (by omega)).trans
        (((hend₁ j (by omega)).wellFormedL_compat hD).2
          (hwa.2 _ (List.getElem_mem (by omega)))))) hn hex (by simp) List.nodup_nil
      (fun _ _ => nfE) (fun _ _ => noE) rfl (by omega)
      (by rw [ExtLftCtx.ext_withExists_nil]; exact ExtLftCtx.split_ext_replicate Γ' υe₀.length)
      (by simp) (fun k hk hk' => ?_)
    rw [List.getElem_replicate]
    have hfw := TypeDecl.fieldTypes_wfL_closed (n := n) (γs := ([] : List Lifetime).map some) hD
      hd hwT hlT k (by omega)
    have hs := ih k (by omega) (by omega) ((hP.withExists_diff _).split hsplit k (by omega))
      ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem (by omega))) hfw.1
      (by lcv_close) hfw.2 (by rw [hsplit.ctx_eq k (by omega)]; exact hctx)
      (hendυ₀ k (by omega)) (hendf k (by omega))
    simpa [endLftArgs] using hs
  case adtStruct =>
    intro Γ Α m v₀ v₁ T T_d αs τs τs' υs τf γs Γs he₀ he₁ hd hlenα hone hlenτ hcompat hex hγ _
      _ _ hf hlenυ hsplit hlenΓ _ ih hP hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
    subst he₀ he₁ hf
    obtain rfl := hP.nil_of_subset hγ
    obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ := h₀.adt_inv
    obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ := h₁.cons_inv
    subst hout₀ hout₁
    obtain ⟨hlenf, hendf⟩ := TypeDecl.fieldTypes_endLifetimes_adt (n := 0)
      (γs := ([] : List Lifetime).map some)
      (γs' := ([] : List Lifetime).map some) hD hd hw hlS hlen₀ hend₀
      (by simp [endLftArgs])
    have hwa := Value.WellFormedL.adt_iff.mp hw
    refine .adtStruct (γs := []) rfl rfl hd (by simpa [endLftArgs] using hlenα) hone (by omega)
      (fun j hj => (((hend₀ j (by omega)).wellFormedL_compat hD).2
          (hwa.2 _ (List.getElem_mem (by omega)))).symm.trans
        ((hcompat j (by omega)).trans (hendτ₁ j (by omega)))) hex (by simp) List.nodup_nil
      (fun _ _ => nfE) (fun _ _ => noE) rfl (by omega)
      (by rw [ExtLftCtx.ext_withExists_nil]; exact ExtLftCtx.split_ext_replicate Γ' υe₁.length)
      (by simp) (fun k hk hk' => ?_)
    rw [List.getElem_replicate]
    have hfw := TypeDecl.fieldTypes_wfL_closed (n := 0) (γs := ([] : List Lifetime).map some) hD
      hd hw hlS k (by omega)
    have hs := ih k (by omega) (by omega) ((hP.withExists_diff _).split hsplit k (by omega))
      hfw.1 ((Value.WellFormedL.cons_iff.mp hwT).2.2 _ (List.getElem_mem (by omega)))
      hfw.2 (by lcv_close) (by rw [hsplit.ctx_eq k (by omega)]; exact hctx)
      (hendf k (by omega)) (hendυ₁ k (by omega))
    simpa [endLftArgs] using hs
  case fnPtr =>
    intro Γ Γ₁ Γ₂ Γ₃ Α m τ_fn τ'_fn γ δ n n' C C' τs τs' τ τ' βs ιs _ _ hγ hΓ₁ hr₀ hr₁ hlen hfr
      hC' hΓ₂ hδ hΓ₃ hιlen hιlive hC hsat hargs hret _ _ hP hw _ hl hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
    -- The premises are plain `fnptr` derivations: rebuild the plain Subtype-FnPtr at the
    -- plain mode of `m` and transport it along the ending.
    have hP₁ : Γ₁.Plain := hΓ₁ ▸ ⟨hP.sealed.1, hP.sealed.2⟩
    have hP₂ : Γ₂.Plain := hΓ₂ ▸ ⟨by simp [ExtLftCtx.extend, hP₁.1],
      by simp [ExtLftCtx.extend, hP₁.2]⟩
    have hP₃ : Γ₃.Plain := hΓ₃ ▸ ⟨hP₂.1, hP₂.2⟩
    have hlt : ∀ {Γx : ExtLftCtx}, Γx.Plain → Γx.lifetimes = Γx.ctx.lifetimes := fun hx => by
      simp [ExtLftCtx.lifetimes, hx.2]
    have hsrc : ∀ (mp : SubtypeMode) (Α₀ : LftSet), SubtypeM D Δ Γ.ctx Α₀ mp τ_fn τ'_fn :=
      fun mp Α₀ => SubtypeM.fnPtr (Γ' := Γ₁.ctx) (Γ'' := Γ₂.ctx) (Γ''' := Γ₃.ctx)
        (by rwa [hlt hP] at hγ) (by rw [hΓ₁]; rfl) hr₀ hr₁ hlen (by rwa [hlt hP₁] at hfr) hC'
        (by rw [hΓ₂]; rfl) (by rwa [hlt hP₂] at hδ) (by rw [hΓ₃]; rfl) hιlen hιlive hC hsat
        (fun k hk => (hargs k hk).fnptr_toPlain hP₃ rfl) (hret.fnptr_toPlain hP₃ rfl)
    cases m with
    | regular =>
        exact (Subtype.endLifetimesCtx_imageRec hD hctx (hsrc .regular Α) hw h₀ h₁ hl hlT).toExt
    | fnptr =>
        exact (SubtypeM.endLifetimesFnptrRec hD hctx (hsrc .fnptr Α) hw h₀ h₁ hl hlT).toExt
    | sharedStrict =>
        exact (SharedSubtype.toExt ExtSubtypeMode.isShared_sharedStrict
          (SharedSubtype.endLifetimesRec hD hctx (hsrc .shared ∅) hw h₀ h₁ hl
            hlT)).of_empty_alpha_ext
    | sharedExists ρ =>
        exact (SharedSubtype.toExt (ExtSubtypeMode.isShared_sharedExists _)
          (SharedSubtype.endLifetimesRec hD hctx (hsrc .shared ∅) hw h₀ h₁ hl
            hlT)).of_empty_alpha_ext
  case symbolicElim =>
    intro Γ Α m v₀ v₁ s τ_lit he₀ he₁ hm _ _ _ _ _ Ξ Γ' σ₀ σ₁ _ h₀ h₁
    subst he₀ he₁
    rw [h₀.symbolic_inv, h₁.lit_inv]
    exact .symbolicElim rfl rfl (ExtSubtypeMode.endLft_ne_fnptr hm)
  case symbolicSubtype =>
    intro Γ Α m v₀ v₁ s τ_lit τ'_lit he₀ he₁ hm _ ih hP _ _ _ _ Ξ Γ' σ₀ σ₁ hctx h₀ h₁
    subst he₀ he₁
    rw [h₀.symbolic_inv, h₁.symbolic_inv]
    exact .symbolicSubtype rfl rfl (ExtSubtypeMode.endLft_ne_fnptr hm)
      (ih hP (by simp) (by simp) (by simp [Value.Closed, Value.ClosedIn])
        (by simp [Value.Closed, Value.ClosedIn]) hctx (.lit rfl rfl) (.lit rfl rfl))
  case ifThenElse =>
    intro Γ Α m v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ s he₀ he₁ _ _ ih₀ ih₁ hP hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx
      h₀ h₁
    subst he₀ he₁
    obtain ⟨a₀, a₁, ho₀, ha₀, ha₁⟩ := h₀.ifThenElse_inv
    obtain ⟨b₀, b₁, ho₁, hb₀, hb₁⟩ := h₁.ifThenElse_inv
    subst ho₀ ho₁
    have hr := Value.WellFormedL.ifThenElse_iff.mp hw
    have hr' := Value.WellFormedL.ifThenElse_iff.mp hwT
    exact .ifThenElse rfl rfl
      (ih₀ hP hr.2.1 hr'.2.1 (by lcv_close) (by lcv_close) hctx ha₀ hb₀)
      (ih₁ hP hr.2.2 hr'.2.2 (by lcv_close) (by lcv_close) hctx ha₁ hb₁)
  case sharedShrLoanLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hm _ ih hP hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
    subst he₀ he₁
    obtain ⟨a, hout₀, ha⟩ := h₀.shrLoan_inv
    subst hout₀
    exact .sharedShrLoanLeft rfl rfl hm.endLft
      (by
        rw [ExtLftCtx.restrict_ext]
        exact ih (hP.restrict α) (Value.WellFormedL.shrLoan_iff.mp hw) hwT (by lcv_close) hlT
          hctx ha h₁)
  case sharedBot =>
    intro Γ Α m v₀ v₁ τ τ_p he₀ he₁ hm hc _ hw _ _ _ Ξ Γ' σ₀ σ₁ _ h₀ h₁
    subst he₀ he₁
    obtain ⟨b, hout₁, hcb⟩ := h₁.bot_inv
    subst hout₁
    exact .sharedBot rfl rfl hm.endLft
      (((h₀.wellFormedL_compat hD (Δ := Δ)).2 hw).symm.trans (hc.trans hcb))
  case sharedMutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hm _ _ ih hP hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
    subst he₀ he₁
    obtain ⟨b, hout₁, hb⟩ := h₁.mutLoan_inv
    subst hout₁
    have hs := ih (hP.sealed.kill α) hw (Value.WellFormedL.mutLoan_iff.mp hwT) hlS (by lcv_close)
      (hctx.kill α) h₀ hb
    exact .sharedMutLoanRight rfl rfl hm.endLft (nfE)
      (by rwa [ExtLftCtx.seal_ext, ExtLftCtx.kill_ext])
  case sharedResLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ hm hα hβ _ hpc _ _ ihc ihf
      hP hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
    subst he₀ he₁
    obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := h₀.resLoan_inv
    obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := h₁.resLoan_inv
    subst ho₀ ho₁
    have hr := Value.WellFormedL.resLoan_iff.mp hw
    have hr' := Value.WellFormedL.resLoan_iff.mp hwT
    exact .sharedResLoan rfl rfl hm.endLft (hctx.lftLe hα) (hctx.lftLe hβ)
      ⟨nfE, nfE,
        nfE, nfE⟩
      (hpc.endLifetimesRec hD hr.2.2.1 hep₀ hep₁)
      (ExtSubtype.endFilterLe hctx
        (ihc hP hr.2.2.2.1 hr'.2.2.2.1 (by lcv_close) (by lcv_close) hctx hec₀ hec₁))
      (by
        rw [ExtLftCtx.seal_ext]
        exact ihf hP.sealed hr.2.2.2.2 hr'.2.2.2.2 (by lcv_close) (by lcv_close) hctx hef₀ hef₁)
  case sharedResLoanActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ hm hd _ hpc hcf hP hw hwT hlS hlT Ξ Γ' σ₀ σ₁
      hctx h₀ h₁
    subst he₀ he₁
    obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := h₀.resLoan_inv
    obtain ⟨bf, ho₁, hef₁⟩ := h₁.mutLoan_inv
    subst ho₀ ho₁
    have hr := Value.WellFormedL.resLoan_iff.mp hw
    exact ExtSubtype.trans_ext
      (.sharedResLoanActivate rfl rfl hm.endLft (hctx.lftDead hd)
        (nfE) (hpc.endLifetimesRec hD hr.2.2.1 hep₀ hec₀)
        (hcf.endLifetimesRec hD hr.2.2.2.1 hec₀ hef₀))
      (.mutLoan rfl rfl (.refl rfl)
        ⟨nfE, nfE⟩
        (by
          rw [ExtLftCtx.seal_ext]
          exact hef₀.extRelated hD hef₁ hr.2.2.2.2 (by lcv_close) Γ' _ _))
  case mutBorrowExists =>
    intro Γ Α m v₀ v₁ ρ α β τ_p τ'_p τ_c τ'_c he₀ he₁ hm hle _ hcp _ ih hP hw hwT hlS hlT Ξ Γ'
      σ₀ σ₁ hctx h₀ h₁
    subst he₀ he₁ hm
    obtain ⟨a_p, a_c, hout₀, ha_p, ha_c⟩ := h₀.mutBorrow_inv
    obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ := h₁.mutBorrow_inv
    subst hout₀ hout₁
    have hwb := Value.WellFormedL.mutBorrow_iff.mp hw
    have hwb' := Value.WellFormedL.mutBorrow_iff.mp hwT
    have hsc := ih hP hwb.2.2 hwb'.2.2 (by lcv_close) (by lcv_close) hctx ha_c hb_c
    have hwc : a_c.WellFormed D Δ := ha_c.wf_fwd hD (hwb.2.2.toWF (by lcv_close))
    exact .mutBorrowExists rfl rfl rfl (hctx.lftLe hle) ⟨nfE, nfE⟩
      (hcp.endLifetimesRec hD hwb.2.1 ha_p hb_p)
      ((ExtSubtype.endFilterLe hctx hsc).relax_mode hD ⟨rfl, rfl⟩
        (ExtSubtypeMode.relax_cross_endLft hctx _ β) hwc)
  case sharedMutLoanExists =>
    intro Γ Α m v₀ v₁ ρ α β τ τ' he₀ he₁ hm hle _ _ ih hP hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
    subst he₀ he₁ hm
    obtain ⟨a, hout₀, ha⟩ := h₀.mutLoan_inv
    obtain ⟨b, hout₁, hb⟩ := h₁.mutLoan_inv
    subst hout₀ hout₁
    exact .sharedMutLoanExists rfl rfl rfl (hctx.lftLe hle) ⟨nfE, nfE, nfE⟩
      (by
        rw [ExtLftCtx.seal_ext]
        exact ih hP.sealed (Value.WellFormedL.mutLoan_iff.mp hw)
          (Value.WellFormedL.mutLoan_iff.mp hwT) (by lcv_close) (by lcv_close) hctx ha hb)
  case sharedResLoanExists =>
    intro Γ Α m v₀ v₁ ρ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ hm hα hρβ _ hcp _ _ ihc
      ihf hP hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
    subst he₀ he₁ hm
    obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := h₀.resLoan_inv
    obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := h₁.resLoan_inv
    subst ho₀ ho₁
    have hr := Value.WellFormedL.resLoan_iff.mp hw
    have hr' := Value.WellFormedL.resLoan_iff.mp hwT
    have hsc := ihc hP hr.2.2.2.1 hr'.2.2.2.1 (by lcv_close) (by lcv_close) hctx hec₀ hec₁
    have hwc : ac.WellFormed D Δ := hec₀.wf_fwd hD (hr.2.2.2.1.toWF (by lcv_close))
    exact .sharedResLoanExists rfl rfl rfl (hctx.lftLe hα) (hctx.lftLe hρβ)
      ⟨nfE, nfE, nfE, nfE, nfE⟩ (hcp.endLifetimesRec hD hr.2.2.1 hep₀ hep₁)
      ((ExtSubtype.endFilterLe hctx hsc).relax_mode hD ⟨rfl, rfl⟩
        (ExtSubtypeMode.relax_cross_endLft hctx _ α') hwc)
      (by
        rw [ExtLftCtx.seal_ext]
        exact ihf hP.sealed hr.2.2.2.2 hr'.2.2.2.2 (by lcv_close) (by lcv_close) hctx hef₀ hef₁)
  case sharedResBorrowExists =>
    intro Γ Α m v₀ v₁ ρ α α' β β' τ_p τ'_p τ_f τ'_f he₀ he₁ hm hρα hβ _ hcp hcf hP hw hwT hlS
      hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
    subst he₀ he₁ hm
    obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := h₀.resBorrow_inv
    obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := h₁.resBorrow_inv
    subst ho₀ ho₁
    have hr := Value.WellFormedL.resBorrow_iff.mp hw
    exact .sharedResBorrowExists rfl rfl rfl (hctx.lftLe hρα) (hctx.lftLe hβ)
      ⟨nfE, nfE, nfE, nfE, nfE⟩ (hcp.endLifetimesRec hD hr.2.1 hep₀ hep₁)
      (hcf.endLifetimesRec hD hr.2.2 hef₀ hef₁)
  case sharedAdtStructView =>
    intro Γ Α m v₀ v₁ ρ T T_d αs τs τf he₀ he₁ hm hd hone hsv hlenα hlenτ _ _ _ hf hP hw hwT hlS hlT
      Ξ Γ' σ₀ σ₁ hctx h₀ h₁
    subst he₀ he₁ hm hf
    obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ := h₀.adt_inv
    obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ := h₁.cons_inv
    subst hout₀ hout₁
    obtain ⟨hlenf, hendf⟩ := TypeDecl.fieldTypes_endLifetimes_adt (n := 0)
      (γs := T_d.existsArgs 0 ρ) hD hd hw hlS hlen₀ hend₀
      (TypeDecl.endLftArgs_existsArgs Ξ T_d 0 ρ)
    have hwa := Value.WellFormedL.adt_iff.mp hw
    -- The view at the ended type arguments, then a field-wise step to the other ending.
    refine ExtSubtype.trans_ext (.sharedAdtStructView rfl rfl rfl hd hone hsv
      (by simpa [endLftArgs] using hlenα) (by omega) (fun _ _ => nfE)
      (fun _ _ => noE) (nfE) rfl)
      (.cons rfl rfl (by omega) (fun j hj => (((hend₀ j (by omega)).wellFormedL_compat hD).2
          (hwa.2 _ (List.getElem_mem (by omega)))).symm.trans (hendτ₁ j (by omega)))
        (by omega) (ExtLftCtx.split_ext_replicate Γ' υe₁.length)
        (by rw [List.length_replicate]; omega) (fun k hk => ?_))
    rw [List.getElem_replicate]
    have hfw := TypeDecl.fieldTypes_wfL_closed (n := 0) (γs := T_d.existsArgs 0 ρ) hD hd hw hlS k
      (by omega)
    exact (hendf k (by omega)).extRelated hD (hendυ₁ k (by omega)) hfw.1 hfw.2 Γ' _ _
  case sharedConsAdtView =>
    intro Γ Α m v₀ v₁ ρ T T_d n αs' τs τs' υs τf Γs he₀ he₁ hm hd hn hlenα hlenτ hcompat _ _ _
      hf hlenυ hsplit hlenΓ _ ih hP hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
    subst he₀ he₁ hm hf
    obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ := h₀.cons_inv
    obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ := h₁.adt_inv
    subst hout₀ hout₁
    obtain ⟨hlenf, hendf⟩ := TypeDecl.fieldTypes_endLifetimes_adt (n := n)
      (γs := T_d.existsArgs n ρ) hD hd hwT hlT hlen₁ hend₁
      (TypeDecl.endLftArgs_existsArgs Ξ T_d n ρ)
    have hwa := Value.WellFormedL.adt_iff.mp hwT
    refine .sharedConsAdtView rfl rfl rfl hd hn (by simpa [endLftArgs] using hlenα) (by omega)
      (fun j hj => (hendτ₀ j (by omega)).symm.trans ((hcompat j (by omega)).trans
        (((hend₁ j (by omega)).wellFormedL_compat hD).2
          (hwa.2 _ (List.getElem_mem (by omega)))))) (fun _ _ => nfE) (fun _ _ => noE)
      (nfE) rfl (by omega) (ExtLftCtx.split_ext_replicate Γ' υe₀.length)
      (by simp) (fun k hk hk' => ?_)
    rw [List.getElem_replicate]
    have hfw := TypeDecl.fieldTypes_wfL_closed (n := n) (γs := T_d.existsArgs n ρ) hD hd hwT hlT k
      (by omega)
    exact ih k (by omega) (by omega) (hP.split hsplit k (by omega))
      ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem (by omega))) hfw.1
      (by lcv_close) hfw.2 (by rw [hsplit.ctx_eq k (by omega)]; exact hctx)
      (hendυ₀ k (by omega)) (hendf k (by omega))
  case covariant =>
    intro Γ m τ τ' _ ih hP hw hwT hl hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
    have hs := ih hP hw hwT hl hlT hctx h₀ h₁
    rw [Finset.image_empty] at hs
    exact .covariant hs
  case contravariant =>
    intro Γ m τ τ' _ ih hP hw hwT hl hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
    have hs := ih hP hwT hw hlT hl hctx h₁ h₀
    rw [Finset.image_empty] at hs
    exact .contravariant hs
  case invariant =>
    intro Γ m τ τ' _ _ ih ih' hP hw hwT hl hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
    have hs := ih hP hw hwT hl hlT hctx h₀ h₁
    have hs' := ih' hP hwT hw hlT hl hctx h₁ h₀
    rw [Finset.image_empty] at hs hs'
    exact .invariant hs hs'
  case fVar =>
    intro Γ α Α inside v a hv hforget _ _ _ Ξ Γ' σ μ _ hend
    subst hv
    rw [hend.var_inv]
    exact .var rfl hforget
  case fBox =>
    intro Γ α Α inside v τ hv _ ih hP hw hl Ξ Γ' σ μ hctx hend
    subst hv
    obtain ⟨a, hout, ha⟩ := hend.box_inv
    subst hout
    exact .box rfl (ih hP (Value.WellFormedL.box_iff.mp hw) (by lcv_close) μ hctx ha)
  case fLit =>
    intro Γ α Α inside v τ_lit hv _ _ _ Ξ Γ' σ μ _ hend
    subst hv
    rw [hend.lit_inv]
    exact .lit rfl
  case fShrBorrow =>
    intro Γ α Α inside v β τ hv _ _ _ _ Ξ Γ' σ μ _ hend
    subst hv
    obtain ⟨a, hout, _⟩ := hend.shrBorrow_inv
    subst hout
    exact .shrBorrow rfl (noE)
  case fBot =>
    intro Γ α Α inside v τ hv _ _ _ Ξ Γ' σ μ _ hend
    subst hv
    obtain ⟨a, hout, _⟩ := hend.bot_inv
    subst hout
    exact .bot rfl
  case fFnPtr =>
    intro Γ α Α inside v n C τs τ hv _ _ _ _ Ξ Γ' σ μ _ hend
    subst hv
    obtain ⟨C', τe, τ', hout, _⟩ := hend.fnPtr_inv
    subst hout
    exact .fnPtr rfl (noE)
  case fTuple =>
    intro Γ α Α inside v τs Γs hv hsplit hlenΓ _ ih hP hw hl Ξ Γ' σ μ hctx hend
    subst hv
    obtain ⟨a, hout, hlenA, ha⟩ := hend.tuple_inv
    subst hout
    refine .tuple rfl (ExtLftCtx.split_ext_replicate Γ' a.length) (by simp) (fun i hi => ?_)
    rw [List.getElem_replicate]
    exact ih i (by omega) (hP.split hsplit i (by omega))
      (Value.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem (by omega))) (by lcv_close) μ
      (by rw [hsplit.ctx_eq i (by omega)]; exact hctx) (ha i (by omega))
  case fMutLoan =>
    intro Γ α Α inside v β τ hv _ _ hallow ih hP hw hl Ξ Γ' σ μ hctx hend
    subst hv
    obtain ⟨a, hout, ha⟩ := hend.mutLoan_inv
    subst hout
    exact .mutLoan rfl (nfE)
      (by
        rw [ExtLftCtx.seal_ext]
        exact ih hP.sealed (Value.WellFormedL.mutLoan_iff.mp hw) (by lcv_close) μ hctx ha)
      (hallow.imp_right hctx.lftDead)
  case fShrLoan =>
    intro Γ α Α inside v β τ hv _ _ hallow ih hP hw hl Ξ Γ' σ μ hctx hend
    subst hv
    obtain ⟨a, hout, ha⟩ := hend.shrLoan_inv
    subst hout
    have hin := ih (hP.restrict β) (Value.WellFormedL.shrLoan_iff.mp hw) (by lcv_close) μ hctx ha
    rw [Finset.image_insert] at hin
    refine .shrLoan rfl (nfE) (by rwa [ExtLftCtx.restrict_ext]) ?_
    rcases hallow with hins | hdead | ⟨γ, hγ, _, hle⟩
    · exact Or.inl hins
    · exact Or.inr (Or.inl (hctx.lftDead hdead))
    · exact Or.inr (Or.inr ⟨LftCtx.endLft Ξ γ, Finset.mem_image_of_mem _ hγ,
        nfE, hctx.lftLe hle⟩)
  case fMutBorrow =>
    intro Γ α Α inside v β τ_p τ_c hv _ _ _ ihsub ihcur hP hw hl Ξ Γ' σ μ hctx hend
    subst hv
    obtain ⟨p, c, hout, hp, hc⟩ := hend.mutBorrow_inv
    subst hout
    have hwb := Value.WellFormedL.mutBorrow_iff.mp hw
    have hs := ihsub (hP.kill β) hwb.2.2 hwb.2.1 (by lcv_close) (by lcv_close) (hctx.kill β) hc hp
    rw [Finset.image_empty] at hs
    exact .mutBorrow rfl (nfE) (by rwa [ExtLftCtx.kill_ext])
      (ihcur hP hwb.2.2 (by lcv_close) _ hctx hc).change_alpha_inside
  case fResBorrow =>
    intro Γ α Α inside v α' β τ_p τ_f hv _ ih hP hw hl Ξ Γ' σ μ hctx hend
    subst hv
    obtain ⟨p, f, hout, hp, hf⟩ := hend.resBorrow_inv
    subst hout
    have hr := Value.WellFormedL.resBorrow_iff.mp hw
    exact .resBorrow rfl
      (ih hP (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) (by lcv_close) μ hctx
        (Value.EndLifetimes.mutBorrow_normalize hf hp))
  case fResLoan =>
    intro Γ α Α inside v α' β τ_p τ_c τ_f hv _ _ ihc ihf hP hw hl Ξ Γ' σ μ hctx hend
    subst hv
    obtain ⟨p, c, f, hout, hp, hc, hf⟩ := hend.resLoan_inv
    subst hout
    have hr := Value.WellFormedL.resLoan_iff.mp hw
    exact .resLoan rfl
      (ihc hP (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1, hr.2.2.1, hr.2.2.2.1⟩) (by lcv_close) μ
        hctx (Value.EndLifetimes.mutBorrow_normalize hp hc))
      (ihf hP (Value.WellFormedL.mutLoan_iff.mpr hr.2.2.2.2) (by lcv_close) μ hctx
        (Value.EndLifetimes.mutLoan_normalize hf))
  case fAdt =>
    intro Γ α Α inside v T T_d αs' τs hv hd hlenα hlenτ _ _ hlft _ ih hP hw hl Ξ Γ' σ μ hctx hend
    subst hv
    obtain ⟨τe, hout, hlen, hends⟩ := hend.adt_inv
    subst hout
    refine .adt rfl hd (by simpa only [endLftArgs, List.length_map] using hlenα)
      (hlenτ.trans hlen) (fun _ _ => nfE) (fun _ _ => noE)
      (hlft.endLifetimes_ext hctx) (fun j hj hC => ?_)
    have hs := ih j (by omega) hC hP.sealed
      ((Value.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem (by omega))) (by lcv_close) none
      hctx (hends j (by omega))
    rw [Finset.image_empty] at hs
    rwa [ExtLftCtx.seal_ext]
  case fCons =>
    intro Γ α Α inside v T T_d n τs υs Γs hv hd hlenτd hn hlenυd hsplit hlenΓ _ ih hP hw hl Ξ
      Γ' σ μ hctx hend
    subst hv
    obtain ⟨τe, υe, hout, hlenτ, hlenυ, _, hendυ⟩ := hend.cons_inv
    subst hout
    refine .cons rfl hd (hlenτd.trans hlenτ) hn (by rw [← hlenυ]; exact hlenυd)
      (ExtLftCtx.split_ext_replicate Γ' υe.length) (by simp) (fun k hk => ?_)
    rw [List.getElem_replicate]
    exact ih k (by omega) (hP.split hsplit k (by omega))
      ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem (by omega))) (by lcv_close) μ
      (by rw [hsplit.ctx_eq k (by omega)]; exact hctx) (hendυ k (by omega))
  case fConsExists =>
    intro Γ Γ₁ α Α inside v T T_d n τs υs γs Γs hv hd hlenτd hn hlenυd _ hγ _ hΓ₁ hsplit hlenΓ
      _ ih hP hw hl Ξ Γ' σ μ hctx hend
    subst hv
    obtain rfl := hP.nil_of_subset hγ
    have hP₁ : Γ₁.Plain := hΓ₁ ▸ (hP.withExists_diff _).extendC _
    have hctx₁ : Γ₁.ctx = Γ.ctx := by
      rw [hΓ₁]
      exact LftCtx.extend_nil_leEach_none Γ.ctx []
    obtain ⟨τe, υe, hout, hlenτ, hlenυ, _, hendυ⟩ := hend.cons_inv
    subst hout
    refine .cons rfl hd (hlenτd.trans hlenτ) hn (by rw [← hlenυ]; exact hlenυd)
      (ExtLftCtx.split_ext_replicate Γ' υe.length) (by simp) (fun k hk => ?_)
    rw [List.getElem_replicate]
    exact ih k (by omega) (hP₁.split hsplit k (by omega))
      ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem (by omega))) (by lcv_close) μ
      (by rw [hsplit.ctx_eq k (by omega), hctx₁]; exact hctx) (hendυ k (by omega))
  case fStruct =>
    intro Γ α Α inside v T T_d αs' τs τf Γs hv hd hlenα hlenτ hone hex _ _ hτf hsplit hlenΓ _ ih
      hP hw hl Ξ Γ' σ μ hctx hend
    subst hv hτf
    obtain ⟨τe, hout, hlen, hends⟩ := hend.adt_inv
    subst hout
    obtain ⟨hlenf, hendf⟩ := TypeDecl.fieldTypes_endLifetimes_adt (n := 0) (γs := [])
      (γs' := []) hD hd hw hl hlen hends rfl
    refine .struct rfl hd (by simpa only [endLftArgs, List.length_map] using hlenα)
      (hlenτ.trans hlen) hone hex (fun _ _ => nfE) (fun _ _ => noE) rfl
      (ExtLftCtx.split_ext_replicate Γ' Γs.length) (by simpa using hlenΓ) (fun k hk hk' => ?_)
    rw [List.getElem_replicate]
    have hk₁ : k < Γs.length := by simpa using hk
    have hfw := TypeDecl.fieldTypes_wfL_closed (n := 0) (γs := []) hD hd hw hl k (by omega)
    have hs := ih k hk₁ (by omega)
      (hP.split hsplit k hk₁) hfw.1 hfw.2 μ
      (by rw [hsplit.ctx_eq k hk₁]; exact hctx) (hendf k (by omega))
    simpa [endLftArgs] using hs
  case fSymbolic =>
    intro Γ α Α inside v s τ_lit hv _ _ _ Ξ Γ' σ μ _ hend
    subst hv
    rw [hend.symbolic_inv]
    exact .symbolic rfl
  case fIfThenElse =>
    intro Γ α Α inside v τ₀ τ₁ s hv _ _ ih₀ ih₁ hP hw hl Ξ Γ' σ μ hctx hend
    subst hv
    obtain ⟨a₀, a₁, ho, ha₀, ha₁⟩ := hend.ifThenElse_inv
    subst ho
    have hr := Value.WellFormedL.ifThenElse_iff.mp hw
    exact .ifThenElse rfl (ih₀ hP hr.2.1 (by lcv_close) μ hctx ha₀)
      (ih₁ hP hr.2.2 (by lcv_close) μ hctx ha₁)

/-- **Ending lifetimes transports extended subtyping in `ext(Γ)`** at any enclosing
    shared-loan set `Α`, which is ended with the types. -/
theorem ExtSubtype.endLifetimesImage {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' Ξ : LftCtx} (hctx : EndCtx Γ Γ' Ξ) {Α : LftSet}
    {m : ExtSubtypeMode} {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : ExtSubtype D Δ (.ext Γ) Α m τ₀ τ₁)
    (hw : τ₀.WellFormedL D Δ) (h₀ : τ₀.EndLifetimes D Ξ τ'₀)
    (h₁ : τ₁.EndLifetimes D Ξ τ'₁) (hl₀ : τ₀.Closed := by lcv_close) :
    ExtSubtype D Δ (.ext Γ') (Α.image (LftCtx.endLft Ξ)) (m.endLft Ξ) τ'₀ τ'₁ :=
  ExtSubtype.endTransport hD h ⟨rfl, rfl⟩ hw ((h.wellFormedL_iff hD hl₀).mp hw)
    hl₀ ((h.closed_iff hD).mp hl₀) hctx h₀ h₁

/-- **Ending lifetimes transports extended subtyping in `ext(Γ)`** between sanitized
    endpoints: the counterpart of `SharedSubtype.endLifetimesSan`. -/
theorem ExtSubtype.endLifetimesSan {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Ξ : LftCtx} (hctx : EndCtx Γ Γ' Ξ) {m : ExtSubtypeMode}
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : ExtSubtype D Δ (.ext Γ) ∅ m τ₀ τ₁)
    (hw : τ₀.WellFormedL D Δ)
    (h₀ : (τ₀.sanitize []).EndLifetimes D Ξ τ'₀)
    (h₁ : (τ₁.sanitize []).EndLifetimes D Ξ τ'₁) (hl₀ : τ₀.Closed := by lcv_close)
    (hl₁ : τ₁.Closed := by lcv_close) :
    ExtSubtype D Δ (.ext Γ') ∅ (m.endLft Ξ) τ'₀ τ'₁ := by
  rw [Value.sanitize_of_LC _ [] hl₀] at h₀
  rw [Value.sanitize_of_LC _ [] hl₁] at h₁
  have ht := ExtSubtype.endTransport hD h ⟨rfl, rfl⟩ hw ((h.wellFormedL_iff hD hl₀).mp hw)
    hl₀ hl₁ hctx h₀ h₁
  rwa [Finset.image_empty] at ht

end BorrowCheck.BC

end
