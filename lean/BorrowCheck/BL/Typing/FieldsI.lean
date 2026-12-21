module

public import BorrowCheck.BL.Logic.IslandsIdxDead
public import BorrowCheck.BL.Logic.IslandsIdxLA
public import BorrowCheck.BL.Logic.IslandsIdxUA
public import BorrowCheck.BL.Typing.ClockI
public import BorrowCheck.BL.Typing.FieldsILeaf
public import BorrowCheck.BL.Sem.TypedI
public import BorrowCheck.BL.Sem.StableI
public import BorrowCheck.BL.Sem.FocusI
public import BorrowCheck.BL.Sem.SeenI
public import BorrowCheck.BL.Sem.ValueFitsI
public import BorrowCheck.BL.Sem.Crossed
public import BorrowCheck.BL.Sem.SeatLoc
public import BorrowCheck.BL.Logic.IslandsQuietBy
public import BorrowCheck.PL.Logic.Init
public import BorrowCheck.BL.Spec.Formed
public import BorrowCheck.BL.Typing.Invariants
public import BorrowCheck.BL.Typing.InvWf
public import BorrowCheck.BC.Proofs.Path

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.unusedVariables false

/-! L6: soundness of BC by induction on BC's derivations, on the new stack. Each judgement has a meaning
    stated with the clock `ClG` (L5), the ownership `RawI.ownI` (L4) and PL's `wp`; a record with one field per
    rule (BC's premises verbatim); the inductions from the records. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS wp wpB curEnv stateInterp pointsTo)
open Iris Iris.BI
open LftCtx (kill)

noncomputable instance decEqPLoc : DecidableEq PLoc := Classical.decEq _

/-- The codes of the registry: a share at a place of PL. -/
abbrev CI := LCode PLoc BCK BC.Shape

/-- Every box in `τ` points to a share that is solid once all its atoms are dead (false for a box of a function
    pointer, whose share is a `none` leaf today, and for a box of a type variable read as such a share). -/
inductive BoxSolid (ι : Interp CAtom) : Ty → Prop
  | box {τ : Ty} : (shareIn ι τ).silent (fun _ => true) = false → BoxSolid ι τ → BoxSolid ι (.box τ)
  | tuple {τs : List Ty} : (∀ τ ∈ τs, BoxSolid ι τ) → BoxSolid ι (.tuple τs)
  | cons {T : String} {n : Nat} {τs υs : List Ty} : (∀ υ ∈ υs, BoxSolid ι υ) → BoxSolid ι (.cons T n τs υs)
  | mutLoan {α : Option LftVar} {τ : Ty} : BoxSolid ι τ → BoxSolid ι (.mutLoan α τ)
  | shrLoan {α : Option LftVar} {τ : Ty} : BoxSolid ι τ → BoxSolid ι (.shrLoan α τ)
  | resLoan {α β : Option LftVar} {τ_p τ_c τ_f : Ty} : BoxSolid ι τ_c → BoxSolid ι (.resLoan α τ_p τ_c β τ_f)
  | mutBorrow {α : Option LftVar} {τ_p τ_c : Ty} : BoxSolid ι τ_c → BoxSolid ι (.mutBorrow α τ_p τ_c)
  | shrBorrow {α : Option LftVar} {τ : Ty} : BoxSolid ι τ → BoxSolid ι (.shrBorrow α τ)
  | lit {l : Literal.Ty} : BoxSolid ι (.lit l)
  | var {a : String} : BoxSolid ι (.var a)
  | symbolic {s : SymbolicId} {l : Literal.Ty} : BoxSolid ι (.symbolic s l)
  | ifThenElse {s : SymbolicId} {τ₀ τ₁ : Ty} : BoxSolid ι (.ifThenElse s τ₀ τ₁)
  | bot {τ : Ty} : BoxSolid ι (.bot τ)
  | adt {T : String} {αs : List (Option LftVar)} {τs : List Ty} : BoxSolid ι (.adt T αs τs)
  | variants {T : String} {τs : List Ty} {V : List (Option (List Ty))} : BoxSolid ι (.variants T τs V)
  | fnPtr {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ : Ty} : BoxSolid ι (.fnPtr n C τs τ)
  | resBorrow {α β : Option LftVar} {τ_p τ_f : Ty} : BoxSolid ι (.resBorrow α τ_p β τ_f)

section Meanings

variable (GF : BundledGFunctors) [PLHeapGS GF] [WpGS GF] (D : DeclCtx) [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]

include D

/-- The places of an environment, read through `ι`. -/
def envOwnI (η : String → PLoc) (ι : Interp CAtom) (Ω : Env) : tProp GF CI :=
  [∗list] p ∈ Ω.bindings, RawI.ownI (GF := GF) (shareIn ι p.2) (η p.1)

/-- BC's invariant of the environments the meanings start from: valid lifetimes, formed types. -/
def EnvOk (Γ : LftCtx) (Ω : Env) : Prop := Env.ValidLifetimes Γ Ω ∧ Env.Formed D Ω

/-- The invariant premise of the meanings: `EnvOk` and well-formedness under the type variables. -/
def EnvInv (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  Env.ValidLifetimes Γ Ω ∧ Env.Formed D Ω ∧ Env.WellFormed D Δ Ω

/-- After a statement: one of its outcomes, read by the clock in the same interface, the interface kept. -/
def postI (σ : Subst) (E : PL.Env) (F : Iface) (ι : Interp CAtom) (J : tProp GF CI) (Out : Set Outcome) (res : Result) :
    IProp GF :=
  iprop(∃ (Γ' : LftCtx) (Ω' : Env) (ι' : Interp CAtom), ⌜Outcome.state res Γ' Ω' ∈ Out ∧ F.Keeps ι ι' ∧ EnvOk D Γ' Ω'⌝ ∗
    plFrame D σ E Ω' ∗ ClG ι' F Γ' iprop(envOwnI GF D (envLoc E) ι' Ω' ∗ J))

/-- The contract of a function. -/
def fnSpecI (f_d : FunDecl) (hc : LftOk f_d) : IProp GF :=
  iprop(□ ∀ (σ : Subst) (ι : Interp CAtom) (E : PL.Env) (F : Iface) (J : tProp GF CI),
    ⌜AgreeI D f_d.tyVarCtx ι σ F ∧ Adm F J ∧ EnvOk D (f_d.lftCtx hc) f_d.env⌝ →
    plFrame D σ E f_d.env -∗ ClG ι F (f_d.lftCtx hc) iprop(envOwnI GF D (envLoc E) ι f_d.env ∗ J) -∗
    wpB D (Block.subst σ f_d.body) (postI GF D σ E F ι J (retOutB D f_d hc)))

/-- The contracts of the functions of the program. -/
def ContractsI (hD : D.WellFormed) : IProp GF :=
  iprop(∀ (f : String) (f_d : FunDecl) (hf : D.HasFunDecl f f_d), fnSpecI GF D f_d (hD.funDecl hf).validLftCtx)

/-- A statement. -/
def SemSI (hD : D.WellFormed) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (s : Statement) (Out : Set Outcome) : Prop :=
  ∀ (E : PL.Env) (σ : Subst) (ι : Interp CAtom) (F : Iface) (J : tProp GF CI),
    AgreeI D Δ ι σ F → Adm F J → EnvInv D Δ Γ Ω →
    iprop(▷ ContractsI GF D hD) ∗ plFrame D σ E Ω ∗ ClG ι F Γ iprop(envOwnI GF D (envLoc E) ι Ω ∗ J) ⊢
      wp D (s.subst σ) (postI GF D σ E F ι J Out)

/-- A block. -/
def SemBI (hD : D.WellFormed) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (b : Block) (Out : Set Outcome) : Prop :=
  ∀ (E : PL.Env) (σ : Subst) (ι : Interp CAtom) (F : Iface) (J : tProp GF CI),
    AgreeI D Δ ι σ F → Adm F J → EnvInv D Δ Γ Ω →
    iprop(▷ ContractsI GF D hD) ∗ plFrame D σ E Ω ∗ ClG ι F Γ iprop(envOwnI GF D (envLoc E) ι Ω ∗ J) ⊢
      wpB D (Block.subst σ b) (postI GF D σ E F ι J Out)

/-- What `X` holds lets PL read the place at `ℓ`. -/
def RdBy (X : IProp GF) (ℓ : PLoc) : Prop :=
  ∀ S, ⊢@{IProp GF} stateInterp D S -∗ X -∗ ⌜∃ v, PL.Logic.StateReadC S ℓ.path ℓ.kind.tags v⌝

/-- `τ` is well formed in a context whose type variables `ι` reads at the shapes of a ground instance. -/
def ShapeAgree (ι : Interp CAtom) (τ : Ty) : Prop :=
  ∃ (Δ : TyVarCtx) (σ : Subst), τ.WellFormed D Δ ∧ ∀ a ∈ Δ.names, ι.args.shp a = (σ.tyVars a).shape

theorem ShapeAgree.mono {ι : Interp CAtom} {τ τ' : Ty} (h : ShapeAgree D ι τ)
    (hw : ∀ Δ, τ.WellFormed D Δ → τ'.WellFormed D Δ) : ShapeAgree D ι τ' :=
  let ⟨Δ, σ, hτ, hs⟩ := h; ⟨Δ, σ, hw Δ hτ, hs⟩

/-- A place at the mutable capability: the place reached, and the way back for any type written there, quiet. -/
def SemPlaceMutI (Γ : LftCtx) (τ : Ty) (P : List Proj) (τ' : Ty) (Pi : PathElems) : Prop :=
  ∀ (ι : Interp CAtom) (F : Iface) (ℓ : PLoc) (R : tProp GF CI) (g : Option ℚ), ShapeAgree D ι τ →
    (PathElem.deref ∈ Pi → τ.ValidLifetimes Γ ∧ BoxSolid ι τ) →
    ClG ι F Γ iprop(RawI.ownO g (shareIn ι τ) ℓ ∗ R) ⊢ |==> ClG ι F Γ iprop((∃ (ℓ' : PLoc) (X : IProp GF)
      (g' : Option ℚ),
      ⌜(X ⊢ crossed (GF := GF) ℓ P ℓ') ∧
        (X ∗ Mem.laid ℓ (ι.layoutOf τ) ⊢ Mem.laid ℓ' (ι.layoutOf τ')) ∧
        ((∀ l₀, g = some l₀ → ∃ l₁, g' = some l₁ ∧ l₀ ≤ l₁) ∨ RdBy GF D X ℓ)⌝ ∧
      (Timed.liftI X ∗ RawI.ownO g' (shareIn ι τ') ℓ' ∗
      IslandsI.quietBy (RdBy GF D X) g' iprop(∀ (τn : Ty) (τo : Ty),
        ⌜Ty.Write τ Pi τn τo ∧ ι.layoutOf τn = ι.layoutOf τ' ∧ τn.shape = τ'.shape⌝ →
        Timed.liftI X -∗ RawI.ownO g' (shareIn ι τn) ℓ' -∗
          upd (RawI.ownO g (shareIn ι τo) ℓ)))) ∗ R)

/-- In `S`, the projections `P` lead from `ℓ` to `ℓ'`: what is read at `ℓ'` through its constructors is what PL's
    place evaluation reaches from what is read at `ℓ` through its constructors. -/
def Leads (S : PL.State) (ℓ : PLoc) (P : List Proj) (ℓ' : PLoc) : Prop :=
  ∀ v', PL.Logic.StateReadC S ℓ'.path ℓ'.kind.tags v' → ∃ v₀, PL.Logic.StateReadC S ℓ.path ℓ.kind.tags v₀ ∧
    PL.PlaceEval D S ℓ.path v₀ P v' ℓ'.path

/-- A place at `deref β`: a shared reference at `β` to `τ` at `ℓ`, laid at `τ`, walks `P` to a reference at `β` to
    `τ'` at a place `P` leads to, laid at `τ'`. -/
def SemPlaceRefI (β : Lifetime) (Γ : LftCtx) (τ : Ty) (P : List Proj) (τ' : Ty) (Pi : PathElems) : Prop :=
  ∀ (ι : Interp CAtom) (F : Iface) (ℓ : PLoc) (R : tProp GF CI) (S : PL.State), LftLive Γ β → ShapeAgree D ι τ →
    stateInterp D S ∗ ClG ι F Γ iprop((Timed.liftI (Mem.laid ℓ (ι.layoutOf τ)) ∗
      RawI.shrI (shareIn ι τ) (ι.lft (some β)).atom ℓ) ∗ R) ⊢ |==> (stateInterp D S ∗
      ClG ι F Γ iprop((∃ z : {ℓ' : PLoc // Leads D S ℓ P ℓ'}, Timed.liftI (Mem.laid z.1 (ι.layoutOf τ')) ∗
        RawI.shrI (shareIn ι τ') (ι.lft (some β)).atom z.1) ∗ R))

/-- Reading a place at `immut`, against PL's state: it reaches a place where `τ'` is seen. -/
def SemPlaceRdSI (Γ : LftCtx) (τ : Ty) (P : List Proj) (τ' : Ty) (Pi : PathElems) : Prop :=
  ∀ (ι : Interp CAtom) (F : Iface) (ℓ : PLoc) (Bk R : tProp GF CI) (S : PL.State),
    (PathElem.deref ∈ Pi → τ.ValidLifetimes Γ ∧ BoxSolid ι τ) →
    stateInterp D S ∗ ClGo ι F Γ iprop(RawI.seenI Bk (shareIn ι τ) ℓ ∗ R) ⊢ |==> (stateInterp D S ∗
      ClGo ι F Γ iprop((∃ z : {ℓ' : PLoc // Leads D S ℓ P ℓ'}, RawI.seenI Bk (shareIn ι τ') z.1) ∗ R))

/-- Reading a place at `immut`, without PL's state. -/
def SemPlaceRdGI (Γ : LftCtx) (τ : Ty) (P : List Proj) (τ' : Ty) (Pi : PathElems) : Prop :=
  ∀ (ι : Interp CAtom) (F : Iface) (ℓ : PLoc) (Bk R : tProp GF CI),
    (PathElem.deref ∈ Pi → τ.ValidLifetimes Γ ∧ BoxSolid ι τ) →
    ClGo ι F Γ iprop(RawI.seenI Bk (shareIn ι τ) ℓ ∗ R) ⊢ |==>
      ClGo ι F Γ iprop((∃ ℓ' : PLoc, RawI.seenI Bk (shareIn ι τ') ℓ') ∗ R)

/-- A place at the capability `immut`: the reading against PL's state and its PL-free form. -/
def SemPlaceRdI (Γ : LftCtx) (τ : Ty) (P : List Proj) (τ' : Ty) (Pi : PathElems) : Prop :=
  SemPlaceRdSI GF D Γ τ P τ' Pi ∧ SemPlaceRdGI GF D Γ τ P τ' Pi

/-- A place projection, by capability. At `noDerefShr` (no shared reference crossed) the focus of `mut`; at
    `deref β` the walk of a shared reference. -/
def SemPlaceI (Γ : LftCtx) (τ : Ty) (P : List Proj) (k : Capa) (τ' : Ty) (Pi : PathElems) : Prop :=
  match k with
  | .mut => SemPlaceMutI GF D Γ τ P τ' Pi
  | .immut => SemPlaceRdI GF D Γ τ P τ' Pi
  | .noDerefShr => SemPlaceMutI GF D Γ τ P τ' Pi
  | .deref β => SemPlaceRefI GF D β Γ τ P τ' Pi

/-- An operand: in any state, PL's value, owned at the share of BC's type, taken out of the environment. -/
def SemOpI (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (op : Operand) (τ : Ty) (Ω' : Env) : Prop :=
  ∀ (E : PL.Env) (σ : Subst) (ι : Interp CAtom) (F : Iface) (J : tProp GF CI),
    AgreeI D Δ ι σ F → EnvInv D Δ Γ Ω → (∀ x τ, (x, τ) ∈ Ω.bindings → (E.lookup x).isSome) →
    ∀ S : PL.State, stateInterp D S ∗ curEnv E ∗ ClG ι F Γ iprop(envOwnI GF D (envLoc E) ι Ω ∗ J) ⊢
      |==> ∃ v, ⌜PL.EvalOp D S (op.subst σ) v⌝ ∗ stateInterp D S ∗ curEnv E ∗
        ClG ι F Γ iprop(RawI.ownVI (GF := GF) (shareIn ι τ) v ∗ envOwnI GF D (envLoc E) ι Ω' ∗ J)

/-- A reorganisation: an update of the clock, the names kept. -/
def SemReorgI (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (Γ' : LftCtx) (Ω' : Env) : Prop :=
  (∀ x τ', (x, τ') ∈ Ω'.bindings → ∃ τ, (x, τ) ∈ Ω.bindings ∧ τ'.shape = τ.shape) ∧
  ∀ (η : String → PLoc) (σ : Subst) (ι : Interp CAtom) (F : Iface) (J : tProp GF CI),
    AgreeI D Δ ι σ F → Adm F J → EnvInv D Δ Γ Ω →
    ClG ι F Γ iprop(envOwnI GF D η ι Ω ∗ J) ⊢ |==> ∃ ι', ⌜F.Keeps ι ι'⌝ ∗ ClG ι' F Γ' iprop(envOwnI GF D η ι' Ω' ∗ J)

/-- The meaning of one destination place at the mutable capability: PL evaluates it to the location reached along
    what is crossed, the place is owned at its type, writing any type there restores the environment BC writes. -/
def EnvFocusAt (Γ : LftCtx) (Ω : Env) (p : Place) (τ : Ty) (π : Path) : Prop :=
  EnvOk D Γ Ω → ∀ {E : PL.Env}, (∀ x τ, (x, τ) ∈ Ω.bindings → (E.lookup x).isSome) →
  ∀ {ι : Interp CAtom} {F : Iface} {J : tProp GF CI}, (∀ x τ, (x, τ) ∈ Ω.bindings → BoxSolid ι τ) →
  (∀ x τ, (x, τ) ∈ Ω.bindings → ShapeAgree D ι τ) →
  ClG ι F Γ iprop(envOwnI GF D (envLoc E) ι Ω ∗ J) ⊢ |==> ClG ι F Γ iprop((∃ (ℓ' : PLoc) (X : IProp GF)
    (g : Option ℚ),
    ⌜∀ S v, ⊢ stateInterp D S -∗ curEnv E -∗ X -∗ pointsTo ℓ'.kind ℓ'.path v -∗ ⌜PL.Place D S p v ℓ'.path⌝⌝ ∧
    (Timed.liftI X ∗ RawI.ownO g (shareIn ι τ) ℓ' ∗
    ∀ (τn : Ty) (Ω' : Env), ⌜Env.Write Ω π τn Ω' ∧ ι.layoutOf τn = ι.layoutOf τ ∧ τn.shape = τ.shape⌝ →
      Timed.liftI X -∗ RawI.ownO g (shareIn ι τn) ℓ' -∗
        upd (envOwnI GF D (envLoc E) ι Ω'))) ∗ J)

/-- An rvalue, at the level of the assignment: at every destination given with its meaning. -/
def SemRvI (hD : D.WellFormed) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (rv : Rvalue) (τ : Ty) (Ω₁ : Env) : Prop :=
  ∀ p τ_dest π Ω₂, Env.PlaceProj Γ Ω₁ p .mut τ_dest π → EnvFocusAt GF D Γ Ω₁ p τ_dest π →
    Forgettable D Δ Γ ∅ false τ_dest →
    Compat D τ τ_dest → Env.Write Ω₁ π τ Ω₂ →
    SemSI GF D hD Δ Γ Ω (.assign p rv) {.state .unit Γ Ω₂}

end Meanings

section EnvInvLaws

variable {D : DeclCtx} [AdtsDecls D] [PLDecls D]

theorem EnvInv.ok {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} (h : EnvInv D Δ Γ Ω) : EnvOk D Γ Ω := ⟨h.1, h.2.1⟩

theorem EnvInv.wf {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} (h : EnvInv D Δ Γ Ω) : Env.WellFormed D Δ Ω := h.2.2

theorem EnvOk.inv {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} (h : EnvOk D Γ Ω) (hw : Env.WellFormed D Δ Ω) :
    EnvInv D Δ Γ Ω := ⟨h.1, h.2, hw⟩

end EnvInvLaws

section RdAccess

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]
  {Γ : LftCtx} {τ τ' : Ty} {P : List Proj} {Pi : PathElems}

theorem SemPlaceI.mkRd (hS : SemPlaceRdSI GF D Γ τ P τ' Pi) (hG : SemPlaceRdGI GF D Γ τ P τ' Pi) :
    SemPlaceI GF D Γ τ P .immut τ' Pi := And.intro hS hG

theorem SemPlaceI.rdS (h : SemPlaceI GF D Γ τ P .immut τ' Pi) : SemPlaceRdSI GF D Γ τ P τ' Pi := And.left h

theorem SemPlaceI.rdG (h : SemPlaceI GF D Γ τ P .immut τ' Pi) : SemPlaceRdGI GF D Γ τ P τ' Pi := And.right h

theorem quietOk_imp {φ φ' : PLoc → Prop} {g : Option ℚ} (h : ∀ x, φ x → φ' x) :
    ∀ (l : ℚ) (p : CI), IslandsI.QuietOk φ g l p → IslandsI.QuietOk φ' g l p :=
  fun _ _ q => q.imp_left (h _)

/-- A quiet way back joined with a quiet part, rebuilt. -/
theorem quietBy_close {φ φ' : PLoc → Prop} {g : Option ℚ} {A B B' W : tProp GF CI}
    (hφ : ∀ x, φ x → φ' x) (hq : B ⊢ IslandsI.quietBy φ' g B') (h : iprop(A ∗ B') ⊢ W) :
    IslandsI.quietBy φ g A ⊢ B -∗ IslandsI.quietBy φ' g W :=
  wand_intro ((sep_mono (quietBy_weaken (quietOk_imp hφ)) hq).trans (quietBy_sep.trans (quietBy_mono h)))

theorem quietBy_close_only {φ φ' : PLoc → Prop} {g : Option ℚ} {A B W : tProp GF CI}
    (hφ : ∀ x, φ x → φ' x) (h : iprop(A ∗ B) ⊢ W) :
    IslandsI.quietBy φ g A ⊢ IslandsI.noBusyOnly B -∗ IslandsI.quietBy φ' g W :=
  quietBy_close hφ quietBy_of_only h

theorem quietBy_close_aff {φ φ' : PLoc → Prop} {g : Option ℚ} {A B W : tProp GF CI} [Affine B]
    (hφ : ∀ x, φ x → φ' x) (h : iprop(A ∗ B) ⊢ W) :
    IslandsI.quietBy φ g A ⊢ B -∗ IslandsI.quietBy φ' g W :=
  quietBy_close hφ (Timed.only_affine.trans quietBy_of_only) h

theorem quietBy_of_emp {φ : PLoc → Prop} {g : Option ℚ} {W : tProp GF CI} (h : emp ⊢ W) :
    emp ⊢ IslandsI.quietBy φ g W :=
  Timed.only_emp.2.trans ((Timed.only_mono h).trans quietBy_of_only)

end RdAccess

section Records

variable (GF : BundledGFunctors) [PLHeapGS GF] [WpGS GF] (D : DeclCtx) [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]

/-- `Ty.PlaceProj`, one field per rule. -/
structure PlaceLawsI : Prop where
  base : ∀ {Γ : LftCtx} {τ : Ty} {ps : List Proj} {ps' : PathElems} {k : Capa},
    ps = [] → ps' = [] → SemPlaceI GF D Γ τ ps k τ ps'
  derefBox : ∀ {Γ : LftCtx} {v τ τ' : Ty} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
    v = .box τ → ps = Proj.deref :: P → ps' = PathElem.deref :: Pi →
    Ty.PlaceProj Γ τ P k τ' Pi → SemPlaceI GF D Γ τ P k τ' Pi → SemPlaceI GF D Γ v ps k τ' ps'
  derefMutBorrow : ∀ {Γ : LftCtx} {v τ' : Ty} {α : Lifetime} {τ_p τ_c : Ty}
    {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
    v = .mutBorrow (some α) τ_p τ_c → ps = Proj.deref :: P → ps' = PathElem.deref :: Pi →
    Ty.PlaceProj Γ τ_c P k τ' Pi →
    (k ∈ ({Capa.mut, .immut, .noDerefShr} : Finset Capa) ∨ ∃ β, k = .deref β ∧ LftLe Γ (some β) (some α)) →
    SemPlaceI GF D Γ τ_c P k τ' Pi → SemPlaceI GF D Γ v ps k τ' ps'
  derefShrBorrow : ∀ {Γ : LftCtx} {v τ τ' : Ty} {α : Lifetime} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
    v = .shrBorrow (some α) τ → ps = Proj.deref :: P → ps' = PathElem.deref :: Pi →
    Ty.PlaceProj Γ τ P k τ' Pi → (k = .immut ∨ ∃ β, k = .deref β ∧ LftLe Γ (some β) (some α)) →
    SemPlaceI GF D Γ τ P k τ' Pi → SemPlaceI GF D Γ v ps k τ' ps'
  enterMutLoan : ∀ {Γ : LftCtx} {v τ τ' : Ty} {α : Option Lifetime} {P : List Proj} {ps' Pi : PathElems} {k : Capa},
    v = .mutLoan α τ → ps' = PathElem.loan :: Pi → LftDead Γ α →
    Ty.PlaceProj Γ τ P k τ' Pi → SemPlaceI GF D Γ τ P k τ' Pi → SemPlaceI GF D Γ v P k τ' ps'
  enterShrLoan : ∀ {Γ : LftCtx} {v τ τ' : Ty} {α : Option Lifetime} {P : List Proj} {ps' Pi : PathElems} {k : Capa},
    v = .shrLoan α τ → ps' = PathElem.loan :: Pi → k ≠ .mut →
    Ty.PlaceProj Γ τ P k τ' Pi → SemPlaceI GF D Γ τ P k τ' Pi → SemPlaceI GF D Γ v P k τ' ps'
  enterResLoan : ∀ {Γ : LftCtx} {v τ τ_p τ_c τ_f : Ty} {α β : Option Lifetime} {P : List Proj}
    {ps' Pi : PathElems} {k : Capa},
    v = .resLoan α τ_p τ_c β τ_f → ps' = PathElem.loan :: Pi → LftLiveOpt Γ α → τ_c.shape = τ_f.shape →
    (k ∈ ({Capa.mut, .immut, .noDerefShr} : Finset Capa) ∨ ∃ γ, k = .deref γ ∧ LftLe Γ (some γ) α) →
    Ty.PlaceProj Γ τ_c P k τ Pi → SemPlaceI GF D Γ τ_c P k τ Pi → SemPlaceI GF D Γ v P k τ ps'
  fieldTuple : ∀ {Γ : LftCtx} {v τ' : Ty} {τs : List Ty} {i : Nat} {ps P : List Proj} {ps' Pi : PathElems}
    {k : Capa}, v = .tuple τs → ps = Proj.tupleField i :: P → ps' = PathElem.field i :: Pi →
    (hi : i < τs.length) → Ty.PlaceProj Γ τs[i] P k τ' Pi → SemPlaceI GF D Γ τs[i] P k τ' Pi →
    SemPlaceI GF D Γ v ps k τ' ps'
  fieldCons : ∀ {Γ : LftCtx} {v τ' : Ty} {T : String} {n : Nat} {τs υs : List Ty} {f : Nat}
    {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
    v = .cons T n τs υs → ps = Proj.consField T n f :: P → ps' = PathElem.field f :: Pi →
    (hf : f < υs.length) → Ty.PlaceProj Γ υs[f] P k τ' Pi → SemPlaceI GF D Γ υs[f] P k τ' Pi →
    SemPlaceI GF D Γ v ps k τ' ps'

/-- `EvalOp`, one field per rule. -/
structure OpLawsI : Prop where
  move : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {op : Operand} {τ : Ty} {Ω' : Env} {p : Place} {π : Path},
    op = .move p → Env.PlaceProj Γ Ω p .mut τ π → τ.Moveable D Δ → Env.Write Ω π (.bot τ) Ω' →
    Env.WellFormed D Δ Ω → SemOpI GF D Δ Γ Ω op τ Ω'
  copy : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {op : Operand} {τ τ' : Ty} {p : Place} {π : Path},
    op = .copy p → Env.PlaceProj Γ Ω p .immut τ π → Copy D Δ τ τ' → SemOpI GF D Δ Γ Ω op τ' Ω
  literal : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {op : Operand} {τ_lit : Ty} {lit : Literal.Val},
    op = .lit lit → τ_lit = lit.toType → SemOpI GF D Δ Γ Ω op τ_lit Ω
  literalValue : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {op : Operand} {τ : Ty} {lit : Literal.Val},
    op = .lit lit → τ = .lit (.val lit) → SemOpI GF D Δ Γ Ω op τ Ω
  tuple : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {op : Operand} {τ : Ty} {Ω' : Env} {n : Nat}
    {ops : List Operand} {τs : List Ty} {Ωs : List Env},
    op = .tuple ops → τ = .tuple τs → (hops : ops.length = n) → (hτs : τs.length = n) →
    (hΩs : Ωs.length = n + 1) → Ωs[0] = Ω → Ωs[n] = Ω' →
    (∀ i (hi : i < n), EvalOp D Δ Γ Ωs[i] ops[i] τs[i] Ωs[i + 1]) →
    (∀ i (hi : i < n), SemOpI GF D Δ Γ Ωs[i] ops[i] τs[i] Ωs[i + 1]) → SemOpI GF D Δ Γ Ω op τ Ω'
  cons : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {op : Operand} {τ : Ty} {Ω' : Env} {T : String} {n m : Nat}
    {τs : List Ty} {ops : List Operand} {υs : List Ty} {Ωs : List Env} {T_d : TypeDecl} {σ : Subst},
    op = .cons T n τs ops → τ = .cons T n τs υs → D.HasTypeDecl T T_d → n < T_d.constructors.length →
    T_d.typeVars.length = τs.length → (∀ j (hj : j < τs.length), Ty.WellFormed D Δ τs[j]) →
    (hm : m = (T_d.ctor n).fields.length) → (hops : ops.length = m) → (hυs : υs.length = m) →
    (hΩs : Ωs.length = m + 1) → Ωs[0] = Ω → Ωs[m] = Ω' →
    (∀ k (hk : k < m), EvalOp D Δ Γ Ωs[k] ops[k] υs[k] Ωs[k + 1]) →
    σ = T_d.substParams T_d.emptyLftArgs τs →
    (∀ k (hk : k < m), Compat D (Ty.subst σ (T_d.ctor n).fields[k]) υs[k]) →
    (∀ k (hk : k < m), SemOpI GF D Δ Γ Ωs[k] ops[k] υs[k] Ωs[k + 1]) → SemOpI GF D Δ Γ Ω op τ Ω'

end Records

section RvRecord

variable (GF : BundledGFunctors) [PLHeapGS GF] [WpGS GF] (D : DeclCtx) [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI] (hD : D.WellFormed)

/-- `EvalRv`, one field per rule. -/
structure RvLawsI : Prop where
  op : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω' : Env} {op : Operand},
    rv = .op op → EvalOp D Δ Γ Ω op τ Ω' → SemOpI GF D Δ Γ Ω op τ Ω' → Env.WellFormed D Δ Ω → SemRvI GF D hD Δ Γ Ω rv τ Ω'
  mutBorrow : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω' : Env} {p : Place} {τ_c τ_p : Ty} {π : Path} {α β : Lifetime},
    rv = .mutBorrow p → Env.PlaceProj Γ Ω p .mut τ_c π → Compat D τ_p τ_c → Ty.ValidLifetimes Γ τ_p →
    LftLive Γ β → LftGe Γ (some α) (some β) → Env.Write Ω π (.mutLoan (some (LftVar.free α)) τ_p) Ω' →
    τ = .mutBorrow (some (LftVar.free β)) τ_p τ_c → Env.WellFormed D Δ Ω → SemRvI GF D hD Δ Γ Ω rv τ Ω'
  shrBorrowFresh : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ_rv : Ty} {Ω' : Env} {p : Place} {τ : Ty} {π : Path} {α β : Lifetime},
    rv = .shrBorrow p → Env.PlaceProj Γ Ω p .noDerefShr τ π → LftLive Γ β → LftGe Γ (some α) (some β) →
    Ty.ValidLifetimes Γ τ → Env.Write Ω π (.shrLoan (some (LftVar.free α)) τ) Ω' →
    τ_rv = .shrBorrow (some (LftVar.free β)) τ → Env.WellFormed D Δ Ω → SemRvI GF D hD Δ Γ Ω rv τ_rv Ω'
  shrBorrowBorrow : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ_rv : Ty} {p : Place} {τ_l τ : Ty} {π : Path} {π' : PathElems} {P : List Proj}
    {α β : Lifetime},
    rv = .shrBorrow (p ++ Proj.deref :: P) →
    Env.PlaceProj Γ Ω p .immut (.shrBorrow (some (LftVar.free α)) τ_l) π → LftLive Γ β →
    LftGe Γ (some α) (some β) → Ty.PlaceProj Γ τ_l P (.deref β) τ π' → Ty.ValidLifetimes Γ τ →
    τ_rv = .shrBorrow (some (LftVar.free β)) τ → Env.WellFormed D Δ Ω → SemRvI GF D hD Δ Γ Ω rv τ_rv Ω
  shrBorrowLoan : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ_rv : Ty} {p : Place} {τ_l τ : Ty} {π : Path} {π' : PathElems} {P : List Proj}
    {α β : Lifetime},
    rv = .shrBorrow (p ++ P) →
    Env.PlaceProj Γ Ω p .noDerefShr (.shrLoan (some (LftVar.free α)) τ_l) π → LftLive Γ β →
    LftGe Γ (some α) (some β) → Ty.PlaceProj Γ τ_l P (.deref β) τ π' → Ty.ValidLifetimes Γ τ →
    τ_rv = .shrBorrow (some (LftVar.free β)) τ → Env.WellFormed D Δ Ω → SemRvI GF D hD Δ Γ Ω rv τ_rv Ω
  resBorrow : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω' : Env} {p : Place} {τ_p τ_c τ_f : Ty} {π : Path} {α β : Lifetime},
    rv = .resBorrow p → Env.PlaceProj Γ Ω p .mut τ_c π → LftLive Γ α → LftLe Γ (some α) (some β) →
    Compat D τ_p τ_c → Compat D τ_p τ_f → Ty.ValidLifetimes Γ τ_p → Ty.ValidLifetimes Γ τ_f →
    Env.Write Ω π (.resLoan (some (LftVar.free α)) τ_p τ_c (some (LftVar.free β)) τ_f) Ω' →
    τ = .resBorrow (some (LftVar.free α)) τ_p (some (LftVar.free β)) τ_f → Env.WellFormed D Δ Ω → SemRvI GF D hD Δ Γ Ω rv τ Ω'
  fnPtr : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {Γ' : LftCtx} {f : String} {f_d : FunDecl} {n : Nat} {αs : List LftVar} {τs : List Ty}
    {βs : List Lifetime} {τ_fn : Ty} {C : List LftVarConstraint} {C_o : List LftOptConstraint}
    {τs' : List Ty} {τ' : Ty},
    rv = .fnPtr f n αs τs → D.HasFunDecl f f_d → αs.length = f_d.lifetimes.length →
    τs.length = f_d.typeVars.length → Fresh n βs (Γ.lifetimes ∪ LftVar.lifetimesOf αs ∪ Tys.lifetimes τs) →
    τ_fn = D.fnSig f βs (LftVar.openFreeList (βs.map some) αs) τs →
    D.fnSig f βs (LftVar.openFreeList (βs.map some) αs) τs = .fnPtr n C τs' τ' →
    (∀ i (hi : i < αs.length), LftLiveOpt (Γ.addLives βs) (LftVar.openFree (βs.map some) αs[i])) →
    LftVarConstraint.open (βs.map some) 0 C = C_o.map LftOptConstraint.toVar → Γ' = Γ.extend βs C_o →
    (∀ j (hj : j < τs.length), Ty.LiveLifetimes Γ τs[j]) → (∀ j (hj : j < τs.length), Ty.WellFormed D Δ τs[j]) →
    (∀ j (hj : j < τs.length), f_d.varIsMove j = true → τs[j].Moveable D Δ) →
    (∀ j (hj : j < τs.length), f_d.varIsCopy j = true → Copyable D Δ τs[j]) →
    (∀ j (hj : j < τs.length), f_d.varIsForget j = true → Forgettable D Δ Γ' ∅ false τs[j]) →
    (∀ j (hj : j < τs.length), τs[j].symbolicIds = ∅) → Env.WellFormed D Δ Ω → SemRvI GF D hD Δ Γ Ω rv τ_fn Ω
  boolNot : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω' : Env} {op : Operand},
    rv = .unOp .not op → EvalOp D Δ Γ Ω op (Ty.lit Literal.Ty.bool) Ω' → τ = (Ty.lit Literal.Ty.bool) →
    SemOpI GF D Δ Γ Ω op (Ty.lit Literal.Ty.bool) Ω' → Env.WellFormed D Δ Ω → SemRvI GF D hD Δ Γ Ω rv τ Ω'
  binOpArith : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω₂ : Env} {op₁ op₂ : Operand} {Ω₁ : Env} {«⊙_arith» : ArithOp} {τ_int : IntTy},
    rv = .binOp (.arith «⊙_arith») op₁ op₂ → EvalOp D Δ Γ Ω op₁ (Ty.lit (Literal.Ty.int τ_int)) Ω₁ → EvalOp D Δ Γ Ω₁ op₂ (Ty.lit (Literal.Ty.int τ_int)) Ω₂ → τ = (Ty.lit (Literal.Ty.int τ_int)) →
    SemOpI GF D Δ Γ Ω op₁ (Ty.lit (Literal.Ty.int τ_int)) Ω₁ → SemOpI GF D Δ Γ Ω₁ op₂ (Ty.lit (Literal.Ty.int τ_int)) Ω₂ → Env.WellFormed D Δ Ω → SemRvI GF D hD Δ Γ Ω rv τ Ω₂
  binOpCmp : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω₂ : Env} {op₁ op₂ : Operand} {Ω₁ : Env} {«⊙_cmp» : CmpOp} {τ_int : IntTy},
    rv = .binOp (.cmp «⊙_cmp») op₁ op₂ → EvalOp D Δ Γ Ω op₁ (Ty.lit (Literal.Ty.int τ_int)) Ω₁ → EvalOp D Δ Γ Ω₁ op₂ (Ty.lit (Literal.Ty.int τ_int)) Ω₂ → τ = (Ty.lit Literal.Ty.bool) →
    SemOpI GF D Δ Γ Ω op₁ (Ty.lit (Literal.Ty.int τ_int)) Ω₁ → SemOpI GF D Δ Γ Ω₁ op₂ (Ty.lit (Literal.Ty.int τ_int)) Ω₂ → Env.WellFormed D Δ Ω → SemRvI GF D hD Δ Γ Ω rv τ Ω₂
  binOpBoolCmp : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω₂ : Env} {op₁ op₂ : Operand} {Ω₁ : Env} {«⊙_cmp» : CmpOp},
    rv = .binOp (.cmp «⊙_cmp») op₁ op₂ → EvalOp D Δ Γ Ω op₁ (Ty.lit Literal.Ty.bool) Ω₁ → EvalOp D Δ Γ Ω₁ op₂ (Ty.lit Literal.Ty.bool) Ω₂ → τ = (Ty.lit Literal.Ty.bool) →
    SemOpI GF D Δ Γ Ω op₁ (Ty.lit Literal.Ty.bool) Ω₁ → SemOpI GF D Δ Γ Ω₁ op₂ (Ty.lit Literal.Ty.bool) Ω₂ → Env.WellFormed D Δ Ω → SemRvI GF D hD Δ Γ Ω rv τ Ω₂
  intNot : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω' : Env} {op : Operand} {τ_int : IntTy},
    rv = .unOp .not op → EvalOp D Δ Γ Ω op (Ty.lit (Literal.Ty.int τ_int)) Ω' → τ = (Ty.lit (Literal.Ty.int τ_int)) →
    SemOpI GF D Δ Γ Ω op (Ty.lit (Literal.Ty.int τ_int)) Ω' → Env.WellFormed D Δ Ω → SemRvI GF D hD Δ Γ Ω rv τ Ω'
  intNeg : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω' : Env} {op : Operand} {τ_int : IntTy},
    rv = .unOp .neg op → EvalOp D Δ Γ Ω op (Ty.lit (Literal.Ty.int τ_int)) Ω' → τ_int.signed = true → τ = (Ty.lit (Literal.Ty.int τ_int)) →
    SemOpI GF D Δ Γ Ω op (Ty.lit (Literal.Ty.int τ_int)) Ω' → Env.WellFormed D Δ Ω → SemRvI GF D hD Δ Γ Ω rv τ Ω'
  binOpBit : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω₂ : Env} {op₁ op₂ : Operand} {Ω₁ : Env} {«⊙_bit» : BitOp} {τ_int : IntTy},
    rv = .binOp (.bit «⊙_bit») op₁ op₂ → EvalOp D Δ Γ Ω op₁ (Ty.lit (Literal.Ty.int τ_int)) Ω₁ → EvalOp D Δ Γ Ω₁ op₂ (Ty.lit (Literal.Ty.int τ_int)) Ω₂ → τ = (Ty.lit (Literal.Ty.int τ_int)) →
    SemOpI GF D Δ Γ Ω op₁ (Ty.lit (Literal.Ty.int τ_int)) Ω₁ → SemOpI GF D Δ Γ Ω₁ op₂ (Ty.lit (Literal.Ty.int τ_int)) Ω₂ → Env.WellFormed D Δ Ω → SemRvI GF D hD Δ Γ Ω rv τ Ω₂
  binOpBoolBit : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω₂ : Env} {op₁ op₂ : Operand} {Ω₁ : Env} {«⊙_bit» : BitOp},
    rv = .binOp (.bit «⊙_bit») op₁ op₂ → EvalOp D Δ Γ Ω op₁ (Ty.lit Literal.Ty.bool) Ω₁ → EvalOp D Δ Γ Ω₁ op₂ (Ty.lit Literal.Ty.bool) Ω₂ → τ = (Ty.lit Literal.Ty.bool) →
    SemOpI GF D Δ Γ Ω op₁ (Ty.lit Literal.Ty.bool) Ω₁ → SemOpI GF D Δ Γ Ω₁ op₂ (Ty.lit Literal.Ty.bool) Ω₂ → Env.WellFormed D Δ Ω → SemRvI GF D hD Δ Γ Ω rv τ Ω₂
  binOpShift : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω₂ : Env} {op₁ op₂ : Operand} {Ω₁ : Env} {«⊙_shift» : ShiftOp} {τ_int τ'_int : IntTy},
    rv = .binOp (.shift «⊙_shift») op₁ op₂ → EvalOp D Δ Γ Ω op₁ (Ty.lit (Literal.Ty.int τ_int)) Ω₁ → EvalOp D Δ Γ Ω₁ op₂ (Ty.lit (Literal.Ty.int τ'_int)) Ω₂ → τ = (Ty.lit (Literal.Ty.int τ_int)) →
    SemOpI GF D Δ Γ Ω op₁ (Ty.lit (Literal.Ty.int τ_int)) Ω₁ → SemOpI GF D Δ Γ Ω₁ op₂ (Ty.lit (Literal.Ty.int τ'_int)) Ω₂ → Env.WellFormed D Δ Ω → SemRvI GF D hD Δ Γ Ω rv τ Ω₂
  intCast : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω' : Env} {op : Operand} {τ_int τ'_int : IntTy},
    rv = .cast op τ_int → EvalOp D Δ Γ Ω op (Ty.lit (Literal.Ty.int τ'_int)) Ω' → τ = (Ty.lit (Literal.Ty.int τ_int)) →
    SemOpI GF D Δ Γ Ω op (Ty.lit (Literal.Ty.int τ'_int)) Ω' → Env.WellFormed D Δ Ω → SemRvI GF D hD Δ Γ Ω rv τ Ω'
  boolCast : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω' : Env} {op : Operand} {τ_int : IntTy},
    rv = .cast op τ_int → EvalOp D Δ Γ Ω op (Ty.lit Literal.Ty.bool) Ω' → τ = (Ty.lit (Literal.Ty.int τ_int)) →
    SemOpI GF D Δ Γ Ω op (Ty.lit Literal.Ty.bool) Ω' → Env.WellFormed D Δ Ω → SemRvI GF D hD Δ Γ Ω rv τ Ω'
  new : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ_rv : Ty} {Ω' : Env} {op : Operand} {τ : Ty},
    rv = .new op → EvalOp D Δ Γ Ω op τ Ω' → τ_rv = .box τ → SemOpI GF D Δ Γ Ω op τ Ω' → Env.WellFormed D Δ Ω → SemRvI GF D hD Δ Γ Ω rv τ_rv Ω'

end RvRecord

section ReorgRecord

variable (GF : BundledGFunctors) [PLHeapGS GF] [WpGS GF] (D : DeclCtx) [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]

/-- `Reorg`, one field per rule. -/
structure ReorgLawsI (hD : D.WellFormed) : Prop where
  refl : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}, SemReorgI GF D Δ Γ Ω Γ Ω
  trans : ∀ {Δ : TyVarCtx} {Γ Γ₁ Γ' : LftCtx} {Ω Ω₁ Ω' : Env},
    Reorg D Δ Γ Ω Γ₁ Ω₁ → Reorg D Δ Γ₁ Ω₁ Γ' Ω' → SemReorgI GF D Δ Γ Ω Γ₁ Ω₁ → SemReorgI GF D Δ Γ₁ Ω₁ Γ' Ω' → SemReorgI GF D Δ Γ Ω Γ' Ω'
  endLifetimes : ∀ {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env} {Α : Finset Lifetime},
    NoOutliveFrozen Γ Α → Env.Endable D Δ (kill Γ Α) Ω → Env.EndLifetimes D (kill Γ Α) Ω Ω' →
    Γ' = kill Γ Α → Env.WellFormed D Δ Ω → SemReorgI GF D Δ Γ Ω Γ' Ω'
  equiv : ∀ {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env}, LftCtx.Le Γ Γ' → LftCtx.Le Γ' Γ → SemReorgI GF D Δ Γ Ω Γ' Ω
  freshLifetime : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {α : Lifetime}, α ∉ Γ → SemReorgI GF D Δ Γ Ω (Γ.addLive α) Ω
  addConstraint : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {α β : Lifetime}, (hα : LftLive Γ α) → (hβ : LftLive Γ β) →
    SemReorgI GF D Δ Γ Ω (Γ.addConstraint ⟨α, β⟩) Ω
  collapseLifetimes : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {σ : Lifetime → Lifetime} {α β : Lifetime},
    σ α = β → LftEq Γ (some α) (some β) → α ∉ Γ.frozen → (∀ α' ≠ α, σ α' = α') →
    SemReorgI GF D Δ Γ Ω (LftCtx.substLifetimes σ Γ) (Env.substLifetimes σ Ω)
  eliminateLifetime : ∀ {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env} {α : Lifetime},
    α ∉ Γ.frozen → α ∉ Ω.lifetimes → Γ' = Γ.remove α →
    (∀ β γ : Lifetime, β ≠ α → γ ≠ α → LftLe Γ (some β) (some γ) → LftLe Γ' (some β) (some γ)) →
    SemReorgI GF D Δ Γ Ω Γ' Ω
  substLifetimes : ∀ {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env} {σ : Lifetime → Lifetime},
    Function.Injective σ → (∀ α ∈ Γ.frozen, σ α = α) → LftCtx.substLifetimes σ Γ = Γ' →
    Env.substLifetimes σ Ω = Ω' → SemReorgI GF D Δ Γ Ω Γ' Ω'
  subtype : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}, Env.Subtype D Δ Γ Ω Ω' → Env.ValidLifetimes Γ Ω' →
    Env.WellFormed D Δ Ω → SemReorgI GF D Δ Γ Ω Γ Ω'
  fold : ∀ {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env} {p : Place} {π : Path} {τ τ' : Ty}
    {γs : List Lifetime},
    Env.PlaceProj Γ Ω p .mut τ π → Fold D Δ Γ γs τ τ' →
    γs.toFinset ⊆ Γ.live → γs.toFinset ∩ Γ.frozen = ∅ →
    (∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.shorter ∉ γs.toFinset ∧ c.longer ∉ γs.toFinset) →
    (γs ≠ [] → Env.Endable D Δ Γ Ω) →
    Env.Write Ω π τ' Ω' → Γ' = kill Γ γs.toFinset → Env.ValidLifetimes Γ' Ω' →
    Env.WellFormed D Δ Ω → SemReorgI GF D Δ Γ Ω Γ' Ω'
  unfold : ∀ {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env} {p : Place} {π : Path} {T : String}
    {αs : List (Option Lifetime)} {τs : List Ty} {T_d : TypeDecl} {γs : List Lifetime},
    Env.PlaceProj Γ Ω p .mut (.adt T (αs.map LftVar.ofOpt) τs) π →
    D.HasTypeDecl T T_d → T_d.constructors.length = 1 →
    Fresh (T_d.ctorExists 0).length γs Γ.lifetimes →
    Γ' = Γ.extend γs [] →
    Env.Write Ω π (.cons T 0 τs (T_d.fieldTypesExists 0 αs τs (γs.map some))) Ω' →
    Env.WellFormed D Δ Ω → SemReorgI GF D Δ Γ Ω Γ' Ω'
  forgetMutBorrow : ∀ {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env} {p : Place} {π : Path} {β : Lifetime}
    {τ_p τ_c : Ty} {n : Nat} {Pis : List PathElems} {γss : List (List Lifetime)}
    {τs υs υs' : List Ty} {H : Finset Lifetime},
    Env.PlaceProj Γ Ω p .mut (.mutBorrow (some β) τ_p τ_c) π →
    (hlenPi : Pis.length = γss.length) → (hlenγ : γss.length = n) →
    (hlenτ : τs.length = n + 1) → (hlenυ : υs.length = n) → (hlenυ' : υs'.length = n) →
    τs[0] = τ_c → H = γss.flatten.toFinset →
    (∀ k (hk : k < n),
      NoBorrowLoanPath τs[k] Pis[k] ∧
      Ty.Read τs[k] Pis[k] υs[k] ∧
      Fold D Δ (Γ.killOpt (some β)) γss[k] υs[k] υs'[k] ∧
      Ty.Write τs[k] Pis[k] υs'[k] τs[k + 1]) →
    γss.flatten.Nodup → H ⊆ Γ.live → H ∩ Γ.frozen = ∅ → β ∉ H →
    (∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.shorter ∉ H ∧ c.longer ∉ H) →
    H ∩ (τs[n].lifetimes ∪ τ_p.lifetimes) = ∅ →
    (H ≠ ∅ → Env.Endable D Δ Γ Ω) →
    Subtype D Δ (Γ.killOpt (some β)) ∅ τs[n] τ_p →
    Forgettable D Δ (Γ.extendConstraints (H.image (fun γ => (⟨β, γ⟩ : LftConstraint)))) ∅ true τ_c →
    Env.Write Ω π (.bot (.mutBorrow (some β) τ_p τ_c)) Ω' →
    Γ' = kill Γ H → Env.ValidLifetimes Γ' Ω' →
    Env.WellFormed D Δ Ω → SemReorgI GF D Δ Γ Ω Γ' Ω'
  freshSymbolic : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env} {s : SymbolicId} {p : Place} {π : Path}
    {τ_lit : Literal.Ty}, s ∉ Ω.symbolicIds → Env.PlaceProj Γ Ω p .mut (.lit τ_lit) π →
    Env.Write Ω π (.symbolic s τ_lit) Ω' → Env.WellFormed D Δ Ω → SemReorgI GF D Δ Γ Ω Γ Ω'
  addIfThenElseTrue : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env} {s : SymbolicId} {p p' : Place}
    {π π' : Path} {τ τ' : Ty},
    Env.PlaceProj Γ Ω p .immut (.symbolic s (.val (.bool true))) π → Env.PlaceProj Γ Ω p' .mut τ π' →
    Compat D τ τ' → τ'.ValidLifetimes Γ → τ'.WellFormed D Δ → Env.Write Ω π' (.ifThenElse s τ τ') Ω' →
    SemReorgI GF D Δ Γ Ω Γ Ω'
  addIfThenElseFalse : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env} {s : SymbolicId} {p p' : Place}
    {π π' : Path} {τ τ' : Ty},
    Env.PlaceProj Γ Ω p .immut (.symbolic s (.val (.bool false))) π → Env.PlaceProj Γ Ω p' .mut τ π' →
    Compat D τ τ' → τ'.ValidLifetimes Γ → τ'.WellFormed D Δ → Env.Write Ω π' (.ifThenElse s τ' τ) Ω' →
    SemReorgI GF D Δ Γ Ω Γ Ω'

end ReorgRecord

section StmtRecord

variable (GF : BundledGFunctors) [PLHeapGS GF] [WpGS GF] (D : DeclCtx) [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI] (hD : D.WellFormed)

/-- `EvalStmt` and `EvalBlock`, one field per rule. -/
structure StmtLawsI : Prop where
  abort : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome},
    s = .abort → Out = ∅ → SemSI GF D hD Δ Γ Ω s Out
  nop : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome},
    s = .nop → Out = {.state .unit Γ Ω} → SemSI GF D hD Δ Γ Ω s Out
  «return» : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome},
    s = .return → Out = {.state .«return» Γ Ω} → SemSI GF D hD Δ Γ Ω s Out
  «break» : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {n : Nat},
    s = .break n → Out = {.state (.break n) Γ Ω} → SemSI GF D hD Δ Γ Ω s Out
  «continue» : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {n : Nat},
    s = .continue n → Out = {.state (.continue n) Γ Ω} → SemSI GF D hD Δ Γ Ω s Out
  assign : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {p : Place}
    {rv : Rvalue} {τ_rv : Ty} {Ω₁ : Env} {τ_dest : Ty} {π_dest : Path} {Ω₂ : Env},
    s = .assign p rv → EvalRv D Δ Γ Ω rv τ_rv Ω₁ → Env.PlaceProj Γ Ω₁ p .mut τ_dest π_dest →
    Forgettable D Δ Γ ∅ false τ_dest → Compat D τ_rv τ_dest → Env.Write Ω₁ π_dest τ_rv Ω₂ →
    Out = {.state .unit Γ Ω₂} → SemRvI GF D hD Δ Γ Ω rv τ_rv Ω₁ → SemSI GF D hD Δ Γ Ω s Out
  free : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {p : Place} {τ : Ty}
    {π : Path} {τ_b : Ty} {Ω' : Env},
    s = .free p → Env.PlaceProj Γ Ω p .mut (.box τ) π → Forgettable D Δ Γ ∅ false τ → Compat D τ_b (.box τ) →
    Env.Write Ω π (.bot τ_b) Ω' → Out = {.state .unit Γ Ω'} → Env.WellFormed D Δ Ω → SemSI GF D hD Δ Γ Ω s Out
  switch : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {p : Place}
    {π : Path} {τ_lit : Ty} {branches : PartialMap Literal.Val Block} {b_other : Option Block}
    {Outs : (lit : Literal.Val) → lit ∈ branches → Set Outcome} {Out_other : Set Outcome},
    s = .switch p branches b_other → Env.PlaceProj Γ Ω p .immut τ_lit π → τ_lit.IsLitType →
    (b_other = none → ∀ v_lit : Literal.Val, v_lit.HasType τ_lit → v_lit ∈ branches) →
    (∀ lit (hlit : lit ∈ branches), EvalBlock D Δ Γ Ω branches[lit] (Outs lit hlit)) →
    (∀ lit (hlit : lit ∈ branches), Outs lit hlit ⊆ Out) →
    (∀ b, b_other = some b → EvalBlock D Δ Γ Ω b Out_other) → (∀ b, b_other = some b → Out_other ⊆ Out) →
    (∀ lit (hlit : lit ∈ branches), SemBI GF D hD Δ Γ Ω branches[lit] (Outs lit hlit)) →
    (∀ b, b_other = some b → SemBI GF D hD Δ Γ Ω b Out_other) → SemSI GF D hD Δ Γ Ω s Out
  matchCons : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {p : Place}
    {π : Path} {T : String} {n : Nat} {τs υs : List Ty} {branches : PartialMap Nat Block} {b_l : Block}
    {Out_l : Set Outcome},
    s = .match p branches → Env.PlaceProj Γ Ω p .immut (.cons T n τs υs) π → (hn : n ∈ branches) →
    branches[n] = b_l → EvalBlock D Δ Γ Ω b_l Out_l → Out_l ⊆ Out → SemBI GF D hD Δ Γ Ω b_l Out_l → SemSI GF D hD Δ Γ Ω s Out
  matchAdt : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {p : Place}
    {π : Path} {T : String} {τs : List Ty} {T_d : TypeDecl} {branches : PartialMap Nat Block}
    {αs : List (Option Lifetime)} {γs : Nat → List Lifetime} {Γs : Nat → LftCtx} {σs : Nat → Subst}
    {Ωs : (k : Nat) → k ∈ branches → Env}
    {Outs : (k : Nat) → k ∈ branches → Set Outcome},
    s = .match p branches → Env.PlaceProj Γ Ω p .immut (.adt T (αs.map LftVar.ofOpt) τs) π →
    D.HasTypeDecl T T_d → (∀ k ∈ branches, k < T_d.constructors.length) →
    (∀ n < T_d.constructors.length, n ∈ branches) →
    (∀ k ∈ branches, Fresh (T_d.ctorExists k).length (γs k) Γ.lifetimes) →
    (∀ k ∈ branches, Γs k = Γ.extend (γs k) []) →
    (∀ k ∈ branches, T_d.ctorExists k ≠ [] → EnvNoShared Ω π) →
    (∀ k ∈ branches, σs k = T_d.substParamsExists k αs τs ((γs k).map some)) →
    (∀ k (hk : k ∈ branches),
      Env.Write Ω π (.cons T k τs ((T_d.ctor k).types.map (Ty.subst (σs k)))) (Ωs k hk)) →
    (∀ k (hk : k ∈ branches), EvalBlock D Δ (Γs k) (Ωs k hk) branches[k] (Outs k hk)) →
    (∀ k (hk : k ∈ branches), Outs k hk ⊆ Out) →
    (∀ k (hk : k ∈ branches), SemBI GF D hD Δ (Γs k) (Ωs k hk) branches[k] (Outs k hk)) →
    Env.WellFormed D Δ Ω → SemSI GF D hD Δ Γ Ω s Out
  matchVariants : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {p : Place}
    {π : Path} {T : String} {τs : List Ty} {T_d : TypeDecl} {branches : PartialMap Nat Block}
    {V : List (Option (List Ty))} {Ωs : (k : Nat) → k ∈ branches → Env}
    {Outs : (k : Nat) → k ∈ branches → Set Outcome},
    s = .match p branches → Env.PlaceProj Γ Ω p .immut (.variants T τs V) π →
    D.HasTypeDecl T T_d → (∀ k ∈ branches, k < T_d.constructors.length) →
    (∀ n υs, Variants.lookup V n = some υs → n ∈ branches) →
    (∀ k (hk : k ∈ branches) υs, Variants.lookup V k = some υs → Env.Write Ω π (.cons T k τs υs) (Ωs k hk)) →
    (∀ k (hk : k ∈ branches) υs, Variants.lookup V k = some υs → EvalBlock D Δ Γ (Ωs k hk) branches[k] (Outs k hk)) →
    (∀ k (hk : k ∈ branches) υs, Variants.lookup V k = some υs → Outs k hk ⊆ Out) →
    (∀ k (hk : k ∈ branches) υs, Variants.lookup V k = some υs → SemBI GF D hD Δ Γ (Ωs k hk) branches[k] (Outs k hk)) →
    Env.WellFormed D Δ Ω → SemSI GF D hD Δ Γ Ω s Out
  loop : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out' : Set Outcome} {b : Block}
    {Γ_f : LftCtx} {Ω_f : Env} {Out : Set Outcome},
    s = .loop b → Γ.Le Γ_f → Env.Subtype D Δ Γ Ω Ω_f → Env.ValidLifetimes Γ_f Ω_f →
    EvalBlock D Δ Γ_f Ω_f b Out →
    (∀ r' Γ' Ω', Outcome.state r' Γ' Ω' ∈ Out →
      r' ≠ .unit ∧ (r' = .continue 0 → Γ'.Le Γ_f ∧ Env.Subtype D Δ Γ' Ω' Ω_f)) →
    Out' = {o' | ∃ o ∈ Out, o.lift = some o'} → SemBI GF D hD Δ Γ_f Ω_f b Out → Env.WellFormed D Δ Ω →
    (∀ r' Γ' Ω', Outcome.state r' Γ' Ω' ∈ Out → Env.WellFormed D Δ Ω') → SemSI GF D hD Δ Γ Ω s Out'
  call : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {p : Place}
    {f : String} {αs : List Lifetime} {τs : List Ty} {ops : List Operand} {f_d : FunDecl} {m : Nat}
    {τ_out τ_dest : Ty} {π_dest : Path} {Ω' : Env} {σ : Subst} {Ωs : List Env} {υs : List Ty},
    s = .call p f αs τs ops → D.HasFunDecl f f_d → αs.length = f_d.lifetimes.length →
    τs.length = f_d.typeVars.length → (hm : m = ops.length) → (hinputs : ops.length = f_d.inputs.length) →
    σ = f_d.substParams (αs.map some) τs → (∀ i (hi : i < αs.length), LftLive Γ αs[i]) →
    (∀ j (hj : j < τs.length), Ty.LiveLifetimes Γ τs[j]) → (∀ j (hj : j < τs.length), Ty.WellFormed D Δ τs[j]) →
    (∀ c ∈ f_d.lifetimeConstraints, LftLe Γ (σ.lftVars c.shorter) (σ.lftVars c.longer)) →
    (∀ j (hj : j < τs.length), f_d.varIsMove j = true → τs[j].Moveable D Δ) →
    (∀ j (hj : j < τs.length), f_d.varIsCopy j = true → Copyable D Δ τs[j]) →
    (∀ j (hj : j < τs.length), f_d.varIsForget j = true → Forgettable D Δ Γ ∅ false τs[j]) →
    (hΩs : Ωs.length = m + 1) → Ωs[0] = Ω → (hυs : υs.length = m) →
    (∀ k (hk : k < ops.length), EvalOp D Δ Γ Ωs[k] ops[k] υs[k] Ωs[k + 1]) →
    (∀ k (hk : k < ops.length), Subtype D Δ Γ ∅ υs[k] (Ty.subst σ f_d.inputs[k].2)) →
    τ_out = Ty.subst σ f_d.output → Env.PlaceProj Γ Ωs[m] p .mut τ_dest π_dest →
    Forgettable D Δ Γ ∅ false τ_dest → Compat D τ_out τ_dest → Env.Write Ωs[m] π_dest τ_out Ω' →
    Out = {.state .unit Γ Ω'} →
    (∀ k (hk : k < ops.length), SemOpI GF D Δ Γ Ωs[k] ops[k] υs[k] Ωs[k + 1]) → Env.WellFormed D Δ Ω → SemSI GF D hD Δ Γ Ω s Out
  callPtr : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {p : Place}
    {op_f : Operand} {ops : List Operand} {m : Nat} {τ_out τ'_out τ_dest : Ty} {π_dest : Path} {Ω' : Env}
    {n : Nat} {C : List LftVarConstraint} {C_o : List LftOptConstraint} {αs : List Lifetime}
    {τs τs' : List Ty} {Ωs : List Env} {υs : List Ty},
    s = .callPtr p op_f αs ops → (hΩs : Ωs.length = m + 1) → EvalOp D Δ Γ Ω op_f (.fnPtr n C τs τ_out) Ωs[0] →
    αs.length = n → (∀ i (hi : i < αs.length), LftLive Γ αs[i]) →
    (∀ k (hk : k < τs.length), τs'[k]? = some (τs[k].open (αs.map some))) →
    τ'_out = τ_out.open (αs.map some) →
    LftVarConstraint.open (αs.map some) 0 C = C_o.map LftOptConstraint.toVar → Γ.SatisfiesList C_o →
    (∀ k (hk : k < τs'.length), Ty.LiveLifetimes Γ τs'[k]) → Ty.LiveLifetimes Γ τ'_out →
    (hm : m = ops.length) → (hτs : ops.length = τs.length) → (hτs' : τs.length = τs'.length) →
    (hυs : υs.length = m) → (∀ k (hk : k < ops.length), EvalOp D Δ Γ Ωs[k] ops[k] υs[k] Ωs[k + 1]) →
    (∀ k (hk : k < ops.length), Subtype D Δ Γ ∅ υs[k] τs'[k]) → Env.PlaceProj Γ Ωs[m] p .mut τ_dest π_dest →
    Forgettable D Δ Γ ∅ false τ_dest → Compat D τ'_out τ_dest → Env.Write Ωs[m] π_dest τ'_out Ω' →
    Out = {.state .unit Γ Ω'} → SemOpI GF D Δ Γ Ω op_f (.fnPtr n C τs τ_out) Ωs[0] →
    (∀ k (hk : k < ops.length), SemOpI GF D Δ Γ Ωs[k] ops[k] υs[k] Ωs[k + 1]) → Env.WellFormed D Δ Ω →
    SemSI GF D hD Δ Γ Ω s Out
  switchSymbolic : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {stmt : Statement} {Out : Set Outcome} {p : Place}
    {π : Path} {s : SymbolicId} {branches : PartialMap Literal.Val Block} {b_true b_false : Block}
    {Ω_true Ω_false : Env} {Out_true Out_false : Set Outcome},
    stmt = .switch p branches none → branches.dom = {.bool true, .bool false} →
    branches[Literal.Val.bool true]? = some b_true → branches[Literal.Val.bool false]? = some b_false →
    Env.PlaceProj Γ Ω p .immut (.symbolic s .bool) π → Env.Expand s true Ω Ω_true →
    EvalBlock D Δ Γ Ω_true b_true Out_true → Env.Expand s false Ω Ω_false →
    EvalBlock D Δ Γ Ω_false b_false Out_false → Out_true ∪ Out_false ⊆ Out →
    SemBI GF D hD Δ Γ Ω_true b_true Out_true → SemBI GF D hD Δ Γ Ω_false b_false Out_false → SemSI GF D hD Δ Γ Ω stmt Out
  empty : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {b : Block} {Out : Set Outcome} {Γ' : LftCtx} {Ω' : Env},
    b = [] → Reorg D Δ Γ Ω Γ' Ω' → Out = {.state .unit Γ' Ω'} → SemReorgI GF D Δ Γ Ω Γ' Ω' → SemBI GF D hD Δ Γ Ω b Out
  seq : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {b : Block} {Out' : Set Outcome} {s : Statement}
    {b_tail : Block} {Γ' : LftCtx} {Ω' : Env} {Out : Set Outcome}
    {cont : (o : Outcome) → o ∈ Out → Set Outcome},
    b = s :: b_tail → Reorg D Δ Γ Ω Γ' Ω' → EvalStmt D Δ Γ' Ω' s Out →
    (∀ o (ho : o ∈ Out), ∀ Γ_o Ω_o, o = .state .unit Γ_o Ω_o → EvalBlock D Δ Γ_o Ω_o b_tail (cont o ho)) →
    (∀ o (ho : o ∈ Out), (∀ Γ_o Ω_o, o ≠ .state .unit Γ_o Ω_o) → cont o ho = {o}) →
    Out' = ⋃ (o) (ho : o ∈ Out), cont o ho → SemReorgI GF D Δ Γ Ω Γ' Ω' → SemSI GF D hD Δ Γ' Ω' s Out →
    Inv.OutInv (fun _ Ω => Env.WellFormed D Δ Ω) Out →
    (∀ o (ho : o ∈ Out), ∀ Γ_o Ω_o, o = .state .unit Γ_o Ω_o → SemBI GF D hD Δ Γ_o Ω_o b_tail (cont o ho)) →
    SemBI GF D hD Δ Γ Ω b Out'

/-- All the rules of BC's evaluation judgements. -/
structure LawsI : Prop where
  op : OpLawsI GF D
  rv : RvLawsI GF D hD
  reorg : ReorgLawsI GF D hD
  stmt : StmtLawsI GF D hD

end StmtRecord

section Theorems

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]

/-- A pure fact is conjoined with `∧` (graded statements). -/
theorem pure_andI {PROP : Type _} [BI PROP] {φ : Prop} {Q : PROP} (h : φ) : Q ⊢ iprop(⌜φ⌝ ∧ Q) :=
  and_intro (pure_intro h) .rfl

theorem placeProj_soundI (L : PlaceLawsI GF D) {Γ : LftCtx} {τ : Ty} {P : List Proj} {k : Capa} {τ' : Ty}
    {Pi : PathElems} (h : Ty.PlaceProj Γ τ P k τ' Pi) (hF : τ.Formed D) : SemPlaceI GF D Γ τ P k τ' Pi := by
  induction h using Ty.PlaceProj.rec with
  | base h₁ h₂ => exact L.base h₁ h₂
  | derefBox h₁ h₂ h₃ hp ih => exact L.derefBox h₁ h₂ h₃ hp (ih (by subst h₁; cases hF; assumption))
  | derefMutBorrow h₁ h₂ h₃ hp hk ih => exact L.derefMutBorrow h₁ h₂ h₃ hp hk (ih (by subst h₁; cases hF; assumption))
  | derefShrBorrow h₁ h₂ h₃ hp hk ih => exact L.derefShrBorrow h₁ h₂ h₃ hp hk (ih (by subst h₁; cases hF; assumption))
  | enterMutLoan h₁ h₂ hd hp ih => exact L.enterMutLoan h₁ h₂ hd hp (ih (by subst h₁; cases hF; assumption))
  | enterShrLoan h₁ h₂ hk hp ih => exact L.enterShrLoan h₁ h₂ hk hp (ih (by subst h₁; cases hF; assumption))
  | enterResLoan h₁ h₂ hα hk hp ih =>
    exact L.enterResLoan h₁ h₂ hα (by subst h₁; cases hF; assumption) hk hp (ih (by subst h₁; cases hF; assumption))
  | fieldTuple h₁ h₂ h₃ hi hp ih =>
    exact L.fieldTuple h₁ h₂ h₃ hi hp (ih (by subst h₁; cases hF with | tuple h => exact h _ (List.getElem_mem hi)))
  | fieldCons h₁ h₂ h₃ hf hp ih =>
    exact L.fieldCons h₁ h₂ h₃ hf hp (ih (by subst h₁; cases hF with | cons _ h => exact h _ (List.getElem_mem hf)))

theorem evalOp_soundI (L : OpLawsI GF D) {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {op : Operand} {τ : Ty} {Ω' : Env}
    (h : EvalOp D Δ Γ Ω op τ Ω') (hw : Env.WellFormed D Δ Ω) : SemOpI GF D Δ Γ Ω op τ Ω' := by
  induction h using EvalOp.rec with
  | move h₁ h₂ h₃ h₄ => exact L.move h₁ h₂ h₃ h₄ hw
  | copy h₁ h₂ h₃ => exact L.copy h₁ h₂ h₃
  | literal h₁ h₂ => exact L.literal h₁ h₂
  | literalValue h₁ h₂ => exact L.literalValue h₁ h₂
  | tuple h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ ih =>
    exact L.tuple h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ fun i hi => ih i hi (Inv.chain (I := Env.WellFormed D Δ) h₅
      (by rw [h₆]; exact hw) (fun j hj hvj => Inv.evalOp_wf PLDecls.wf (h₈ j hj) hvj) i (by omega))
  | cons h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ ih =>
    exact L.cons h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ fun i hi => ih i hi
      (Inv.chain (I := Env.WellFormed D Δ) h₁₀ (by rw [h₁₁]; exact hw)
        (fun j hj hvj => Inv.evalOp_wf PLDecls.wf (h₁₃ j hj) hvj) i (by omega))

theorem evalRv_soundI {hD : D.WellFormed} (L : RvLawsI GF D hD) (LO : OpLawsI GF D) {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω' : Env} (h : EvalRv D Δ Γ Ω rv τ Ω') (hw : Env.WellFormed D Δ Ω) :
    SemRvI GF D hD Δ Γ Ω rv τ Ω' := by
  have h2 : ∀ {op₁ τ₁ Ω₁}, EvalOp D Δ Γ Ω op₁ τ₁ Ω₁ → Env.WellFormed D Δ Ω₁ := fun h => Inv.evalOp_wf hD h hw
  induction h using EvalRv.rec with
  | op a b => exact L.op a b (evalOp_soundI LO b hw) hw
  | mutBorrow a b c d e f g h => exact L.mutBorrow a b c d e f g h hw
  | shrBorrowFresh a b c d e f g => exact L.shrBorrowFresh a b c d e f g hw
  | shrBorrowBorrow a b c d e f g => exact L.shrBorrowBorrow a b c d e f g hw
  | shrBorrowLoan a b c d e f g => exact L.shrBorrowLoan a b c d e f g hw
  | resBorrow a b c d e f g h i j => exact L.resBorrow a b c d e f g h i j hw
  | fnPtr a b c d e f g h i j k l m n o p => exact L.fnPtr a b c d e f g h i j k l m n o p hw
  | boolNot a b c => exact L.boolNot a b c (evalOp_soundI LO b hw) hw
  | binOpArith a b c d => exact L.binOpArith a b c d (evalOp_soundI LO b hw) (evalOp_soundI LO c (h2 b)) hw
  | binOpCmp a b c d => exact L.binOpCmp a b c d (evalOp_soundI LO b hw) (evalOp_soundI LO c (h2 b)) hw
  | binOpBoolCmp a b c d => exact L.binOpBoolCmp a b c d (evalOp_soundI LO b hw) (evalOp_soundI LO c (h2 b)) hw
  | intNot a b c => exact L.intNot a b c (evalOp_soundI LO b hw) hw
  | intNeg a b c d => exact L.intNeg a b c d (evalOp_soundI LO b hw) hw
  | binOpBit a b c d => exact L.binOpBit a b c d (evalOp_soundI LO b hw) (evalOp_soundI LO c (h2 b)) hw
  | binOpBoolBit a b c d => exact L.binOpBoolBit a b c d (evalOp_soundI LO b hw) (evalOp_soundI LO c (h2 b)) hw
  | binOpShift a b c d => exact L.binOpShift a b c d (evalOp_soundI LO b hw) (evalOp_soundI LO c (h2 b)) hw
  | intCast a b c => exact L.intCast a b c (evalOp_soundI LO b hw) hw
  | boolCast a b c => exact L.boolCast a b c (evalOp_soundI LO b hw) hw
  | new a b c => exact L.new a b c (evalOp_soundI LO b hw) hw

theorem reorg_soundI {hD : D.WellFormed} (L : ReorgLawsI GF D hD) {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {Γ' : LftCtx} {Ω' : Env}
    (h : Reorg D Δ Γ Ω Γ' Ω') (hw : Env.WellFormed D Δ Ω) : SemReorgI GF D Δ Γ Ω Γ' Ω' := by
  induction h using Reorg.rec with
  | refl => exact L.refl
  | trans a b iha ihb => exact L.trans a b (iha hw) (ihb (Inv.reorg_wf hD a hw))
  | endLifetimes a b c d => exact L.endLifetimes a b c d hw
  | equiv a b => exact L.equiv a b
  | freshLifetime a => exact L.freshLifetime a
  | addConstraint a b => exact L.addConstraint a b
  | collapseLifetimes a b c d => exact L.collapseLifetimes a b c d
  | eliminateLifetime a b c d => exact L.eliminateLifetime a b c d
  | substLifetimes a b c d => exact L.substLifetimes a b c d
  | subtype a b => exact L.subtype a b hw
  | fold a b c d e f g h i => exact L.fold a b c d e f g h i hw
  | unfold a b c d e f => exact L.unfold a b c d e f hw
  | forgetMutBorrow a b c d e f g h i j k l m n o p q r s t u =>
    exact L.forgetMutBorrow a b c d e f g h i j k l m n o p q r s t u hw
  | freshSymbolic a b c => exact L.freshSymbolic a b c hw
  | addIfThenElseTrue a b c d e f => exact L.addIfThenElseTrue a b c d e f
  | addIfThenElseFalse a b c d e f => exact L.addIfThenElseFalse a b c d e f

/-- A statement judged on the outcomes its derivation can justify from a well-formed environment: a trimmed
    derivation whose outcomes are well formed, with its meaning. -/
def TrimSemS (hD : D.WellFormed) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (s : Statement) (Out : Set Outcome) : Prop :=
  ∃ Out' ⊆ Out, EvalStmt D Δ Γ Ω s Out' ∧ Inv.OutInv (fun _ Ω => Env.WellFormed D Δ Ω) Out' ∧
    SemSI GF D hD Δ Γ Ω s Out'

def TrimSemB (hD : D.WellFormed) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (b : Block) (Out : Set Outcome) : Prop :=
  ∃ Out' ⊆ Out, EvalBlock D Δ Γ Ω b Out' ∧ Inv.OutInv (fun _ Ω => Env.WellFormed D Δ Ω) Out' ∧
    SemBI GF D hD Δ Γ Ω b Out'

theorem trimSemS_single {hD : D.WellFormed} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement}
    {Out : Set Outcome} {r : Result} {Γ' : LftCtx} {Ω' : Env} (h : EvalStmt D Δ Γ Ω s Out)
    (e : Out = {.state r Γ' Ω'}) (hi : Env.WellFormed D Δ Ω') (hs : SemSI GF D hD Δ Γ Ω s Out) :
    TrimSemS (GF := GF) hD Δ Γ Ω s Out :=
  ⟨Out, subset_rfl, h, e ▸ Inv.outInv_single hi, hs⟩

open Classical in
mutual
theorem evalStmt_soundI {hD : D.WellFormed} (L : LawsI GF D hD) {Δ : TyVarCtx} :
    ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome}, EvalStmt D Δ Γ Ω s Out →
      Env.WellFormed D Δ Ω → TrimSemS (GF := GF) hD Δ Γ Ω s Out
  | _, _, _, _, h@(.abort a b), _ =>
    ⟨_, subset_rfl, h, by subst b; intro _ _ _ h; exact h.elim, L.stmt.abort a b⟩
  | _, _, _, _, h@(.nop a b), hw => trimSemS_single h b hw (L.stmt.nop a b)
  | _, _, _, _, h@(.return a b), hw => trimSemS_single h b hw (L.stmt.return a b)
  | _, _, _, _, h@(.break a b), hw => trimSemS_single h b hw (L.stmt.break a b)
  | _, _, _, _, h@(.continue a b), hw => trimSemS_single h b hw (L.stmt.continue a b)
  | _, _, _, _, h@(.assign a b c d e f g), hw =>
    trimSemS_single h g ((Inv.preserves_wf hD).assign b c e f hw) (L.stmt.assign a b c d e f g (evalRv_soundI L.rv L.op b hw))
  | _, _, _, _, h@(.free a b c d e f), hw =>
    trimSemS_single h f ((Inv.preserves_wf hD).write (by simp [Ty.ValidLifetimes, Ty.allLifetimes]) b (.bot rfl d) e hw)
      (L.stmt.free a b c d e f hw)
  | Γ, Ω, _, Out, .switch (b_other := b_other) (Out_other := Out_other) e hp hlit hcov hb hsub ho hosub, hw => by
    have ih := fun lit hlit => evalBlock_soundI L (hb lit hlit) hw
    choose O hO hev hinv hsem using ih
    have iho : ∃ Oo, Oo ⊆ Out ∧ (∀ b, b_other = some b → EvalBlock D Δ Γ Ω b Oo) ∧
        Inv.OutInv (fun _ Ω => Env.WellFormed D Δ Ω) Oo ∧ (∀ b, b_other = some b → SemBI GF D hD Δ Γ Ω b Oo) := by
      cases hbo : b_other with
      | none =>
        refine ⟨∅, Set.empty_subset _, fun b h => ?_, fun _ _ _ h => ?_, fun b h => ?_⟩
        · cases h
        · simp at h
        · cases h
      | some b =>
        obtain ⟨Oo, hOo, hevo, hinvo, hsemo⟩ := evalBlock_soundI L (ho b hbo) hw
        exact ⟨Oo, hOo.trans (hosub b hbo), fun b' h => by cases h; exact hevo, hinvo,
          fun b' h => by cases h; exact hsemo⟩
    obtain ⟨Oo, hOo, hevo, hinvo, hsemo⟩ := iho
    have hsubl : ∀ lit hlit, O lit hlit ⊆ (⋃ lit, ⋃ hlit, O lit hlit) ∪ Oo := fun lit hlit =>
      Set.subset_union_of_subset_left (Set.subset_iUnion₂ (s := fun lit hlit => O lit hlit) lit hlit) _
    refine ⟨(⋃ lit, ⋃ hlit, O lit hlit) ∪ Oo, ?_, ?_, ?_, ?_⟩
    · exact Set.union_subset (Set.iUnion₂_subset fun lit hlit => (hO lit hlit).trans (hsub lit hlit)) hOo
    · exact .switch e hp hlit hcov hev hsubl hevo (fun _ _ => Set.subset_union_right)
    · intro r Γ' Ω' hm
      rcases hm with hm | hm
      · rw [Set.mem_iUnion₂] at hm
        obtain ⟨lit, hlit, hm⟩ := hm
        exact hinv lit hlit r Γ' Ω' hm
      · exact hinvo r Γ' Ω' hm
    · exact L.stmt.switch e hp hlit hcov hev hsubl hevo (fun _ _ => Set.subset_union_right) hsem hsemo
  | _, _, _, _, .matchCons e hp hn hbl hb hsub, hw => by
    obtain ⟨O, hO, hev, hinv, hsem⟩ := evalBlock_soundI L hb hw
    exact ⟨O, hO.trans hsub, .matchCons e hp hn hbl hev subset_rfl, hinv,
      L.stmt.matchCons e hp hn hbl hev subset_rfl hsem⟩
  | _, _, _, _, .matchAdt e hp hT hk hn hfr hΓ hns hσ hwr hb hsub, hw => by
    have hwk := fun k hk' =>
      (Inv.preserves_wf hD).matchAdt hp hT (hk k hk') (hfr k hk') (hns k hk') (hσ k hk' ▸ hwr k hk') hw
    have ih := fun k hk' => evalBlock_soundI L (hb k hk') (hwk k hk')
    choose O hO hev hinv hsem using ih
    have hsubk : ∀ k hk, O k hk ⊆ ⋃ k, ⋃ hk, O k hk := fun k hk => Set.subset_iUnion₂ (s := fun k hk => O k hk) k hk
    refine ⟨⋃ k, ⋃ hk, O k hk, Set.iUnion₂_subset fun k hk => (hO k hk).trans (hsub k hk), ?_, ?_, ?_⟩
    · exact .matchAdt e hp hT hk hn hfr hΓ hns hσ hwr hev hsubk
    · intro r Γ' Ω' hm
      rw [Set.mem_iUnion₂] at hm
      obtain ⟨k, hk, hm⟩ := hm
      exact hinv k hk r Γ' Ω' hm
    · exact L.stmt.matchAdt e hp hT hk hn hfr hΓ hns hσ hwr hev hsubk hsem hw
  | Γ, _, _, _, .matchVariants (V := V) (branches := branches) (Ωs := Ωs) (Outs := Outs)
      e hp hT hk hcov hwr hb hsub, hw => by
    have ih : ∀ k (hk' : k ∈ branches), ∃ O : Set Outcome,
        (∀ υs, Variants.lookup V k = some υs →
          O ⊆ Outs k hk' ∧ EvalBlock D Δ Γ (Ωs k hk') branches[k] O ∧
          Inv.OutInv (fun _ Ω => Env.WellFormed D Δ Ω) O ∧ SemBI GF D hD Δ Γ (Ωs k hk') branches[k] O) ∧
        (Variants.lookup V k = none → O = ∅) := by
      intro k hk'
      cases hlu : Variants.lookup V k with
      | none => exact ⟨∅, fun _ h => by simp at h, fun _ => rfl⟩
      | some υs =>
        have hwk := (Inv.preserves_wf hD).matchVariants hp hT (hk k hk') hlu (hwr k hk' υs hlu) hw
        obtain ⟨O, hO, hev, hinv, hsem⟩ := evalBlock_soundI L (hb k hk' υs hlu) hwk
        exact ⟨O, fun _ _ => ⟨hO, hev, hinv, hsem⟩, fun h => by simp at h⟩
    choose O hO using ih
    have hsubk : ∀ k hk' υs, Variants.lookup V k = some υs → O k hk' ⊆ ⋃ k, ⋃ hk', O k hk' :=
      fun k hk' _ _ => Set.subset_iUnion₂ (s := fun k hk' => O k hk') k hk'
    refine ⟨⋃ k, ⋃ hk', O k hk', ?_, ?_, ?_, ?_⟩
    · refine Set.iUnion₂_subset fun k hk' => ?_
      cases hlu : Variants.lookup V k with
      | none => rw [(hO k hk').2 hlu]; exact Set.empty_subset _
      | some υs => exact ((hO k hk').1 υs hlu).1.trans (hsub k hk' υs hlu)
    · exact .matchVariants e hp hT hk hcov hwr (fun k hk' υs hlu => ((hO k hk').1 υs hlu).2.1) hsubk
    · intro r Γ' Ω' hm
      rw [Set.mem_iUnion₂] at hm
      obtain ⟨k, hk', hm⟩ := hm
      cases hlu : Variants.lookup V k with
      | none => rw [(hO k hk').2 hlu] at hm; exact hm.elim
      | some υs => exact ((hO k hk').1 υs hlu).2.2.1 r Γ' Ω' hm
    · exact L.stmt.matchVariants e hp hT hk hcov hwr
        (fun k hk' υs hlu => ((hO k hk').1 υs hlu).2.1) hsubk
        (fun k hk' υs hlu => ((hO k hk').1 υs hlu).2.2.2) hw
  | _, _, _, _, .loop e hle hsub hv hb hout e', hw => by
    subst e'
    obtain ⟨O, hO, hev, hinv, hsem⟩ := evalBlock_soundI L hb ((Inv.preserves_wf hD).loop hle hsub hv hw)
    have hout' : ∀ r' Γ' Ω', Outcome.state r' Γ' Ω' ∈ O → _ := fun r' Γ' Ω' ho => hout r' Γ' Ω' (hO ho)
    refine ⟨{o' | ∃ o ∈ O, o.lift = some o'}, fun o' ⟨o, ho, hl⟩ => ⟨o, hO ho, hl⟩, ?_, ?_, ?_⟩
    · exact .loop e hle hsub hv hev hout' rfl
    · intro r Γ' Ω' ⟨o, ho, hl⟩
      obtain ⟨r', rfl⟩ := Inv.lift_state hl
      exact hinv r' Γ' Ω' ho
    · exact L.stmt.loop e hle hsub hv hev hout' rfl hsem hw hinv
  | _, _, _, _, h@(.call a b c d hm hi e f g h' i j k l hΩs m hυs n o q r t u v w), hw => by
    have hch := Inv.chain (I := Env.WellFormed D Δ) hΩs (by rw [m]; exact hw)
      (fun i' hi' hvi => Inv.evalOp_wf hD (n i' (by omega)) hvi)
    refine trimSemS_single h w ?_ (L.stmt.call a b c d hm hi e f g h' i j k l hΩs m hυs n o q r t u v w
      (fun k' hk => evalOp_soundI L.op (n k' hk) (hch k' (by omega))) hw)
    subst hm
    exact Inv.write_wf hD (hch _ le_rfl) r u v
  | _, _, _, _, h@(.callPtr a hΩs b c d e f g h' i j hm hτs hτs' hυs k l n o q r t), hw => by
    have hw0 := Inv.evalOp_wf hD b hw
    have hch := Inv.chain (I := Env.WellFormed D Δ) hΩs hw0
      (fun i' hi' hvi => Inv.evalOp_wf hD (k i' (by omega)) hvi)
    refine trimSemS_single h t ?_ (L.stmt.callPtr a hΩs b c d e f g h' i j hm hτs hτs' hυs k l n o q r t
      (evalOp_soundI L.op b hw) (fun k' hk => evalOp_soundI L.op (k k' hk) (hch k' (by omega))) hw)
    subst hm
    exact Inv.write_wf hD (hch _ le_rfl) n q r
  | Γ, _, _, _, .switchSymbolic e hdom ht hf hp het hbt hef hbf hsub, hw => by
    obtain ⟨Ot, hOt, hevt, hinvt, hsemt⟩ := evalBlock_soundI L hbt ((Inv.preserves_wf hD).expand (Γ := Γ) het hw)
    obtain ⟨Of, hOf, hevf, hinvf, hsemf⟩ := evalBlock_soundI L hbf ((Inv.preserves_wf hD).expand (Γ := Γ) hef hw)
    refine ⟨Ot ∪ Of, (Set.union_subset_union hOt hOf).trans hsub, ?_, ?_, ?_⟩
    · exact .switchSymbolic e hdom ht hf hp het hevt hef hevf subset_rfl
    · intro r Γ' Ω' hm
      rcases hm with hm | hm
      · exact hinvt r Γ' Ω' hm
      · exact hinvf r Γ' Ω' hm
    · exact L.stmt.switchSymbolic e hdom ht hf hp het hevt hef hevf subset_rfl hsemt hsemf

theorem evalBlock_soundI {hD : D.WellFormed} (L : LawsI GF D hD) {Δ : TyVarCtx} :
    ∀ {Γ : LftCtx} {Ω : Env} {b : Block} {Out : Set Outcome}, EvalBlock D Δ Γ Ω b Out →
      Env.WellFormed D Δ Ω → TrimSemB (GF := GF) hD Δ Γ Ω b Out
  | _, _, _, _, h@(.empty a b c), hw =>
    ⟨_, subset_rfl, h, by subst c; exact Inv.outInv_single (Inv.reorg_wf hD b hw),
      L.stmt.empty a b c (reorg_soundI L.reorg b hw)⟩
  | _, _, _, _, .seq (b_tail := b_tail) (Out := Os) (cont := cont) e hr hs hk hcont e', hw => by
    subst e'
    have hw' := Inv.reorg_wf hD hr hw
    obtain ⟨Os', hOs, hevs, hinvs, hsems⟩ := evalStmt_soundI L hs hw'
    have ih : ∀ o (ho : o ∈ Os'), ∃ O : Set Outcome,
        (∀ Γo Ωo, o = .state .unit Γo Ωo → O ⊆ cont o (hOs ho) ∧ EvalBlock D Δ Γo Ωo b_tail O ∧
          Inv.OutInv (fun _ Ω => Env.WellFormed D Δ Ω) O ∧ SemBI GF D hD Δ Γo Ωo b_tail O) ∧
        ((∀ Γo Ωo, o ≠ .state .unit Γo Ωo) → O = {o}) := by
      intro o ho
      by_cases hu : ∃ Γo Ωo, o = .state .unit Γo Ωo
      · obtain ⟨Γo, Ωo, rfl⟩ := hu
        obtain ⟨O, hO, hev, hinv, hsem⟩ := evalBlock_soundI L (hk _ (hOs ho) Γo Ωo rfl) (hinvs _ _ _ ho)
        refine ⟨O, fun Γ' Ω' e => ?_, fun hne => absurd rfl (hne Γo Ωo)⟩
        cases e
        exact ⟨hO, hev, hinv, hsem⟩
      · simp only [not_exists] at hu
        exact ⟨{o}, fun Γo Ωo e => absurd e (hu Γo Ωo), fun _ => rfl⟩
    choose cont' hcont' using ih
    refine ⟨⋃ o, ⋃ ho, cont' o ho, ?_, ?_, ?_, ?_⟩
    · refine Set.iUnion₂_subset fun o ho => ?_
      refine subset_trans ?_ (Set.subset_iUnion₂ (s := fun o ho => cont o ho) o (hOs ho))
      by_cases hu : ∃ Γo Ωo, o = .state .unit Γo Ωo
      · obtain ⟨Γo, Ωo, e⟩ := hu
        exact ((hcont' o ho).1 Γo Ωo e).1
      · simp only [not_exists] at hu
        rw [(hcont' o ho).2 hu, hcont o (hOs ho) hu]
    · exact .seq e hr hevs (fun o ho Γo Ωo eo => ((hcont' o ho).1 Γo Ωo eo).2.1)
        (fun o ho hne => (hcont' o ho).2 hne) rfl
    · intro r Γ' Ω' hm
      rw [Set.mem_iUnion₂] at hm
      obtain ⟨o, ho, hm⟩ := hm
      by_cases hu : ∃ Γo Ωo, o = .state .unit Γo Ωo
      · obtain ⟨Γo, Ωo, eo⟩ := hu
        exact ((hcont' o ho).1 Γo Ωo eo).2.2.1 r Γ' Ω' hm
      · simp only [not_exists] at hu
        rw [(hcont' o ho).2 hu, Set.mem_singleton_iff] at hm
        subst hm
        exact hinvs _ _ _ ho
    · exact L.stmt.seq e hr hevs (fun o ho Γo Ωo eo => ((hcont' o ho).1 Γo Ωo eo).2.1)
        (fun o ho hne => (hcont' o ho).2 hne) rfl (reorg_soundI L.reorg hr hw) hsems hinvs
        (fun o ho Γo Ωo eo => ((hcont' o ho).1 Γo Ωo eo).2.2.2)
end

end Theorems

section Contracts

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]

instance {f_d : FunDecl} {hc : LftOk f_d} : Persistent (fnSpecI GF D f_d hc) := by
  unfold fnSpecI
  infer_instance

instance (hD : D.WellFormed) : Persistent (ContractsI GF D hD) := by
  unfold ContractsI
  infer_instance

theorem wpB_monoI {b : Block} {Φ Ψ : Result → IProp GF} (h : ∀ r, Φ r ⊢ Ψ r) : wpB D b Φ ⊢ wpB D b Ψ := by
  iintro H
  iapply PL.Logic.wpB_wand $$ H
  iintro %r Hr
  iapply (h r)
  iexact Hr

theorem frameLaid_mono {σ : Subst} {E : PL.Env} {Ω Ω' : Env}
    (h : ∀ x τ', (x, τ') ∈ Ω'.bindings → ∃ τ, (x, τ) ∈ Ω.bindings ∧ τ'.shape = τ.shape) :
    frameLaid (GF := GF) D σ E Ω ⊢ frameLaid D σ E Ω' := by
  unfold frameLaid
  iintro #Hl
  imodintro
  iintro %x %τ' %hm
  obtain ⟨τ, hτ, hs⟩ := h x τ' hm
  have e : FromBC.layoutOf (τ'.subst σ) = FromBC.layoutOf (τ.subst σ) := by
    simp only [FromBC.layoutOf, Ty.shape_subst, hs]
  rw [e]
  iapply Hl $$ %x %τ %hτ

/-- A frame stays a frame for an environment whose variables have types of the same shapes. -/
theorem plFrame_mono {σ : Subst} {E : PL.Env} {Ω Ω' : Env}
    (h : ∀ x τ', (x, τ') ∈ Ω'.bindings → ∃ τ, (x, τ) ∈ Ω.bindings ∧ τ'.shape = τ.shape) :
    plFrame (GF := GF) D σ E Ω ⊢ plFrame D σ E Ω' := by
  unfold plFrame
  iintro ⟨Hc, %hn, #Hl⟩
  iframe Hc
  isplitr
  · ipureintro
    intro x τ' hm
    obtain ⟨τ, hτ, -⟩ := h x τ' hm
    exact hn x τ hτ
  · iapply (frameLaid_mono h) $$ Hl

theorem postI_mono {E : PL.Env} {F : Iface} {ι : Interp CAtom} {J : tProp GF CI} {Out Out' : Set Outcome}
    (h : Out ⊆ Out') (res : Result) : postI GF D σ E F ι J Out res ⊢ postI GF D σ E F ι J Out' res := by
  unfold postI
  iintro ⟨%Γ', %Ω', %ι', %⟨hm, hk, hv⟩, H⟩
  iexists Γ', Ω', ι'
  isplitr
  · ipureintro; exact ⟨h hm, hk, hv⟩
  · iexact H

theorem postI_intro {E : PL.Env} {F : Iface} {ι ι' : Interp CAtom} {J : tProp GF CI} {Out : Set Outcome}
    {res : Result} {Γ : LftCtx} {Ω : Env} (hm : Outcome.state res Γ Ω ∈ Out) (hk : F.Keeps ι ι') (hv : EnvOk D Γ Ω) :
    plFrame D σ E Ω ∗ ClG ι' F Γ iprop(envOwnI GF D (envLoc E) ι' Ω ∗ J) ⊢ postI GF D σ E F ι J Out res := by
  unfold postI
  iintro H
  iexists Γ, Ω, ι'
  isplitr
  · ipureintro; exact ⟨hm, hk, hv⟩
  · iexact H

theorem postI_keeps {E : PL.Env} {F : Iface} {ι ι₁ : Interp CAtom} {J : tProp GF CI} {Out Out' : Set Outcome}
    (hk : F.Keeps ι ι₁) (h : Out ⊆ Out') (res : Result) :
    postI GF D σ E F ι₁ J Out res ⊢ postI GF D σ E F ι J Out' res := by
  unfold postI
  iintro ⟨%Γ', %Ω', %ι', %⟨hm, hk', hv⟩, H⟩
  iexists Γ', Ω', ι'
  isplitr
  · ipureintro; exact ⟨h hm, hk.trans hk', hv⟩
  · iexact H

theorem contractI_apply (hD : D.WellFormed) {f : String} {f_d : FunDecl} (hf : D.HasFunDecl f f_d) {σ : Subst}
    {ι : Interp CAtom} {E_f : PL.Env} {F : Iface} {J : tProp GF CI}
    (hA : AgreeI D f_d.tyVarCtx ι σ F) (hJ : Adm F J) (hok : EnvOk D (f_d.lftCtx (hD.funDecl hf).validLftCtx) f_d.env) :
    ContractsI GF D hD ∗ plFrame D σ E_f f_d.env ∗
        ClG ι F (f_d.lftCtx (hD.funDecl hf).validLftCtx) iprop(envOwnI GF D (envLoc E_f) ι f_d.env ∗ J) ⊢
      wpB D (Block.subst σ f_d.body) (postI GF D σ E_f F ι J (retOutB D f_d (hD.funDecl hf).validLftCtx)) := by
  unfold ContractsI fnSpecI
  iintro ⟨HC, HF, Hcl⟩
  ispecialize HC $$ %f %f_d %hf
  iapply HC $$ %σ %ι %E_f %F %J %⟨hA, hJ, hok⟩ HF Hcl

/-- A function that borrow-checks meets its contract, under the contracts one step later. -/
theorem fun_soundI {hD : D.WellFormed} (L : LawsI GF D hD) {f_d : FunDecl} {hwf : f_d.WellFormed D}
    (h : f_d.BorrowChecks D hwf) : ▷ ContractsI GF D hD ⊢ fnSpecI GF D f_d hwf.validLftCtx := by
  obtain ⟨Out₀, hb₀, hret₀⟩ := h
  obtain ⟨Out, hsub, hb, hnm⟩ := Inv.evalBlock_names hb₀
  have hret : ∀ o ∈ Out, o ∈ retOutB D f_d hwf.validLftCtx := fun o ho => by
    obtain ⟨Γ', Ω', rfl, h₁, h₂, h₃⟩ := hret₀ o (hsub ho)
    exact ⟨Γ', Ω', rfl, h₁, h₂, h₃, hnm _ _ _ ho⟩
  unfold fnSpecI
  iintro #HC
  iintro !> %σ %ι %E %F %J %⟨hA, hJ, hok⟩ HF HCl
  obtain ⟨Out', hsub', -, -, hsem⟩ := evalBlock_soundI L hb (Inv.fnEnv_wf hwf)
  iapply wpB_monoI fun r => postI_mono (fun o ho => hret o (hsub' ho)) r
  iapply (hsem E σ ι F J hA hJ (hok.inv (Inv.fnEnv_wf hwf)))
  isplitr
  · iexact HC
  · iframe

/-- The contracts hold for a program whose functions borrow-check: Löb induction. -/
theorem contracts_soundI (hD : D.WellFormed) (L : LawsI GF D hD)
    (hB : ∀ f f_d (hf : D.HasFunDecl f f_d), f_d.BorrowChecks D (hD.funDecl hf)) : ⊢ ContractsI GF D hD := by
  have hstep : ▷ ContractsI GF D hD ⊢ ContractsI GF D hD := by
    unfold ContractsI
    exact forall_intro fun f => forall_intro fun f_d => forall_intro fun hf => fun_soundI L (hB f f_d hf)
  iapply loeb
  iintro #IH
  iapply hstep
  iexact IH

end Contracts

section Main

open BorrowCheck.PL.Logic
open Iris.Algebra Std

/-- The registry's instances on `GF`. -/
structure Registry (GF : BundledGFunctors) [PLHeapGS GF] (D : DeclCtx) [PLDecls D] where
  [tok : IslandsTok GF CI]
  [tok0 : IslandsIdxTok0 GF CI]
  [exTok : IslandsExTok GF]
  [tokBind : IslandsTokBind GF CI]
  [rdIEmpty : RdIEmpty GF CI]
  [leaf : LeafI GF BCK]
  [leafVal : LeafValI GF D]
  [leafFn : LeafFnI GF D]
  [isl : IslandsG GF CI interpI]
  [idx : IslandsIdxTok GF CI interpI]
  [own : IslandsO GF CI interpI]
  [openTriv : IslandsOpenTriv GF CI interpI]
  [ex : IslandsEx GF CI interpI]
  [live : IslandsSeatLive GF CI interpI]
  [fin : IslandsFin GF CI interpI]
  [ix : IslandsIdx GF CI interpI]
  [ixW : IslandsIdxW GF CI interpI]
  [ixHead : IslandsIdxHead GF CI interpI]
  [ixDead : IslandsIdxDead GF CI interpI]
  [ixA : IslandsIdxA GF CI interpI]
  [ixUA : IslandsIdxUA GF CI interpI]
  [ixLA : IslandsIdxLA GF CI interpI]

variable {GF : BundledGFunctors} {D : DeclCtx} [AdtsDecls D]

/-- The records, at the instances of `R`. -/
def LawsR [PLHeapGS GF] [WpGS GF] [PLDecls D] (R : Registry GF D) (hD : D.WellFormed) : Prop :=
  letI := R.tok; letI := R.tok0; letI := R.exTok; letI := R.tokBind; letI := R.leaf; letI := R.isl; letI := R.idx
  letI := R.own; letI := R.openTriv; letI := R.ex; LawsI GF D hD

/-- The contracts, at the instances of `R`. -/
def ContractsR [PLHeapGS GF] [WpGS GF] [PLDecls D] (R : Registry GF D) (hD : D.WellFormed) : IProp GF :=
  letI := R.tok; letI := R.tok0; letI := R.exTok; letI := R.tokBind; letI := R.leaf; letI := R.isl; letI := R.idx
  letI := R.own; letI := R.openTriv; letI := R.ex; ContractsI GF D hD

theorem contractsR_sound [PLHeapGS GF] [WpGS GF] [PLDecls D] (R : Registry GF D) (hD : D.WellFormed)
    (L : LawsR R hD) (hB : ∀ f f_d (hf : D.HasFunDecl f f_d), f_d.BorrowChecks D (hD.funDecl hf)) :
    ⊢ ContractsR R hD := by
  let _ := R.tok; let _ := R.tok0; let _ := R.exTok; let _ := R.tokBind; let _ := R.leaf; let _ := R.isl; let _ := R.idx
  let _ := R.own; let _ := R.openTriv; let _ := R.ex
  exact contracts_soundI hD L hB

/-- BC is sound, given the rules of its evaluation judgements on the new stack (`LawsR`, at every instance of
    the registry) and the start of `main` (`hMain`: the registry is allocated, and the contracts give the body of
    `main` with its postcondition): a program that borrow-checks, started at a function `f(u32) -> u32`, never
    gets stuck, and if it stops it has returned with a `u32` in its output variable. -/
theorem bc_soundI [InvGpreS GF] [GhostMapG GF (List Nat) (CellKind × Cell) CellMapF] [GhostVarG GF PL.Env]
    [GhostMapG GF Nat BC.Ty BlockMapF] (hD : D.WellFormed)
    (L : ∀ [PLHeapGS GF] [WpGS GF] [PLDecls D] (R : Registry GF D), LawsR R hD)
    (hMain : ∀ [PLHeapGS GF] [WpGS GF] [PLDecls D] {f : String} {v : UInt32} {S_e : PL.State} {b : Block},
      PL.ProgramInit D f v S_e b → stateInterp D ⟨∅, []⟩ ∗ curEnv [] ⊢
        |==> ∃ R : Registry GF D, stateInterp D S_e ∗ (ContractsR R hD -∗ wpB D b (mainPost S_e.env)))
    (hB : D.BorrowChecks) {f : String} {v : UInt32} {S_e : PL.State} {b : Block}
    (hinit : PL.ProgramInit D f v S_e b) :
    PL.Safe D (PL.Cfg.init b, S_e) ∧
      ∀ res S', PL.Steps D (PL.Cfg.init b, S_e) (⟨.fin (.res res), []⟩, S') →
        res = .return ∧ ∃ v' : UInt32, PL.EvalOp D S' (.move outPlace) (.lit (.int .u32 v'.toBitVec)) := by
  have _ : PLDecls D := ⟨hD⟩
  obtain ⟨_, hB'⟩ := hB
  refine PL.Logic.wpB_safe (GF := GF) 0 ?_
  intro _ _
  iintro
  imod PL.Logic.heap_init_empty (GF := GF) (D := D) with ⟨%inst, HS, Hcur⟩
  imod (hMain hinit) $$ [HS Hcur] with ⟨%R, HS, Hwp⟩
  · iframe
  ihave HC := contractsR_sound R hD (L R) hB'
  ispecialize Hwp $$ HC
  imodintro
  iexists inferInstance, _
  iframe HS Hwp
  iintro %res %S' HS ⟨%hres, %b, %c, %⟨hb, hc⟩, Hcur, Hpt⟩
  icases +keep PL.Logic.curEnv_agree $$ HS Hcur with %hE
  icases PL.Logic.pointsTo_readC $$ HS Hpt with %hrc
  ipureintro
  rw [envLoc_eq hb] at hrc
  refine ⟨hres, ?_⟩
  obtain ⟨bv, rfl⟩ : ∃ bv, c = .int .u32 bv := by
    cases c with
    | bool _ => rcases hc with hc | hc <;> simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at hc
    | int τ bv =>
      rcases hc with hc | hc
      · simp only [BC.Literal.Val.toType, BC.Literal.Val.ty, Ty.lit.injEq, Literal.Ty.int.injEq] at hc
        subst hc
        exact ⟨bv, rfl⟩
      · simp at hc
  exact ⟨UInt32.ofBitVec bv, .move rfl (.base rfl (hE ▸ hb) hrc.read (.base rfl rfl rfl))⟩

end Main

end BorrowCheck.BL.RulesI
