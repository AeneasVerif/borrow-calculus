module

public import BorrowCheck.BL.Typing.FieldsI
public import BorrowCheck.BL.Logic.ModelLdDead
public import BorrowCheck.BL.Typing.FnLeafI
public import BorrowCheck.BL.Typing.RuleFnPtrI
public import BorrowCheck.BL.Sem.RealI
public import BorrowCheck.BL.Typing.EntryPL
public import BorrowCheck.BL.Typing.RuleEntryI
public import BorrowCheck.BL.Typing.Invariants
public import BorrowCheck.BL.Typing.InvFormed
public import BorrowCheck.PL.Logic.Init
public import BorrowCheck.BL.Spec.SolidIn
public import BorrowCheck.BL.Typing.CallStep
public import BorrowCheck.BL.Logic.IslandsFz
public import BorrowCheck.BL.Sem.CodeLoc
public import BorrowCheck.BL.Typing.AdequacyLdInitI
public import BorrowCheck.BL.Sem.SeatLoc
public import BorrowCheck.BL.Sem.HeadCodesLoc
public import BorrowCheck.BL.Typing.AdequacyLdCodesI
public import BorrowCheck.BL.Logic.ModelLdHeadInst
public import BorrowCheck.BL.Logic.ModelLdTLNLA
public import BorrowCheck.BL.Logic.ModelLdTLNUA
public import BorrowCheck.BL.Logic.RegIEx

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! L7, adequacy: the model of the registry (L3) at the real reading (L4) closes the knot of L6. The only
    file that imports both the model and the rules. -/

set_option linter.concreteInstances false

namespace BorrowCheck.BL.AdequacyI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI BorrowCheck.BL.RulesI
open BorrowCheck.PL.Logic (PLHeapGS WpGS wp wpB curEnv stateInterp pointsTo)
open Iris Iris.BI Timed
open Islands2 (Codes IReq RegG RegExG NMap Pin ExEntry)
open Islands2.Lodger (RegLG Ct)

attribute [local instance] RawI.cellAtDecI

/-! ## The leaf at PL -/

/-- The value types of BC at PL: a literal of its type; a pointer to a declared function of its shape. -/
instance plLeafI {GF : BundledGFunctors} [PLHeapGS GF] {D : DeclCtx} [PLDecls D] :
    LeafI GF BCK (Loc := PLoc) where
  interp
    | .lit l, v => iprop(⌜∃ c : BC.Literal.Val, v = .lit c ∧ c.HasType (.lit l)⌝)
    | .fn s, v => iprop(⌜FnValI D s v⌝)
    | .item _ _, _ | .ty _ _, _ | .args _, _ => iprop(False)
  interp_fits {k v} := by
    rcases k with l | s | _ | _ | _
    · exact pure_mono fun ⟨c, hv, hc⟩ => hv ▸ fits_lit_hasType hc
    · exact pure_mono FnValI.fits
    · exact false_elim
    · exact false_elim
    · exact false_elim
  interp_persistent k _ := by
    cases k <;> exact inferInstance
  fnInterp k b v := iprop(⌜FnWitVal D k b v⌝)
  fnInterp_fits := pure_mono fun h => h.2.2
  fnInterp_persistent _ _ _ := inferInstanceAs (Persistent iprop(⌜_⌝))

/-- The function pointers of PL at the witness codes, read and made. -/
instance plLeafFnI {GF : BundledGFunctors} [PLHeapGS GF] {D : DeclCtx} [PLDecls D] :
    @RulesI.LeafFnI _ GF _ D _ plLeafI where
  read _ _ _ := pure_mono fun h => h.1
  make _ _ _ h := pure_intro h

/-! ## The ghost names and the registry -/

section Registry

variable {GF : BundledGFunctors} [PLHeapGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]

variable [RegG GF World CI] [RegLG GF CI] [RegExG GF CI]

local instance : Islands2.RegXExtra GF World CI := Islands2.regXExtraEx
local instance : IslandsExTok GF := Islands2.instIslandsExTokEx (C := CI)
local instance : IslandsTokBind GF CI := instIslandsTokBindEx

attribute [local instance] islandsIdxTok0LR

/-- The reading the registry is instantiated with, at the model's tokens and PL's leaves. -/
abbrev interpM : CI → tProp GF CI := interpI (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)

local instance : Islands2.StoreBindReq GF World CI (ii (interpM (GF := GF) (D := D))) :=
  Islands2.storeBindReq_of_exBindInterp RawI.exBindInterpI

/-- The registry of the model: the lodger's with existential-lifetime support. -/
def registryM : Registry GF D where
  tok := tokModelLR
  tok0 := islandsIdxTok0LR
  exTok := Islands2.instIslandsExTokEx (C := CI)
  tokBind := instIslandsTokBindEx
  rdIEmpty := ⟨fun _ => only_liftI⟩
  leaf := plLeafI
  leafVal := ⟨fun _ _ => .rfl⟩
  leafFn := plLeafFnI
  isl := islandsModelLR (ireqI (GF := GF)) RawI.headReqI
  idx := islandsIdxTokLR (ireqI (GF := GF)) RawI.headReqI
  own := islandsOModelLR (ireqI (GF := GF)) RawI.headReqI
  openTriv :=
    letI := islandsModelLR (ireqI (GF := GF)) RawI.headReqI
    letI := islandsExModelLR (ireqI (GF := GF)) RawI.headReqI RawI.exInterpI RawI.exBindInterpI
    RawI.islandsOpenTriv_of_ex
  ex := islandsExModelLR (ireqI (GF := GF)) RawI.headReqI RawI.exInterpI RawI.exBindInterpI
  live := islandsSeatLiveModelLR (ireqI (GF := GF)) RawI.headReqI
  fin := islandsFinModelLR (ireqI (GF := GF)) RawI.headReqI
  ix := islandsIdxModelLR (ireqI (GF := GF)) RawI.headReqI
  ixW := islandsIdxWModelLR (ireqI (GF := GF)) RawI.headReqI
  ixHead := islandsIdxHeadModelLR (ireqI (GF := GF)) RawI.headReqI
  ixDead := islandsIdxDeadModelLR (ireqI (GF := GF)) RawI.headReqI
  ixA := islandsIdxAModelLR (ireqI (GF := GF)) RawI.headReqI
  ixUA := islandsIdxUAModelLR (ireqI (GF := GF)) RawI.headReqI
  ixLA := islandsIdxLAModelLR (ireqI (GF := GF)) RawI.headReqI

theorem supp_startW : Supp startW :=
  ⟨{0}, fun a ha => ⟨fun h => ha (Finset.mem_singleton.2 h), fun b hb => hb.elim Eq.symm id⟩⟩

/-- The sealed state of the model at the start world, with the initial existential tokens and the judgement's token. -/
abbrev ClStart : IProp GF :=
  ClLR (interpM (GF := GF) (D := D)) startW iprop(
    liftI (Islands2.StackTopEx (GF := GF) (C := CI) 0 ∅ ∅ ∅ startW) ∗
    liftI (HiddenHalf (GF := GF) ∅) ∗
    liftI (IslandsExTok.DeadEx 0) ∗
    RdI (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape))

/-- The empty lodger registry at the start world, with the initial existential tokens and the judgement's token. -/
theorem clM_start :
    InitLR GF CI ∗ Islands2.InitEx GF CI startW ∗
      HiddenHalf (GF := GF) ∅ ∗
      Islands2.StackTopEx (GF := GF) (C := CI) 0 ∅ ∅ ∅ startW ∗
      IslandsExTok.DeadEx 0 ⊢
      |==> ClStart (GF := GF) (D := D) := by
  have hRd : RdILR (GF := GF) (C := CI) 0 ⊢ RdI (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) := by
    unfold RdI
    exact exists_intro (Ψ := fun n => IslandsIdxTok0.RdI (GF := GF) (C := CI) n) 0
  iintro ⟨Hlr, Hex, HH, Htop, Hd0⟩
  imod (clEx_initRdI (interp := interpM (GF := GF) (D := D)) startW supp_startW (fun _ h => h)) $$ [Hlr Hex] with Hcl
  · iframe Hlr Hex
  imodintro
  iapply (clLR_embed (interp := interpM (GF := GF) (D := D))).2
  isplitl [Htop]
  · iexact Htop
  iapply (clLR_embed (interp := interpM (GF := GF) (D := D))).2
  isplitl [HH]
  · iexact HH
  iapply (clLR_embed (interp := interpM (GF := GF) (D := D))).2
  isplitl [Hd0]
  · iexact Hd0
  iapply (clLR_mono hRd)
  iexact Hcl

end Registry

/-- Allocate the existential-lifetime ghost state at `startW` with tokens keyed directly on the allocated `RegExG`. -/
theorem regEx_alloc_start {GF : BundledGFunctors} [GhostMapG GF Atom Bool NMap]
    [GhostVarG GF (Finset Atom)] [GhostMapG GF Nat (ExEntry CI) NMap] :
    ⊢@{IProp GF} |==> ∃ (rex : RegExG GF CI),
      letI : IslandsExTok GF := Islands2.instIslandsExTokEx (C := CI)
      iprop(Islands2.InitEx GF CI startW ∗ HiddenHalf (GF := GF) ∅ ∗
        Islands2.StackTopEx (GF := GF) (C := CI) 0 ∅ ∅ ∅ startW ∗
        IslandsExTok.DeadEx 0) := by
  imod ghost_map_alloc_empty (K := Atom) (V := Bool) (H := NMap) with ⟨%γ_ex, Hex⟩
  imod (ghost_map_insert_persist (GF := GF) (K := Atom) (V := Bool) (H := NMap) (0 : Atom) true
    (Iris.Std.get?_empty 0)) $$ Hex with ⟨Hex, #Hd0⟩
  imod ghost_var_alloc (GF := GF) (∅ : Finset Atom) with ⟨%γ_H, HH⟩
  have hsplit : ghost_var (GF := GF) γ_H (DFrac.own 1) (∅ : Finset Atom) ⊢
      ghost_var γ_H (DFrac.own (1 : Qp).half) (∅ : Finset Atom) ∗
      ghost_var γ_H (DFrac.own (1 : Qp).half) (∅ : Finset Atom) := by
    have h := ghost_var_split (GF := GF) γ_H (∅ : Finset Atom) (1 : Qp).half (1 : Qp).half
    rw [Qp.half_add_half] at h
    iintro H; iapply h $$ H
  icases hsplit $$ HH with ⟨HH1, HH2⟩
  imod ghost_map_alloc_empty (K := Nat) (V := ExEntry CI) (H := NMap) with ⟨%γ_st, Hst⟩
  imod (ghost_map_insert (GF := GF) (K := Nat) (V := ExEntry CI) (H := NMap) 1 (.top 0 ∅ ∅ ∅ startW)
    (Iris.Std.get?_empty 1)) $$ Hst with ⟨Hst, Htop⟩
  imodintro
  iexists { γ_ex := γ_ex, γ_H := γ_H, γ_st := γ_st }
  unfold Islands2.InitEx Islands2.StackTopEx HiddenHalf
  iframe Hex HH1 Hst HH2 Htop Hd0

/-! ## The clock of `main` -/

/-! ## The places of `main` -/

section Places

variable {GF : BundledGFunctors} [PLHeapGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]

local notation "T" => tProp GF CI

/-- The interpretation `main` starts with: every name read as the dead atom `0`, every type variable absurd. -/
abbrev ι₀ : Interp CAtom := (Interp.ofLft fun _ => ⟨0, 0⟩).raw

theorem agreeI₀ {Δ : TyVarCtx} (hΔ : Δ.names = ∅) (hc : Δ.constraints = ∅) (σ : Subst) (F : Iface) :
    AgreeI D Δ ι₀ σ F where
  shape a ha := by simp [hΔ] at ha
  ground a ha := by simp [hΔ] at ha
  frameH _ _ _ := ((Share.droppableH_iff.1 (Sound.droppableH_absurdOf _) _ le_rfl).2).settlesLiveH
  forgetH a ha := by simp [TyVarForget, hc] at ha
  move a ha := by simp [TyVarMove, hc] at ha
  solid _ := Share.silent_absurdOf _
  copy a ha := by simp [TyVarCopy, hc] at ha
  codes _ := fun a h => absurd .var (h a)
  fin := ⟨[], fun a ha => by simp [hΔ] at ha⟩
  reads a := .inr fun h => h a .var
  codeLive _ _ h := by simp [TyArgs.codeAtoms, Interp.raw] at h
  codeProt _ _ h := by simp [TyArgs.codeAtoms, Interp.raw] at h
  copyRd a ha := by simp [TyVarCopy, hc] at ha
  forgetNames a ha := by simp [TyVarForget, hc] at ha
  readOk a ha := by simp [hΔ] at ha

theorem pt_lit {ℓ : PLoc} {c : BC.Literal.Val} :
    Mem.pt (GF := GF) ℓ (PL.Value.lit c) = pointsTo ℓ.kind ℓ.path (.lit c) := by
  show spt _ _ _ = _
  simp only [spt]

theorem cell_ownI_u32 {E : PL.Env} {x : String} {bv : BitVec IntTy.u32.width} :
    liftI (pointsTo (GF := GF) (envLoc E x).kind (envLoc E x).path (.lit (.int .u32 bv))) ⊢@{T}
      ownI (shareIn ι₀ (.lit (.int .u32))) (envLoc E x) := by
  rw [shareIn_lit]
  refine Entails.trans ?_ ownI_of_rawI
  rw [rawI]
  refine liftI_mono ?_
  unfold leafI
  refine Entails.trans ?_ (exists_intro (PL.Value.lit (.int .u32 bv)))
  rw [pt_lit]
  exact sep_emp.2.trans (sep_mono_right (pure_intro ⟨_, rfl, .inl rfl⟩))

/-- The places of `main`, from the cells of its first frame. -/
theorem main_envOwnI {E : PL.Env} {f_d : FunDecl} {x_input : String} {bv : BitVec IntTy.u32.width}
    (hin : f_d.inputs = [(x_input, .lit (.int .u32))]) (hout : f_d.output = .lit (.int .u32))
    (hwfl : ∀ q ∈ f_d.locals, q.2.WellFormed D .empty) (hwfo : (Ty.lit (.int .u32)).WellFormed D .empty) :
    liftI ([∗list] q ∈ (outVar, PL.Value.bot (.lit (.int .u32))) :: (x_input, .lit (.int .u32 bv)) ::
        f_d.locals.map (fun p => (p.1, PL.Value.bot p.2)),
      pointsTo (GF := GF) (envLoc E q.1).kind (envLoc E q.1).path q.2) ⊢@{T}
      envOwnI GF D (envLoc E) ι₀ f_d.env := by
  have hcv : ([∗list] q ∈ (outVar, PL.Value.bot (.lit (.int .u32))) :: (x_input, .lit (.int .u32 bv)) ::
        f_d.locals.map (fun p => (p.1, PL.Value.bot p.2)),
      pointsTo (GF := GF) (envLoc E q.1).kind (envLoc E q.1).path q.2) ⊣⊢
      iprop(pointsTo (envLoc E outVar).kind (envLoc E outVar).path (.bot (.lit (.int .u32))) ∗
        pointsTo (envLoc E x_input).kind (envLoc E x_input).path (.lit (.int .u32 bv)) ∗
        [∗list] q ∈ f_d.locals, pointsTo (envLoc E q.1).kind (envLoc E q.1).path (.bot q.2)) :=
    BigSepL.bigSepL_cons.trans (sep_congr .rfl (BigSepL.bigSepL_cons.trans
      (sep_congr .rfl (BiEntails.of_eq (BigSepL.bigSepL_map _)))))
  have henv : envOwnI GF D (envLoc E) ι₀ f_d.env ⊣⊢
      iprop((([∗list] q ∈ f_d.locals, ownI (shareIn ι₀ (Ty.bot q.2)) (envLoc E q.1)) ∗
        ownI (shareIn ι₀ (Ty.lit (.int .u32))) (envLoc E x_input)) ∗
        ownI (shareIn ι₀ (Ty.bot (Ty.lit (.int .u32)))) (envLoc E outVar)) := by
    unfold envOwnI FunDecl.env
    rw [hin, hout]
    exact BigSepL.bigSepL_append.trans (sep_congr (BigSepL.bigSepL_append.trans
      (sep_congr ((BiEntails.of_eq (BigSepL.bigSepL_map _)).trans (BigSepL.bigSepL_perm (List.reverse_perm _)))
        BigSepL.bigSepL_singleton)) BigSepL.bigSepL_singleton)
  refine (liftI_mono hcv.1).trans <| (liftI_sep.1.trans (sep_mono_right liftI_sep.1)).trans ?_
  refine Entails.trans ?_ henv.2
  iintro ⟨Ho, Hi, Hl⟩
  isplitr [Ho]
  · isplitl [Hl]
    · iapply (show ([∗list] q ∈ f_d.locals, ownI (shareIn (Interp.ofLft fun _ => (⟨0, 0⟩ : CAtom)) (Ty.bot q.2))
          (envLoc E q.1)) ⊢@{T} [∗list] q ∈ f_d.locals, ownI (shareIn ι₀ (Ty.bot q.2)) (envLoc E q.1) from .rfl)
      iapply (locals_ownI (E := E) hwfl); iexact Hl
    · iapply cell_ownI_u32; iexact Hi
  · iapply (show ownI (shareIn (Interp.ofLft fun _ => (⟨0, 0⟩ : CAtom)) (Ty.bot (Ty.lit (.int .u32)))) (envLoc E outVar)
        ⊢@{T} ownI (shareIn ι₀ (Ty.bot (Ty.lit (.int .u32)))) (envLoc E outVar) from .rfl)
    iapply (cell_ownI_bot (E := E) hwfo); iexact Ho

theorem leafI_u32 {ℓ : PLoc} {k' : BCK} {w : World} (hk : LeafLe.le w k' (.lit (.int .u32))) :
    leafI (GF := GF) (B := BC.Shape) ℓ k' ⊢ iprop(∃ c : BC.Literal.Val,
      pointsTo (GF := GF) ℓ.kind ℓ.path (.lit c) ∗ ⌜c.HasType (.lit (.int .u32))⌝) := by
  obtain ⟨k', rfl⟩ : ∃ l, k' = .lit l := by cases k' <;> first | exact ⟨_, rfl⟩ | exact hk.elim
  unfold leafI
  iintro ⟨%v, Hp, Hv⟩
  ihave %hv := (show LeafI.interp (GF := GF) PLoc BC.Shape (.lit k' : BCK) v ⊢
    iprop(⌜∃ c : BC.Literal.Val, v = .lit c ∧ c.HasType (.lit k')⌝) from .rfl) $$ Hv
  obtain ⟨c, rfl, hc⟩ := hv
  ihave Hp := (BiEntails.of_eq (pt_lit (GF := GF) (ℓ := ℓ) (c := c))).1 $$ Hp
  iexists c
  isplitl [Hp]
  · iexact Hp
  · ipureintro
    rcases hk with rfl | ⟨c', rfl, e⟩
    · exact hc
    · obtain rfl := hasType_of_le hc
      exact .inl (by rw [e]; rfl)

/-- A place of type `u32` holds a `u32` literal, once its witness is normalised. -/
theorem ownI_u32 [IslandsFin GF (LCode PLoc BCK Shape) interpI] {ℓ : PLoc} :
    ownI (.val (.lit (.int .u32))) ℓ ⊢@{T} upd (liftI iprop(∃ c : BC.Literal.Val,
      pointsTo (GF := GF) ℓ.kind ℓ.path (.lit c) ∗ ⌜c.HasType (.lit (.int .u32))⌝)) := by
  iintro HO
  imod own_dnfP (GF := GF) (K := BCK) (B := BC.Shape) (τ := .val (.lit (.int .u32))) (ℓ := ℓ) $$ HO
    with ⟨%σ, %hp, Hs, #HD, HR⟩
  by_cases hv : σ.Void
  · iexfalso; iapply (rawI_void (GF := GF) (ℓ := ℓ) hv); iexact HR
  have hu0 : σ.unpin = σ := ResCore.unpin_of_not_pin hp
  have hW : dnfN σ ⊢@{T} whnfN σ := by
    have := dnfN_whnfN_unpin (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (σ := σ) (by rwa [hu0])
    rwa [hu0] at this
  ihave #HW := hW $$ HD
  ihave ⟨%r, %Zs, %Ds, %hu, #HDs, HE, #Hle, #Hr⟩ := satF_whnf_dnf (GF := GF) (σ := σ) (ℓ := ℓ) hp $$ [Hs]
  · isplitl [Hs]; iexact Hs; isplitl []; iexact HD; iexact HW
  ihave HE := evLog_drop (GF := GF) (Zs := Zs) (Ds := Ds) $$ HE
  ihave %hd := deaths_dnf (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (σ := σ) (Ds := Ds) $$ [HDs]
  · isplitl []; iexact HDs; iexact HD
  obtain ⟨d, hD, hn⟩ := hd
  ihave %h := leF_val_whnf (GF := GF) (K := BCK) (B := BC.Shape) (σ := r) (k := .lit (.int .u32)) (ℓ := ℓ) $$ [Hle Hr]
  · isplitl [] <;> iassumption
  rcases h with hv' | ⟨k', rfl, w, hk⟩
  · exact absurd (ResCore.ResLaws.void_dnf (R := ((r, ℓ) : LCode PLoc BCK BC.Shape)) hD hp hn hu hv') hv
  obtain rfl := ResCore.ResLaws.val_dnf hD hp hn hu
  imodintro
  ihave HR := (show rawI (GF := GF) (.val k') ℓ ⊢@{T} liftI (leafI ℓ k') by rw [rawI]) $$ HR
  iapply (show liftI (leafI (GF := GF) (B := BC.Shape) ℓ k') ⊢@{T} liftI _ from liftI_mono (leafI_u32 (GF := GF) (ℓ := ℓ) hk))
  iexact HR

/-- The output variable of a returned environment holds a `u32`, given BC's subtyping read on the clock. -/
theorem envOwn_out [IslandsFin GF (LCode PLoc BCK Shape) interpI] {Δ : TyVarCtx} {Γ : LftCtx} {ι : Interp CAtom} {η : String → PLoc} {Ω : Env} {J : T} {k : Nat}
    {τ : Ty} (hk : Ω.bindings[k]? = some (outVar, τ)) (hs : Subtype D Δ Γ ∅ τ (.lit (.int .u32)))
    (hw : τ.WellFormed D Δ) :
    iprop(□ (∀ (x : Ty × Ty × PLoc), ⌜Subtype D Δ Γ ∅ x.1 x.2.1 ∧ x.1.WellFormed D Δ⌝ → leF (shareIn ι x.1, x.2.2) (shareIn ι x.2.1, x.2.2)) ∗
      (envOwnI GF D η ι Ω ∗ J)) ⊢@{T}
      upd iprop(liftI iprop(∃ c : BC.Literal.Val, pointsTo (GF := GF) (η outVar).kind (η outVar).path (.lit c) ∗
        ⌜c.HasType (.lit (.int .u32))⌝) ∗ True) := by
  unfold envOwnI
  refine (sep_mono_right (sep_mono_left (BigSepL.bigSepL_lookup_acc hk).1)).trans ?_
  refine (sep_mono_right sep_assoc.1).trans (sep_assoc.2.trans ?_)
  refine (sep_mono ?_ true_intro).trans IslandsG.upd_frame_r
  have hle : (∀ (x : Ty × Ty × PLoc), ⌜Subtype D Δ Γ ∅ x.1 x.2.1 ∧ x.1.WellFormed D Δ⌝ →
      leF (shareIn ι x.1, x.2.2) (shareIn ι x.2.1, x.2.2)) ⊢@{T} leF (shareIn ι τ, η outVar) (.val (.lit (.int .u32)), η outVar) :=
    (forall_elim (τ, Ty.lit (.int .u32), η outVar)).trans (pure_imp_elim ⟨hs, hw⟩)
  iintro ⟨#HS, HO⟩
  ihave #Hle := hle $$ HS
  ihave HO := sub (GF := GF) (τ := shareIn ι τ) (τ' := .val (.lit (.int .u32))) (ℓ := η outVar) $$ [HO]
  · isplitl []
    · iexact Hle
    · iexact HO
  iapply ownI_u32; iexact HO

end Places

/-! ## The start and the exit of `main` -/

section Main

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]

section Generic

variable [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]

/-- The exit of `main`: BC's return outcome read on the clock gives PL's postcondition of `main`. -/
theorem main_exit [IslandsFin GF (LCode PLoc BCK Shape) interpI] (hD : D.WellFormed) (ts : TypeSound D) {f_d : FunDecl} (hc : LftOk f_d) (htv : f_d.typeVars = [])
    (hout : f_d.output = .lit (.int .u32)) {E : PL.Env} (res : Result) (S : PL.State) :
    stateInterp D S ∗ postI GF D σ E Iface.top ι₀ emp (retOutB D f_d hc) res ⊢
      |={⊤}=> (stateInterp D S ∗ mainPost E res) := by
  unfold postI
  iintro ⟨HS, %Γ', %Ω', %ι', %⟨hm, hk, -⟩, HF, Hcl⟩
  obtain ⟨Γ'', Ω'', e, -, ⟨τ_out, hτo, hsubo⟩, -⟩ := hm
  cases e
  rw [hout] at hsubo
  icases (show plFrame D σ E Ω' ⊢ iprop(curEnv E ∗ ⌜∀ x τ, (x, τ) ∈ Ω'.bindings → (E.lookup x).isSome⌝) by
      unfold plFrame; exact sep_mono_right sep_elim_left)
    $$ HF with ⟨Hcur, %hn⟩
  obtain ⟨k, hk'⟩ := lookupVar_mem hτo
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hn outVar τ_out (List.mem_of_getElem? hk'))
  have htn := tyVarCtx_nil htv
  have hA : AgreeI D f_d.tyVarCtx ι' ⟨some, Ty.var⟩ Iface.top := AgreeI.keeps (agreeI₀ htn.1 htn.2 _ _) hk
  ihave Hcl := clG_subtype ts hA $$ Hcl
  ihave Hcl := clG_mono (envOwn_out (GF := GF) (D := D) (J := emp) hk' hsubo
    (hsubo.wf_bwd hD (Ty.WellFormed.lit rfl))) $$ Hcl
  imod clG_run $$ Hcl with Hcl
  icases clG_embed.mp $$ Hcl with ⟨⟨%c, Hpt, %hcty⟩, -⟩
  imodintro
  iframe HS
  isplitr
  · ipureintro; rfl
  iexists b, c
  isplitr
  · ipureintro; exact ⟨hb, hcty⟩
  iframe

/-- The body of `main` runs to PL's postcondition of `main`, from the contracts, its first frame, and the
    registry at the start world. -/
theorem main_wp_of [IslandsFin GF (LCode PLoc BCK Shape) interpI] (hD : D.WellFormed) (ts : TypeSound D) {f : String} {f_d : FunDecl} {x_input : String}
    {v : UInt32} {S_e : PL.State} (hf : D.HasFunDecl f f_d) (hlft : f_d.lifetimes = []) (htv : f_d.typeVars = [])
    (hin : f_d.inputs = [(x_input, .lit (.int .u32))]) (hout : f_d.output = .lit (.int .u32))
    (hA : PL.AllocFrame ⟨∅, []⟩ ((outVar, PL.Value.bot (.lit (.int .u32))) :: (x_input, .lit (.int .u32 v.toBitVec)) ::
      f_d.locals.map (fun p => (p.1, PL.Value.bot p.2))).reverse S_e) :
    ContractsI GF D hD ∗ curEnv S_e.env ∗ frameLaid D ⟨some, Ty.var⟩ S_e.env f_d.env ∗
      PL.Logic.frameCells S_e.env ((outVar, PL.Value.bot (.lit (.int .u32))) :: (x_input, .lit (.int .u32 v.toBitVec)) ::
        f_d.locals.map (fun p => (p.1, PL.Value.bot p.2))).reverse ∗
      IslandsG.Cl (interp := interpI (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)) startW iprop(
        liftI (IslandsEx.StackTop (GF := GF) (C := CI)
          (interp := interpI (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)) 0 ∅ ∅ ∅ startW) ∗
        liftI (HiddenHalf (GF := GF) ∅) ∗
        liftI (IslandsExTok.DeadEx 0) ∗ RdI) ⊢
        wpB D f_d.body (mainPost S_e.env) := by
  set vars := (outVar, PL.Value.bot (.lit (.int .u32))) :: (x_input, .lit (.int .u32 v.toBitVec)) ::
    f_d.locals.map (fun p => (p.1, PL.Value.bot p.2)) with hvars
  have hwf := hD.funDecl hf
  have hnames : vars.map Prod.fst = outVar :: (f_d.inputs ++ f_d.locals).map Prod.fst := by
    rw [hvars, hin]
    simp [Function.comp_def]
  have hnd0 : (vars.map Prod.fst).Nodup := hnames ▸ names_nodup hwf
  have hwfE : ∀ τ : Ty, τ.WellFormed D f_d.tyVarCtx → τ.WellFormed D .empty := fun τ h =>
    (Ty.WellFormed.names_congr (by simp [FunDecl.tyVarCtx, TyVarCtx.empty, htv]) τ).1 h
  have hwfl : ∀ q ∈ f_d.locals, q.2.WellFormed D .empty := fun q hq =>
    hwfE _ (hwf.typesWf _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_right _ hq))))
  have hwfo : (Ty.lit (.int .u32)).WellFormed D .empty :=
    hwfE _ (hout ▸ hwf.typesWf _ (List.mem_append_right _ (List.mem_singleton_self _)))
  obtain ⟨bs, hbl, hSe⟩ := allocFrame_env hA
  have hfr : FrameOn [] (vars.map Prod.fst) S_e.env := ⟨bs, by simpa using hbl, by rw [hSe, List.map_reverse]⟩
  have hnf : ∀ x τ, (x, τ) ∈ f_d.env.bindings → (S_e.env.lookup x).isSome := fun x τ hm =>
    frameOn_lookup hfr hnd0 (by
      rw [hnames]
      exact (env_names_perm f_d).subset (List.mem_map_of_mem (f := Prod.fst) hm))
  have htn := tyVarCtx_nil htv
  have hspec := contractI_apply (GF := GF) hD hf (σ := ⟨some, Ty.var⟩) (ι := ι₀) (E_f := S_e.env) (F := Iface.top)
    (J := emp) (agreeI₀ htn.1 htn.2 _ _) adm_emp ⟨Inv.fnEnv_valid hwf, Inv.fnEnv_formed hwf⟩
  rw [Block.subst_id] at hspec
  have hfc : PL.Logic.frameCells (GF := GF) S_e.env vars.reverse ⊢
      [∗list] q ∈ vars, pointsTo (envLoc S_e.env q.1).kind (envLoc S_e.env q.1).path q.2 := by
    refine Entails.trans ?_ (BigSepL.bigSepL_perm (List.reverse_perm vars)).1
    unfold PL.Logic.frameCells
    refine BigSepL.bigSepL_mono fun _ => ?_
    iintro ⟨%b, %hb, Hp⟩
    rw [envLoc_eq hb]
    iexact Hp
  iintro ⟨HC, Hcur, #HFL, Hcells, Hst⟩
  ihave Hcells := hfc $$ Hcells
  ihave Hst := (IslandsG.cl_mono (sep_mono_right (sep_mono_right (sep_mono_right sep_emp.2))) :
    IslandsG.Cl (interp := interpI (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)) startW iprop(
      liftI (IslandsEx.StackTop (GF := GF) (C := CI)
        (interp := interpI (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)) 0 ∅ ∅ ∅ startW) ∗
      liftI (HiddenHalf (GF := GF) ∅) ∗ liftI (IslandsExTok.DeadEx 0) ∗ RdI) ⊢
    IslandsG.Cl startW iprop(
      liftI (IslandsEx.StackTop (GF := GF) (C := CI)
        (interp := interpI (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)) 0 ∅ ∅ ∅ startW) ∗
      liftI (HiddenHalf (GF := GF) ∅) ∗ liftI (IslandsExTok.DeadEx 0) ∗ RdI ∗ emp)) $$ Hst
  ihave Hcl := clG_start (Γ := f_d.lftCtx hwf.validLftCtx) (ι := ι₀) (by simp [FunDecl.lftCtx, hlft])
    (fun _ => rfl) $$ Hst
  ihave Hcl := (clG_embed (ι := ι₀) (F := Iface.top) (Γ := f_d.lftCtx hwf.validLftCtx) (P := emp)).2 $$ [Hcells Hcl]
  · isplitl [Hcells]
    · iexact Hcells
    · iexact Hcl
  have hown : liftI ([∗list] q ∈ vars, pointsTo (GF := GF) (envLoc S_e.env q.1).kind (envLoc S_e.env q.1).path q.2)
      ⊢@{tProp GF CI} envOwnI GF D (envLoc S_e.env) ι₀ f_d.env :=
    main_envOwnI (GF := GF) (D := D) (E := S_e.env) (bv := v.toBitVec) hin hout hwfl hwfo
  ihave Hcl := clG_mono (sep_mono_left hown) $$ Hcl
  iapply PL.Logic.wpB_post_state (main_exit hD ts hwf.validLftCtx htv hout)
  iapply hspec
  iframe HC
  isplitl [Hcur]
  · unfold plFrame
    iframe Hcur
    isplitr
    · ipureintro
      exact hnf
    · iexact HFL
  · iexact Hcl

end Generic

/-- The start of `main` from the model: the registry's ghost maps allocated, the registry of the model, the
    first frame, and the contracts applied to `main`. -/
theorem main_start [GhostMapG GF Nat (Pin World CI) NMap] [GhostMapG GF Nat CI NMap]
    [GhostMapG GF Nat (Finset Slot × List Slot) NMap] [GhostMapG GF Nat (ℚ × CI) NMap] [GhostMapG GF Nat (BorrowCheck.BL.Islands2.Seat.Cert CI) NMap] [GhostMapG GF Nat (Slot × CI × Finset (BorrowCheck.BL.Islands2.End CI)) NMap]
    [GhostMapG GF Nat (Ct CI) NMap] [GhostMapG GF Nat (Nat × List Slot) NMap]
    [GhostMapG GF Atom Bool NMap] [GhostVarG GF (Finset Atom)] [GhostMapG GF Nat (ExEntry CI) NMap] (hD : D.WellFormed)
    (ts : TypeSound D)
    {f : String} {v : UInt32} {S_e : PL.State}
    {b : Block} (hinit : PL.ProgramInit D f v S_e b) :
    stateInterp D ⟨∅, []⟩ ∗ curEnv [] ⊢
      |==> ∃ R : Registry GF D, stateInterp D S_e ∗ (ContractsR R hD -∗ wpB D b (mainPost S_e.env)) := by
  cases hinit with
  | @init f_d x_input locals vars hf hlft htv hin hout hloc hvars hA hb =>
  subst hb hvars hloc
  set vars := (outVar, PL.Value.bot (.lit (.int .u32))) :: (x_input, .lit (.int .u32 v.toBitVec)) ::
    f_d.locals.map (fun p => (p.1, PL.Value.bot p.2)) with hvars
  have hwf := hD.funDecl hf
  have hnames : vars.map Prod.fst = outVar :: (f_d.inputs ++ f_d.locals).map Prod.fst := by
    rw [hvars, hin]
    simp [Function.comp_def]
  have hnd0 : (vars.map Prod.fst).Nodup := hnames ▸ names_nodup hwf
  have hnd : (vars.reverse.map Prod.fst).Nodup := by rw [List.map_reverse]; exact List.nodup_reverse.2 hnd0
  have hwfE : ∀ τ : Ty, τ.WellFormed D f_d.tyVarCtx → τ.WellFormed D .empty := fun τ h =>
    (Ty.WellFormed.names_congr (by simp [FunDecl.tyVarCtx, TyVarCtx.empty, htv]) τ).1 h
  have hwfl : ∀ q ∈ f_d.locals, q.2.WellFormed D .empty := fun q hq =>
    hwfE _ (hwf.typesWf _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_right _ hq))))
  have hwfo : (Ty.lit (.int .u32)).WellFormed D .empty :=
    hwfE _ (hout ▸ hwf.typesWf _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have hlay : ∀ q ∈ vars.reverse, ∃ τ, q.2.HasLayout D τ ∧ τ.WellFormed D .empty := by
    intro q hq
    simp only [hvars, List.mem_reverse, List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | rfl | ⟨r, hr, rfl⟩
    · exact ⟨_, by simp [PL.Value.HasLayout, PL.Value.layout], hwfo⟩
    · exact ⟨_, by simp [PL.Value.HasLayout, PL.Value.layout, BC.Literal.Val.toType, BC.Literal.Val.ty], hwfo⟩
    · exact ⟨_, by simp [PL.Value.HasLayout, PL.Value.layout], hwfl r hr⟩
  have hlaid : ∀ q ∈ vars.reverse, q.2.Laid D := by
    intro q hq
    simp only [hvars, List.mem_reverse, List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | rfl | ⟨r, hr, rfl⟩
    · exact .bot _
    · exact .lit _
    · exact .bot _
  have hsc : ∀ q ∈ vars.reverse, (∀ vs, q.2 ≠ .tuple vs) ∧ ∀ T c τs vs, q.2 ≠ .adt T c τs vs := by
    intro q hq
    simp only [hvars, List.mem_reverse, List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | rfl | ⟨r, hr, rfl⟩ <;> exact ⟨fun _ => nofun, fun _ _ _ _ => nofun⟩
  have hfits : ∀ x τ, (x, τ) ∈ f_d.env.bindings → ∃ q ∈ vars.reverse, q.1 = x ∧
      Fits D q.2 (layoutOf (τ.subst ⟨some, Ty.var⟩)) := by
    intro x τ hm
    rw [Ty.subst_id]
    simp only [FunDecl.env, List.mem_append, List.mem_map, List.mem_reverse, hin, hout,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    simp only [List.mem_reverse]
    rcases hm with (⟨p, hp, e⟩ | e) | e
    · cases e
      refine ⟨(p.1, .bot p.2), by simp [hvars, hp], rfl, ?_⟩
      have := fits_of_hasLayout (D := D) (v := .bot p.2) (τ := p.2) (by simp [PL.Value.HasLayout, PL.Value.layout]) (hwfl p hp)
      simpa [layoutOf, Ty.shape] using this
    · cases e
      refine ⟨(x_input, .lit (.int .u32 v.toBitVec)), by simp [hvars], rfl, ?_⟩
      exact fits_of_hasLayout (D := D) (by simp [PL.Value.HasLayout, PL.Value.layout, BC.Literal.Val.toType,
        BC.Literal.Val.ty]) hwfo
    · cases e
      refine ⟨(outVar, .bot (.lit (.int .u32))), by simp [hvars], rfl, ?_⟩
      have := fits_of_hasLayout (D := D) (v := .bot (.lit (.int .u32))) (τ := .lit (.int .u32))
        (by simp [PL.Value.HasLayout, PL.Value.layout]) hwfo
      simpa [layoutOf, Ty.shape] using this
  have key : ∀ [RegG GF World CI] [RegLG GF CI] [RegExG GF CI], stateInterp D S_e ∗ curEnv S_e.env ∗
      PL.Logic.frameCells S_e.env vars.reverse ∗ ClStart (GF := GF) (D := D) ⊢
      ∃ R : Registry GF D, stateInterp D S_e ∗ (ContractsR R hD -∗ wpB D f_d.body (mainPost S_e.env)) := by
    intro rg rl rex
    let _ : Islands2.RegXExtra GF World CI := Islands2.regXExtraEx
    let _ : IslandsExTok GF := Islands2.instIslandsExTokEx (C := CI)
    let _ : IslandsTokBind GF CI := instIslandsTokBindEx
    let _ : IslandsIdxTok0 GF CI := islandsIdxTok0LR
    let _ : Islands2.StoreBindReq GF World CI (ii (interpM (GF := GF) (D := D))) :=
      Islands2.storeBindReq_of_exBindInterp RawI.exBindInterpI
    let _ : IslandsG GF CI interpI := islandsModelLR (ireqI (GF := GF)) RawI.headReqI
    let _ : IslandsIdxTok GF CI interpI := islandsIdxTokLR (ireqI (GF := GF)) RawI.headReqI
    let _ : IslandsO GF CI interpI := islandsOModelLR (ireqI (GF := GF)) RawI.headReqI
    let _ : IslandsEx GF CI interpI := islandsExModelLR (ireqI (GF := GF)) RawI.headReqI RawI.exInterpI RawI.exBindInterpI
    let _ : IslandsOpenTriv GF CI interpI := RawI.islandsOpenTriv_of_ex
    let _ : IslandsFin GF CI interpI := islandsFinModelLR (ireqI (GF := GF)) RawI.headReqI
    iintro ⟨HS, Hcur, Hcells, Hst⟩
    ihave ⟨HS, Hcells, #HLc⟩ := frameCells_laid (D := D) (S := S_e) (E := S_e.env) vars.reverse hsc $$ [HS Hcells]
    · iframe
    ihave #HFL := frameLaid_of_cells (D := D) (σ := ⟨some, Ty.var⟩) (E_f := S_e.env) (Ω := f_d.env) hfits $$ HLc
    iexists registryM (D := D)
    iframe HS
    iintro HC
    iapply (main_wp_of (GF := GF) hD ts hf hlft htv hin hout hA)
    isplitl [HC]
    · iapply (show ContractsR (registryM (D := D)) hD ⊢ ContractsI GF D hD from .rfl)
      iexact HC
    isplitl [Hcur]
    · iexact Hcur
    isplitl []
    · iexact HFL
    isplitl [Hcells]
    · iexact Hcells
    · iapply (show ClStart (GF := GF) (D := D) ⊢
        IslandsG.Cl (interp := interpI) startW iprop(
          liftI (IslandsEx.StackTop (GF := GF) (C := CI) (interp := interpI) 0 ∅ ∅ ∅ startW) ∗
          liftI (HiddenHalf (GF := GF) ∅) ∗ liftI (IslandsExTok.DeadEx 0) ∗ RdI) from .rfl)
      iexact Hst
  iintro ⟨HS, Hcur⟩
  imod regLR_alloc (GF := GF) (C := CI) with ⟨%rg, %rl, Hauth⟩
  imod regEx_alloc_start (GF := GF) with ⟨%rex, Hex, HH, Htop, Hd0⟩
  imod (@clM_start _ GF _ D _ _ rg rl rex) $$ [Hauth Hex HH Htop Hd0] with Hauth
  · isplitl [Hauth]; · iexact Hauth
    isplitl [Hex]; · iexact Hex
    isplitl [HH]; · iexact HH
    isplitl [Htop]; · iexact Htop
    iexact Hd0
  imod (PL.Logic.allocFrame_law (GF := GF) (D := D) hA hnd hlay hlaid) $$ HS Hcur with ⟨HS, Hcur, Hcells⟩
  imodintro
  iapply (@key rg rl rex)
  iframe

end Main

/-- BC is sound on the new stack, from its rules at every registry and the model of the registry: a program
    that borrow-checks, started at a function `f(u32) -> u32`, never gets stuck, and if it stops it has
    returned with a `u32` in its output variable. The hypotheses besides the rules: the type-level judgements
    (`TypeSound`). -/
theorem bc_sound_model {GF : BundledGFunctors} {D : DeclCtx} [AdtsDecls D] [InvGpreS GF]
    [GhostMapG GF (List Nat) (PL.Logic.CellKind × PL.Logic.Cell) PL.Logic.CellMapF] [GhostVarG GF PL.Env]
    [GhostMapG GF Nat BC.Ty PL.Logic.BlockMapF] [GhostMapG GF Nat (Pin World CI) NMap] [GhostMapG GF Nat CI NMap]
    [GhostMapG GF Nat (Finset Slot × List Slot) NMap] [GhostMapG GF Nat (ℚ × CI) NMap] [GhostMapG GF Nat (BorrowCheck.BL.Islands2.Seat.Cert CI) NMap] [GhostMapG GF Nat (Slot × CI × Finset (BorrowCheck.BL.Islands2.End CI)) NMap]
    [GhostMapG GF Nat (Ct CI) NMap] [GhostMapG GF Nat (Nat × List Slot) NMap]
    [GhostMapG GF Atom Bool NMap] [GhostVarG GF (Finset Atom)] [GhostMapG GF Nat (ExEntry CI) NMap]
    (hD : D.WellFormed) (ts : TypeSound D)
    (L : ∀ [PLHeapGS GF] [WpGS GF] [PLDecls D] (R : Registry GF D), LawsR R hD)
    (hB : D.BorrowChecks) {f : String} {v : UInt32} {S_e : PL.State} {b : Block}
    (hinit : PL.ProgramInit D f v S_e b) :
    PL.Safe D (PL.Cfg.init b, S_e) ∧
      ∀ res S', PL.Steps D (PL.Cfg.init b, S_e) (⟨.fin (.res res), []⟩, S') →
        res = .return ∧ ∃ v' : UInt32, PL.EvalOp D S' (.move outPlace) (.lit (.int .u32 v'.toBitVec)) :=
  bc_soundI hD L (fun hinit => main_start hD ts hinit) hB hinit

end BorrowCheck.BL.AdequacyI
