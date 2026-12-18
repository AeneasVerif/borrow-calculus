module

public import BorrowCheck.BL.Typing.AdequacyBCI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L7: a general entry — a function without lifetime or type parameters whose inputs have literal types (possibly
    none), its first frame allocated as PL's `ProgramInit` does — and BC's soundness from it. -/

namespace BorrowCheck.BL.AdequacyI

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI BorrowCheck.BL.RulesI
open BorrowCheck.PL.Logic (PLHeapGS WpGS wp wpB curEnv stateInterp pointsTo)
open Iris Iris.BI Timed
open Islands2 (Codes IReq RegG RegExG NMap Pin ExEntry)

attribute [local instance] RawI.cellAtDecI

/-- The first frame of an entry: the output variable `⊥`, the inputs holding the literals `vs`, the locals `⊥`. -/
def entryVars (f_d : FunDecl) (vs : List BC.Literal.Val) : List (String × PL.Value) :=
  (outVar, PL.Value.bot f_d.output) :: ((f_d.inputs.zip vs).map (fun p => (p.1.1, PL.Value.lit p.2)) ++
    f_d.locals.map (fun p => (p.1, PL.Value.bot p.2)))

/-- A program started at `f`: no lifetime or type parameter, inputs of literal types given the literals `vs`. -/
inductive ProgramInitG (D : DeclCtx) (f : String) (vs : List BC.Literal.Val) (S_e : PL.State) (b : Block) : Prop
  | init : ∀ {f_d : FunDecl} {lits : List BC.Literal.Ty},
      D.HasFunDecl f f_d → f_d.lifetimes = [] → f_d.typeVars = [] →
      f_d.inputs.map Prod.snd = lits.map Ty.lit →
      List.Forall₂ (fun (c : BC.Literal.Val) (l : BC.Literal.Ty) => c.HasType (.lit l)) vs lits →
      PL.AllocFrame ⟨∅, []⟩ (entryVars f_d vs).reverse S_e →
      b = f_d.body → ProgramInitG D f vs S_e b

variable [Adts]

section Places

variable {GF : BundledGFunctors} [PLHeapGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]

local notation "T" => tProp GF CI

theorem cell_ownI_lit {E : PL.Env} {x : String} {c : BC.Literal.Val} {l : BC.Literal.Ty} (hc : c.HasType (.lit l)) :
    liftI (pointsTo (GF := GF) (envLoc E x).kind (envLoc E x).path (.lit c)) ⊢@{T}
      ownI (shareIn ι₀ (.lit l)) (envLoc E x) := by
  rw [shareIn_lit]
  refine Entails.trans ?_ ownI_of_rawI
  rw [rawI]
  refine liftI_mono ?_
  unfold leafI
  refine Entails.trans ?_ (exists_intro (PL.Value.lit c))
  rw [pt_lit]
  exact sep_emp.2.trans (sep_mono_right (pure_intro ⟨_, rfl, hc⟩))

theorem inputs_ownI {E : PL.Env} : ∀ {ins : List (String × Ty)} {vs : List BC.Literal.Val} {lits : List BC.Literal.Ty},
    ins.map Prod.snd = lits.map Ty.lit →
    List.Forall₂ (fun (c : BC.Literal.Val) (l : BC.Literal.Ty) => c.HasType (.lit l)) vs lits →
    liftI ([∗list] q ∈ (ins.zip vs).map (fun p => (p.1.1, PL.Value.lit p.2)),
      pointsTo (GF := GF) (envLoc E q.1).kind (envLoc E q.1).path q.2) ⊢@{T}
      [∗list] q ∈ ins, ownI (shareIn ι₀ q.2) (envLoc E q.1)
  | [], _, _, _, _ => by
    simp only [List.zip_nil_left, List.map_nil]
    change liftI (emp : IProp GF) ⊢@{T} (emp : T)
    rw [liftI_emp]
  | _ :: _, [], _, he, h => by cases h; simp at he
  | (x, τ) :: ins, c :: vs, lits, he, h => by
    cases h with
    | @cons _ l _ ls hc h =>
      simp only [List.map_cons, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      simp only [List.zip_cons_cons, List.map_cons]
      exact (liftI_mono (BigSepL.bigSepL_cons (PROP := IProp GF)
          (A := String × PL.Value) (Φ := fun _ (q : String × PL.Value) => pointsTo (GF := GF) (envLoc E q.1).kind (envLoc E q.1).path q.2)
          (x := (x, PL.Value.lit c)) (xs := (ins.zip vs).map (fun p => (p.1.1, PL.Value.lit p.2)))).1).trans <| liftI_sep.1.trans <|
        (sep_mono (cell_ownI_lit (x := x) hc) (inputs_ownI he h)).trans
          (BigSepL.bigSepL_cons (PROP := T) (A := String × Ty) (Φ := fun _ (q : String × Ty) => ownI (shareIn ι₀ q.2) (envLoc E q.1))
            (x := (x, Ty.lit l)) (xs := ins)).2

theorem entry_envOwnI {E : PL.Env} {f_d : FunDecl} {vs : List BC.Literal.Val} {lits : List BC.Literal.Ty}
    (hin : f_d.inputs.map Prod.snd = lits.map Ty.lit)
    (hvs : List.Forall₂ (fun (c : BC.Literal.Val) (l : BC.Literal.Ty) => c.HasType (.lit l)) vs lits)
    (hwfl : ∀ q ∈ f_d.locals, q.2.WellFormed D .empty) (hwfo : f_d.output.WellFormed D .empty) :
    liftI ([∗list] q ∈ entryVars f_d vs, pointsTo (GF := GF) (envLoc E q.1).kind (envLoc E q.1).path q.2) ⊢@{T}
      envOwnI GF D (envLoc E) ι₀ f_d.env := by
  have hcv : ([∗list] q ∈ entryVars f_d vs, pointsTo (GF := GF) (envLoc E q.1).kind (envLoc E q.1).path q.2) ⊣⊢
      iprop(pointsTo (envLoc E outVar).kind (envLoc E outVar).path (.bot f_d.output) ∗
        ([∗list] q ∈ (f_d.inputs.zip vs).map (fun p => (p.1.1, PL.Value.lit p.2)),
          pointsTo (envLoc E q.1).kind (envLoc E q.1).path q.2) ∗
        [∗list] q ∈ f_d.locals, pointsTo (envLoc E q.1).kind (envLoc E q.1).path (.bot q.2)) :=
    BigSepL.bigSepL_cons.trans (sep_congr .rfl (BigSepL.bigSepL_append.trans
      (sep_congr .rfl (BiEntails.of_eq (BigSepL.bigSepL_map _)))))
  have henv : envOwnI GF D (envLoc E) ι₀ f_d.env ⊣⊢
      iprop((([∗list] q ∈ f_d.locals, ownI (shareIn ι₀ (Ty.bot q.2)) (envLoc E q.1)) ∗
        [∗list] q ∈ f_d.inputs, ownI (shareIn ι₀ q.2) (envLoc E q.1)) ∗
        ownI (shareIn ι₀ (Ty.bot f_d.output)) (envLoc E outVar)) := by
    unfold envOwnI FunDecl.env
    exact BigSepL.bigSepL_append.trans (sep_congr (BigSepL.bigSepL_append.trans
      (sep_congr ((BiEntails.of_eq (BigSepL.bigSepL_map _)).trans (BigSepL.bigSepL_perm (List.reverse_perm _)))
        (BigSepL.bigSepL_perm (List.reverse_perm _)))) BigSepL.bigSepL_singleton)
  refine (liftI_mono hcv.1).trans <| (liftI_sep.1.trans (sep_mono_right liftI_sep.1)).trans ?_
  refine Entails.trans ?_ henv.2
  iintro ⟨Ho, Hi, Hl⟩
  isplitr [Ho]
  · isplitl [Hl]
    · iapply (show ([∗list] q ∈ f_d.locals, ownI (shareIn (Interp.ofLft fun _ => (⟨0, 0⟩ : CAtom)) (Ty.bot q.2))
          (envLoc E q.1)) ⊢@{T} [∗list] q ∈ f_d.locals, ownI (shareIn ι₀ (Ty.bot q.2)) (envLoc E q.1) from .rfl)
      iapply (locals_ownI (E := E) hwfl); iexact Hl
    · iapply (inputs_ownI (E := E) hin hvs); iexact Hi
  · iapply (show ownI (shareIn (Interp.ofLft fun _ => (⟨0, 0⟩ : CAtom)) (Ty.bot f_d.output)) (envLoc E outVar)
        ⊢@{T} ownI (shareIn ι₀ (Ty.bot f_d.output)) (envLoc E outVar) from .rfl)
    iapply (cell_ownI_bot (E := E) hwfo); iexact Ho

end Places

section Entry

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]

/-- What the end-to-end theorem says at the exit of a general entry: it has returned. -/
abbrev entryPost (res : Result) : IProp GF := iprop(⌜res = .return⌝)

section Generic

variable [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]

theorem entry_exit {f_d : FunDecl} (hc : LftOk f_d) {E : PL.Env} (res : Result) (S : PL.State) :
    stateInterp D S ∗ postI GF D σ E Iface.top ι₀ emp (retOutB D f_d hc) res ⊢
      |={⊤}=> (stateInterp D S ∗ entryPost (GF := GF) res) := by
  unfold postI entryPost
  iintro ⟨HS, %Γ', %Ω', %ι', %⟨hm, -, -⟩, -⟩
  obtain ⟨Γ'', Ω'', e, -⟩ := hm
  cases e
  imodintro
  iframe HS
  ipureintro; rfl

theorem names_entry {f_d : FunDecl} {vs : List BC.Literal.Val} {lits : List BC.Literal.Ty}
    (hin : f_d.inputs.map Prod.snd = lits.map Ty.lit)
    (hvs : List.Forall₂ (fun (c : BC.Literal.Val) (l : BC.Literal.Ty) => c.HasType (.lit l)) vs lits) :
    (entryVars f_d vs).map Prod.fst = outVar :: (f_d.inputs ++ f_d.locals).map Prod.fst := by
  have hl : f_d.inputs.length ≤ vs.length := by
    have := congrArg List.length hin
    simp only [List.length_map] at this
    rw [this, hvs.length_eq]
  have hz : (f_d.inputs.zip vs).map Prod.fst = f_d.inputs := List.map_fst_zip hl
  have h2 : ((f_d.inputs.zip vs).map (fun p => (p.1.1, PL.Value.lit p.2))).map Prod.fst =
      f_d.inputs.map Prod.fst := by
    conv_rhs => rw [← hz]
    rw [List.map_map, List.map_map]
    rfl
  simp only [entryVars, List.map_cons, List.map_append, h2, List.map_map]
  rfl

theorem entryVars_fits {f_d : FunDecl} {vs : List BC.Literal.Val} {lits : List BC.Literal.Ty}
    (hin : f_d.inputs.map Prod.snd = lits.map Ty.lit)
    (hvs : List.Forall₂ (fun (c : BC.Literal.Val) (l : BC.Literal.Ty) => c.HasType (.lit l)) vs lits)
    (hwfo : f_d.output.WellFormed D .empty) (hwfl : ∀ q ∈ f_d.locals, q.2.WellFormed D .empty) :
    ∀ x τ, (x, τ) ∈ f_d.env.bindings → ∃ q ∈ (entryVars f_d vs).reverse, q.1 = x ∧
      Fits D q.2 (layoutOf (τ.subst ⟨some, Ty.var⟩)) := by
  have hbot : ∀ t : Ty, t.WellFormed D .empty → Fits D (.bot t) (layoutOf (Ty.bot t)) := fun t ht => by
    have := fits_of_hasLayout (D := D) (v := .bot t) (τ := t) (by simp [PL.Value.HasLayout, PL.Value.layout]) ht
    simpa [layoutOf, Ty.shape] using this
  have hlen : vs.length = f_d.inputs.length := by
    rw [hvs.length_eq, ← List.length_map (f := Ty.lit), ← hin, List.length_map]
  intro x τ hm
  rw [Ty.subst_id]
  simp only [FunDecl.env, List.mem_append, List.mem_map, List.mem_reverse, List.mem_singleton] at hm
  simp only [List.mem_reverse]
  rcases hm with (⟨p, hp, e⟩ | hp) | e
  · cases e
    refine ⟨(p.1, .bot p.2), ?_, rfl, hbot _ (hwfl p hp)⟩
    simp only [entryVars, List.mem_cons, List.mem_append, List.mem_map]
    exact .inr (.inr ⟨p, hp, rfl⟩)
  · obtain ⟨k, hk, e⟩ := List.getElem_of_mem hp
    have hkl : k < lits.length := by rw [← hvs.length_eq]; omega
    have hτ : τ = .lit lits[k] := by
      have := congrArg (fun l => l[k]?) hin
      simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hkl, e,
        Option.map_some, Option.some.injEq] at this
      exact this
    have hc : (vs[k]'(by omega)).HasType (.lit lits[k]) := (List.forall₂_iff_get.1 hvs).2 k (by omega) hkl
    refine ⟨(x, .lit (vs[k]'(by omega))), ?_, rfl, ?_⟩
    · simp only [entryVars, List.mem_cons, List.mem_append, List.mem_map]
      refine .inr (.inl ⟨(f_d.inputs[k], vs[k]'(by omega)), List.mem_iff_getElem.2 ⟨k, by simp; omega, by simp⟩, ?_⟩)
      rw [e]
    · subst hτ
      have hf := fits_of_hasLayout (D := D) (v := .lit (vs[k]'(by omega))) (τ := (vs[k]'(by omega)).toType)
        (by simp [PL.Value.HasLayout, PL.Value.layout, BC.Literal.Val.toType]) (.lit rfl)
      rcases hc with h | h
      · rw [← h]; exact hf
      · rw [← h]
        convert hf using 1
        cases vs[k]'(by omega) <;> simp [layoutOf, Ty.shape, Literal.Ty.shape, BC.Literal.Val.toType, BC.Literal.Val.ty]
  · cases e
    exact ⟨(outVar, .bot f_d.output), by simp [entryVars], rfl, hbot _ hwfo⟩

/-- The body of a general entry runs to `entryPost`, from the contracts, its first frame, and the registry at the
    start world. -/
theorem entry_wp_of (hD : D.WellFormed) {f : String} {f_d : FunDecl} {vs : List BC.Literal.Val}
    {lits : List BC.Literal.Ty} {S_e : PL.State} (hf : D.HasFunDecl f f_d) (hlft : f_d.lifetimes = [])
    (htv : f_d.typeVars = []) (hin : f_d.inputs.map Prod.snd = lits.map Ty.lit)
    (hvs : List.Forall₂ (fun (c : BC.Literal.Val) (l : BC.Literal.Ty) => c.HasType (.lit l)) vs lits)
    (hA : PL.AllocFrame ⟨∅, []⟩ (entryVars f_d vs).reverse S_e) :
    ContractsI GF D hD ∗ curEnv S_e.env ∗ frameLaid D ⟨some, Ty.var⟩ S_e.env f_d.env ∗
      PL.Logic.frameCells S_e.env (entryVars f_d vs).reverse ∗
      IslandsG.Cl (interp := interpI (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)) startW iprop(
        liftI (IslandsEx.StackTop (GF := GF) (C := CI)
          (interp := interpI (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)) 0 ∅ ∅ ∅ startW) ∗
        liftI (HiddenHalf (GF := GF) ∅) ∗
        liftI (IslandsExTok.DeadEx 0) ∗ RdI) ⊢
        wpB D f_d.body (entryPost (GF := GF)) := by
  set vars := entryVars f_d vs with hvars
  have hwf := hD.funDecl hf
  have hnames : vars.map Prod.fst = outVar :: (f_d.inputs ++ f_d.locals).map Prod.fst := names_entry hin hvs
  have hnd0 : (vars.map Prod.fst).Nodup := hnames ▸ names_nodup hwf
  have hwfE : ∀ τ : Ty, τ.WellFormed D f_d.tyVarCtx → τ.WellFormed D .empty := fun τ h =>
    (Ty.WellFormed.names_congr (by simp [FunDecl.tyVarCtx, TyVarCtx.empty, htv]) τ).1 h
  have hwfl : ∀ q ∈ f_d.locals, q.2.WellFormed D .empty := fun q hq =>
    hwfE _ (hwf.typesWf _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_right _ hq))))
  have hwfo : f_d.output.WellFormed D .empty :=
    hwfE _ (hwf.typesWf _ (List.mem_append_right _ (List.mem_singleton_self _)))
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
    entry_envOwnI (GF := GF) (D := D) (E := S_e.env) hin hvs hwfl hwfo
  ihave Hcl := clG_mono (sep_mono_left hown) $$ Hcl
  iapply PL.Logic.wpB_post_state (entry_exit (GF := GF) (D := D) hwf.validLftCtx)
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

/-- The start of a general entry from the model. -/
theorem entry_start [GhostMapG GF Nat (Pin World CI) NMap] [GhostMapG GF Nat CI NMap]
    [GhostMapG GF Nat (Finset Slot × List Slot) NMap] [GhostMapG GF Nat (ℚ × CI) NMap] [GhostMapG GF Nat (BorrowCheck.BL.Islands2.Seat.Cert CI) NMap] [GhostMapG GF Nat (Slot × CI × Finset (BorrowCheck.BL.Islands2.End CI)) NMap] [GhostMapG GF Nat (Islands2.Lodger.Ct CI) NMap] [GhostMapG GF Nat (Nat × List Slot) NMap]
    [GhostMapG GF Atom Bool NMap] [GhostVarG GF (Finset Atom)] [GhostMapG GF Nat (ExEntry CI) NMap] (hD : D.WellFormed)
    {f : String} {vs : List BC.Literal.Val} {S_e : PL.State} {b : Block} (hinit : ProgramInitG D f vs S_e b) :
    stateInterp D ⟨∅, []⟩ ∗ curEnv [] ⊢
      |==> ∃ R : Registry GF D, stateInterp D S_e ∗ (ContractsR R hD -∗ wpB D b (entryPost (GF := GF))) := by
  cases hinit with
  | @init f_d lits hf hlft htv hin hvs hA hb =>
  subst hb
  set vars := entryVars f_d vs with hvars
  have hwf := hD.funDecl hf
  have hnames : vars.map Prod.fst = outVar :: (f_d.inputs ++ f_d.locals).map Prod.fst := names_entry hin hvs
  have hnd0 : (vars.map Prod.fst).Nodup := hnames ▸ names_nodup hwf
  have hnd : (vars.reverse.map Prod.fst).Nodup := by rw [List.map_reverse]; exact List.nodup_reverse.2 hnd0
  have hwfE : ∀ τ : Ty, τ.WellFormed D f_d.tyVarCtx → τ.WellFormed D .empty := fun τ h =>
    (Ty.WellFormed.names_congr (by simp [FunDecl.tyVarCtx, TyVarCtx.empty, htv]) τ).1 h
  have hwfl : ∀ q ∈ f_d.locals, q.2.WellFormed D .empty := fun q hq =>
    hwfE _ (hwf.typesWf _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_right _ hq))))
  have hwfo : f_d.output.WellFormed D .empty :=
    hwfE _ (hwf.typesWf _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have hlay : ∀ q ∈ vars.reverse, ∃ τ, q.2.HasLayout D τ ∧ τ.WellFormed D .empty := by
    intro q hq
    simp only [hvars, entryVars, List.mem_reverse, List.mem_cons, List.mem_append, List.mem_map] at hq
    rcases hq with rfl | ⟨r, -, rfl⟩ | ⟨r, hr, rfl⟩
    · exact ⟨_, by simp [PL.Value.HasLayout, PL.Value.layout], hwfo⟩
    · exact ⟨r.2.toType, by simp [PL.Value.HasLayout, PL.Value.layout, BC.Literal.Val.toType], .lit rfl⟩
    · exact ⟨_, by simp [PL.Value.HasLayout, PL.Value.layout], hwfl r hr⟩
  have hlaid : ∀ q ∈ vars.reverse, q.2.Laid D := by
    intro q hq
    simp only [hvars, entryVars, List.mem_reverse, List.mem_cons, List.mem_append, List.mem_map] at hq
    rcases hq with rfl | ⟨r, -, rfl⟩ | ⟨r, hr, rfl⟩
    · exact .bot _
    · exact .lit _
    · exact .bot _
  have hsc : ∀ q ∈ vars.reverse, (∀ vs, q.2 ≠ .tuple vs) ∧ ∀ T c τs vs, q.2 ≠ .adt T c τs vs := by
    intro q hq
    simp only [hvars, entryVars, List.mem_reverse, List.mem_cons, List.mem_append, List.mem_map] at hq
    rcases hq with rfl | ⟨r, -, rfl⟩ | ⟨r, hr, rfl⟩ <;> exact ⟨fun _ => nofun, fun _ _ _ _ => nofun⟩
  have key : ∀ [RegG GF World CI] [Islands2.Lodger.RegLG GF CI] [RegExG GF CI], stateInterp D S_e ∗ curEnv S_e.env ∗ PL.Logic.frameCells S_e.env vars.reverse ∗
      ClStart (GF := GF) (D := D) ⊢
      ∃ R : Registry GF D, stateInterp D S_e ∗ (ContractsR R hD -∗ wpB D f_d.body (entryPost (GF := GF))) := by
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
    iintro ⟨HS, Hcur, Hcells, Hst⟩
    ihave ⟨HS, Hcells, #HLc⟩ := frameCells_laid (D := D) (S := S_e) (E := S_e.env) vars.reverse hsc $$ [HS Hcells]
    · iframe
    ihave #HFL := frameLaid_of_cells (D := D) (σ := ⟨some, Ty.var⟩) (E_f := S_e.env) (Ω := f_d.env)
      (entryVars_fits hin hvs hwfo hwfl) $$ HLc
    iexists registryM (D := D)
    iframe HS
    iintro HC
    iapply (entry_wp_of (GF := GF) hD hf hlft htv hin hvs hA)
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

end Entry

/-- BC is sound from a general entry: no lifetime or type parameter, literal inputs. -/
theorem bc_sound_entry_at {GF : BundledGFunctors} {D : DeclCtx} [AdtsDecls D] [InvGpreS GF]
    [GhostMapG GF (List Nat) (PL.Logic.CellKind × PL.Logic.Cell) PL.Logic.CellMapF] [GhostVarG GF PL.Env]
    [GhostMapG GF Nat BC.Ty PL.Logic.BlockMapF] [GhostMapG GF Nat (Pin World CI) NMap] [GhostMapG GF Nat CI NMap]
    [GhostMapG GF Nat (Finset Slot × List Slot) NMap] [GhostMapG GF Nat (ℚ × CI) NMap] [GhostMapG GF Nat (BorrowCheck.BL.Islands2.Seat.Cert CI) NMap] [GhostMapG GF Nat (Slot × CI × Finset (BorrowCheck.BL.Islands2.End CI)) NMap] [GhostMapG GF Nat (Islands2.Lodger.Ct CI) NMap] [GhostMapG GF Nat (Nat × List Slot) NMap]
    [GhostMapG GF Atom Bool NMap] [GhostVarG GF (Finset Atom)] [GhostMapG GF Nat (ExEntry CI) NMap]
    (hD : D.WellFormed) (hB : D.BorrowChecks) {f : String} {vs : List BC.Literal.Val}
    {S_e : PL.State} {b : Block} (hinit : ProgramInitG D f vs S_e b) :
    PL.Safe D (PL.Cfg.init b, S_e) ∧
      ∀ res S', PL.Steps D (PL.Cfg.init b, S_e) (⟨.fin (.res res), []⟩, S') → res = .return := by
  have T := sideT_closed hD
  have _ : PLDecls D := ⟨hD⟩
  obtain ⟨hD', hB'⟩ := hB.named
  refine PL.Logic.wpB_safe (GF := GF) 0 ?_
  intro _ _
  iintro
  imod PL.Logic.heap_init_empty (GF := GF) (D := D) with ⟨%inst, HS, Hcur⟩
  imod (entry_start hD hinit) $$ [HS Hcur] with ⟨%Rg, HS, Hwp⟩
  · iframe
  ihave HC := contractsR_closed Rg hD T hB'
  ispecialize Hwp $$ HC
  imodintro
  iexists inferInstance, _
  iframe HS Hwp
  iintro %res %S' HS %hres
  ipureintro
  exact hres

omit [Adts] in
theorem bc_sound_entry {GF : BundledGFunctors} {D : DeclCtx} [InvGpreS GF]
    [GhostMapG GF (List Nat) (PL.Logic.CellKind × PL.Logic.Cell) PL.Logic.CellMapF] [GhostVarG GF PL.Env]
    [GhostMapG GF Nat BC.Ty PL.Logic.BlockMapF] [GhostMapG GF Nat (Pin World CI) NMap] [GhostMapG GF Nat CI NMap]
    [GhostMapG GF Nat (Finset Slot × List Slot) NMap] [GhostMapG GF Nat (ℚ × CI) NMap] [GhostMapG GF Nat (BorrowCheck.BL.Islands2.Seat.Cert CI) NMap] [GhostMapG GF Nat (Slot × CI × Finset (BorrowCheck.BL.Islands2.End CI)) NMap] [GhostMapG GF Nat (Islands2.Lodger.Ct CI) NMap] [GhostMapG GF Nat (Nat × List Slot) NMap]
    [GhostMapG GF Atom Bool NMap] [GhostVarG GF (Finset Atom)] [GhostMapG GF Nat (ExEntry CI) NMap] :
    letI : Adts := Adts.ofDeclsNom D
    haveI : AdtsDecls D := AdtsDecls.ofDeclsNom D
    D.WellFormed → D.BorrowChecks →
    ∀ {f : String} {vs : List BC.Literal.Val} {S_e : PL.State} {b : Block}, ProgramInitG D f vs S_e b →
    PL.Safe D (PL.Cfg.init b, S_e) ∧
      ∀ res S', PL.Steps D (PL.Cfg.init b, S_e) (⟨.fin (.res res), []⟩, S') → res = .return :=
  fun hD hB _ _ _ _ hinit =>
    @bc_sound_entry_at (Adts.ofDeclsNom D) GF D (AdtsDecls.ofDeclsNom D) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hD hB _ _ _ _ hinit

end BorrowCheck.BL.AdequacyI
