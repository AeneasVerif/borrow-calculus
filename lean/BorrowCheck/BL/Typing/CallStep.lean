module

public import BorrowCheck.BL.Typing.HeapPL
public import BorrowCheck.BL.Typing.BCLevel
public import BorrowCheck.BL.Typing.EntryPL
public import BorrowCheck.PL.Logic.Call
public import BorrowCheck.PL.Logic.Match
public import BorrowCheck.PL.Logic.Frame
public import BorrowCheck.PL.Logic.Init
public import BorrowCheck.PL.Proofs.Determinism.Comparison
public import BorrowCheck.BC.Proofs.Declarations

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! A call in the pointer language, in the vocabulary of the logic: the cells of the callee's frame, the
    body, and the return into the caller's place. No world, no types. -/

namespace BorrowCheck.BL

variable [Adts]

open BorrowCheck.BC FromBC
open BorrowCheck.PL.Logic (PLHeapGS WpGS wp wpB pointsTo curEnv stateInterp)
open Iris
open Iris.BI

/-- The variables of the frame of a call with their first values: the output variable and the locals
    uninitialised, the inputs holding the arguments. -/
def callVars (f_d : FunDecl) (σ : Subst) (vs : List PL.Value) : List (String × PL.Value) :=
  (outVar, .bot (f_d.output.subst σ)) :: (f_d.inputs.zip vs).map (fun q => (q.1.1, q.2)) ++
    f_d.locals.map (fun q => (q.1, .bot (q.2.subst σ)))

section Frames

theorem topBlocks_frame {E : PL.Env} : ∀ {xs : List String} {bs : List PL.BlockId}, xs.length = bs.length →
    PL.Logic.topBlocks (List.zipWith PL.EnvElem.binding xs bs ++ .frame :: E) = bs
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | x :: xs, b :: bs, h => by
    simp only [List.zipWith_cons_cons, List.cons_append, PL.Logic.topBlocks]
    rw [topBlocks_frame (by simpa using h)]

theorem popFrame_exists {E : PL.Env} : ∀ {xs : List String} {bs : List PL.BlockId} {H : PL.Heap},
    ∃ H', PL.PopFrame ⟨H, List.zipWith PL.EnvElem.binding xs bs ++ .frame :: E⟩ ⟨H', E⟩
  | [], _, H => ⟨H, .frame (by simp) rfl⟩
  | _ :: _, [], H => ⟨H, .frame (by simp) rfl⟩
  | x :: xs, b :: bs, H => by
    obtain ⟨H', h⟩ := popFrame_exists (E := E) (xs := xs) (bs := bs) (H := H)
    exact ⟨_, .binding (x := x) (id_block := b) (by simp) h rfl rfl⟩

end Frames

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [PLDecls D] [AdtsDecls D]

section Cells

omit [PLHeapGS GF] [WpGS GF] in
theorem Fits.hasLayout {v : PL.Value} {L : Layout BC.Shape} (h : Fits D v L) :
    ∃ τ, v.HasLayout D τ ∧ τ.WellFormed D .empty := by
  obtain ⟨_, ⟨τ₀, h0, hc⟩, hw, -⟩ := h
  exact ⟨τ₀, h0, Compat.wf_bwd hc PLDecls.wf hw⟩

omit [WpGS GF] in
theorem bigSepL_spt {S : PL.State} {α : Type} {ℓ : α → PLoc} {g : α → PL.Value} : ∀ l : List α,
    stateInterp D S ∗ ([∗list] a ∈ l, pointsTo (ℓ a).kind (ℓ a).path (g a)) ⊢
      |==> (stateInterp D S ∗ [∗list] a ∈ l, Mem.pt (GF := GF) (ℓ a) (g a))
  | [] => by
    iintro ⟨HS, -⟩
    imodintro
    iframe HS
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | a :: l => by
    iintro ⟨HS, Ha, Hl⟩
    imod pointsTo_spt (D := D) (k := (ℓ a).kind) (g a) (ℓ a).path $$ [HS Ha] with ⟨HS, Ha⟩
    · iframe
    imod bigSepL_spt l $$ [HS Hl] with ⟨HS, Hl⟩
    · iframe
    imodintro
    iframe HS
    iapply BigSepL.bigSepL_cons.2
    iframe

omit [WpGS GF] in
theorem bigSepL_unspt {S : PL.State} {α : Type} {ℓ : α → PLoc} : ∀ l : List α,
    stateInterp D S ∗ ([∗list] a ∈ l, ∃ v, Mem.pt (GF := GF) (ℓ a) v) ⊢
      |==> (stateInterp D S ∗ [∗list] a ∈ l, ∃ v, pointsTo (ℓ a).kind (ℓ a).path v)
  | [] => by
    iintro ⟨HS, -⟩
    imodintro
    iframe HS
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | a :: l => by
    iintro ⟨HS, ⟨%v, Ha⟩, Hl⟩
    imod spt_pointsTo (D := D) (k := (ℓ a).kind) v (ℓ a).path $$ [HS Ha] with ⟨HS, Ha⟩
    · iframe
    imod bigSepL_unspt l $$ [HS Hl] with ⟨HS, Hl⟩
    · iframe
    imodintro
    iframe HS
    iapply BigSepL.bigSepL_cons.2
    isplitl [Ha]
    · iexists v
      iexact Ha
    · iexact Hl

omit [WpGS GF] in
theorem laid_of_pt_all {S : PL.State} {ℓ : PLoc} {v : PL.Value} :
    stateInterp D S ∗ Mem.pt (GF := GF) ℓ v ⊢
      stateInterp D S ∗ Mem.pt (GF := GF) ℓ v ∗ □ (∀ L, ⌜Fits D v L⌝ → Mem.laid (GF := GF) ℓ L) := by
  by_cases h : ∃ L₀, Fits D v L₀
  · obtain ⟨L₀, h₀⟩ := h
    refine (laid_of_pt h₀).trans (sep_mono_right (sep_mono_right ?_))
    iintro #Hl
    imodintro
    iintro %L %hL
    rw [← Fits.unique h₀ hL]
    iexact Hl
  · iintro ⟨HS, Hp⟩
    iframe
    imodintro
    iintro %L %hL
    exact (h ⟨L, hL⟩).elim

omit [WpGS GF] in
theorem bigSepL_laid_all {S : PL.State} {E_f : PL.Env} : ∀ l : List (String × PL.Value),
    stateInterp D S ∗ ([∗list] q ∈ l, Mem.pt (GF := GF) (envLoc E_f q.1) q.2) ⊢
      stateInterp D S ∗ ([∗list] q ∈ l, Mem.pt (GF := GF) (envLoc E_f q.1) q.2) ∗
        □ ([∗list] q ∈ l, ∀ L, ⌜Fits D q.2 L⌝ → Mem.laid (GF := GF) (envLoc E_f q.1) L)
  | [] => by
    iintro ⟨HS, Hl⟩
    iframe
    imodintro
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | q :: l => by
    iintro ⟨HS, Hq, Hl⟩
    ihave ⟨HS, Hq, #Hq'⟩ := laid_of_pt_all (D := D) (S := S) (ℓ := envLoc E_f q.1) (v := q.2) $$ [HS Hq]
    · iframe
    ihave ⟨HS, Hl, #Hl'⟩ := bigSepL_laid_all (S := S) (E_f := E_f) l $$ [HS Hl]
    · iframe
    iframe HS
    isplitl [Hq Hl]
    · iapply BigSepL.bigSepL_cons.2
      iframe
    · imodintro
      iapply BigSepL.bigSepL_cons.2
      isplitl []
      · iexact Hq'
      · iexact Hl'

omit [WpGS GF] in
theorem frameLaid_of_cells {σ : Subst} {E_f : PL.Env} {Ω : Env} {l : List (String × PL.Value)}
    (h : ∀ x τ, (x, τ) ∈ Ω.bindings → ∃ q ∈ l, q.1 = x ∧ Fits D q.2 (layoutOf (τ.subst σ))) :
    □ ([∗list] q ∈ l, ∀ L, ⌜Fits D q.2 L⌝ → Mem.laid (GF := GF) (envLoc E_f q.1) L) ⊢
      frameLaid (GF := GF) D σ E_f Ω := by
  unfold frameLaid
  iintro #H
  imodintro
  iintro %x %τ %hm
  obtain ⟨q, hq, rfl, hf⟩ := h x τ hm
  ihave Hq := (BigSepL.bigSepL_mem (Φ := fun q : String × PL.Value =>
    iprop(∀ L, ⌜Fits D q.2 L⌝ → Mem.laid (GF := GF) (envLoc E_f q.1) L)) hq) $$ H
  iapply Hq $$ %_ %hf

omit [PLHeapGS GF] [WpGS GF] in
theorem callVars_fits {f_d : FunDecl} {σ : Subst} {vs : List PL.Value} (hin : vs.length = f_d.inputs.length)
    (hwfo : (f_d.output.subst σ).WellFormed D .empty) (hwfl : ∀ r ∈ f_d.locals, (r.2.subst σ).WellFormed D .empty)
    (hfit : ∀ k (h₁ : k < vs.length) (h₂ : k < f_d.inputs.length),
      Fits D vs[k] (layoutOf (f_d.inputs[k].2.subst σ))) :
    ∀ x τ, (x, τ) ∈ f_d.env.bindings → ∃ q ∈ callVars f_d σ vs, q.1 = x ∧ Fits D q.2 (layoutOf (τ.subst σ)) := by
  have hbot : ∀ t : Ty, t.WellFormed D .empty → Fits D (.bot t) (layoutOf (Ty.bot t)) := fun t ht => by
    have := fits_of_hasLayout (D := D) (v := .bot t) (τ := t) (by simp [PL.Value.HasLayout, PL.Value.layout]) ht
    simpa [layoutOf, Ty.shape] using this
  intro x τ hm
  simp only [FunDecl.env, List.mem_append, List.mem_map, List.mem_reverse, List.mem_singleton] at hm
  rcases hm with (⟨p, hp, e⟩ | hp) | e
  · cases e
    refine ⟨(p.1, .bot (p.2.subst σ)), ?_, rfl, ?_⟩
    · simp only [callVars, List.cons_append, List.mem_cons, List.mem_append, List.mem_map]
      exact .inr (.inr ⟨p, hp, rfl⟩)
    · simpa [Ty.subst] using hbot _ (hwfl p hp)
  · obtain ⟨k, hk, e⟩ := List.getElem_of_mem hp
    refine ⟨(f_d.inputs[k].1, vs[k]'(by omega)), ?_, by rw [e], ?_⟩
    swap
    · have := hfit k (by omega) hk
      rw [e] at this
      exact this
    simp only [callVars, List.cons_append, List.mem_cons, List.mem_append, List.mem_map]
    refine .inr (.inl ⟨(f_d.inputs[k], vs[k]'(by omega)), List.mem_iff_getElem.2 ⟨k, by simp; omega, by simp⟩, rfl⟩)
  · cases e
    refine ⟨(outVar, .bot (f_d.output.subst σ)), by simp [callVars], rfl, ?_⟩
    simpa [Ty.subst] using hbot _ hwfo

omit [WpGS GF] [PLDecls D] in
theorem spt_pointsTo_of {k : PL.Logic.CellKind} {π : PL.Path} {v : PL.Value} (hv : ∀ vs, v ≠ .tuple vs)
    (ha : ∀ T c τs vs, v ≠ .adt T c τs vs) : spt (GF := GF) k v π ⊢ pointsTo k π v := by
  cases v <;> simp only [spt] <;> first | exact .rfl | exact absurd rfl (hv _) | exact absurd rfl (ha _ _ _ _)

omit [WpGS GF] in
theorem frameCells_laid {S : PL.State} {E : PL.Env} : ∀ (l : List (String × PL.Value)),
    (∀ q ∈ l, (∀ vs, q.2 ≠ .tuple vs) ∧ ∀ T c τs vs, q.2 ≠ .adt T c τs vs) →
    stateInterp D S ∗ PL.Logic.frameCells E l ⊢
      stateInterp D S ∗ PL.Logic.frameCells E l ∗
        □ ([∗list] q ∈ l, ∀ L, ⌜Fits D q.2 L⌝ → Mem.laid (GF := GF) (envLoc E q.1) L)
  | [], _ => by
    iintro ⟨HS, Hl⟩
    iframe
    imodintro
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | q :: l, h => by
    obtain ⟨hv, ha⟩ := h q List.mem_cons_self
    have ih := frameCells_laid (S := S) (E := E) l (fun r hr => h r (List.mem_cons_of_mem _ hr))
    simp only [PL.Logic.frameCells] at ih ⊢
    iintro ⟨HS, ⟨%b, %hb, Hq⟩, Hl⟩
    ihave Hq := pointsTo_spt_of (GF := GF) (k := .stack) (π := ⟨b, []⟩) hv ha $$ Hq
    ihave ⟨HS, Hq, #Hq'⟩ := laid_of_pt_all (D := D) (S := S) (ℓ := ⟨.stack, ⟨b, []⟩⟩) (v := q.2) $$ [HS Hq]
    · iframe
    ihave Hq := spt_pointsTo_of (GF := GF) (k := .stack) (π := ⟨b, []⟩) hv ha $$ Hq
    ihave ⟨HS, Hl, #Hl'⟩ := ih $$ [HS Hl]
    · iframe
    iframe HS
    isplitl [Hq Hl]
    · iapply BigSepL.bigSepL_cons.2
      isplitl [Hq]
      · iexists b
        iframe Hq
        ipureintro
        exact hb
      · iexact Hl
    · imodintro
      iapply BigSepL.bigSepL_cons.2
      isplitl []
      · rw [envLoc_eq hb]
        iexact Hq'
      · iexact Hl'

omit [PLHeapGS GF] [WpGS GF] [PLDecls D] in
theorem bigSepL_frame {E_f : PL.Env} {Ψ : PLoc → IProp GF} :
    ∀ {l : List (String × PL.Value)} {bs : List PL.BlockId} (hl : l.length = bs.length),
      (∀ i (hi : i < l.length), E_f.lookup l[i].1 = some (bs[i]'(hl ▸ hi))) →
      ([∗list] q ∈ l, Ψ (envLoc E_f q.1)) ⊢ [∗list] b ∈ bs, Ψ ⟨.stack, ⟨b, []⟩⟩
  | [], [], _, _ => .rfl
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl
  | q :: l, b :: bs, hl, h => by
    have h0 : E_f.lookup q.1 = some b := h 0 (by simp)
    refine sep_mono (by simp only [envLoc_eq h0]; exact .rfl) (bigSepL_frame (by simpa using hl) fun i hi => ?_)
    have := h (i + 1) (by simpa using hi)
    simp only [List.getElem_cons_succ] at this
    exact this

end Cells

/-- The common part of a direct call and of a call through a pointer: `step` is PL's rule for the statement,
    given the initialisation (with the extra fact `Ext` about the state), the return and the postcondition. -/
theorem wp_call_gen {E : PL.Env} {p : BC.Place} {f : String} {αs : List Lifetime} {τs : List Ty}
    {ops : List Operand} {f_d : FunDecl} {P Q : IProp GF} {P' : List PL.Value → IProp GF}
    {R : PL.Env → IProp GF} {Φ : Result → IProp GF} {s : Statement} {Ext : PL.State → Prop}
    (step : ∀ (P₀ Q₀ R₀ : IProp GF) (Φ₀ : Result → IProp GF),
      (∀ S, ⊢@{IProp GF} stateInterp D S -∗ P₀ ={⊤}=∗
        ⌜Ext S ∧ ∃ S_e b, PL.CallInit D S f αs τs ops S_e b⌝ ∗
        ▷ ∀ S_e b, ⌜PL.CallInit D S f αs τs ops S_e b⌝ ={⊤}=∗ stateInterp D S_e ∗
          wpB D b (fun res => iprop(⌜res = .return⌝ ∗ R₀))) →
      (∀ S₁, ⊢@{IProp GF} stateInterp D S₁ -∗ R₀ ={⊤}=∗ ∃ v_out S₂ v_dest k π,
        ⌜PL.EvalOp D S₁ (.move BC.outPlace) v_out ∧ PL.PopFrame S₁ S₂ ∧ PL.Place D S₂ p v_dest π ∧
          PL.ValuesCompatible D v_out v_dest⌝ ∗
        stateInterp D S₂ ∗ pointsTo k π v_dest ∗ (pointsTo k π v_out -∗ Q₀)) →
      (∀ res S, stateInterp D S ∗ Φ₀ res ⊢ |={⊤}=> (stateInterp D S ∗ Φ res)) →
      P₀ ∗ (Q₀ -∗ Φ₀ .unit) ⊢ wp D s Φ)
    (hf : D.HasFunDecl f f_d) (hα : αs.length = f_d.lifetimes.length) (hτ : τs.length = f_d.typeVars.length)
    (hnd : ∀ vs : List PL.Value, vs.length = f_d.inputs.length →
      ((callVars f_d (f_d.substParams (αs.map some) τs) vs).map Prod.fst).Nodup)
    (hwf : ∀ τ ∈ f_d.output :: (f_d.inputs ++ f_d.locals).map Prod.snd,
      (τ.subst (f_d.substParams (αs.map some) τs)).WellFormed D .empty)
    (hops : ∀ S, stateInterp D S ∗ curEnv E ∗ P ⊢ |==> ∃ vs : List PL.Value,
      ⌜Ext S ∧ List.Forall₂ (PL.EvalOp D S) ops vs ∧ vs.length = f_d.inputs.length ∧
        ∀ k (h₁ : k < vs.length) (h₂ : k < f_d.inputs.length),
          Fits D vs[k] (layoutOf (f_d.inputs[k].2.subst (f_d.substParams (αs.map some) τs)))⌝ ∗
      stateInterp D S ∗ curEnv E ∗ P' vs) :
    curEnv E ∗ P ∗
      (∀ vs : List PL.Value, ⌜vs.length = f_d.inputs.length⌝ →
        ▷ ∀ E_f, ⌜FrameOn E ((callVars f_d (f_d.substParams (αs.map some) τs) vs).map Prod.fst) E_f⌝ →
          curEnv E_f -∗ P' vs -∗ frameLaid D (f_d.substParams (αs.map some) τs) E_f f_d.env -∗
          ([∗list] q ∈ callVars f_d (f_d.substParams (αs.map some) τs) vs,
            Mem.pt (GF := GF) (envLoc E_f q.1) q.2) -∗
          wpB D (Block.subst (f_d.substParams (αs.map some) τs) f_d.body)
            (fun res => iprop(⌜res = .return⌝ ∗ R E_f))) ∗
      (∀ vs : List PL.Value, ⌜vs.length = f_d.inputs.length⌝ → ∀ E_f, R E_f ==∗ ∃ v_out, curEnv E_f ∗
          Mem.pt (GF := GF) (envLoc E_f outVar) v_out ∗
          ([∗list] q ∈ (callVars f_d (f_d.substParams (αs.map some) τs) vs).tail,
            ∃ v, Mem.pt (GF := GF) (envLoc E_f q.1) v) ∗
          (|==> ∃ (ℓp : PLoc) (L : Layout BC.Shape) (Rp : IProp GF),
            ⌜Fits D v_out L ∧ ∀ S v', ⊢@{IProp GF} stateInterp D S -∗ curEnv E -∗ Rp -∗
              pointsTo ℓp.kind ℓp.path v' -∗ ⌜PL.Place D S p v' ℓp.path⌝⌝ ∗
            Rp ∗ Mem.cell (GF := GF) ℓp L ∗ (curEnv E -∗ Rp -∗ Mem.pt (GF := GF) ℓp v_out -∗ Q))) ∗
      (Q -∗ Φ .unit) ⊢
    wp D s Φ := by
  set σ := f_d.substParams (αs.map some) τs with hσ
  let Ret : List PL.Value → IProp GF := fun vs => iprop(∀ E_f, R E_f ==∗ ∃ v_out, curEnv E_f ∗
    Mem.pt (GF := GF) (envLoc E_f outVar) v_out ∗
    ([∗list] q ∈ (callVars f_d σ vs).tail, ∃ v, Mem.pt (GF := GF) (envLoc E_f q.1) v) ∗
    (|==> ∃ (ℓp : PLoc) (L : Layout BC.Shape) (Rp : IProp GF),
      ⌜Fits D v_out L ∧ ∀ S v', ⊢@{IProp GF} stateInterp D S -∗ curEnv E -∗ Rp -∗
        pointsTo ℓp.kind ℓp.path v' -∗ ⌜PL.Place D S p v' ℓp.path⌝⌝ ∗
      Rp ∗ Mem.cell (GF := GF) ℓp L ∗ (curEnv E -∗ Rp -∗ Mem.pt (GF := GF) ℓp v_out -∗ Q)))
  let Body : IProp GF := iprop(∀ vs : List PL.Value, ⌜vs.length = f_d.inputs.length⌝ →
    ▷ ∀ E_f, ⌜FrameOn E ((callVars f_d σ vs).map Prod.fst) E_f⌝ → curEnv E_f -∗ P' vs -∗ frameLaid D σ E_f f_d.env -∗
      ([∗list] q ∈ callVars f_d σ vs, Mem.pt (GF := GF) (envLoc E_f q.1) q.2) -∗
      wpB D (Block.subst σ f_d.body) (fun res => iprop(⌜res = .return⌝ ∗ R E_f)))
  let RetAll : IProp GF := iprop(∀ vs : List PL.Value, ⌜vs.length = f_d.inputs.length⌝ → Ret vs)
  let R' : IProp GF := iprop(∃ (vs : List PL.Value) (E_f : PL.Env),
    ⌜vs.length = f_d.inputs.length ∧ FrameOn E ((callVars f_d σ vs).map Prod.fst) E_f⌝ ∗ R E_f ∗ Ret vs)
  let Q' : IProp GF := iprop(∃ (ℓ : PLoc) (v : PL.Value), pointsTo ℓ.kind ℓ.path v ∗ (Mem.pt (GF := GF) ℓ v -∗ Q))
  let Φ₀ : Result → IProp GF := fun res => iprop(∃ (ℓ : PLoc) (v : PL.Value), pointsTo ℓ.kind ℓ.path v ∗
    (Mem.pt (GF := GF) ℓ v -∗ Φ res))
  have hmem : ∀ vs : List PL.Value, (hin : vs.length = f_d.inputs.length) → ∀ q ∈ callVars f_d σ vs,
      q = (outVar, .bot (f_d.output.subst σ)) ∨
      (∃ k, ∃ hk : k < vs.length, q = ((f_d.inputs[k]'(by omega)).1, vs[k])) ∨
      (∃ r ∈ f_d.locals, q = (r.1, .bot (r.2.subst σ))) := by
    intro vs hin q hq
    simp only [callVars, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at hq
    rcases hq with h | ⟨⟨a, b⟩, hab, rfl⟩ | ⟨r, hr, rfl⟩
    · exact .inl h
    · obtain ⟨k, hk, he⟩ := List.getElem_of_mem hab
      simp only [List.getElem_zip, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact .inr (.inl ⟨k, by simp at hk; omega, rfl⟩)
    · exact .inr (.inr ⟨r, hr, rfl⟩)
  have hwfo : (f_d.output.subst σ).WellFormed D .empty := hwf _ List.mem_cons_self
  have hwfi : ∀ k (hk : k < f_d.inputs.length), ((f_d.inputs[k]).2.subst σ).WellFormed D .empty :=
    fun k hk => hwf _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_append_left _ (List.getElem_mem hk))))
  have hwfl : ∀ r ∈ f_d.locals, (r.2.subst σ).WellFormed D .empty :=
    fun r hr => hwf _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_append_right _ hr)))
  have hpost : ∀ res S, stateInterp D S ∗ Φ₀ res ⊢ |={⊤}=> (stateInterp D S ∗ Φ res) := by
    intro res S
    iintro ⟨HS, %ℓ, %v, Hpt, HΦ⟩
    imod pointsTo_spt (D := D) (k := ℓ.kind) v ℓ.path $$ [HS Hpt] with ⟨HS, Hpt⟩
    · iframe
    imodintro
    iframe HS
    iapply HΦ $$ Hpt
  have hinit : ∀ S, ⊢@{IProp GF} stateInterp D S -∗ iprop(curEnv E ∗ P ∗ Body ∗ RetAll) ={⊤}=∗
      ⌜Ext S ∧ ∃ S_e b, PL.CallInit D S f αs τs ops S_e b⌝ ∗
      ▷ ∀ S_e b, ⌜PL.CallInit D S f αs τs ops S_e b⌝ ={⊤}=∗ stateInterp D S_e ∗
        wpB D b (fun res => iprop(⌜res = .return⌝ ∗ R')) := by
    intro S
    iintro HS ⟨Hcur, HP, Hbody, HRet⟩
    imod hops S $$ [HS Hcur HP] with ⟨%vs, %⟨hx, hvs, hin, hfit⟩, HS, Hcur, HP⟩
    · iframe
    have hlen : ops.length = vs.length := hvs.length_eq
    have hev : ∀ k (hk : k < ops.length), PL.EvalOp D S ops[k] (vs[k]'(hlen ▸ hk)) :=
      fun k hk => (List.forall₂_iff_get.1 hvs).2 k hk _
    set vars := callVars f_d σ vs with hvars
    have hlay : ∀ q ∈ vars.reverse, ∃ τ, q.2.HasLayout D τ ∧ τ.WellFormed D .empty := by
      intro q hq
      rcases hmem vs hin q (List.mem_reverse.1 hq) with rfl | ⟨k, hk, rfl⟩ | ⟨r, hr, rfl⟩
      · exact ⟨_, by simp [PL.Value.HasLayout, PL.Value.layout], hwfo⟩
      · exact Fits.hasLayout (hfit k hk (by omega))
      · exact ⟨_, by simp [PL.Value.HasLayout, PL.Value.layout], hwfl r hr⟩
    have hndr : (vars.reverse.map Prod.fst).Nodup := by
      rw [List.map_reverse]; exact List.nodup_reverse.2 (hnd vs hin)
    icases +keep PL.Logic.curEnv_agree $$ HS Hcur with %hE
    icases +keep PL.Logic.stateInterp_laid $$ HS with %hS
    have hcomp : ∀ k (hk : k < ops.length), (vs[k]'(hlen ▸ hk)).Compatible D
        ((f_d.inputs[k]'(by omega)).2.subst σ) :=
      fun k hk => (hfit k (by omega) (by omega)).compatible (hwfi k (by omega)) rfl
    have hlaid : ∀ q ∈ vars.reverse, q.2.Laid D := by
      intro q hq
      rcases hmem vs hin q (List.mem_reverse.1 hq) with rfl | ⟨k, hk, rfl⟩ | ⟨r, hr, rfl⟩
      · exact .bot _
      · exact hS.evalOp (hev k (by omega))
      · exact .bot _
    ispecialize Hbody $$ %vs %hin
    ispecialize HRet $$ %vs %hin
    imodintro
    isplitr
    · ipureintro
      obtain ⟨S_e, hA⟩ := PL.Logic.AllocFrame.exists S vars.reverse
      exact ⟨hx, S_e, _, .init hf rfl rfl hα hτ rfl hlen hin hev rfl hcomp rfl hA rfl⟩
    iintro !> %S_e %b %hc
    cases hc with
    | @init f_d' inputs locals m vs' σ' vars' hf' hin' hloc' hα' hτ' hm hops' hinputs hev' hσ' hcomp' hvars'
        hA hb =>
      obtain rfl := hf.unique hf'
      subst hin' hloc' hm hσ' hvars' hb
      obtain rfl : vs = vs' := List.ext_getElem (by omega) fun k h₁ h₂ =>
        PL.EvalOp.deterministic (hev k (by omega)) _ (hev' k (by omega))
      change PL.AllocFrame S vars.reverse S_e at hA
      obtain ⟨bs, hbl, hSe⟩ := allocFrame_env hA
      have hfr : FrameOn E (vars.map Prod.fst) S_e.env :=
        ⟨bs, by simpa using hbl, by rw [hSe, hE, List.map_reverse]⟩
      have hlaw := PL.Logic.allocFrame_law (GF := GF) (D := D) hA hndr hlay hlaid
      rw [hE] at hlaw
      imod hlaw $$ HS Hcur with ⟨HS, Hcur, Hcells⟩
      have hfc : PL.Logic.frameCells (GF := GF) S_e.env vars.reverse ⊢
          [∗list] q ∈ vars.reverse, pointsTo (envLoc S_e.env q.1).kind (envLoc S_e.env q.1).path q.2 := by
        unfold PL.Logic.frameCells
        refine BigSepL.bigSepL_mono fun _ => ?_
        iintro ⟨%b, %hb, Hp⟩
        rw [envLoc_eq hb]
        iexact Hp
      imod bigSepL_spt (ℓ := fun q : String × PL.Value => envLoc S_e.env q.1) (g := Prod.snd) vars.reverse
        $$ [HS Hcells] with ⟨HS, Hcells⟩
      · iframe HS
        iapply hfc $$ Hcells
      icases (BigSepL.bigSepL_perm (List.reverse_perm vars)).1 $$ Hcells with Hcells
      ihave ⟨HS, Hcells, #HLc⟩ := bigSepL_laid_all (D := D) (S := S_e) (E_f := S_e.env) vars $$ [HS Hcells]
      · iframe
      ihave #HFL := frameLaid_of_cells (D := D) (σ := σ) (Ω := f_d.env) (callVars_fits hin hwfo hwfl hfit) $$ HLc
      ispecialize Hbody $$ %S_e.env %hfr Hcur HP HFL Hcells
      imodintro
      iframe HS
      iapply (PL.Logic.wpB_wand (D := D)) $$ Hbody
      iintro %res ⟨%hr, HR⟩
      isplitr
      · ipureintro
        exact hr
      iexists vs, S_e.env
      iframe HR HRet
      ipureintro
      exact ⟨hin, hfr⟩
  have hret : ∀ S₁, ⊢@{IProp GF} stateInterp D S₁ -∗ R' ={⊤}=∗ ∃ v_out S₂ v_dest k π,
      ⌜PL.EvalOp D S₁ (.move BC.outPlace) v_out ∧ PL.PopFrame S₁ S₂ ∧ PL.Place D S₂ p v_dest π ∧
        PL.ValuesCompatible D v_out v_dest⌝ ∗
      stateInterp D S₂ ∗ pointsTo k π v_dest ∗ (pointsTo k π v_out -∗ Q') := by
    intro S₁
    iintro HS ⟨%vs, %E_f, %⟨hin, hfr⟩, HR, HRet⟩
    set vars := callVars f_d σ vs with hvars
    have hndr : (vars.reverse.map Prod.fst).Nodup := by
      rw [List.map_reverse]; exact List.nodup_reverse.2 (hnd vs hin)
    imod HRet $$ HR with ⟨%v_out, Hcur, Hout, Hcells, Hdest⟩
    icases +keep PL.Logic.curEnv_agree $$ HS Hcur with %hE₁
    obtain ⟨bs, hbl, hEf⟩ := hfr
    rw [← List.map_reverse] at hEf
    have hlen' : (vars.reverse.map Prod.fst).length = bs.length := by simp [hbl]
    have hlk : ∀ i (hi : i < vars.reverse.length),
        E_f.lookup vars.reverse[i].1 = some (bs[i]'(by rw [← hlen']; simpa using hi)) := by
      intro i hi
      have := lookup_frame (E := E) hndr hlen' i (by simpa using hi)
      simp only [List.getElem_map] at this
      rw [hEf]
      exact this
    obtain ⟨b₀, hb₀⟩ : ∃ b₀, E_f.lookup outVar = some b₀ := by
      have hm : outVar ∈ vars.reverse.map Prod.fst := by simp [vars, callVars]
      obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
      have := lookup_frame (E := E) hndr hlen' i hi
      rw [he] at this
      exact ⟨_, hEf ▸ this⟩
    have hout : envLoc E_f outVar = ⟨.stack, ⟨b₀, []⟩⟩ := envLoc_eq hb₀
    icases +keep spt_readC (D := D) (k := .stack) v_out (⟨b₀, []⟩ : PL.Path) $$ HS [Hout] with %hrc
    · rw [hout]
      iexact Hout
    have hevo : PL.EvalOp D S₁ (.move BC.outPlace) v_out :=
      .move rfl (.base rfl (hE₁ ▸ hb₀) hrc.read (.base rfl rfl rfl))
    have hall : iprop(Mem.pt (GF := GF) (envLoc E_f outVar) v_out ∗
        [∗list] q ∈ vars.tail, ∃ v, Mem.pt (GF := GF) (envLoc E_f q.1) v) ⊢
        [∗list] b ∈ bs, ∃ v, Mem.pt (GF := GF) (⟨.stack, ⟨b, []⟩⟩ : PLoc) v := by
      refine .trans ?_ ((BigSepL.bigSepL_perm (List.reverse_perm vars)).2.trans
        (bigSepL_frame (Ψ := fun ℓ => iprop(∃ v, Mem.pt (GF := GF) ℓ v)) (by simpa using hlen') hlk))
      exact sep_mono_left (exists_intro (Ψ := fun v => Mem.pt (GF := GF) (envLoc E_f outVar) v) v_out)
    obtain ⟨H', hpop⟩ := popFrame_exists (E := E) (xs := vars.reverse.map Prod.fst) (bs := bs) (H := S₁.heap)
    have hS₁ : S₁ = ⟨S₁.heap, List.zipWith PL.EnvElem.binding (vars.reverse.map Prod.fst) bs ++ .frame :: E⟩ := by
      rw [← hEf, ← hE₁]
    rw [← hS₁] at hpop
    have htop : PL.Logic.topBlocks S₁.env = bs := by
      rw [hE₁, hEf]
      exact topBlocks_frame hlen'
    imod bigSepL_unspt (ℓ := fun b : PL.BlockId => (⟨.stack, ⟨b, []⟩⟩ : PLoc)) bs $$ [HS Hout Hcells]
      with ⟨HS, Hcells⟩
    · iframe HS
      iapply hall
      iframe
    have hlaw := PL.Logic.popFrame_law (GF := GF) (D := D) hpop
    rw [htop, hE₁] at hlaw
    imod hlaw $$ HS Hcur Hcells with ⟨HS, Hcur⟩
    imod Hdest with ⟨%ℓp, %L, %Rp, %⟨hfit', hp⟩, HRp, Hc, Hw⟩
    imod cell_pointsTo $$ [HS Hc] with ⟨HS, %v_d, Hpt, %hvd⟩
    · iframe
    icases +keep hp _ v_d $$ HS Hcur HRp Hpt with %hpl
    imodintro
    iexists v_out, ⟨H', E⟩, v_d, ℓp.kind, ℓp.path
    isplitr
    · ipureintro
      exact ⟨hevo, hpop, hpl, hfit'.valuesCompatible hvd⟩
    iframe HS Hpt
    iintro Hpt
    iexists ℓp, v_out
    iframe Hpt
    iintro Hp
    iapply Hw $$ Hcur HRp Hp
  let P₀ : IProp GF := iprop(curEnv E ∗ P ∗ Body ∗ RetAll)
  refine Entails.trans ?_ (step P₀ Q' R' Φ₀ hinit hret hpost)
  have hQ : (Q -∗ Φ .unit) ⊢ (Q' -∗ Φ₀ .unit) := by
    iintro HΦ ⟨%ℓ, %v, Hpt, Hw⟩
    iexists ℓ, v
    iframe Hpt
    iintro Hp
    iapply HΦ
    iapply Hw $$ Hp
  iintro ⟨Hcur, HP, Hbody, HRet, HΦ⟩
  isplitl [Hcur HP Hbody HRet]
  · isplitl [Hcur]
    · iexact Hcur
    isplitl [HP]
    · iexact HP
    isplitl [Hbody]
    · iexact Hbody
    · iexact HRet
  · iapply hQ
    iexact HΦ

/-- A call. In the state at hand the operands are read, to values `vs` that fit the inputs; in whatever frame
    PL makes, the body runs from the cells of its variables to a `return` with `R`; from `R` come the output
    value and the cells of the frame, which is popped; back in the caller's environment the destination is
    found and written. -/
theorem wp_call_at {E : PL.Env} {p : BC.Place} {f : String} {αs : List Lifetime} {τs : List Ty}
    {ops : List Operand} {f_d : FunDecl} {P Q : IProp GF} {P' : List PL.Value → IProp GF}
    {R : PL.Env → IProp GF} {Φ : Result → IProp GF}
    (hf : D.HasFunDecl f f_d) (hα : αs.length = f_d.lifetimes.length) (hτ : τs.length = f_d.typeVars.length)
    (hnd : ∀ vs : List PL.Value, vs.length = f_d.inputs.length →
      ((callVars f_d (f_d.substParams (αs.map some) τs) vs).map Prod.fst).Nodup)
    (hwf : ∀ τ ∈ f_d.output :: (f_d.inputs ++ f_d.locals).map Prod.snd,
      (τ.subst (f_d.substParams (αs.map some) τs)).WellFormed D .empty)
    (hops : ∀ S, stateInterp D S ∗ curEnv E ∗ P ⊢ |==> ∃ vs : List PL.Value,
      ⌜List.Forall₂ (PL.EvalOp D S) ops vs ∧ vs.length = f_d.inputs.length ∧
        ∀ k (h₁ : k < vs.length) (h₂ : k < f_d.inputs.length),
          Fits D vs[k] (layoutOf (f_d.inputs[k].2.subst (f_d.substParams (αs.map some) τs)))⌝ ∗
      stateInterp D S ∗ curEnv E ∗ P' vs) :
    curEnv E ∗ P ∗
      (∀ vs : List PL.Value, ⌜vs.length = f_d.inputs.length⌝ →
        ▷ ∀ E_f, ⌜FrameOn E ((callVars f_d (f_d.substParams (αs.map some) τs) vs).map Prod.fst) E_f⌝ →
          curEnv E_f -∗ P' vs -∗ frameLaid D (f_d.substParams (αs.map some) τs) E_f f_d.env -∗
          ([∗list] q ∈ callVars f_d (f_d.substParams (αs.map some) τs) vs,
            Mem.pt (GF := GF) (envLoc E_f q.1) q.2) -∗
          wpB D (Block.subst (f_d.substParams (αs.map some) τs) f_d.body)
            (fun res => iprop(⌜res = .return⌝ ∗ R E_f))) ∗
      (∀ vs : List PL.Value, ⌜vs.length = f_d.inputs.length⌝ → ∀ E_f, R E_f ==∗ ∃ v_out, curEnv E_f ∗
          Mem.pt (GF := GF) (envLoc E_f outVar) v_out ∗
          ([∗list] q ∈ (callVars f_d (f_d.substParams (αs.map some) τs) vs).tail,
            ∃ v, Mem.pt (GF := GF) (envLoc E_f q.1) v) ∗
          (|==> ∃ (ℓp : PLoc) (L : Layout BC.Shape) (Rp : IProp GF),
            ⌜Fits D v_out L ∧ ∀ S v', ⊢@{IProp GF} stateInterp D S -∗ curEnv E -∗ Rp -∗
              pointsTo ℓp.kind ℓp.path v' -∗ ⌜PL.Place D S p v' ℓp.path⌝⌝ ∗
            Rp ∗ Mem.cell (GF := GF) ℓp L ∗ (curEnv E -∗ Rp -∗ Mem.pt (GF := GF) ℓp v_out -∗ Q))) ∗
      (Q -∗ Φ .unit) ⊢
    wp D (.call p f αs τs ops) Φ := by
  refine wp_call_gen (Ext := fun _ => True) (fun P₀ Q₀ R₀ Φ₀ hinit hret hpost => ?_) hf hα hτ hnd hwf
    (fun S => (hops S).trans (BIUpdate.mono (exists_mono fun vs => sep_mono_left
      (pure_mono fun h => ⟨trivial, h⟩)))) 
  refine Entails.trans ?_ ((PL.Logic.wp_call (P := P₀) (Q := Q₀) (R := R₀) (Φ := Φ₀) (fun S => ?_) hret).trans
    (PL.Logic.wp_post_state hpost))
  · exact .rfl
  · iintro HS HP
    imod hinit S $$ HS HP with ⟨%h, H⟩
    imodintro
    isplitr
    · ipureintro
      exact h.2
    · iexact H

end BorrowCheck.BL
