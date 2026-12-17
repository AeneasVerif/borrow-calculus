module

public import BorrowCheck.BL.Typing.CallStep

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L5: a call through a pointer whose callee is known only from the value read: the function and its declaration
    come with the operands. No world, no types. -/

namespace BorrowCheck.BL

variable [Adts]

open BorrowCheck.BC FromBC
open BorrowCheck.PL.Logic (PLHeapGS WpGS wp wpB pointsTo curEnv stateInterp)
open Iris
open Iris.BI

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [PLDecls D] [AdtsDecls D]

/-- The substitution of a callee read through a pointer at the type arguments `τp`: its lifetimes erased. -/
abbrev ptrSubst (f_d : FunDecl) (τp : List Ty) : Subst := f_d.substParams ((PL.FunDecl.erasedArgs f_d).map some) τp

/-- The type arguments of a pointer read: one per type parameter, closed and well formed. -/
def PtrArgs (D : DeclCtx) (f_d : FunDecl) (τp : List Ty) : Prop :=
  τp.length = f_d.typeVars.length ∧ ∀ τ ∈ τp, τ.WellFormed D .empty

/-- **A call through a pointer, the callee read with the operands.** In the state at hand the pointer and the
    operands are read: the pointer to a declared, non-generic `f`, the operands to values that fit its inputs; the
    rest is the direct call's, for whichever `f` was read. -/
theorem wp_callPtr_ex {E : PL.Env} {p : BC.Place} {op : Operand} {αs_p : List Lifetime} {ops : List Operand}
    {P Q : IProp GF} {P' : String → FunDecl → List Ty → List PL.Value → IProp GF}
    {R : String → FunDecl → List Ty → PL.Env → IProp GF} {Φ : Result → IProp GF}
    (hdecl : ∀ f f_d τp, D.HasFunDecl f f_d → PtrArgs D f_d τp →
      (∀ vs : List PL.Value, vs.length = f_d.inputs.length →
        ((callVars f_d (ptrSubst f_d τp) vs).map Prod.fst).Nodup) ∧
      ∀ τ ∈ f_d.output :: (f_d.inputs ++ f_d.locals).map Prod.snd, (τ.subst (ptrSubst f_d τp)).WellFormed D .empty)
    (hops : ∀ S, stateInterp D S ∗ curEnv E ∗ P ⊢ |==> ∃ (f : String) (f_d : FunDecl) (τp : List Ty) (vs : List PL.Value),
      ⌜PL.EvalOp D S op (.fnPtr f τp) ∧ D.HasFunDecl f f_d ∧ PtrArgs D f_d τp ∧
        List.Forall₂ (PL.EvalOp D S) ops vs ∧ vs.length = f_d.inputs.length ∧
        ∀ k (h₁ : k < vs.length) (h₂ : k < f_d.inputs.length),
          Fits D vs[k] (layoutOf (f_d.inputs[k].2.subst (ptrSubst f_d τp)))⌝ ∗
      stateInterp D S ∗ curEnv E ∗ P' f f_d τp vs) :
    curEnv E ∗ P ∗
      (∀ (f : String) (f_d : FunDecl) (τp : List Ty) (vs : List PL.Value),
        ⌜D.HasFunDecl f f_d ∧ PtrArgs D f_d τp ∧ vs.length = f_d.inputs.length⌝ →
        ▷ ∀ E_f, ⌜FrameOn E ((callVars f_d (ptrSubst f_d τp) vs).map Prod.fst) E_f⌝ →
          curEnv E_f -∗ P' f f_d τp vs -∗ frameLaid D (ptrSubst f_d τp) E_f f_d.env -∗
          ([∗list] q ∈ callVars f_d (ptrSubst f_d τp) vs, Mem.pt (GF := GF) (envLoc E_f q.1) q.2) -∗
          wpB D (Block.subst (ptrSubst f_d τp) f_d.body) (fun res => iprop(⌜res = .return⌝ ∗ R f f_d τp E_f))) ∗
      (∀ (f : String) (f_d : FunDecl) (τp : List Ty) (vs : List PL.Value),
        ⌜D.HasFunDecl f f_d ∧ PtrArgs D f_d τp ∧ vs.length = f_d.inputs.length⌝ →
        ∀ E_f, R f f_d τp E_f ==∗ ∃ v_out, curEnv E_f ∗
          Mem.pt (GF := GF) (envLoc E_f outVar) v_out ∗
          ([∗list] q ∈ (callVars f_d (ptrSubst f_d τp) vs).tail, ∃ v, Mem.pt (GF := GF) (envLoc E_f q.1) v) ∗
          (|==> ∃ (ℓp : PLoc) (L : Layout BC.Shape) (Rp : IProp GF),
            ⌜Fits D v_out L ∧ ∀ S v', ⊢@{IProp GF} stateInterp D S -∗ curEnv E -∗ Rp -∗
              pointsTo ℓp.kind ℓp.path v' -∗ ⌜PL.Place D S p v' ℓp.path⌝⌝ ∗
            Rp ∗ Mem.cell (GF := GF) ℓp L ∗ (curEnv E -∗ Rp -∗ Mem.pt (GF := GF) ℓp v_out -∗ Q))) ∗
      (Q -∗ Φ .unit) ⊢
    wp D (.callPtr p op αs_p ops) Φ := by
  let Ret : String → FunDecl → List Ty → List PL.Value → IProp GF := fun f f_d τp vs => iprop(∀ E_f, R f f_d τp E_f ==∗
    ∃ v_out, curEnv E_f ∗
    Mem.pt (GF := GF) (envLoc E_f outVar) v_out ∗
    ([∗list] q ∈ (callVars f_d (ptrSubst f_d τp) vs).tail, ∃ v, Mem.pt (GF := GF) (envLoc E_f q.1) v) ∗
    (|==> ∃ (ℓp : PLoc) (L : Layout BC.Shape) (Rp : IProp GF),
      ⌜Fits D v_out L ∧ ∀ S v', ⊢@{IProp GF} stateInterp D S -∗ curEnv E -∗ Rp -∗
        pointsTo ℓp.kind ℓp.path v' -∗ ⌜PL.Place D S p v' ℓp.path⌝⌝ ∗
      Rp ∗ Mem.cell (GF := GF) ℓp L ∗ (curEnv E -∗ Rp -∗ Mem.pt (GF := GF) ℓp v_out -∗ Q)))
  let Body : IProp GF := iprop(∀ (f : String) (f_d : FunDecl) (τp : List Ty) (vs : List PL.Value),
    ⌜D.HasFunDecl f f_d ∧ PtrArgs D f_d τp ∧ vs.length = f_d.inputs.length⌝ →
    ▷ ∀ E_f, ⌜FrameOn E ((callVars f_d (ptrSubst f_d τp) vs).map Prod.fst) E_f⌝ → curEnv E_f -∗ P' f f_d τp vs -∗ frameLaid D (ptrSubst f_d τp) E_f f_d.env -∗
      ([∗list] q ∈ callVars f_d (ptrSubst f_d τp) vs, Mem.pt (GF := GF) (envLoc E_f q.1) q.2) -∗
      wpB D (Block.subst (ptrSubst f_d τp) f_d.body) (fun res => iprop(⌜res = .return⌝ ∗ R f f_d τp E_f)))
  let RetAll : IProp GF := iprop(∀ (f : String) (f_d : FunDecl) (τp : List Ty) (vs : List PL.Value),
    ⌜D.HasFunDecl f f_d ∧ PtrArgs D f_d τp ∧ vs.length = f_d.inputs.length⌝ → Ret f f_d τp vs)
  let R' : String → FunDecl → List Ty → IProp GF := fun f f_d τp => iprop(∃ (vs : List PL.Value) (E_f : PL.Env),
    ⌜vs.length = f_d.inputs.length ∧ FrameOn E ((callVars f_d (ptrSubst f_d τp) vs).map Prod.fst) E_f⌝ ∗ R f f_d τp E_f ∗
      Ret f f_d τp vs)
  let Q' : IProp GF := iprop(∃ (ℓ : PLoc) (v : PL.Value), pointsTo ℓ.kind ℓ.path v ∗ (Mem.pt (GF := GF) ℓ v -∗ Q))
  let Φ₀ : Result → IProp GF := fun res => iprop(∃ (ℓ : PLoc) (v : PL.Value), pointsTo ℓ.kind ℓ.path v ∗
    (Mem.pt (GF := GF) ℓ v -∗ Φ res))
  have hmem : ∀ (f_d : FunDecl) (τp : List Ty) (vs : List PL.Value), (hin : vs.length = f_d.inputs.length) → ∀ q ∈ callVars f_d (ptrSubst f_d τp) vs,
      q = (outVar, .bot (f_d.output.subst (ptrSubst f_d τp))) ∨
      (∃ k, ∃ hk : k < vs.length, q = ((f_d.inputs[k]'(by omega)).1, vs[k])) ∨
      (∃ r ∈ f_d.locals, q = (r.1, .bot (r.2.subst (ptrSubst f_d τp)))) := by
    intro f_d τp vs hin q hq
    simp only [callVars, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at hq
    rcases hq with h | ⟨⟨a, b⟩, hab, rfl⟩ | ⟨r, hr, rfl⟩
    · exact .inl h
    · obtain ⟨k, hk, he⟩ := List.getElem_of_mem hab
      simp only [List.getElem_zip, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact .inr (.inl ⟨k, by simp at hk; omega, rfl⟩)
    · exact .inr (.inr ⟨r, hr, rfl⟩)
  have hpost : ∀ res S, stateInterp D S ∗ Φ₀ res ⊢ |={⊤}=> (stateInterp D S ∗ Φ res) := by
    intro res S
    iintro ⟨HS, %ℓ, %v, Hpt, HΦ⟩
    imod pointsTo_spt (D := D) (k := ℓ.kind) v ℓ.path $$ [HS Hpt] with ⟨HS, Hpt⟩
    · iframe
    imodintro
    iframe HS
    iapply HΦ $$ Hpt
  have hret : ∀ (f : String) (f_d : FunDecl) (τp : List Ty), D.HasFunDecl f f_d → PtrArgs D f_d τp → ∀ S₁,
      ⊢@{IProp GF} stateInterp D S₁ -∗ R' f f_d τp ={⊤}=∗ ∃ v_out S₂ v_dest k π,
      ⌜PL.EvalOp D S₁ (.move BC.outPlace) v_out ∧ PL.PopFrame S₁ S₂ ∧ PL.Place D S₂ p v_dest π ∧
        PL.ValuesCompatible D v_out v_dest⌝ ∗
      stateInterp D S₂ ∗ pointsTo k π v_dest ∗ (pointsTo k π v_out -∗ Q') := by
    intro f f_d τp hf htv S₁
    obtain ⟨hnd, -⟩ := hdecl f f_d τp hf htv
    iintro HS ⟨%vs, %E_f, %⟨hin, hfr⟩, HR, HRet⟩
    set vars := callVars f_d (ptrSubst f_d τp) vs with hvars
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
  have hinit : ∀ S, ⊢@{IProp GF} stateInterp D S -∗ iprop(curEnv E ∗ P ∗ Body ∗ RetAll) ={⊤}=∗
      ∃ (f : String) (f_d : FunDecl) (τs : List Ty), ⌜PL.EvalOp D S op (.fnPtr f τs) ∧ D.HasFunDecl f f_d ∧
        ∃ S_e b, PL.CallInit D S f (PL.FunDecl.erasedArgs f_d) τs ops S_e b⌝ ∗
      ▷ ∀ S_e b, ⌜PL.CallInit D S f (PL.FunDecl.erasedArgs f_d) τs ops S_e b⌝ ={⊤}=∗
        ∃ R₀ : IProp GF, stateInterp D S_e ∗ wpB D b (fun res => iprop(⌜res = .return⌝ ∗ R₀)) ∗
        (∀ S₁, stateInterp D S₁ -∗ R₀ ={⊤}=∗ ∃ v_out S₂ v_dest k π,
          ⌜PL.EvalOp D S₁ (.move BC.outPlace) v_out ∧ PL.PopFrame S₁ S₂ ∧ PL.Place D S₂ p v_dest π ∧
            PL.ValuesCompatible D v_out v_dest⌝ ∗
          stateInterp D S₂ ∗ pointsTo k π v_dest ∗ (pointsTo k π v_out -∗ Q')) := by
    intro S
    iintro HS ⟨Hcur, HP, Hbody, HRet⟩
    imod hops S $$ [HS Hcur HP] with ⟨%f, %f_d, %τp, %vs, %⟨hx, hf, htv, hvs, hin, hfit⟩, HS, Hcur, HP⟩
    · iframe
    obtain ⟨hnd, hwf⟩ := hdecl f f_d τp hf htv
    have hwfo : (f_d.output.subst (ptrSubst f_d τp)).WellFormed D .empty := hwf _ List.mem_cons_self
    have hwfi : ∀ k (hk : k < f_d.inputs.length), ((f_d.inputs[k]).2.subst (ptrSubst f_d τp)).WellFormed D .empty :=
      fun k hk => hwf _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_append_left _ (List.getElem_mem hk))))
    have hwfl : ∀ r ∈ f_d.locals, (r.2.subst (ptrSubst f_d τp)).WellFormed D .empty :=
      fun r hr => hwf _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_append_right _ hr)))
    have hα : (PL.FunDecl.erasedArgs f_d).length = f_d.lifetimes.length := by simp [PL.FunDecl.erasedArgs]
    have hτ : τp.length = f_d.typeVars.length := htv.1
    have hlen : ops.length = vs.length := hvs.length_eq
    have hev : ∀ k (hk : k < ops.length), PL.EvalOp D S ops[k] (vs[k]'(hlen ▸ hk)) :=
      fun k hk => (List.forall₂_iff_get.1 hvs).2 k hk _
    set vars := callVars f_d (ptrSubst f_d τp) vs with hvars
    have hlay : ∀ q ∈ vars.reverse, ∃ τ, q.2.HasLayout D τ ∧ τ.WellFormed D .empty := by
      intro q hq
      rcases hmem f_d τp vs hin q (List.mem_reverse.1 hq) with rfl | ⟨k, hk, rfl⟩ | ⟨r, hr, rfl⟩
      · exact ⟨_, by simp [PL.Value.HasLayout, PL.Value.layout], hwfo⟩
      · exact Fits.hasLayout (hfit k hk (by omega))
      · exact ⟨_, by simp [PL.Value.HasLayout, PL.Value.layout], hwfl r hr⟩
    have hndr : (vars.reverse.map Prod.fst).Nodup := by
      rw [List.map_reverse]; exact List.nodup_reverse.2 (hnd vs hin)
    icases +keep PL.Logic.curEnv_agree $$ HS Hcur with %hE
    icases +keep PL.Logic.stateInterp_laid $$ HS with %hS
    have hcomp : ∀ k (hk : k < ops.length), (vs[k]'(hlen ▸ hk)).Compatible D
        ((f_d.inputs[k]'(by omega)).2.subst (ptrSubst f_d τp)) :=
      fun k hk => (hfit k (by omega) (by omega)).compatible (hwfi k (by omega)) rfl
    have hlaid : ∀ q ∈ vars.reverse, q.2.Laid D := by
      intro q hq
      rcases hmem f_d τp vs hin q (List.mem_reverse.1 hq) with rfl | ⟨k, hk, rfl⟩ | ⟨r, hr, rfl⟩
      · exact .bot _
      · exact hS.evalOp (hev k (by omega))
      · exact .bot _
    ispecialize Hbody $$ %f %f_d %τp %vs %⟨hf, htv, hin⟩
    ispecialize HRet $$ %f %f_d %τp %vs %⟨hf, htv, hin⟩
    imodintro
    iexists f, f_d, τp
    isplitr
    · ipureintro
      obtain ⟨S_e, hA⟩ := PL.Logic.AllocFrame.exists S vars.reverse
      exact ⟨hx, hf, S_e, _, .init hf rfl rfl hα hτ rfl hlen hin hev rfl hcomp rfl hA rfl⟩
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
      ihave #HFL := frameLaid_of_cells (D := D) (σ := ptrSubst f_d τp) (Ω := f_d.env) (callVars_fits hin hwfo hwfl hfit) $$ HLc
      ispecialize Hbody $$ %S_e.env %hfr Hcur HP HFL Hcells
      imodintro
      iexists R' f f_d τp
      iframe HS
      isplitl [Hbody HRet]
      · iapply (PL.Logic.wpB_wand (D := D)) $$ Hbody
        iintro %res ⟨%hr, HR⟩
        isplitr
        · ipureintro
          exact hr
        iexists vs, S_e.env
        iframe HR HRet
        ipureintro
        exact ⟨hin, hfr⟩
      · iintro %S₁ HS₁ HR
        iapply hret f f_d τp hf htv S₁ $$ HS₁ HR
  refine Entails.trans ?_ ((PL.Logic.wp_call_ptr (P := iprop(curEnv E ∗ P ∗ Body ∗ RetAll)) (Q := Q') (Φ := Φ₀)
    hinit).trans (PL.Logic.wp_post_state hpost))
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

end BorrowCheck.BL
