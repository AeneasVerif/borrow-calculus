module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyBlockComposition
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyLoopComposition
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodySwitchComposition
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyMatchComposition
public import BorrowCheck.Tactics.Termination
public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.BC.Proofs.ExpandSubtyping
import all BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Operations.BodyPathWellFormed
import all BorrowCheck.BC.Proofs.Path
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.LLBCA.Call

open private cons_fields_compat
  from BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Operations.BodyPathWellFormed
open private BC.Env.lookup_update_self BC.Env.lookup_update_ne
  from BorrowCheck.BC.Proofs.Path

private theorem expand_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    (hD : D.WellFormed) (symbol : BC.SymbolId) (b : Bool) (Ω : BC.Env)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) :
    ∀ p ∈ (Ω.expandFn symbol b).bindings, p.2.WellFormedV D Δ := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact ⟨(hw q hq).1.expandFn symbol b,
    (BC.Compat.wellFormedL_iff hD
      (BC.Value.compat_expandRec symbol b q.2 (hw q hq).toL (hw q hq).toLCv)
      ((hw q hq).1.expandFn symbol b)).mpr
      (hw q hq).toL⟩

private theorem forall_mem_set {α : Type} {P : α → Prop} {xs : List α}
    {y : α} (hy : P y) (hx : ∀ x ∈ xs, P x) (i : Nat) :
    ∀ x ∈ xs.set i y, P x := by
  induction xs generalizing i with
  | nil => simp
  | cons z zs ih =>
      cases i with
      | zero => simpa using And.intro hy (fun x h => hx x (List.mem_cons_of_mem z h))
      | succ i =>
          simpa using And.intro (hx z (List.mem_cons_self ..))
            (ih (fun x h => hx x (List.mem_cons_of_mem z h)) i)

private theorem write_valid {Ξ : BC.LftCtx} {v new out : BC.Value} {P : BC.PathElems}
    (hw : BC.Write v P new out)
    (hv : v.AllValidLifetimes Ξ) (hn : new.AllValidLifetimes Ξ) :
    out.AllValidLifetimes Ξ := by
  induction hw with
  | base hp ho => subst ho; exact hn
  | derefBox hv₀ hp ho h ih =>
      subst hv₀; subst ho
      exact BC.Value.AllValidLifetimes_box.mpr (ih (BC.Value.AllValidLifetimes_box.mp hv) hn)
  | derefMutBorrow hv₀ hp ho h ih =>
      subst hv₀; subst ho
      have hv_u := BC.Value.AllValidLifetimes_mutBorrow.mp hv
      exact BC.Value.AllValidLifetimes_mutBorrow.mpr ⟨hv_u.1, hv_u.2.1, ih hv_u.2.2 hn⟩
  | derefShrBorrow hv₀ hp ho h ih =>
      subst hv₀; subst ho
      have hv_u := BC.Value.AllValidLifetimes_shrBorrow.mp hv
      exact BC.Value.AllValidLifetimes_shrBorrow.mpr ⟨hv_u.1, ih hv_u.2 hn⟩
  | mutLoan hv₀ hp ho h ih =>
      subst hv₀; subst ho
      have hv_u := BC.Value.AllValidLifetimes_mutLoan.mp hv
      exact BC.Value.AllValidLifetimes_mutLoan.mpr ⟨hv_u.1, ih hv_u.2 hn⟩
  | shrLoan hv₀ hp ho h ih =>
      subst hv₀; subst ho
      have hv_u := BC.Value.AllValidLifetimes_shrLoan.mp hv
      exact BC.Value.AllValidLifetimes_shrLoan.mpr ⟨hv_u.1, ih hv_u.2 hn⟩
  | resLoan hv₀ hp ho h ih =>
      subst hv₀; subst ho
      have hv_u := BC.Value.AllValidLifetimes_resLoan.mp hv
      exact BC.Value.AllValidLifetimes_resLoan.mpr
        ⟨hv_u.1, hv_u.2.1, hv_u.2.2.1, ih hv_u.2.2.2.1 hn, hv_u.2.2.2.2⟩
  | fieldTuple hv₀ hg hp ho h ih =>
      subst hv₀; subst ho
      rw [BC.Value.AllValidLifetimes_tuple] at hv ⊢
      exact forall_mem_set (P := fun v => BC.Value.AllValidLifetimes Ξ v)
        (ih (hv _ (List.mem_of_getElem? hg)) hn) hv _
  | fieldCons hv₀ hg hp ho h ih =>
      subst hv₀; subst ho
      rw [BC.Value.AllValidLifetimes_cons] at hv ⊢
      exact forall_mem_set (P := fun v => BC.Value.AllValidLifetimes Ξ v)
        (ih (hv _ (List.mem_of_getElem? hg)) hn) hv _

private theorem envWrite_valid {Ξ : BC.LftCtx} {Ω Ω' : BC.Env}
    {π : BC.Path} {new : BC.Value} (hw : BC.EnvWrite Ω π new Ω')
    (hv : BC.Env.AllValidLifetimes Ξ Ω) (hn : new.AllValidLifetimes Ξ) :
    BC.Env.AllValidLifetimes Ξ Ω' := by
  cases hw with
  | @base root out hl hwrite he =>
      subst Ω'
      cases hg : Ω.bindings[π.pos]? with
      | none => simp [BC.Env.lookup, hg] at hl
      | some pair =>
          have hroot : pair.2 = root := by
            simpa [BC.Env.lookup, hg] using hl
          have hout := write_valid hwrite (hroot ▸ hv pair.1 pair.2 (List.mem_of_getElem? hg)) hn
          simp only [BC.Env.update, hg]
          intro x τ hmem
          exact forall_mem_set (P := fun p : String × BC.Value => p.2.AllValidLifetimes Ξ)
            (y := (pair.1, out)) hout (fun p hp => hv p.1 p.2 hp) π.pos (x, τ) hmem

private theorem read_valid {Ξ : BC.LftCtx} {v out : BC.Value} {P : BC.PathElems}
    (h : BC.Read v P out) (hv : v.AllValidLifetimes Ξ) :
    out.AllValidLifetimes Ξ := by
  induction h with
  | base hp he => subst he; exact hv
  | derefBox he hp hr ih =>
      subst he
      exact ih (BC.Value.AllValidLifetimes_box.mp hv)
  | derefMutBorrow he hp hr ih =>
      subst he
      exact ih (BC.Value.AllValidLifetimes_mutBorrow.mp hv).2.2
  | derefShrBorrow he hp hr ih =>
      subst he
      exact ih (BC.Value.AllValidLifetimes_shrBorrow.mp hv).2
  | mutLoan he hp hr ih =>
      subst he
      exact ih (BC.Value.AllValidLifetimes_mutLoan.mp hv).2
  | shrLoan he hp hr ih =>
      subst he
      exact ih (BC.Value.AllValidLifetimes_shrLoan.mp hv).2
  | resLoan he hp hr ih =>
      subst he
      exact ih (BC.Value.AllValidLifetimes_resLoan.mp hv).2.2.2.1
  | fieldTuple he hg hp hr ih =>
      subst he
      exact ih (BC.Value.AllValidLifetimes_tuple.mp hv _ (List.mem_of_getElem? hg))
  | fieldCons he hg hp hr ih =>
      subst he
      exact ih (BC.Value.AllValidLifetimes_cons.mp hv _ (List.mem_of_getElem? hg))

private theorem envAccess_valid {Ξ : BC.LftCtx} {Ω : BC.Env} {p : BC.Place}
    {k : BC.Capa} {v : BC.Value} {π : BC.Path}
    (ha : BC.EnvAccess Ξ Ω p k v π) (hv : BC.Env.AllValidLifetimes Ξ Ω) :
    v.AllValidLifetimes Ξ := by
  cases ha with
  | base hf hl ha hp =>
      have hroot : ∀ {root}, Ω.lookup π.pos = some root → root.AllValidLifetimes Ξ := by
        intro root hroot
        cases hg : Ω.bindings[π.pos]? with
        | none => simp [BC.Env.lookup, hg] at hroot
        | some pair =>
            have he : pair.2 = root := by simpa [BC.Env.lookup, hg] using hroot
            exact he ▸ hv pair.1 pair.2 (List.mem_of_getElem? hg)
      subst π
      have hs := hroot hl
      exact read_valid (access_read ha) hs

private theorem fold_set_mono {A : Type} (f : A → Finset BC.SymbolId)
    {xs : List A} {i : Nat} {old new : A} (hg : xs[i]? = some old)
    (hm : f old ⊆ f new) :
    xs.foldl (fun acc v => acc ∪ f v) ∅ ⊆
      (xs.set i new).foldl (fun acc v => acc ∪ f v) ∅ := by
  intro s hs
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hg
  rcases (mem_foldl_union f xs ∅ s).mp hs with hs | ⟨v, hv, hs⟩
  · exact False.elim (Finset.notMem_empty s hs)
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have hj' : j < (xs.set i new).length := by simpa using hj
    apply (mem_foldl_union f (xs.set i new) ∅ s).mpr
    refine Or.inr ⟨(xs.set i new)[j], List.getElem_mem hj', ?_⟩
    by_cases hij : i = j
    · subst j
      simp only [List.getElem_set]
      exact hm (he ▸ hs)
    · simpa only [List.getElem_set, if_neg hij] using hs

private theorem write_symbols {v old new out : BC.Value} {P : BC.PathElems}
    (hw : BC.Write v P new out) (hr : BC.Read v P old)
    (hm : old.symbols ⊆ new.symbols) : v.symbols ⊆ out.symbols := by
  induction hw with
  | base hp ho =>
      subst hp; subst ho
      have he := BC.Read.eq_of_nil hr
      exact he ▸ hm
  | derefBox hv hp ho h ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Value.symbols]
      exact ih (BC.Read.tail_of_prefix (.derefBox rfl rfl (.base rfl)) hr) hm
  | derefMutBorrow hv hp ho h ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Value.symbols]
      exact Finset.union_subset_union Finset.Subset.rfl
        (ih (BC.Read.tail_of_prefix (.derefMutBorrow rfl rfl (.base rfl)) hr) hm)
  | derefShrBorrow hv hp ho h ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Value.symbols]
      exact ih (BC.Read.tail_of_prefix (.derefShrBorrow rfl rfl (.base rfl)) hr) hm
  | mutLoan hv hp ho h ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Value.symbols]
      exact ih (BC.Read.tail_of_prefix (.mutLoan rfl rfl (.base rfl)) hr) hm
  | shrLoan hv hp ho h ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Value.symbols]
      exact ih (BC.Read.tail_of_prefix (.shrLoan rfl rfl (.base rfl)) hr) hm
  | resLoan hv hp ho h ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Value.symbols]
      exact Finset.union_subset_union
        (Finset.union_subset_union Finset.Subset.rfl
          (ih (BC.Read.tail_of_prefix (.resLoan rfl rfl (.base rfl)) hr) hm))
        Finset.Subset.rfl
  | fieldTuple hv hg hp ho h ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Value.symbols]
      exact fold_set_mono BC.Value.symbols hg
        (ih (BC.Read.tail_of_prefix (.fieldTupleOld rfl hg rfl (.base rfl)) hr) hm)
  | fieldCons hv hg hp ho h ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Value.symbols]
      exact fold_set_mono BC.Value.symbols hg
        (ih (BC.Read.tail_of_prefix (.fieldConsOld rfl hg rfl (.base rfl)) hr) hm)

private theorem envWrite_symbols {Ω Ω' : BC.Env} {π : BC.Path} {old new : BC.Value}
    (hw : BC.EnvWrite Ω π new Ω') (hr : BC.EnvRead Ω π old)
    (hm : old.symbols ⊆ new.symbols) : Ω.symbols ⊆ Ω'.symbols := by
  cases hw with
  | @base root out hl hwrite he =>
      cases hr with
      | @base root' hl' hread =>
          have heq := Option.some.inj (hl'.symm.trans hl)
          subst root'
          subst Ω'
          cases hg : Ω.bindings[π.pos]? with
          | none => simp [BC.Env.lookup, hg] at hl
          | some pair =>
              have hroot : pair.2 = root := by simpa [BC.Env.lookup, hg] using hl
              simp only [BC.Env.update, hg, BC.Env.symbols]
              exact fold_set_mono (fun p : String × BC.Value => p.2.symbols) hg
                (hroot.symm ▸ write_symbols hwrite hread hm)

private theorem write_symbolic_root {v new out : BC.Value} {P : BC.PathElems}
    {s : BC.SymbolId} {l : BC.Literal.Ty}
    (hw : BC.Write v P new out) (he : out = .symbolic s l) :
    new = .symbolic s l := by
  cases hw with
  | base hp ho => exact ho.symm.trans he
  | derefBox hv hp ho | derefMutBorrow hv hp ho | derefShrBorrow hv hp ho
  | mutLoan hv hp ho | shrLoan hv hp ho | resLoan hv hp ho
  | fieldTuple hv hg hp ho | fieldCons hv hg hp ho =>
      cases ho.symm.trans he

private theorem envWrite_symbolic_root {Ω Ω' : BC.Env} {π : BC.Path} {new : BC.Value}
    {s : BC.SymbolId} {l : BC.Literal.Ty}
    (hw : BC.EnvWrite Ω π new Ω') (he : Ω'.lookup 0 = some (.symbolic s l)) :
    Ω.lookup 0 = some (.symbolic s l) ∨ new = .symbolic s l := by
  cases hw with
  | @base root out hl hwrite hΩ =>
      subst Ω'
      by_cases hi : π.pos = 0
      · rw [← hi, BC.Env.lookup_update_self hl] at he
        exact Or.inr (write_symbolic_root hwrite (Option.some.inj he))
      · exact Or.inl ((BC.Env.lookup_update_ne hi).symm.trans he)

private theorem substLifetimes_eq_subst (f : Lifetime → Lifetime) (v : BC.Value) :
    v.substLifetimes f = v.subst (⟨f, BC.Value.var⟩ : BC.RenSubst) := by
  induction v using BC.Value.induct with
  | lit | symbolic => simp only [BC.Value.substLifetimes, BC.Value.subst]
  | var => simp only [BC.Value.substLifetimes, BC.Value.subst, BC.RenSubst.toSubst_ty]; rfl
  | fnPtr n C τs τ ihs ih =>
      have hσ : BC.RenSubst.shift ⟨f, BC.Value.var⟩ = ⟨f, BC.Value.var⟩ := by
        simp only [BC.RenSubst.shift, BC.Value.shiftLft]
      simp only [BC.Value.substLifetimes, BC.Value.subst, BC.RenSubst.coe_shift, hσ, ih,
        List.map_congr_left ihs, BC.RenSubst.lftVar_subst_eq]
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Value.substLifetimes, BC.Value.subst, BC.RenSubst.lftVar_subst_eq, ihp, ihc]
  | shrBorrow α v ih | mutLoan α v ih | shrLoan α v ih | box v ih | bot v ih =>
      simp only [BC.Value.substLifetimes, BC.Value.subst, BC.RenSubst.lftVar_subst_eq, ih]
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Value.substLifetimes, BC.Value.subst, BC.RenSubst.lftVar_subst_eq, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Value.substLifetimes, BC.Value.subst, BC.RenSubst.lftVar_subst_eq, ihp, ihc,
        ihf]
  | ifThenElse s left right ihl ihr =>
      simp only [BC.Value.substLifetimes, BC.Value.subst, ihl, ihr]
  | tuple vs ih =>
      simp only [BC.Value.substLifetimes, BC.Value.subst]
      exact congrArg BC.Value.tuple (List.map_congr_left ih)
  | adt T αs vs ih =>
      simp only [BC.Value.substLifetimes, BC.Value.subst, BC.RenSubst.lftVar_subst_eq]
      exact congrArg (BC.Value.adt T (αs.map (fun α => α.map (BC.LftVar.rename f))))
        (List.map_congr_left ih)
  | cons T n ts vs iht ihv =>
      simp only [BC.Value.substLifetimes, BC.Value.subst]
      exact congrArg₂ (BC.Value.cons T n) (List.map_congr_left iht) (List.map_congr_left ihv)

private theorem substLifetimes_symbols (f : Lifetime → Lifetime) (v : BC.Value) :
    (v.substLifetimes f).symbols = v.symbols := by
  apply BC.Value.rec
    (motive_1 := fun v => (v.substLifetimes f).symbols = v.symbols)
    (motive_2 := fun vs =>
      (vs.map (BC.Value.substLifetimes f)).foldl (fun acc v => acc ∪ v.symbols) ∅ =
        vs.foldl (fun acc v => acc ∪ v.symbols) ∅)
    (t := v)
  case lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan
      | resBorrow | resLoan | box | adt | bot | symbolic | ifThenElse | fnPtr =>
      intros
      simp_all only [BC.Value.substLifetimes, BC.Value.symbols]
  case cons =>
      intros
      simp_all only [BC.Value.substLifetimes, BC.Value.symbols]
  case nil => rfl
  case cons =>
      intros
      simp_all only [List.map_cons, foldl_union_cons]

private theorem env_substLifetimes_symbols (f : Lifetime → Lifetime) (Ω : BC.Env) :
    (Ω.substLifetimes f).symbols = Ω.symbols := by
  simp only [BC.Env.substLifetimes, BC.Env.symbols, List.foldl_map,
    substLifetimes_symbols]

private theorem env_substLifetimes_symbolic_root (f : Lifetime → Lifetime)
    {Ω : BC.Env} {s : BC.SymbolId} {l : BC.Literal.Ty}
    (h : (Ω.substLifetimes f).lookup 0 = some (.symbolic s l)) :
    Ω.lookup 0 = some (.symbolic s l) := by
  have he : (Ω.substLifetimes f).lookup 0 = (Ω.lookup 0).map (BC.Value.substLifetimes f) := by
    simp [BC.Env.substLifetimes, BC.Env.lookup, List.getElem?_map, Option.map_map,
      Function.comp_def]
  rw [he] at h
  obtain ⟨v, hv, hs⟩ := Option.map_eq_some_iff.mp h
  have hs' : v = .symbolic s l := by
    cases v with
    | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow
    | resLoan | box | adt | cons | bot | ifThenElse | fnPtr =>
        simp only [BC.Value.substLifetimes, reduceCtorEq] at hs
    | symbolic =>
        simpa only [BC.Value.substLifetimes] using hs
  exact hv.trans (congrArg some hs')

private theorem env_ending_valid {D : BC.DeclCtx} {Ξ Ξ₀ : BC.LftCtx} {Ω Ω' : BC.Env}
    (h : BC.Env.EndLifetimes D Ξ Ω Ω') (hv : BC.Env.AllValidLifetimes Ξ₀ Ω) :
    BC.Env.AllValidLifetimes Ξ Ω' := by
  cases Ω with
  | mk xs =>
      cases Ω' with
      | mk ys =>
          change List.Forall₂ _ xs ys at h
          replace hv : ∀ p ∈ xs, p.2.AllValidLifetimes Ξ₀ := fun p hp => hv p.1 p.2 hp
          suffices hs : ∀ p ∈ ys, p.2.AllValidLifetimes Ξ from fun x τ hp => hs (x, τ) hp
          induction h with
          | nil => simp
          | cons hh ht ih =>
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hp
              · exact hh.2.allValid_right
              · exact ih (fun q hq => hv q (List.mem_cons_of_mem _ hq)) p hp

/-- Pointwise equal symbols give equal folded symbols. -/
private theorem foldl_symbols_congr :
    ∀ (τs τs' : List BC.Value) (acc : Finset BC.SymbolId) (hlen : τs.length = τs'.length),
      (∀ i (hi : i < τs.length), τs'[i].symbols = τs[i].symbols) →
      τs'.foldl (fun acc τ => acc ∪ τ.symbols) acc =
        τs.foldl (fun acc τ => acc ∪ τ.symbols) acc
  | [], [], _, _, _ => rfl
  | τ :: τs, τ' :: τs', acc, hlen, h => by
      have h0 := h 0 (by simp)
      simp only [List.getElem_cons_zero] at h0
      simp only [List.foldl_cons]
      rw [h0]
      exact foldl_symbols_congr τs τs' _ (by simpa using hlen)
        (fun i hi => h (i + 1) (by simpa using hi))

/-- Ending lifetimes does not create a symbolic root. -/
private theorem env_endLifetimes_symbolic_root {D : BC.DeclCtx} {Ξ : BC.LftCtx}
    {Ω Ω' : BC.Env} {s : BC.SymbolId} {l : BC.Literal.Ty}
    (h : BC.Env.EndLifetimes D Ξ Ω Ω') (he : Ω'.lookup 0 = some (.symbolic s l)) :
    Ω.lookup 0 = some (.symbolic s l) := by
  obtain ⟨xs⟩ := Ω
  obtain ⟨ys⟩ := Ω'
  change List.Forall₂ _ xs ys at h
  cases h with
  | nil => simp [BC.Env.lookup] at he
  | cons hh _ =>
      simp only [BC.Env.lookup, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq] at he ⊢
      have h2 := hh.2
      rw [he] at h2
      cases h2 with
      | symbolic h₁ h₂ => cases h₂; exact h₁
      | lit _ h₂ | var _ h₂ | bot _ h₂ | tuple _ h₂ | adt _ h₂ | cons _ h₂
      | mutBorrowDead _ h₂ | mutBorrowLive _ h₂ | shrBorrowDead _ h₂ | shrBorrowLive _ h₂
      | mutLoanDead _ h₂ | mutLoanLive _ h₂ | shrLoanDead _ h₂ | shrLoanLive _ h₂
      | resBorrow _ h₂ | resLoan _ h₂ | box _ h₂ | fnPtr _ h₂ | ifThenElse _ h₂ => cases h₂


private theorem expand_eq_of_not_mem (s : BC.SymbolId) (b : Bool) (v : BC.Value) :
    s ∉ v.symbols → v.expandFn s b = v := by
  apply BC.Value.rec
    (motive_1 := fun v => s ∉ v.symbols → v.expandFn s b = v)
    (motive_2 := fun vs =>
      s ∉ vs.foldl (fun acc v => acc ∪ v.symbols) ∅ →
        vs.map (BC.Value.expandFn s b) = vs)
    (t := v)
  case lit | var | bot | symbolic =>
      intros
      simp only [BC.Value.expandFn]
  case tuple =>
      intro vs ih hs
      simp only [BC.Value.symbols] at hs
      simp only [BC.Value.expandFn, ih hs]
  case mutBorrow =>
      intro α p c ihp ihc hs
      simp only [BC.Value.symbols, Finset.mem_union, not_or] at hs
      simp only [BC.Value.expandFn, ihp hs.1, ihc hs.2]
  case shrBorrow | mutLoan | shrLoan | box =>
      intros
      rename_i ih hs
      simp only [BC.Value.symbols] at hs
      simp only [BC.Value.expandFn, ih hs]
  case resBorrow =>
      intro α p β f ihp ihf hs
      simp only [BC.Value.symbols, Finset.mem_union, not_or] at hs
      simp only [BC.Value.expandFn, ihp hs.1, ihf hs.2]
  case resLoan =>
      intro α p c β f ihp ihc ihf hs
      simp only [BC.Value.symbols, Finset.mem_union, not_or] at hs
      simp only [BC.Value.expandFn, ihp hs.1.1, ihc hs.1.2, ihf hs.2]
  case adt =>
      intro T αs vs ih hs
      simp only [BC.Value.symbols] at hs
      simp only [BC.Value.expandFn, ih hs]
  case cons =>
      intro T n ts vs iht ihv hs
      simp only [BC.Value.symbols] at hs
      simp only [BC.Value.expandFn, ihv hs]
  case fnPtr =>
      intro n C τs τ ihs ih hs
      simp only [BC.Value.symbols, Finset.mem_union, not_or] at hs
      simp only [BC.Value.expandFn, ihs hs.1, ih hs.2]
  case ifThenElse =>
      intro symbol left right ihl ihr hs
      simp only [BC.Value.symbols, Finset.mem_union, Finset.mem_singleton, not_or] at hs
      simp only [BC.Value.expandFn, hs.1.1, ↓reduceIte, ihl hs.1.2, ihr hs.2]
  case nil => intro hs; rfl
  case cons =>
      intro v vs ih iht hs
      simp only [foldl_union_cons, Finset.mem_union, not_or] at hs
      simp only [List.map_cons, ih hs.1, iht hs.2]

theorem bc_reorg_prefix {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Ξ Ξ' : BC.LftCtx} {Ω Ω' : BC.Env} {b : BC.Block} {Out : Set BC.Outcome}
    (hpre : BC.Reorg D Δ Ξ Ω Ξ' Ω') (h : BC.EvalBlock D Δ Ξ' Ω' b Out) :
    BC.EvalBlock D Δ Ξ Ω b Out := by
  cases h with
  | empty he hr ho => exact .empty he (hpre.trans hr) ho
  | seq he hr hs ht hx ho => exact .seq he (hpre.trans hr) hs ht hx ho

end BorrowCheck.LLBCA.Call

end
