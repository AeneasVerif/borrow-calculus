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

@[expose] public section

namespace BorrowCheck.LLBCA.Call

open private cons_fields_compat
  from BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Operations.BodyPathWellFormed
open private BC.Env.lookup_update_self BC.Env.lookup_update_ne
  from BorrowCheck.BC.Proofs.Path

private theorem expand_compat {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    (symbol : BC.SymbolId) (b : Bool) (v : BC.Value)
    (hw : v.WellFormedL D Δ) :
    BC.Compat D (v.expandFn symbol b) v := by
  revert hw
  apply BC.Value.rec
    (motive_1 := fun v => v.WellFormedL D Δ →
      BC.Compat D (v.expandFn symbol b) v)
    (motive_2 := fun vs => ∀ i (hi : i < vs.length),
      vs[i].WellFormedL D Δ → BC.Compat D (vs[i].expandFn symbol b) vs[i])
    (t := v)
  case lit | var | bot | symbolic =>
    intros
    simp only [BC.Value.expandFn]
    exact .refl rfl
  case tuple =>
    intro vs ih hw
    simp only [BC.Value.WellFormedL] at hw
    simp only [BC.Value.expandFn]
    refine .tuple rfl rfl (List.length_map ..) ?_
    intro i hi
    simpa only [List.getElem_map] using
      ih i (by simpa using hi) (hw _ (List.getElem_mem (by simpa using hi)))
  case mutBorrow =>
    intro α p c ihp ihc hw
    simp only [BC.Value.WellFormedL] at hw
    simp only [BC.Value.expandFn]
    exact .mutBorrow rfl rfl (ihp hw.2.1) (ihc hw.2.2)
  case shrBorrow =>
    intro α v ih hw
    simp only [BC.Value.WellFormedL] at hw
    simp only [BC.Value.expandFn]
    exact .shrBorrow rfl rfl (ih hw)
  case mutLoan =>
    intro α v ih hw
    simp only [BC.Value.WellFormedL] at hw
    simp only [BC.Value.expandFn]
    exact (BC.Compat.mutLoan rfl (ih hw)).trans
      (BC.Compat.mutLoan rfl (.refl rfl)).symm
  case shrLoan =>
    intro α v ih hw
    simp only [BC.Value.WellFormedL] at hw
    simp only [BC.Value.expandFn]
    exact (BC.Compat.shrLoan rfl (ih hw)).trans
      (BC.Compat.shrLoan rfl (.refl rfl)).symm
  case resBorrow =>
    intro α p β f ihp ihf hw
    simp only [BC.Value.WellFormedL] at hw
    simp only [BC.Value.expandFn]
    exact (BC.Compat.resBorrow rfl
      (.mutBorrow rfl rfl (ihf hw.2.2) (ihp hw.2.1))).trans
      (BC.Compat.resBorrow rfl (.refl rfl)).symm
  case resLoan =>
    intro α p c β f ihp ihc ihf hw
    simp only [BC.Value.WellFormedL] at hw
    have hp := ihp hw.2.2.1
    have hc := ihc hw.2.2.2.1
    have hf := ihf hw.2.2.2.2
    simp only [BC.Value.expandFn]
    exact (BC.Compat.resLoan rfl
      (hp.trans (hw.1.trans hc.symm))
      (hc.trans (hw.1.symm.trans (hw.2.1.trans hf.symm))) hc).trans
      (BC.Compat.resLoan rfl hw.1 (hw.1.symm.trans hw.2.1) (.refl rfl)).symm
  case box =>
    intro v ih hw
    simp only [BC.Value.WellFormedL] at hw
    simp only [BC.Value.expandFn]
    exact .box rfl rfl (ih hw)
  case adt =>
    intro T αs vs ih hw
    simp only [BC.Value.WellFormedL] at hw
    simp only [BC.Value.expandFn]
    refine .adt rfl rfl rfl (List.length_map ..) ?_
    intro i hi
    simpa only [List.getElem_map] using
      ih i (by simpa using hi) (hw.2 _ (List.getElem_mem (by simpa using hi)))
  case cons =>
    intro T n ts vs iht ihv hw
    have hwf := BC.Value.WellFormedL.cons_iff.mp hw
    simp only [BC.Value.expandFn]
    apply cons_fields_compat hw (List.length_map ..)
    intro i hi
    simpa only [List.getElem_map] using
      ihv i (by simpa using hi) (hwf.2.2 _ (List.getElem_mem (by simpa using hi)))
  case fnPtr =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case ifThenElse =>
    intro s left right ihl ihr hw
    simp only [BC.Value.WellFormedL] at hw
    have hl := ihl hw.2.1
    have hr := ihr hw.2.2
    by_cases hs : symbol = s
    · subst s
      cases b with
      | false =>
          simp only [BC.Value.expandFn, ↓reduceIte, Bool.false_eq_true]
          exact hr.trans (BC.Compat.ifThenElse rfl hw.1 (.refl rfl)).symm
      | true =>
          simp only [BC.Value.expandFn, ↓reduceIte]
          exact hl.trans (BC.Compat.ifThenElse rfl (.refl rfl) hw.1.symm).symm
    · simp only [BC.Value.expandFn, hs, ↓reduceIte]
      exact .ifThenElse rfl
        (hl.trans (BC.Compat.ifThenElse rfl (.refl rfl) hw.1.symm).symm)
        (hr.trans (BC.Compat.ifThenElse rfl hw.1 (.refl rfl)).symm)
  case nil =>
    intro i hi
    simp at hi
  case cons =>
    intro v vs ih iht i hi hw
    cases i with
    | zero => exact ih hw
    | succ i => exact iht i (by simpa using hi) hw

private theorem expand_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    (hD : D.WellFormed) (symbol : BC.SymbolId) (b : Bool) (Ω : BC.Env)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) :
    ∀ p ∈ (Ω.expandFn symbol b).bindings, p.2.WellFormedV D Δ := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact ⟨(hw q hq).1.expandFn symbol b,
    (BC.Compat.wellFormedL_iff hD (expand_compat symbol b q.2 (hw q hq).toL)).mpr
      (hw q hq).toL⟩

private theorem values_valid_iff (Ξ : BC.LftCtx) (vs : List BC.Value) :
    BC.Values.AllValidLifetimes Ξ vs ↔ ∀ v ∈ vs, v.AllValidLifetimes Ξ := by
  induction vs with
  | nil => simp [BC.Values.AllValidLifetimes]
  | cons v vs ih => simp [BC.Values.AllValidLifetimes, ih]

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
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | derefMutBorrow hv₀ hp ho h ih =>
      subst hv₀; subst ho
      have hv_u := hv
      rw [BC.Value.AllValidLifetimes] at hv_u
      exact (by rw [BC.Value.AllValidLifetimes]; exact ⟨hv_u.1, hv_u.2.1, ih hv_u.2.2 hn⟩)
  | derefShrBorrow hv₀ hp ho h ih
  | mutLoan hv₀ hp ho h ih | shrLoan hv₀ hp ho h ih =>
      subst hv₀; subst ho
      have hv_u := hv
      rw [BC.Value.AllValidLifetimes] at hv_u
      exact (by rw [BC.Value.AllValidLifetimes]; exact ⟨hv_u.1, ih hv_u.2 hn⟩)
  | resLoan hv₀ hp ho h ih =>
      subst hv₀; subst ho
      have hv_u := hv
      rw [BC.Value.AllValidLifetimes] at hv_u
      exact (by rw [BC.Value.AllValidLifetimes]; exact ⟨hv_u.1, hv_u.2.1, hv_u.2.2.1, ih hv_u.2.2.2.1 hn, hv_u.2.2.2.2⟩)
  | fieldTuple hv₀ hg hp ho h ih | fieldCons hv₀ hg hp ho h ih =>
      subst hv₀; subst ho
      rw [BC.Value.AllValidLifetimes, values_valid_iff] at hv ⊢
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
          have hout := write_valid hwrite (hroot ▸ hv pair (List.mem_of_getElem? hg)) hn
          simp only [BC.Env.update, hg]
          exact forall_mem_set (P := fun p : String × BC.Value => p.2.AllValidLifetimes Ξ)
            (y := (pair.1, out)) hout hv π.pos

private theorem read_valid {Ξ : BC.LftCtx} {v out : BC.Value} {P : BC.PathElems}
    (h : BC.Read v P out) (hv : v.AllValidLifetimes Ξ) :
    out.AllValidLifetimes Ξ := by
  induction h with
  | base hp he => subst he; exact hv
  | derefBox he hp hr ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | derefMutBorrow he hp hr ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | derefShrBorrow he hp hr ih | mutLoan he hp hr ih | shrLoan he hp hr ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | resLoan he hp hr ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | fieldTuple he hg hp hr ih | fieldCons he hg hp hr ih =>
      subst he
      rw [BC.Value.AllValidLifetimes, values_valid_iff] at hv
      exact ih (hv _ (List.mem_of_getElem? hg))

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
            exact he ▸ hv pair (List.mem_of_getElem? hg)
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
      exact ih (BC.Read.tail_of_prefix (.derefBox rfl rfl (.base rfl rfl)) hr) hm
  | derefMutBorrow hv hp ho h ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Value.symbols]
      exact Finset.union_subset_union Finset.Subset.rfl
        (ih (BC.Read.tail_of_prefix (.derefMutBorrow rfl rfl (.base rfl rfl)) hr) hm)
  | derefShrBorrow hv hp ho h ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Value.symbols]
      exact ih (BC.Read.tail_of_prefix (.derefShrBorrow rfl rfl (.base rfl rfl)) hr) hm
  | mutLoan hv hp ho h ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Value.symbols]
      exact ih (BC.Read.tail_of_prefix (.mutLoan rfl rfl (.base rfl rfl)) hr) hm
  | shrLoan hv hp ho h ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Value.symbols]
      exact ih (BC.Read.tail_of_prefix (.shrLoan rfl rfl (.base rfl rfl)) hr) hm
  | resLoan hv hp ho h ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Value.symbols]
      exact Finset.union_subset_union
        (Finset.union_subset_union Finset.Subset.rfl
          (ih (BC.Read.tail_of_prefix (.resLoan rfl rfl (.base rfl rfl)) hr) hm))
        Finset.Subset.rfl
  | fieldTuple hv hg hp ho h ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Value.symbols]
      exact fold_set_mono BC.Value.symbols hg
        (ih (BC.Read.tail_of_prefix (.fieldTuple rfl hg rfl (.base rfl rfl)) hr) hm)
  | fieldCons hv hg hp ho h ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Value.symbols]
      exact fold_set_mono BC.Value.symbols hg
        (ih (BC.Read.tail_of_prefix (.fieldCons rfl hg rfl (.base rfl rfl)) hr) hm)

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
    v.substLifetimes f = v.subst ⟨f, BC.Value.var⟩ := by
  induction v using BC.Value.induct with
  | lit | var | symbolic => simp only [BC.Value.substLifetimes, BC.Value.subst]
  | fnPtr n C τs τ ihs ih =>
      have hσ : BC.Subst.shift ⟨f, BC.Value.var⟩ = ⟨f, BC.Value.var⟩ := by
        simp only [BC.Subst.shift, BC.Value.shiftLft]
      simp only [BC.Value.substLifetimes, BC.Value.subst, hσ, ih, List.map_congr_left ihs]
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Value.substLifetimes, BC.Value.subst, ihp, ihc]
  | shrBorrow α v ih | mutLoan α v ih | shrLoan α v ih | box v ih | bot v ih =>
      simp only [BC.Value.substLifetimes, BC.Value.subst, ih]
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Value.substLifetimes, BC.Value.subst, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Value.substLifetimes, BC.Value.subst, ihp, ihc, ihf]
  | ifThenElse s left right ihl ihr =>
      simp only [BC.Value.substLifetimes, BC.Value.subst, ihl, ihr]
  | tuple vs ih =>
      simp only [BC.Value.substLifetimes, BC.Value.subst]
      exact congrArg BC.Value.tuple (List.map_congr_left ih)
  | adt T αs vs ih =>
      simp only [BC.Value.substLifetimes, BC.Value.subst]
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

private theorem env_substLifetimes_valid {Ξ : BC.LftCtx} {Ω : BC.Env}
    (f : Lifetime → Lifetime) (hv : BC.Env.AllValidLifetimes Ξ Ω) :
    BC.Env.AllValidLifetimes (BC.LftCtx.substLifetimes f Ξ) (Ω.substLifetimes f) := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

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
          change ∀ p ∈ xs, p.2.AllValidLifetimes Ξ₀ at hv
          change ∀ p ∈ ys, p.2.AllValidLifetimes Ξ
          induction h with
          | nil => simp
          | cons hh ht ih =>
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hp
              · exact hh.2.allValid_right_of_valid (hv _ List.mem_cons_self)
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

/-- Ending lifetimes does not change the symbols of a value. -/
private theorem value_endLifetimes_symbols {D : BC.DeclCtx} {Ξ : BC.LftCtx}
    {v v' : BC.Value} (h : v.EndLifetimes D Ξ v') : v'.symbols = v.symbols := by
  induction h with
  | lit h₁ h₂ | var h₁ h₂ | bot h₁ h₂ | symbolic h₁ h₂ =>
      subst h₁ h₂
      simp only [BC.Value.symbols]
  | tuple h₁ h₂ hlen _ ih | adt h₁ h₂ hlen _ ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | cons h₁ h₂ _ _ hlen _ ih =>
      subst h₁ h₂
      simp only [BC.Value.symbols]
      exact foldl_symbols_congr _ _ _ hlen ih
  | mutBorrowDead h₁ h₂ _ _ _ ihp ihc | mutBorrowLive h₁ h₂ _ _ _ ihp ihc =>
      subst h₁ h₂
      simp only [BC.Value.symbols, ihp, ihc]
  | shrBorrowDead h₁ h₂ _ _ ih | shrBorrowLive h₁ h₂ _ _ ih | mutLoanDead h₁ h₂ _ _ ih
  | mutLoanLive h₁ h₂ _ _ ih | shrLoanDead h₁ h₂ _ _ ih | shrLoanLive h₁ h₂ _ _ ih =>
      subst h₁ h₂
      simp only [BC.Value.symbols, ih]
  | box h₁ h₂ _ ih =>
      subst h₁ h₂
      simp only [BC.Value.symbols, ih]
  | resBorrow h₁ h₂ _ _ _ _ ihp ihf =>
      subst h₁ h₂
      simp only [BC.Value.symbols, ihp, ihf]
  | resLoan h₁ h₂ _ _ _ _ _ ihp ihc ihf =>
      subst h₁ h₂
      simp only [BC.Value.symbols, ihp, ihc, ihf]
  | fnPtr h₁ h₂ hlen _ _ ihs ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | ifThenElse h₁ h₂ _ _ ih₀ ih₁ =>
      subst h₁ h₂
      simp only [BC.Value.symbols, ih₀, ih₁]

/-- Ending lifetimes does not change the symbols of an environment. -/
private theorem env_endLifetimes_symbols {D : BC.DeclCtx} {Ξ : BC.LftCtx}
    {Ω Ω' : BC.Env} (h : BC.Env.EndLifetimes D Ξ Ω Ω') : Ω'.symbols = Ω.symbols := by
  obtain ⟨xs⟩ := Ω
  obtain ⟨ys⟩ := Ω'
  change List.Forall₂ _ xs ys at h
  simp only [BC.Env.symbols]
  suffices hs : ∀ acc, ys.foldl (fun acc (p : String × BC.Value) => acc ∪ p.2.symbols) acc =
      xs.foldl (fun acc (p : String × BC.Value) => acc ∪ p.2.symbols) acc from hs ∅
  induction h with
  | nil => intro acc; rfl
  | cons hh _ ih =>
      intro acc
      simp only [List.foldl_cons, value_endLifetimes_symbols hh.2]
      exact ih _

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

private theorem direct_symbolic_collision {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Ξ Ξ' : BC.LftCtx} {Ω Ω' : BC.Env} {s : BC.SymbolId}
    (h : BC.DirectReorg D Δ Ξ Ω Ξ' Ω')
    (hstate : BC.Env.AllValidLifetimes Ξ Ω ∨
      (s ∈ Ω.symbols ∧ Ω.lookup 0 ≠ some (.symbolic s .bool))) :
    BC.Env.AllValidLifetimes Ξ' Ω' ∨
      (s ∈ Ω'.symbols ∧ Ω'.lookup 0 ≠ some (.symbolic s .bool)) := by
  cases h with
  | endLifetimes hg he hend hΓ =>
      subst Ξ'
      rcases hstate with hv | hs
      · exact Or.inl (env_ending_valid hend hv)
      · refine Or.inr ⟨?_, fun he => hs.2 (env_endLifetimes_symbolic_root hend he)⟩
        rw [env_endLifetimes_symbols hend]
        exact hs.1
  | subtype hΓ hs hv =>
      subst Ξ'
      exact Or.inl hv
  | equiv hle hge hΩ =>
      subst Ω'
      rcases hstate with hv | hs
      · exact Or.inl (fun p hp => BC.Value.AllValidLifetimes.monoLive hle.1 (hv p hp))
      · exact Or.inr hs
  | freshLifetime hf hΓ hΩ =>
      subst Ξ'; subst Ω'
      rcases hstate with hv | hs
      · exact Or.inl (fun p hp => BC.Value.AllValidLifetimes.monoLive
          (fun _ ha => Finset.mem_insert_of_mem ha) (hv p hp))
      · exact Or.inr hs
  | addConstraint hα hβ hΓ hΩ =>
      subst Ω'
      rcases hstate with hv | hs
      · have hmap : ∀ α, BC.LftLive Ξ α → BC.LftLive Ξ' α := by
          intro α ha
          rw [hΓ]
          exact ha
        exact Or.inl (fun p hp => BC.Value.AllValidLifetimes.monoLive hmap (hv p hp))
      · exact Or.inr hs
  | collapseLifetimes hm he hn hf hΓ hΩ | substLifetimes hi hf hΓ hΩ =>
      subst Ξ'; subst Ω'
      rcases hstate with hv | ⟨hs, hn⟩
      · exact Or.inl (env_substLifetimes_valid _ hv)
      · refine Or.inr ⟨?_, ?_⟩
        · simpa only [env_substLifetimes_symbols] using hs
        · intro he
          exact hn (env_substLifetimes_symbolic_root _ he)
  | freshSymbolic hf ha hw hΓ =>
      subst Ξ'
      rcases hstate with hv | ⟨hs, hn⟩
      · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      · have hm := envWrite_symbols hw (envAccess_read ha)
          (by simp only [BC.Value.symbols, Finset.empty_subset])
        refine Or.inr ⟨hm hs, ?_⟩
        intro he
        rcases envWrite_symbolic_root hw he with he | he
        · exact hn he
        · have hid := (BC.Value.symbolic.inj he).1
          subst hid
          exact hf hs
  | addIfThenElseTrue hg ha hc hl hv hw hΓ =>
      subst Ξ'
      rcases hstate with hvalid | ⟨hs, hn⟩
      · exact Or.inl (envWrite_valid hw hvalid (by rw [BC.Value.AllValidLifetimes]; exact ⟨envAccess_valid ha hvalid, hl⟩))
      · have hm := envWrite_symbols hw (envAccess_read ha)
          (by intro x hx; simp only [BC.Value.symbols, Finset.mem_union]; exact Or.inl (Or.inr hx))
        refine Or.inr ⟨hm hs, ?_⟩
        intro he
        rcases envWrite_symbolic_root hw he with he | he
        · exact hn he
        · cases he
  | addIfThenElseFalse hg ha hc hl hv hw hΓ =>
      subst Ξ'
      rcases hstate with hvalid | ⟨hs, hn⟩
      · exact Or.inl (envWrite_valid hw hvalid (by rw [BC.Value.AllValidLifetimes]; exact ⟨hl, envAccess_valid ha hvalid⟩))
      · have hm := envWrite_symbols hw (envAccess_read ha)
          (by intro x hx; simp only [BC.Value.symbols, Finset.mem_union]; exact Or.inr hx)
        refine Or.inr ⟨hm hs, ?_⟩
        intro he
        rcases envWrite_symbolic_root hw he with he | he
        · exact hn he
        · cases he

private theorem reorg_symbolic_collision {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Ξ Ξ' : BC.LftCtx} {Ω Ω' : BC.Env} {s : BC.SymbolId}
    (h : BC.Reorg D Δ Ξ Ω Ξ' Ω') (hs : s ∈ Ω.symbols)
    (hn : Ω.lookup 0 ≠ some (.symbolic s .bool))
    (he : Ω'.lookup 0 = some (.symbolic s .bool)) :
    BC.Env.AllValidLifetimes Ξ' Ω' := by
  have hstate : ∀ target : BC.LftCtx × BC.Env,
      Relation.ReflTransGen
        (fun a b : BC.LftCtx × BC.Env => BC.DirectReorg D Δ a.1 a.2 b.1 b.2)
        (Ξ, Ω) target →
      BC.Env.AllValidLifetimes target.1 target.2 ∨
        (s ∈ target.2.symbols ∧ target.2.lookup 0 ≠ some (.symbolic s .bool)) := by
    intro target hr
    induction hr with
    | refl => exact Or.inr ⟨hs, hn⟩
    | tail hp hl ih => exact direct_symbolic_collision hl ih
  exact (hstate (Ξ', Ω') h).elim id (fun h => False.elim (h.2 he))


/-- The universal source-WF interface includes environments with nonlive
    annotations. Such a binding prevents erasure/reconstruction from hiding
    a collision introduced by a type image. -/
private theorem type_image_symbols_of_transport
    {D : BC.DeclCtx} {Δ Δ' : BC.TyVarCtx} {Ξ Ξ' : BC.LftCtx} {σ : BC.Subst}
    (hdead : ∀ α : Lifetime, BC.LftDead Ξ (some (.free α)) →
      BC.LftDead Ξ' (some (.free (σ.applyLft α))))
    (htransport : ∀ Ω Ω' : BC.Env,
      (∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) →
      BC.Reorg D Δ Ξ Ω Ξ Ω' →
      BC.Reorg D Δ' Ξ' (substEnv σ Ω) Ξ' (substEnv σ Ω'))
    (a : String) (ha : a ∈ Δ.names) : (σ.applyTy a).symbols = ∅ := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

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

private theorem subst_expand_comm {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {σ : BC.Subst}
    (himages : ∀ a ∈ Δ.names, (σ.applyTy a).symbols = ∅)
    (s : BC.SymbolId) (b : Bool) (v : BC.Value) :
    v.WellFormedV D Δ →
      (v.expandFn s b).subst σ = (v.subst σ).expandFn s b := by
  intro hw
  /- Under a function-pointer binder the substitution is shifted, so the
     induction generalizes over the substitution. -/
  have key : ∀ v : BC.Value, v.WellFormedL D Δ → ∀ σ : BC.Subst,
      (∀ a ∈ Δ.names, (σ.applyTy a).symbols = ∅) →
      (v.expandFn s b).subst σ = (v.subst σ).expandFn s b := by
    intro v
    apply BC.Value.rec
      (motive_1 := fun v => v.WellFormedL D Δ → ∀ σ : BC.Subst,
        (∀ a ∈ Δ.names, (σ.applyTy a).symbols = ∅) →
        (v.expandFn s b).subst σ = (v.subst σ).expandFn s b)
      (motive_2 := fun vs => (∀ v ∈ vs, v.WellFormedL D Δ) → ∀ σ : BC.Subst,
        (∀ a ∈ Δ.names, (σ.applyTy a).symbols = ∅) →
        (vs.map (BC.Value.expandFn s b)).map (BC.Value.subst σ) =
          (vs.map (BC.Value.subst σ)).map (BC.Value.expandFn s b))
      (t := v)
    case lit | symbolic | bot =>
        intros
        simp only [BC.Value.expandFn, BC.Value.subst]
    case var =>
        intro a hw σ himages
        simp only [BC.Value.WellFormedL] at hw
        simp only [BC.Value.expandFn, BC.Value.subst]
        apply Eq.symm
        apply expand_eq_of_not_mem
        rw [show (σ.ty a).symbols = ∅ from himages a hw]
        exact Finset.notMem_empty s
    case tuple =>
        intro vs ih hw σ himages
        simp only [BC.Value.WellFormedL] at hw
        simp only [BC.Value.expandFn, BC.Value.subst, ih hw σ himages]
    case mutBorrow =>
        intro α p c ihp ihc hw σ himages
        simp only [BC.Value.WellFormedL] at hw
        simp only [BC.Value.expandFn, BC.Value.subst, ihp hw.2.1 σ himages, ihc hw.2.2 σ himages]
    case shrBorrow | mutLoan | shrLoan | box =>
        intros
        rename_i ih hw σ himages
        simp only [BC.Value.WellFormedL] at hw
        simp only [BC.Value.expandFn, BC.Value.subst, ih hw σ himages]
    case resBorrow =>
        intro α p β f ihp ihf hw σ himages
        simp only [BC.Value.WellFormedL] at hw
        simp only [BC.Value.expandFn, BC.Value.subst, ihp hw.2.1 σ himages, ihf hw.2.2 σ himages]
    case resLoan =>
        intro α p c β f ihp ihc ihf hw σ himages
        simp only [BC.Value.WellFormedL] at hw
        simp only [BC.Value.expandFn, BC.Value.subst,
          ihp hw.2.2.1 σ himages, ihc hw.2.2.2.1 σ himages, ihf hw.2.2.2.2 σ himages]
    case adt =>
        intro T αs vs ih hw σ himages
        simp only [BC.Value.WellFormedL] at hw
        simp only [BC.Value.expandFn, BC.Value.subst, ih hw.2 σ himages]
    case cons =>
        intro T n ts vs iht ihv hw σ himages
        have hwv := (BC.Value.WellFormedL.cons_iff.mp hw).2.2
        simp only [BC.Value.expandFn, BC.Value.subst, ihv hwv σ himages]
    case fnPtr =>
      -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
      sorry
    case ifThenElse =>
        intro symbol left right ihl ihr hw σ himages
        simp only [BC.Value.WellFormedL] at hw
        by_cases hs : s = symbol
        · subst symbol
          cases b with
          | false =>
              simpa only [BC.Value.expandFn, BC.Value.subst, ↓reduceIte, Bool.false_eq_true] using
                ihr hw.2.2 σ himages
          | true =>
              simpa only [BC.Value.expandFn, BC.Value.subst, ↓reduceIte] using
                ihl hw.2.1 σ himages
        · simp only [BC.Value.expandFn, BC.Value.subst, hs, ↓reduceIte,
            ihl hw.2.1 σ himages, ihr hw.2.2 σ himages]
    case nil => intros; rfl
    case cons =>
        intro v vs ih iht hw σ himages
        have hv := hw v (List.mem_cons_self ..)
        have hvs := fun u hu => hw u (List.mem_cons_of_mem v hu)
        simp only [List.map_cons, ih hv σ himages, iht hvs σ himages]
  exact key v hw.toL σ himages

private theorem substEnv_expand_comm {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {σ : BC.Subst} {Ω : BC.Env}
    (himages : ∀ a ∈ Δ.names, (σ.applyTy a).symbols = ∅)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) (s : BC.SymbolId) (b : Bool) :
    substEnv σ (Ω.expandFn s b) = (substEnv σ Ω).expandFn s b := by
  simp only [substEnv, BC.Env.expandFn, List.map_map, Function.comp_def]
  apply congrArg BC.Env.mk
  apply List.map_congr_left
  intro p hp
  exact congrArg (Prod.mk p.1) (subst_expand_comm himages s b p.2 (hw p hp))

theorem bc_reorg_prefix {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Ξ Ξ' : BC.LftCtx} {Ω Ω' : BC.Env} {b : BC.Block} {Out : Set BC.Outcome}
    (hpre : BC.Reorg D Δ Ξ Ω Ξ' Ω') (h : BC.EvalBlock D Δ Ξ' Ω' b Out) :
    BC.EvalBlock D Δ Ξ Ω b Out := by
  cases h with
  | empty he hr ho => exact .empty he (hpre.trans hr) ho
  | seq he hr hs ht hx ho => exact .seq he (hpre.trans hr) hs ht hx ho

end BorrowCheck.LLBCA.Call

end
