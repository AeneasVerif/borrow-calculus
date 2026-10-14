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
    (hw : v.WellFormedRec D Δ) :
    BC.Compat D (v.expand symbol b) v := by
  revert hw
  apply BC.Value.rec
    (motive_1 := fun v => v.WellFormedRec D Δ →
      BC.Compat D (v.expand symbol b) v)
    (motive_2 := fun vs => ∀ i (hi : i < vs.length),
      vs[i].WellFormedRec D Δ → BC.Compat D (vs[i].expand symbol b) vs[i])
    (t := v)
  case lit | var | bot | symbolic =>
    intros
    simp only [BC.Value.expand]
    exact .refl rfl
  case tuple =>
    intro vs ih hw
    simp only [BC.Value.WellFormedRec] at hw
    simp only [BC.Value.expand]
    refine .tuple rfl rfl (List.length_map ..) ?_
    intro i hi
    simpa only [List.getElem_map] using
      ih i (by simpa using hi) (hw _ (List.getElem_mem (by simpa using hi)))
  case mutBorrow =>
    intro α p c ihp ihc hw
    simp only [BC.Value.WellFormedRec] at hw
    simp only [BC.Value.expand]
    exact .mutBorrow rfl rfl (ihp hw.2.1) (ihc hw.2.2)
  case shrBorrow =>
    intro α v ih hw
    simp only [BC.Value.WellFormedRec] at hw
    simp only [BC.Value.expand]
    exact .shrBorrow rfl rfl (ih hw)
  case mutLoan =>
    intro α v ih hw
    simp only [BC.Value.WellFormedRec] at hw
    simp only [BC.Value.expand]
    exact (BC.Compat.mutLoan rfl (ih hw)).trans
      (BC.Compat.mutLoan rfl (.refl rfl)).symm
  case shrLoan =>
    intro α v ih hw
    simp only [BC.Value.WellFormedRec] at hw
    simp only [BC.Value.expand]
    exact (BC.Compat.shrLoan rfl (ih hw)).trans
      (BC.Compat.shrLoan rfl (.refl rfl)).symm
  case resBorrow =>
    intro α p β f ihp ihf hw
    simp only [BC.Value.WellFormedRec] at hw
    simp only [BC.Value.expand]
    exact (BC.Compat.resBorrow rfl
      (.mutBorrow rfl rfl (ihf hw.2.2) (ihp hw.2.1))).trans
      (BC.Compat.resBorrow rfl (.refl rfl)).symm
  case resLoan =>
    intro α p c β f ihp ihc ihf hw
    simp only [BC.Value.WellFormedRec] at hw
    have hp := ihp hw.2.2.1
    have hc := ihc hw.2.2.2.1
    have hf := ihf hw.2.2.2.2
    simp only [BC.Value.expand]
    exact (BC.Compat.resLoan rfl
      (hp.trans (hw.1.trans hc.symm))
      (hc.trans (hw.1.symm.trans (hw.2.1.trans hf.symm))) hc).trans
      (BC.Compat.resLoan rfl hw.1 (hw.1.symm.trans hw.2.1) (.refl rfl)).symm
  case box =>
    intro v ih hw
    simp only [BC.Value.WellFormedRec] at hw
    simp only [BC.Value.expand]
    exact .box rfl rfl (ih hw)
  case adt =>
    intro T αs vs ih hw
    simp only [BC.Value.WellFormedRec] at hw
    simp only [BC.Value.expand]
    refine .adt rfl rfl rfl (List.length_map ..) ?_
    intro i hi
    simpa only [List.getElem_map] using
      ih i (by simpa using hi) (hw.2 _ (List.getElem_mem (by simpa using hi)))
  case cons =>
    intro T n ts vs iht ihv hw
    have hwf := BC.Value.WellFormedRec.cons_iff.mp hw
    simp only [BC.Value.expand]
    apply cons_fields_compat hw (List.length_map ..)
    intro i hi
    simpa only [List.getElem_map] using
      ihv i (by simpa using hi) (hwf.2.2 _ (List.getElem_mem (by simpa using hi)))
  case fnPtr =>
    intro n C τs τ ihs ih hw
    rw [BC.Value.WellFormedRec.fnPtr_iff] at hw
    simp only [BC.Value.expand]
    refine .fnPtr rfl rfl (List.length_map ..) ?_ (ih hw.2)
    intro i hi
    simpa only [List.getElem_map] using
      ihs i (by simpa using hi) (hw.1 _ (List.getElem_mem (by simpa using hi)))
  case ifThenElse =>
    intro s left right ihl ihr hw
    simp only [BC.Value.WellFormedRec] at hw
    have hl := ihl hw.2.1
    have hr := ihr hw.2.2
    by_cases hs : symbol = s
    · subst s
      cases b with
      | false =>
          simp only [BC.Value.expand, ↓reduceIte, Bool.false_eq_true]
          exact hr.trans (BC.Compat.ifThenElse rfl hw.1 (.refl rfl)).symm
      | true =>
          simp only [BC.Value.expand, ↓reduceIte]
          exact hl.trans (BC.Compat.ifThenElse rfl (.refl rfl) hw.1.symm).symm
    · simp only [BC.Value.expand, hs, ↓reduceIte]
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
    ∀ p ∈ (Ω.expand symbol b).bindings, p.2.WellFormedV D Δ := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact ⟨(hw q hq).1.expand symbol b,
    (BC.Compat.wellFormedRec_iff hD (expand_compat symbol b q.2 (hw q hq).toRec)).mpr
      (hw q hq).toRec⟩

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
      subst hv₀; subst ho
      exact ih hv hn
  | derefMutBorrow hv₀ hp ho h ih =>
      subst hv₀; subst ho
      exact ⟨hv.1, hv.2.1, ih hv.2.2 hn⟩
  | derefShrBorrow hv₀ hp ho h ih
  | mutLoan hv₀ hp ho h ih | shrLoan hv₀ hp ho h ih =>
      subst hv₀; subst ho
      exact ⟨hv.1, ih hv.2 hn⟩
  | resLoan hv₀ hp ho h ih =>
      subst hv₀; subst ho
      exact ⟨hv.1, hv.2.1, hv.2.2.1, ih hv.2.2.2.1 hn, hv.2.2.2.2⟩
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
  | derefBox he hp hr ih => subst he; exact ih hv
  | derefMutBorrow he hp hr ih => subst he; exact ih hv.2.2
  | derefShrBorrow he hp hr ih | mutLoan he hp hr ih | shrLoan he hp hr ih =>
      subst he; exact ih hv.2
  | resLoan he hp hr ih => subst he; exact ih hv.2.2.2.1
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
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨name, v⟩ := q
  change (v.substLifetimes f).AllValidLifetimes (BC.LftCtx.substLifetimes f Ξ)
  rw [substLifetimes_eq_subst]
  apply allValid_subst (σ := ⟨f, BC.Value.var⟩) ?_ (fun _ => trivial) (hv (name, v) hq)
  intro α ha
  exact Finset.mem_image.mpr ⟨α, ha, rfl⟩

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
      subst h₁ h₂
      simp only [BC.Value.symbols]
      exact foldl_symbols_congr _ _ _ hlen ih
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
      subst h₁ h₂
      simp only [BC.Value.symbols, ih, foldl_symbols_congr _ _ _ hlen ihs]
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
      · exact Or.inl (envWrite_valid hw hv trivial)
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
      · exact Or.inl (envWrite_valid hw hvalid ⟨envAccess_valid ha hvalid, hl⟩)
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
      · exact Or.inl (envWrite_valid hw hvalid ⟨hl, envAccess_valid ha hvalid⟩)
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
  classical
  let : Infinite Lifetime := Infinite.of_injective BC.Lifetime.mk
    (fun _ _ h => congrArg BC.Lifetime.name h)
  obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset Ξ.live
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  let source : BC.Env :=
    ⟨[("probe", .lit .bool), ("image", .var a),
      ("poison", .shrBorrow (some α) (.lit .bool))]⟩
  let target : BC.Env :=
    ⟨[("probe", .symbolic s .bool), ("image", .var a),
      ("poison", .shrBorrow (some α) (.lit .bool))]⟩
  have hw : ∀ p ∈ source.bindings, p.2.WellFormedV D Δ := by
    intro p hp
    simp only [source, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by simp [BC.Value.LCv], by simp⟩
    · exact ⟨by simp [BC.Value.LCv], by simpa using ha⟩
    · exact ⟨by simp [BC.Value.LCv, BC.LftVar.LC], by simp⟩
  have hd : BC.DirectReorg D Δ Ξ source Ξ target :=
    .freshSymbolic (s := s) (p := ⟨"probe", []⟩) (π := ⟨0, []⟩)
      (by simp [source, BC.Env.symbols, BC.Value.symbols])
      (.base rfl rfl (.base rfl rfl rfl) rfl)
      (.base rfl (.base rfl rfl) rfl) rfl
  have hr : BC.Reorg D Δ Ξ source Ξ target := .single hd
  have ht := htransport source target hw hr
  have hmem : s ∈ (substEnv σ source).symbols := by
    simpa [source, substEnv, BC.Env.symbols, BC.Value.symbols,
      BC.Value.subst, BC.Subst.applyTy] using hs
  have hbefore : (substEnv σ source).lookup 0 ≠ some (.symbolic s .bool) := by
    simp [source, substEnv, BC.Env.lookup, BC.Value.subst]
  have hafter : (substEnv σ target).lookup 0 = some (.symbolic s .bool) := by
    simp [target, substEnv, BC.Env.lookup, BC.Value.subst]
  have hv := reorg_symbolic_collision ht hmem hbefore hafter
  have hpoison : (BC.Value.shrBorrow (some (.free (σ.applyLft α))) (.lit .bool)).AllValidLifetimes Ξ' :=
    hv ("poison", .shrBorrow (some (.free (σ.applyLft α))) (.lit .bool))
      (by simp [target, substEnv, BC.Value.subst, BC.Subst.applyLft, BC.LftVar.rename])
  exact (hdead α (.mem hα)).not_live hpoison.1

private theorem expand_eq_of_not_mem (s : BC.SymbolId) (b : Bool) (v : BC.Value) :
    s ∉ v.symbols → v.expand s b = v := by
  apply BC.Value.rec
    (motive_1 := fun v => s ∉ v.symbols → v.expand s b = v)
    (motive_2 := fun vs =>
      s ∉ vs.foldl (fun acc v => acc ∪ v.symbols) ∅ →
        vs.map (BC.Value.expand s b) = vs)
    (t := v)
  case lit | var | bot | symbolic =>
      intros
      simp only [BC.Value.expand]
  case tuple =>
      intro vs ih hs
      simp only [BC.Value.symbols] at hs
      simp only [BC.Value.expand, ih hs]
  case mutBorrow =>
      intro α p c ihp ihc hs
      simp only [BC.Value.symbols, Finset.mem_union, not_or] at hs
      simp only [BC.Value.expand, ihp hs.1, ihc hs.2]
  case shrBorrow | mutLoan | shrLoan | box =>
      intros
      rename_i ih hs
      simp only [BC.Value.symbols] at hs
      simp only [BC.Value.expand, ih hs]
  case resBorrow =>
      intro α p β f ihp ihf hs
      simp only [BC.Value.symbols, Finset.mem_union, not_or] at hs
      simp only [BC.Value.expand, ihp hs.1, ihf hs.2]
  case resLoan =>
      intro α p c β f ihp ihc ihf hs
      simp only [BC.Value.symbols, Finset.mem_union, not_or] at hs
      simp only [BC.Value.expand, ihp hs.1.1, ihc hs.1.2, ihf hs.2]
  case adt =>
      intro T αs vs ih hs
      simp only [BC.Value.symbols] at hs
      simp only [BC.Value.expand, ih hs]
  case cons =>
      intro T n ts vs iht ihv hs
      simp only [BC.Value.symbols] at hs
      simp only [BC.Value.expand, ihv hs]
  case fnPtr =>
      intro n C τs τ ihs ih hs
      simp only [BC.Value.symbols, Finset.mem_union, not_or] at hs
      simp only [BC.Value.expand, ihs hs.1, ih hs.2]
  case ifThenElse =>
      intro symbol left right ihl ihr hs
      simp only [BC.Value.symbols, Finset.mem_union, Finset.mem_singleton, not_or] at hs
      simp only [BC.Value.expand, hs.1.1, ↓reduceIte, ihl hs.1.2, ihr hs.2]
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
      (v.expand s b).subst σ = (v.subst σ).expand s b := by
  intro hw
  /- Under a function-pointer binder the substitution is shifted, so the
     induction generalizes over the substitution. -/
  have key : ∀ v : BC.Value, v.WellFormedRec D Δ → ∀ σ : BC.Subst,
      (∀ a ∈ Δ.names, (σ.applyTy a).symbols = ∅) →
      (v.expand s b).subst σ = (v.subst σ).expand s b := by
    intro v
    apply BC.Value.rec
      (motive_1 := fun v => v.WellFormedRec D Δ → ∀ σ : BC.Subst,
        (∀ a ∈ Δ.names, (σ.applyTy a).symbols = ∅) →
        (v.expand s b).subst σ = (v.subst σ).expand s b)
      (motive_2 := fun vs => (∀ v ∈ vs, v.WellFormedRec D Δ) → ∀ σ : BC.Subst,
        (∀ a ∈ Δ.names, (σ.applyTy a).symbols = ∅) →
        (vs.map (BC.Value.expand s b)).map (BC.Value.subst σ) =
          (vs.map (BC.Value.subst σ)).map (BC.Value.expand s b))
      (t := v)
    case lit | symbolic | bot =>
        intros
        simp only [BC.Value.expand, BC.Value.subst]
    case var =>
        intro a hw σ himages
        simp only [BC.Value.WellFormedRec] at hw
        simp only [BC.Value.expand, BC.Value.subst]
        apply Eq.symm
        apply expand_eq_of_not_mem
        rw [show (σ.ty a).symbols = ∅ from himages a hw]
        exact Finset.notMem_empty s
    case tuple =>
        intro vs ih hw σ himages
        simp only [BC.Value.WellFormedRec] at hw
        simp only [BC.Value.expand, BC.Value.subst, ih hw σ himages]
    case mutBorrow =>
        intro α p c ihp ihc hw σ himages
        simp only [BC.Value.WellFormedRec] at hw
        simp only [BC.Value.expand, BC.Value.subst, ihp hw.2.1 σ himages, ihc hw.2.2 σ himages]
    case shrBorrow | mutLoan | shrLoan | box =>
        intros
        rename_i ih hw σ himages
        simp only [BC.Value.WellFormedRec] at hw
        simp only [BC.Value.expand, BC.Value.subst, ih hw σ himages]
    case resBorrow =>
        intro α p β f ihp ihf hw σ himages
        simp only [BC.Value.WellFormedRec] at hw
        simp only [BC.Value.expand, BC.Value.subst, ihp hw.2.1 σ himages, ihf hw.2.2 σ himages]
    case resLoan =>
        intro α p c β f ihp ihc ihf hw σ himages
        simp only [BC.Value.WellFormedRec] at hw
        simp only [BC.Value.expand, BC.Value.subst,
          ihp hw.2.2.1 σ himages, ihc hw.2.2.2.1 σ himages, ihf hw.2.2.2.2 σ himages]
    case adt =>
        intro T αs vs ih hw σ himages
        simp only [BC.Value.WellFormedRec] at hw
        simp only [BC.Value.expand, BC.Value.subst, ih hw.2 σ himages]
    case cons =>
        intro T n ts vs iht ihv hw σ himages
        have hwv := (BC.Value.WellFormedRec.cons_iff.mp hw).2.2
        simp only [BC.Value.expand, BC.Value.subst, ihv hwv σ himages]
    case fnPtr =>
        intro n C τs τ ihs ih hw σ himages
        rw [BC.Value.WellFormedRec.fnPtr_iff] at hw
        have himages' : ∀ a ∈ Δ.names, (σ.shift.applyTy a).symbols = ∅ := by
          intro a ha
          change ((σ.ty a).shiftLft 0).symbols = ∅
          rw [BC.Value.symbols_shiftLft]
          exact himages a ha
        simp only [BC.Value.expand, BC.Value.subst, ihs hw.1 σ.shift himages',
          ih hw.2 σ.shift himages']
    case ifThenElse =>
        intro symbol left right ihl ihr hw σ himages
        simp only [BC.Value.WellFormedRec] at hw
        by_cases hs : s = symbol
        · subst symbol
          cases b with
          | false =>
              simpa only [BC.Value.expand, BC.Value.subst, ↓reduceIte, Bool.false_eq_true] using
                ihr hw.2.2 σ himages
          | true =>
              simpa only [BC.Value.expand, BC.Value.subst, ↓reduceIte] using
                ihl hw.2.1 σ himages
        · simp only [BC.Value.expand, BC.Value.subst, hs, ↓reduceIte,
            ihl hw.2.1 σ himages, ihr hw.2.2 σ himages]
    case nil => intros; rfl
    case cons =>
        intro v vs ih iht hw σ himages
        have hv := hw v (List.mem_cons_self ..)
        have hvs := fun u hu => hw u (List.mem_cons_of_mem v hu)
        simp only [List.map_cons, ih hv σ himages, iht hvs σ himages]
  exact key v hw.toRec σ himages

private theorem substEnv_expand_comm {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {σ : BC.Subst} {Ω : BC.Env}
    (himages : ∀ a ∈ Δ.names, (σ.applyTy a).symbols = ∅)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) (s : BC.SymbolId) (b : Bool) :
    substEnv σ (Ω.expand s b) = (substEnv σ Ω).expand s b := by
  simp only [substEnv, BC.Env.expand, List.map_map, Function.comp_def]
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

section

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
  {f_d : BC.FunDecl} {σ : BC.Subst}

mutual

/-- Instantiate the actual source derivation. Primitive transports are supplied
by the proved call-site interfaces; control flow recursively transports only
real source subderivations and returns witnessed, possibly pruned outcomes. -/
theorem callee_evalStmt_subst
  (hD : D.WellFormed)
  (hm : ∀ Ξ : BC.LftCtx, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ (liftContext Γ Ξ σ.applyLft))
  (hop : ∀ (Ξ : BC.LftCtx) (Ω Ω' : BC.Env) (op : BC.Operand) (τ : BC.Value),
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    BC.EvalOp D f_d.tyVarCtx Ξ Ω op τ Ω' →
    BC.EvalOp D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (BC.Operand.subst σ op) (τ.subst σ) (substEnv σ Ω') ∧
    τ.WellFormedV D f_d.tyVarCtx ∧ ∀ p ∈ Ω'.bindings, p.2.WellFormedV D f_d.tyVarCtx)
  (hrv : ∀ (Ξ : BC.LftCtx) (Ω Ω' : BC.Env) (rv : BC.Rvalue) (τ : BC.Value),
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    BC.EvalRv D f_d.tyVarCtx Ξ Ω rv τ Ω' →
    BC.EvalRv D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (BC.Rvalue.subst σ rv) (τ.subst σ) (substEnv σ Ω') ∧
    τ.WellFormedV D f_d.tyVarCtx ∧ ∀ p ∈ Ω'.bindings, p.2.WellFormedV D f_d.tyVarCtx)
  (hcall : ∀ (Ξ : BC.LftCtx) (Ω : BC.Env) (p : BC.Place) (g : String)
    (βs : List Lifetime) (υs : List BC.Value) (ops : List BC.Operand) (Out : Set BC.Outcome),
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    BC.EvalStmt D f_d.tyVarCtx Ξ Ω (.call p g βs υs ops) Out →
    ∃ Ω', Out = {.abort, .state .unit Ξ Ω'} ∧
      BC.EvalStmt D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
        (.call p g (βs.map σ.applyLft) (υs.map (BC.Value.subst σ))
          (ops.map (BC.Operand.subst σ)))
        {.abort, .state .unit (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω')} ∧
      ∀ p ∈ Ω'.bindings, p.2.WellFormedV D f_d.tyVarCtx)
  (hcallPtr : ∀ (Ξ : BC.LftCtx) (Ω : BC.Env) (p : BC.Place) (op : BC.Operand)
    (αs : List (Option Lifetime)) (ops : List BC.Operand) (Out : Set BC.Outcome),
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    BC.EvalStmt D f_d.tyVarCtx Ξ Ω (.callPtr p op αs ops) Out →
    ∃ Ω', Out = {.abort, .state .unit Ξ Ω'} ∧
      BC.EvalStmt D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
        (.callPtr p (op.subst σ) (αs.map (·.map σ.lft)) (ops.map (BC.Operand.subst σ)))
        {.abort, .state .unit (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω')} ∧
      ∀ p ∈ Ω'.bindings, p.2.WellFormedV D f_d.tyVarCtx)
  (hforget : ∀ (Ξ : BC.LftCtx) (τ : BC.Value) (inside : Bool),
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    τ.ArityOk D → BC.Forgettable D f_d.tyVarCtx Ξ ∅ inside τ →
    BC.Forgettable D Δ (liftContext Γ Ξ σ.applyLft) ∅ inside (τ.subst σ))
  (henvsub : ∀ (Ξ : BC.LftCtx) (Ω Ω' : BC.Env),
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    BC.EnvSubtype D f_d.tyVarCtx Ξ Ω Ω' →
    BC.EnvSubtype D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω) (substEnv σ Ω'))
  (hle : ∀ Ξ Ξ' : BC.LftCtx, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) → Ξ.Le Ξ' →
    (liftContext Γ Ξ σ.applyLft).Le (liftContext Γ Ξ' σ.applyLft))
  (hvalid : ∀ (Ξ : BC.LftCtx) (Ω : BC.Env), BC.Env.AllValidLifetimes Ξ Ω →
    BC.Env.AllValidLifetimes (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω))
  (hreorg : ∀ (Ξ Ξ' : BC.LftCtx) (Ω Ω' : BC.Env),
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω' →
    BC.Reorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (liftContext Γ Ξ' σ.applyLft) (substEnv σ Ω') ∧
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ'.frozen) ∧
    ∀ p ∈ Ω'.bindings, p.2.WellFormedV D f_d.tyVarCtx)

    {Ξ : BC.LftCtx} {Ω : BC.Env}
    {s : BC.Statement} {Out : Set BC.Outcome}
    (h : BC.EvalStmt D f_d.tyVarCtx Ξ Ω s Out)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) :
    ∃ Out', BC.EvalStmt D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (s.subst σ) Out' ∧ ∀ o ∈ Out', SourceOutcome D f_d Γ σ Out o := by
  have hsource := h
  have hL : σ.lft = σ.applyLft := by rfl
  cases h with
  | assign he heval ha hf hc hwrite hOut =>
      subst he; subst hOut
      rename_i p rv τ_rv Ω₁ τ_dest π_dest Ω₂
      obtain ⟨heval', hτ, hw₁⟩ := hrv Ξ Ω Ω₁ rv τ_rv hsig hw heval
      have hwdest := envAccess_wellFormed hw₁ ha
      have hw₂ := envWrite_wellFormed hD hwrite (envAccess_read ha) hw₁ hc hτ.1
      have ha' := envAccess_subst_lift (hm Ξ hsig) ha
      simp only [substCapa] at ha'
      refine ⟨{.state .unit (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω₂)}, ?_, ?_⟩
      · simp only [BC.Statement.subst]
        exact .assign rfl heval' ha' (hforget Ξ τ_dest false hsig hwdest.arityOk hf)
          (compat_subst hD hτ.arityOk hc) (envWrite_subst hwrite) rfl
      · intro o ho
        obtain rfl := Set.mem_singleton_iff.mp ho
        exact .state (Set.mem_singleton _) hsig hw₂
  | abort he hOut =>
      subst he; subst hOut
      refine ⟨{.abort}, ?_, ?_⟩
      · simp only [BC.Statement.subst]
        exact .abort rfl rfl
      · intro o ho
        obtain rfl := Set.mem_singleton_iff.mp ho
        exact .abort (Set.mem_singleton _)
  | nop he hOut =>
      subst he; subst hOut
      refine ⟨{.state .unit (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)}, ?_, ?_⟩
      · simp only [BC.Statement.subst]
        exact .nop rfl rfl
      · intro o ho
        obtain rfl := Set.mem_singleton_iff.mp ho
        exact .state (Set.mem_singleton _) hsig hw
  | «return» he hOut =>
      subst he; subst hOut
      refine ⟨{.state .return (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)}, ?_, ?_⟩
      · simp only [BC.Statement.subst]
        exact .return rfl rfl
      · intro o ho
        obtain rfl := Set.mem_singleton_iff.mp ho
        exact .state (Set.mem_singleton _) hsig hw
  | «break» he hOut =>
      subst he; subst hOut
      rename_i n
      refine ⟨{.state (.break n) (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)}, ?_, ?_⟩
      · simp only [BC.Statement.subst]
        exact .break rfl rfl
      · intro o ho
        obtain rfl := Set.mem_singleton_iff.mp ho
        exact .state (Set.mem_singleton _) hsig hw
  | «continue» he hOut =>
      subst he; subst hOut
      rename_i n
      refine ⟨{.state (.continue n) (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)}, ?_, ?_⟩
      · simp only [BC.Statement.subst]
        exact .continue rfl rfl
      · intro o ho
        obtain rfl := Set.mem_singleton_iff.mp ho
        exact .state (Set.mem_singleton _) hsig hw
  | free he ha hf hc hwrite hOut =>
      subst he; subst hOut
      rename_i p τ π τ_b Ω'
      have hwbox := envAccess_wellFormed hw ha
      have hwτ : τ.WellFormedV D f_d.tyVarCtx := BC.Value.WellFormedV.box_iff.mp hwbox
      have hwb := (BC.Compat.wellFormedRec_iff hD hc).mpr hwbox.2
      have hw' := envWrite_wellFormed hD hwrite (envAccess_read ha) hw (.bot rfl hc) trivial
      have ha' := envAccess_subst_lift (hm Ξ hsig) ha
      simp only [substCapa, BC.Value.subst] at ha'
      refine ⟨{.state .unit (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω')}, ?_, ?_⟩
      · simp only [BC.Statement.subst]
        refine .free (τ_b := τ_b.subst σ) rfl ha'
          (hforget Ξ τ false hsig hwτ.arityOk hf) ?_ ?_ rfl
        · simpa only [BC.Value.subst] using compat_subst hD hwb.arityOk hc
        · simpa only [BC.Value.subst] using envWrite_subst hwrite
      · intro o ho
        obtain rfl := Set.mem_singleton_iff.mp ho
        exact .state (Set.mem_singleton _) hsig hw'
  | @switch Ξ Ω s Out p π τ_lit branches fallback outs out_other
      he ha hlit hcover hbranches hsubsets hfallback hfsubset =>
      subst s
      have ha' := envAccess_subst_lift (hm Ξ hsig) ha
      rw [isLitType_subst_eq hlit] at ha'
      simp only [substCapa] at ha'
      simp only [BC.Statement.subst]
      apply switch_subst ha' hlit hcover
      · intro lv b_i hget
        obtain ⟨C, he, hwC⟩ := callee_evalBlock_subst
          hD hm hop hrv hcall hcallPtr hforget henvsub hle hvalid hreorg
          (hbranches lv b_i hget) hsig hw
        exact ⟨C, he, fun o ho => (hwC o ho).mono (hsubsets lv b_i hget)⟩
      · intro b hf
        obtain ⟨C, he, hwC⟩ := callee_evalBlock_subst
          hD hm hop hrv hcall hcallPtr hforget henvsub hle hvalid hreorg (hfallback b hf) hsig hw
        exact ⟨C, he, fun o ho => (hwC o ho).mono (hfsubset b hf)⟩
  | @switchSymbolic Ξ Ω stmt Out p π symbol branches b_true b_false
      Out_true Out_false hstmt hdom htrue hfalse ha hbody_true hbody_false hsubset =>
      subst hstmt
      have ha' := envAccess_subst_lift (hm Ξ hsig) ha
      simp only [substCapa, BC.Value.subst] at ha'
      have hw_branch_true := expand_wellFormed hD symbol true _ hw
      have hw_branch_false := expand_wellFormed hD symbol false _ hw
      obtain ⟨C_true, heval_true, hsource_true⟩ := callee_evalBlock_subst
        hD hm hop hrv hcall hcallPtr hforget henvsub hle hvalid hreorg
        hbody_true hsig hw_branch_true
      obtain ⟨C_false, heval_false, hsource_false⟩ := callee_evalBlock_subst
        hD hm hop hrv hcall hcallPtr hforget henvsub hle hvalid hreorg
        hbody_false hsig hw_branch_false
      have himages := type_image_symbols_of_transport (σ := σ)
        (fun α hd => (hm Ξ hsig).dead hd)
        (fun Ω₀ Ω₁ hw₀ hr => (hreorg Ξ Ξ Ω₀ Ω₁ hsig hw₀ hr).1)
      refine ⟨C_true ∪ C_false, ?_, ?_⟩
      · refine .switchSymbolic (branches := BC.Statement.substLitBranches σ branches)
          (b_true := BC.Block.subst σ b_true) (b_false := BC.Block.subst σ b_false)
          rfl ?_ ?_ ?_ ha' ?_ ?_ (fun _ h => h)
        · rw [substLitBranches_eq_map, BC.PartialMap.map_dom]
          exact hdom
        · rw [substLitBranches_eq_map]
          exact BC.PartialMap.getElem?_map_of_getElem? htrue
        · rw [substLitBranches_eq_map]
          exact BC.PartialMap.getElem?_map_of_getElem? hfalse
        · simpa only [substEnv_expand_comm himages hw symbol true] using heval_true
        · simpa only [substEnv_expand_comm himages hw symbol false] using heval_false
      · intro o ho
        rcases ho with ht | hf
        · exact (hsource_true o ht).mono (fun _ h => hsubset (Or.inl h))
        · exact (hsource_false o hf).mono (fun _ h => hsubset (Or.inr h))
  | @matchCons Ξ Ω s Out p π T n τs υs branches b_l Out_l
      he ha hget hbody hsubset =>
      subst s
      obtain ⟨C, heval, hwC⟩ := callee_evalBlock_subst
        hD hm hop hrv hcall hcallPtr hforget henvsub hle hvalid hreorg hbody hsig hw
      have ha' := envAccess_subst_lift (hm Ξ hsig) ha
      simp only [substCapa, BC.Value.subst] at ha'
      refine ⟨C, ?_, fun o ho => (hwC o ho).mono hsubset⟩
      simp only [BC.Statement.subst]
      refine .matchCons rfl ha' ?_ heval (fun _ ho => ho)
      rw [substCtorBranches_eq_map]
      exact BC.PartialMap.getElem?_map_of_getElem? hget
  | @matchAdt Ξ Ω s Out p π T αs τs T_d branches Ωs outs
      he ha hd hbounds hcover hwrites hbranches hsubsets =>
      subst s
      simp only [BC.Statement.subst]
      apply matchAdt_subst hD (hm Ξ hsig) hw ha hd hbounds hcover hwrites
      intro k b_k hget hwk
      obtain ⟨C, heval, hwC⟩ := callee_evalBlock_subst
        hD hm hop hrv hcall hcallPtr hforget henvsub hle hvalid hreorg
        (hbranches k b_k hget) hsig hwk
      exact ⟨C, heval, fun o ho => (hwC o ho).mono (hsubsets k b_k hget)⟩
  | @loop Ξ Ω s Out b Ξ_f Ω_f Out_b he hctx hsub hall hbody hnonunit hback hOut =>
      subst s; subst Out
      have hsig_f : ∀ α ∈ f_d.lifetimes, α ∈ Ξ_f.frozen :=
        fun α ha => hctx.2.1 α (hsig α ha)
      have hw_f := envSubtype_wellFormed_full hD hsub hall hw
      obtain ⟨C, heval, hwC⟩ := callee_evalBlock_subst
        hD hm hop hrv hcall hcallPtr hforget henvsub hle hvalid hreorg hbody hsig_f hw_f
      simp only [BC.Statement.subst]
      apply loop_subst (hle Ξ Ξ_f hsig hctx) (henvsub Ξ Ω Ω_f hsig hw hsub)
        (hvalid Ξ_f Ω_f hall) heval hwC hnonunit
      intro Ξ₀ Ω₀ hmem hsig₀ hw₀
      obtain ⟨hl, hs⟩ := hback _ hmem Ξ₀ Ω₀ rfl
      exact ⟨hle Ξ₀ Ξ_f hsig₀ hl, henvsub Ξ₀ Ω₀ Ω_f hsig₀ hw₀ hs⟩
  | @call Ξ Ω s Out p g βs υs ops g_d m τ_out τ_dest π_dest Ω' Ωs values
      he hd hα hτ hlen hinputs hαlive hτlive hwargs heargs hconstraints hmove hfg
      hzero hops hargs hout ha hdrop hc hwrite hOut =>
      subst s
      obtain ⟨Ω₁, hOut₁, heval, hw₁⟩ := hcall Ξ Ω p g βs υs ops Out hsig hw hsource
      refine ⟨{.abort, .state .unit (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω₁)}, ?_, ?_⟩
      · simpa only [BC.Statement.subst, hL] using heval
      · intro o ho
        rcases Set.mem_insert_iff.mp ho with rfl | ho
        · exact .abort (by simp [hOut₁])
        · obtain rfl := Set.mem_singleton_iff.mp ho
          exact .state (by simp [hOut₁]) hsig hw₁
  | @callPtr Ξ Ω s Out p op ops _ _ _ _ _ _ _ _ αs _ _ _ _ he =>
      subst s
      obtain ⟨Ω₁, hOut₁, heval, hw₁⟩ := hcallPtr Ξ Ω p op αs ops Out hsig hw hsource
      refine ⟨{.abort, .state .unit (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω₁)}, ?_, ?_⟩
      · simpa only [BC.Statement.subst] using heval
      · intro o ho
        rcases Set.mem_insert_iff.mp ho with rfl | ho
        · exact .abort (by simp [hOut₁])
        · obtain rfl := Set.mem_singleton_iff.mp ho
          exact .state (by simp [hOut₁]) hsig hw₁
termination_by BC.Statement.rank s
decreasing_by
  all_goals
    remove_invImage_assumptions
    statement_rank_decreasing

theorem callee_evalBlock_subst
  (hD : D.WellFormed)
  (hm : ∀ Ξ : BC.LftCtx, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ (liftContext Γ Ξ σ.applyLft))
  (hop : ∀ (Ξ : BC.LftCtx) (Ω Ω' : BC.Env) (op : BC.Operand) (τ : BC.Value),
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    BC.EvalOp D f_d.tyVarCtx Ξ Ω op τ Ω' →
    BC.EvalOp D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (BC.Operand.subst σ op) (τ.subst σ) (substEnv σ Ω') ∧
    τ.WellFormedV D f_d.tyVarCtx ∧ ∀ p ∈ Ω'.bindings, p.2.WellFormedV D f_d.tyVarCtx)
  (hrv : ∀ (Ξ : BC.LftCtx) (Ω Ω' : BC.Env) (rv : BC.Rvalue) (τ : BC.Value),
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    BC.EvalRv D f_d.tyVarCtx Ξ Ω rv τ Ω' →
    BC.EvalRv D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (BC.Rvalue.subst σ rv) (τ.subst σ) (substEnv σ Ω') ∧
    τ.WellFormedV D f_d.tyVarCtx ∧ ∀ p ∈ Ω'.bindings, p.2.WellFormedV D f_d.tyVarCtx)
  (hcall : ∀ (Ξ : BC.LftCtx) (Ω : BC.Env) (p : BC.Place) (g : String)
    (βs : List Lifetime) (υs : List BC.Value) (ops : List BC.Operand) (Out : Set BC.Outcome),
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    BC.EvalStmt D f_d.tyVarCtx Ξ Ω (.call p g βs υs ops) Out →
    ∃ Ω', Out = {.abort, .state .unit Ξ Ω'} ∧
      BC.EvalStmt D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
        (.call p g (βs.map σ.applyLft) (υs.map (BC.Value.subst σ))
          (ops.map (BC.Operand.subst σ)))
        {.abort, .state .unit (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω')} ∧
      ∀ p ∈ Ω'.bindings, p.2.WellFormedV D f_d.tyVarCtx)
  (hcallPtr : ∀ (Ξ : BC.LftCtx) (Ω : BC.Env) (p : BC.Place) (op : BC.Operand)
    (αs : List (Option Lifetime)) (ops : List BC.Operand) (Out : Set BC.Outcome),
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    BC.EvalStmt D f_d.tyVarCtx Ξ Ω (.callPtr p op αs ops) Out →
    ∃ Ω', Out = {.abort, .state .unit Ξ Ω'} ∧
      BC.EvalStmt D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
        (.callPtr p (op.subst σ) (αs.map (·.map σ.lft)) (ops.map (BC.Operand.subst σ)))
        {.abort, .state .unit (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω')} ∧
      ∀ p ∈ Ω'.bindings, p.2.WellFormedV D f_d.tyVarCtx)
  (hforget : ∀ (Ξ : BC.LftCtx) (τ : BC.Value) (inside : Bool),
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    τ.ArityOk D → BC.Forgettable D f_d.tyVarCtx Ξ ∅ inside τ →
    BC.Forgettable D Δ (liftContext Γ Ξ σ.applyLft) ∅ inside (τ.subst σ))
  (henvsub : ∀ (Ξ : BC.LftCtx) (Ω Ω' : BC.Env),
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    BC.EnvSubtype D f_d.tyVarCtx Ξ Ω Ω' →
    BC.EnvSubtype D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω) (substEnv σ Ω'))
  (hle : ∀ Ξ Ξ' : BC.LftCtx, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) → Ξ.Le Ξ' →
    (liftContext Γ Ξ σ.applyLft).Le (liftContext Γ Ξ' σ.applyLft))
  (hvalid : ∀ (Ξ : BC.LftCtx) (Ω : BC.Env), BC.Env.AllValidLifetimes Ξ Ω →
    BC.Env.AllValidLifetimes (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω))
  (hreorg : ∀ (Ξ Ξ' : BC.LftCtx) (Ω Ω' : BC.Env),
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω' →
    BC.Reorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (liftContext Γ Ξ' σ.applyLft) (substEnv σ Ω') ∧
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ'.frozen) ∧
    ∀ p ∈ Ω'.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    {Ξ : BC.LftCtx} {Ω : BC.Env}
    {b : BC.Block} {Out : Set BC.Outcome}
    (h : BC.EvalBlock D f_d.tyVarCtx Ξ Ω b Out)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) :
    ∃ Out', BC.EvalBlock D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (BC.Block.subst σ b) Out' ∧ ∀ o ∈ Out', SourceOutcome D f_d Γ σ Out o := by
  cases h with
  | empty he hr hOut =>
      subst he; subst hOut
      rename_i Ξ' Ω'
      obtain ⟨hr', hsig', hw'⟩ := hreorg Ξ Ξ' Ω Ω' hsig hw hr
      refine ⟨{.state .unit (liftContext Γ Ξ' σ.applyLft) (substEnv σ Ω')}, ?_, ?_⟩
      · simp only [BC.Block.subst]
        exact .empty rfl hr' rfl
      · intro o ho
        obtain rfl := Set.mem_singleton_iff.mp ho
        exact .state (Set.mem_singleton _) hsig' hw'
  | @seq Ξ Ω b Out s b_tail Ξ_h Ω_h Out_s cont he hr hs ht hx hOut =>
      subst b; subst Out
      obtain ⟨hr', hsig_h, hw_h⟩ := hreorg Ξ Ξ_h Ω Ω_h hsig hw hr
      obtain ⟨Out_s', hs', hw_s⟩ := callee_evalStmt_subst
        hD hm hop hrv hcall hcallPtr hforget henvsub hle hvalid hreorg hs hsig_h hw_h
      apply blockSeq_subst hr' hs' hw_s ?_ hx
      intro Ξ₀ Ω₀ hmem hsig₀ hw₀
      exact callee_evalBlock_subst hD hm hop hrv hcall hcallPtr hforget henvsub hle hvalid hreorg
        (ht (.state .unit Ξ₀ Ω₀) hmem Ξ₀ Ω₀ rfl) hsig₀ hw₀
termination_by BC.Statement.blockRank b
decreasing_by
  all_goals
    remove_invImage_assumptions
    statement_rank_decreasing

end

end

end BorrowCheck.LLBCA.Call

end
