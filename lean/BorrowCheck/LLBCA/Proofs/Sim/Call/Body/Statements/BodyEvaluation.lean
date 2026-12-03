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
    (hD : D.WellFormed) (symbol : BC.SymbolicId) (b : Bool) (Ω : BC.Env)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) :
    ∀ p ∈ (Ω.expandFn symbol b).bindings, p.2.WellFormedV D Δ := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact ⟨(hw q hq).1.expandFn symbol b,
    (BC.Compat.wellFormedL_iff hD
      (BC.Ty.compat_expandRec symbol b q.2 (hw q hq).toL (hw q hq).toLCv)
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

private theorem write_valid {Ξ : BC.LftCtx} {v new out : BC.Ty} {P : BC.PathElems}
    (hw : BC.Ty.Write v P new out)
    (hv : v.ValidLifetimes Ξ) (hn : new.ValidLifetimes Ξ) :
    out.ValidLifetimes Ξ := by
  induction hw with
  | empty hp ho => subst ho; exact hn
  | derefBox hv₀ hp ho h ih =>
      subst hv₀; subst ho
      exact BC.Ty.ValidLifetimes_box.mpr (ih (BC.Ty.ValidLifetimes_box.mp hv) hn)
  | mutBorrow hv₀ hp ho h ih =>
      subst hv₀; subst ho
      have hv_u := BC.Ty.ValidLifetimes_mutBorrow.mp hv
      exact BC.Ty.ValidLifetimes_mutBorrow.mpr ⟨hv_u.1, hv_u.2.1, ih hv_u.2.2 hn⟩
  | shrBorrow hv₀ hp ho h ih =>
      subst hv₀; subst ho
      have hv_u := BC.Ty.ValidLifetimes_shrBorrow.mp hv
      exact BC.Ty.ValidLifetimes_shrBorrow.mpr ⟨hv_u.1, ih hv_u.2 hn⟩
  | mutLoan hv₀ hp ho h ih =>
      subst hv₀; subst ho
      have hv_u := BC.Ty.ValidLifetimes_mutLoan.mp hv
      exact BC.Ty.ValidLifetimes_mutLoan.mpr ⟨hv_u.1, ih hv_u.2 hn⟩
  | shrLoan hv₀ hp ho h ih =>
      subst hv₀; subst ho
      have hv_u := BC.Ty.ValidLifetimes_shrLoan.mp hv
      exact BC.Ty.ValidLifetimes_shrLoan.mpr ⟨hv_u.1, ih hv_u.2 hn⟩
  | resLoan hv₀ hp ho h ih =>
      subst hv₀; subst ho
      have hv_u := BC.Ty.ValidLifetimes_resLoan.mp hv
      exact BC.Ty.ValidLifetimes_resLoan.mpr
        ⟨hv_u.1, hv_u.2.1, hv_u.2.2.1, ih hv_u.2.2.2.1 hn, hv_u.2.2.2.2⟩
  | fieldTuple hv₀ hg hp ho h ih =>
      subst hv₀; subst ho
      rw [BC.Ty.ValidLifetimes_tuple] at hv ⊢
      exact forall_mem_set (P := fun v => BC.Ty.ValidLifetimes Ξ v)
        (ih (hv _ (List.mem_of_getElem? hg)) hn) hv _
  | fieldCons hv₀ hg hp ho h ih =>
      subst hv₀; subst ho
      rw [BC.Ty.ValidLifetimes_cons] at hv ⊢
      exact forall_mem_set (P := fun v => BC.Ty.ValidLifetimes Ξ v)
        (ih (hv _ (List.mem_of_getElem? hg)) hn) hv _

private theorem envWrite_valid {Ξ : BC.LftCtx} {Ω Ω' : BC.Env}
    {π : BC.Path} {new : BC.Ty} (hw : BC.Env.Write Ω π new Ω')
    (hv : BC.Env.ValidLifetimes Ξ Ω) (hn : new.ValidLifetimes Ξ) :
    BC.Env.ValidLifetimes Ξ Ω' := by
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
          exact forall_mem_set (P := fun p : String × BC.Ty => p.2.ValidLifetimes Ξ)
            (y := (pair.1, out)) hout (fun p hp => hv p.1 p.2 hp) π.pos (x, τ) hmem

private theorem read_valid {Ξ : BC.LftCtx} {v out : BC.Ty} {P : BC.PathElems}
    (h : BC.Ty.Read v P out) (hv : v.ValidLifetimes Ξ) :
    out.ValidLifetimes Ξ := by
  induction h with
  | empty hp he => subst he; exact hv
  | derefBox he hp hr ih =>
      subst he
      exact ih (BC.Ty.ValidLifetimes_box.mp hv)
  | mutBorrow he hp hr ih =>
      subst he
      exact ih (BC.Ty.ValidLifetimes_mutBorrow.mp hv).2.2
  | shrBorrow he hp hr ih =>
      subst he
      exact ih (BC.Ty.ValidLifetimes_shrBorrow.mp hv).2
  | mutLoan he hp hr ih =>
      subst he
      exact ih (BC.Ty.ValidLifetimes_mutLoan.mp hv).2
  | shrLoan he hp hr ih =>
      subst he
      exact ih (BC.Ty.ValidLifetimes_shrLoan.mp hv).2
  | resLoan he hp hr ih =>
      subst he
      exact ih (BC.Ty.ValidLifetimes_resLoan.mp hv).2.2.2.1
  | fieldTuple he hg hp hr ih =>
      subst he
      exact ih (BC.Ty.ValidLifetimes_tuple.mp hv _ (List.mem_of_getElem? hg))
  | fieldCons he hg hp hr ih =>
      subst he
      exact ih (BC.Ty.ValidLifetimes_cons.mp hv _ (List.mem_of_getElem? hg))

private theorem envAccess_valid {Ξ : BC.LftCtx} {Ω : BC.Env} {p : BC.Place}
    {k : BC.Capa} {v : BC.Ty} {π : BC.Path}
    (ha : BC.Env.PlaceProj Ξ Ω p k v π) (hv : BC.Env.ValidLifetimes Ξ Ω) :
    v.ValidLifetimes Ξ := by
  cases ha with
  | base hf hl ha hp =>
      have hroot : ∀ {root}, Ω.lookup π.pos = some root → root.ValidLifetimes Ξ := by
        intro root hroot
        cases hg : Ω.bindings[π.pos]? with
        | none => simp [BC.Env.lookup, hg] at hroot
        | some pair =>
            have he : pair.2 = root := by simpa [BC.Env.lookup, hg] using hroot
            exact he ▸ hv pair.1 pair.2 (List.mem_of_getElem? hg)
      subst π
      have hs := hroot hl
      exact read_valid (access_read ha) hs

private theorem fold_set_mono {A : Type} (f : A → Finset BC.SymbolicId)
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

private theorem write_symbolicIds {v old new out : BC.Ty} {P : BC.PathElems}
    (hw : BC.Ty.Write v P new out) (hr : BC.Ty.Read v P old)
    (hm : old.symbolicIds ⊆ new.symbolicIds) : v.symbolicIds ⊆ out.symbolicIds := by
  induction hw with
  | empty hp ho =>
      subst hp; subst ho
      have he := BC.Ty.Read.eq_of_nil hr
      exact he ▸ hm
  | derefBox hv hp ho h ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Ty.symbolicIds]
      exact ih (BC.Ty.Read.tail_of_prefix (.derefBox rfl rfl (.empty rfl)) hr) hm
  | mutBorrow hv hp ho h ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Ty.symbolicIds]
      exact Finset.union_subset_union Finset.Subset.rfl
        (ih (BC.Ty.Read.tail_of_prefix (.mutBorrow rfl rfl (.empty rfl)) hr) hm)
  | shrBorrow hv hp ho h ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Ty.symbolicIds]
      exact ih (BC.Ty.Read.tail_of_prefix (.shrBorrow rfl rfl (.empty rfl)) hr) hm
  | mutLoan hv hp ho h ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Ty.symbolicIds]
      exact ih (BC.Ty.Read.tail_of_prefix (.mutLoan rfl rfl (.empty rfl)) hr) hm
  | shrLoan hv hp ho h ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Ty.symbolicIds]
      exact ih (BC.Ty.Read.tail_of_prefix (.shrLoan rfl rfl (.empty rfl)) hr) hm
  | resLoan hv hp ho h ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Ty.symbolicIds]
      exact Finset.union_subset_union
        (Finset.union_subset_union Finset.Subset.rfl
          (ih (BC.Ty.Read.tail_of_prefix (.resLoan rfl rfl (.empty rfl)) hr) hm))
        Finset.Subset.rfl
  | fieldTuple hv hg hp ho h ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Ty.symbolicIds]
      exact fold_set_mono BC.Ty.symbolicIds hg
        (ih (BC.Ty.Read.tail_of_prefix (.fieldTupleOld rfl hg rfl (.empty rfl)) hr) hm)
  | fieldCons hv hg hp ho h ih =>
      subst hv; subst hp; subst ho
      simp only [BC.Ty.symbolicIds]
      exact fold_set_mono BC.Ty.symbolicIds hg
        (ih (BC.Ty.Read.tail_of_prefix (.fieldConsOld rfl hg rfl (.empty rfl)) hr) hm)

private theorem envWrite_symbolicIds {Ω Ω' : BC.Env} {π : BC.Path} {old new : BC.Ty}
    (hw : BC.Env.Write Ω π new Ω') (hr : BC.Env.Read Ω π old)
    (hm : old.symbolicIds ⊆ new.symbolicIds) : Ω.symbolicIds ⊆ Ω'.symbolicIds := by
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
              simp only [BC.Env.update, hg, BC.Env.symbolicIds]
              exact fold_set_mono (fun p : String × BC.Ty => p.2.symbolicIds) hg
                (hroot.symm ▸ write_symbolicIds hwrite hread hm)

private theorem write_symbolic_root {v new out : BC.Ty} {P : BC.PathElems}
    {s : BC.SymbolicId} {l : BC.Literal.Ty}
    (hw : BC.Ty.Write v P new out) (he : out = .symbolic s l) :
    new = .symbolic s l := by
  cases hw with
  | empty hp ho => exact ho.symm.trans he
  | derefBox hv hp ho | mutBorrow hv hp ho | shrBorrow hv hp ho
  | mutLoan hv hp ho | shrLoan hv hp ho | resLoan hv hp ho
  | fieldTuple hv hg hp ho | fieldCons hv hg hp ho =>
      cases ho.symm.trans he

private theorem envWrite_symbolic_root {Ω Ω' : BC.Env} {π : BC.Path} {new : BC.Ty}
    {s : BC.SymbolicId} {l : BC.Literal.Ty}
    (hw : BC.Env.Write Ω π new Ω') (he : Ω'.lookup 0 = some (.symbolic s l)) :
    Ω.lookup 0 = some (.symbolic s l) ∨ new = .symbolic s l := by
  cases hw with
  | @base root out hl hwrite hΩ =>
      subst Ω'
      by_cases hi : π.pos = 0
      · rw [← hi, BC.Env.lookup_update_self hl] at he
        exact Or.inr (write_symbolic_root hwrite (Option.some.inj he))
      · exact Or.inl ((BC.Env.lookup_update_ne hi).symm.trans he)

private theorem substLifetimes_eq_subst (f : Lifetime → Lifetime) (v : BC.Ty) :
    v.substLifetimes f = v.subst (⟨f, BC.Ty.var⟩ : BC.RenSubst) := by
  induction v using BC.Ty.induct with
  | lit | symbolic => simp only [BC.Ty.substLifetimes, BC.Ty.subst]
  | var => simp only [BC.Ty.substLifetimes, BC.Ty.subst, BC.RenSubst.toSubst_ty]; rfl
  | fnPtr n C τs τ ihs ih =>
      have hσ : BC.RenSubst.shift ⟨f, BC.Ty.var⟩ = ⟨f, BC.Ty.var⟩ := by
        simp only [BC.RenSubst.shift, BC.Ty.shiftLft]
      simp only [BC.Ty.substLifetimes, BC.Ty.subst, BC.RenSubst.coe_shift, hσ, ih,
        List.map_congr_left ihs, BC.RenSubst.lftVar_subst_eq]
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Ty.substLifetimes, BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, ihp, ihc]
  | shrBorrow α v ih | mutLoan α v ih | shrLoan α v ih | box v ih | bot v ih =>
      simp only [BC.Ty.substLifetimes, BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, ih]
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Ty.substLifetimes, BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Ty.substLifetimes, BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, ihp, ihc,
        ihf]
  | ifThenElse s left right ihl ihr =>
      simp only [BC.Ty.substLifetimes, BC.Ty.subst, ihl, ihr]
  | tuple vs ih =>
      simp only [BC.Ty.substLifetimes, BC.Ty.subst]
      exact congrArg BC.Ty.tuple (List.map_congr_left ih)
  | adt T αs vs ih =>
      simp only [BC.Ty.substLifetimes, BC.Ty.subst, BC.RenSubst.lftVar_subst_eq]
      exact congrArg (BC.Ty.adt T (αs.map (fun α => α.map (BC.LftVar.rename f))))
        (List.map_congr_left ih)
  | cons T n ts vs iht ihv =>
      simp only [BC.Ty.substLifetimes, BC.Ty.subst]
      exact congrArg₂ (BC.Ty.cons T n) (List.map_congr_left iht) (List.map_congr_left ihv)
  | variants T τs V ihτ ihV =>
      rw [BC.Ty.substLifetimes_variants, BC.Ty.subst_variants,
        BC.Variants.map_optMap_congr fun υs hυs => List.map_congr_left (ihV υs hυs)]
      exact congrArg (BC.Ty.variants T · _) (List.map_congr_left ihτ)

private theorem substLifetimes_symbolicIds (f : Lifetime → Lifetime) (v : BC.Ty) :
    (v.substLifetimes f).symbolicIds = v.symbolicIds := by
  apply BC.Ty.rec
    (motive_1 := fun v => (v.substLifetimes f).symbolicIds = v.symbolicIds)
    (motive_2 := fun vs =>
      (vs.map (BC.Ty.substLifetimes f)).foldl (fun acc v => acc ∪ v.symbolicIds) ∅ =
        vs.foldl (fun acc v => acc ∪ v.symbolicIds) ∅)
    (motive_3 := fun V => ∀ υs, some υs ∈ V →
      (υs.map (BC.Ty.substLifetimes f)).foldl (fun acc v => acc ∪ v.symbolicIds) ∅ =
        υs.foldl (fun acc v => acc ∪ v.symbolicIds) ∅)
    (motive_4 := fun o => ∀ υs, o = some υs →
      (υs.map (BC.Ty.substLifetimes f)).foldl (fun acc v => acc ∪ v.symbolicIds) ∅ =
        υs.foldl (fun acc v => acc ∪ v.symbolicIds) ∅)
    (t := v)
  case lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan
      | resBorrow | resLoan | box | adt | bot | symbolic | ifThenElse | fnPtr =>
      intros
      simp_all only [BC.Ty.substLifetimes, BC.Ty.symbolicIds]
  case variants =>
      intro T τs V ihτ ihV
      rw [BC.Ty.substLifetimes_variants, BC.Ty.symbolicIds_variants, BC.Ty.symbolicIds_variants,
        BC.Variants.unionMap_map_optMap]
      exact BC.Variants.unionMap_congr ihV
  case cons =>
      intros
      simp_all only [BC.Ty.substLifetimes, BC.Ty.symbolicIds]
  case nil => rfl
  case cons =>
      intros
      simp_all only [List.map_cons, foldl_union_cons]
  case nil =>
      intro υs h
      simp at h
  case cons =>
      intro o V iho ihV υs h
      rcases List.mem_cons.mp h with h | h
      · exact iho υs h.symm
      · exact ihV υs h
  case none =>
      intro υs h
      cases h
  case some =>
      intro υs ih υs' h
      cases h
      exact ih

private theorem env_substLifetimes_symbolicIds (f : Lifetime → Lifetime) (Ω : BC.Env) :
    (Ω.substLifetimes f).symbolicIds = Ω.symbolicIds := by
  simp only [BC.Env.substLifetimes, BC.Env.symbolicIds, List.foldl_map,
    substLifetimes_symbolicIds]

private theorem env_substLifetimes_symbolic_root (f : Lifetime → Lifetime)
    {Ω : BC.Env} {s : BC.SymbolicId} {l : BC.Literal.Ty}
    (h : (Ω.substLifetimes f).lookup 0 = some (.symbolic s l)) :
    Ω.lookup 0 = some (.symbolic s l) := by
  have he : (Ω.substLifetimes f).lookup 0 = (Ω.lookup 0).map (BC.Ty.substLifetimes f) := by
    simp [BC.Env.substLifetimes, BC.Env.lookup, List.getElem?_map, Option.map_map,
      Function.comp_def]
  rw [he] at h
  obtain ⟨v, hv, hs⟩ := Option.map_eq_some_iff.mp h
  have hs' : v = .symbolic s l := by
    cases v with
    | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow
    | resLoan | box | adt | variants | cons | bot | ifThenElse | fnPtr =>
        simp only [BC.Ty.substLifetimes, reduceCtorEq] at hs
    | symbolic =>
        simpa only [BC.Ty.substLifetimes] using hs
  exact hv.trans (congrArg some hs')

private theorem env_ending_valid {D : BC.DeclCtx} {Ξ Ξ₀ : BC.LftCtx} {Ω Ω' : BC.Env}
    (h : BC.Env.EndLifetimes D Ξ Ω Ω') (hv : BC.Env.ValidLifetimes Ξ₀ Ω) :
    BC.Env.ValidLifetimes Ξ Ω' := by
  cases Ω with
  | mk xs =>
      cases Ω' with
      | mk ys =>
          change List.Forall₂ _ xs ys at h
          replace hv : ∀ p ∈ xs, p.2.ValidLifetimes Ξ₀ := fun p hp => hv p.1 p.2 hp
          suffices hs : ∀ p ∈ ys, p.2.ValidLifetimes Ξ from fun x τ hp => hs (x, τ) hp
          induction h with
          | nil => simp
          | cons hh ht ih =>
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hp
              · exact hh.2.allValid_right
              · exact ih (fun q hq => hv q (List.mem_cons_of_mem _ hq)) p hp

/-- Pointwise equal symbolic ids give equal folded symbolic ids. -/
private theorem foldl_symbolicIds_congr :
    ∀ (τs τs' : List BC.Ty) (acc : Finset BC.SymbolicId) (hlen : τs.length = τs'.length),
      (∀ i (hi : i < τs.length), τs'[i].symbolicIds = τs[i].symbolicIds) →
      τs'.foldl (fun acc τ => acc ∪ τ.symbolicIds) acc =
        τs.foldl (fun acc τ => acc ∪ τ.symbolicIds) acc
  | [], [], _, _, _ => rfl
  | τ :: τs, τ' :: τs', acc, hlen, h => by
      have h0 := h 0 (by simp)
      simp only [List.getElem_cons_zero] at h0
      simp only [List.foldl_cons]
      rw [h0]
      exact foldl_symbolicIds_congr τs τs' _ (by simpa using hlen)
        (fun i hi => h (i + 1) (by simpa using hi))

/-- Ending lifetimes does not create a symbolic root. -/
private theorem env_endLifetimes_symbolic_root {D : BC.DeclCtx} {Ξ : BC.LftCtx}
    {Ω Ω' : BC.Env} {s : BC.SymbolicId} {l : BC.Literal.Ty}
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
      | resBorrow _ h₂ | resLoan _ h₂ | box _ h₂ | fnPtr _ h₂ | ifThenElse _ h₂
      | variants _ h₂ => cases h₂


private theorem expand_eq_of_not_mem (s : BC.SymbolicId) (b : Bool) (v : BC.Ty) :
    s ∉ v.symbolicIds → v.expandFn s b = v := by
  apply BC.Ty.rec
    (motive_1 := fun v => s ∉ v.symbolicIds → v.expandFn s b = v)
    (motive_2 := fun vs =>
      s ∉ vs.foldl (fun acc v => acc ∪ v.symbolicIds) ∅ →
        vs.map (BC.Ty.expandFn s b) = vs)
    (motive_3 := fun V =>
      (∀ υs, some υs ∈ V → s ∉ υs.foldl (fun acc v => acc ∪ v.symbolicIds) ∅) →
        V.map (Option.map (List.map (BC.Ty.expandFn s b))) = V)
    (motive_4 := fun o =>
      (∀ υs, o = some υs → s ∉ υs.foldl (fun acc v => acc ∪ v.symbolicIds) ∅) →
        o.map (List.map (BC.Ty.expandFn s b)) = o)
    (t := v)
  case lit | var | bot | symbolic =>
      intros
      simp only [BC.Ty.expandFn]
  case tuple =>
      intro vs ih hs
      simp only [BC.Ty.symbolicIds] at hs
      simp only [BC.Ty.expandFn, ih hs]
  case mutBorrow =>
      intro α p c ihp ihc hs
      simp only [BC.Ty.symbolicIds, Finset.mem_union, not_or] at hs
      simp only [BC.Ty.expandFn, ihp hs.1, ihc hs.2]
  case shrBorrow | mutLoan | shrLoan | box =>
      intros
      rename_i ih hs
      simp only [BC.Ty.symbolicIds] at hs
      simp only [BC.Ty.expandFn, ih hs]
  case resBorrow =>
      intro α p β f ihp ihf hs
      simp only [BC.Ty.symbolicIds, Finset.mem_union, not_or] at hs
      simp only [BC.Ty.expandFn, ihp hs.1, ihf hs.2]
  case resLoan =>
      intro α p c β f ihp ihc ihf hs
      simp only [BC.Ty.symbolicIds, Finset.mem_union, not_or] at hs
      simp only [BC.Ty.expandFn, ihp hs.1.1, ihc hs.1.2, ihf hs.2]
  case adt =>
      intro T αs vs ih hs
      simp only [BC.Ty.symbolicIds] at hs
      simp only [BC.Ty.expandFn, ih hs]
  case cons =>
      intro T n ts vs iht ihv hs
      simp only [BC.Ty.symbolicIds] at hs
      simp only [BC.Ty.expandFn, ihv hs]
  case fnPtr =>
      intro n C τs τ ihs ih hs
      simp only [BC.Ty.symbolicIds, Finset.mem_union, not_or] at hs
      simp only [BC.Ty.expandFn, ihs hs.1, ih hs.2]
  case ifThenElse =>
      intro symbol left right ihl ihr hs
      simp only [BC.Ty.symbolicIds, Finset.mem_union, Finset.mem_singleton, not_or] at hs
      simp only [BC.Ty.expandFn, hs.1.1, ↓reduceIte, ihl hs.1.2, ihr hs.2]
  case variants =>
      intro T τs V ihτ ihV hs
      rw [BC.Ty.symbolicIds_variants] at hs
      rw [BC.Ty.expandFn_variants,
        ihV fun υs h hm => hs (BC.Variants.mem_unionMap.mpr ⟨υs, h, hm⟩)]
  case nil => intro hs; rfl
  case cons =>
      intro v vs ih iht hs
      simp only [foldl_union_cons, Finset.mem_union, not_or] at hs
      simp only [List.map_cons, ih hs.1, iht hs.2]
  case nil => intro hs; rfl
  case cons =>
      intro o V iho ihV hs
      simp only [List.map_cons]
      rw [iho fun υs h => hs υs (h ▸ List.mem_cons_self ..),
        ihV fun υs h => hs υs (List.mem_cons_of_mem _ h)]
  case none => intro hs; rfl
  case some =>
      intro υs ih hs
      simp only [Option.map_some]
      rw [ih (hs υs rfl)]

theorem bc_reorg_prefix {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Ξ Ξ' : BC.LftCtx} {Ω Ω' : BC.Env} {b : BC.Block} {Out : Set BC.Outcome}
    (hpre : BC.Reorg D Δ Ξ Ω Ξ' Ω') (h : BC.EvalBlock D Δ Ξ' Ω' b Out) :
    BC.EvalBlock D Δ Ξ Ω b Out := by
  cases h with
  | empty he hr ho => exact .empty he (hpre.trans hr) ho
  | seq he hr hs ht hx ho => exact .seq he (hpre.trans hr) hs ht hx ho

end BorrowCheck.LLBCA.Call

end
