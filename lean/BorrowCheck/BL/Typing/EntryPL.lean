module

public import BorrowCheck.BL.Typing.HeapPL
public import BorrowCheck.BC.FunDeclWellFormed
public import BorrowCheck.PL.Frame

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The entry of a function in the pointer language, without the logic: the names of its frame. -/

namespace BorrowCheck.BL

variable [Adts]

open BorrowCheck.BC FromBC

variable {D : DeclCtx} [AdtsDecls D]

theorem env_names_perm (f_d : FunDecl) :
    (f_d.env.bindings.map Prod.fst).Perm (outVar :: (f_d.inputs ++ f_d.locals).map Prod.fst) := by
  have h : f_d.env.bindings.map Prod.fst =
      (f_d.locals.map Prod.fst).reverse ++ (f_d.inputs.map Prod.fst).reverse ++ [outVar] := by
    simp [FunDecl.env, List.map_append, List.map_reverse, List.map_map, Function.comp_def]
  rw [h]
  refine (List.perm_append_singleton _ _).trans (List.Perm.cons _ ?_)
  rw [List.map_append]
  exact ((List.reverse_perm _).append (List.reverse_perm _)).trans List.perm_append_comm

theorem names_nodup {f_d : FunDecl} (hwf : f_d.WellFormed D) :
    (outVar :: (f_d.inputs ++ f_d.locals).map Prod.fst).Nodup :=
  List.nodup_cons.2 ⟨fun h => by
    obtain ⟨p, hp, e⟩ := List.mem_map.1 h
    exact hwf.2.2.2.1 p hp e, hwf.2.2.1⟩

theorem lookupVar_mem {Ω : Env} {x : String} {τ : Ty} (h : Ω.lookupVar x = some τ) :
    ∃ k : Nat, Ω.bindings[k]? = some (x, τ) := by
  unfold Env.lookupVar at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  have hpx : x = p.1 := by simpa using List.find?_some hp
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some hp)
  exact ⟨k, by rw [hk, hpx]⟩

theorem allocFrame_env {S S' : PL.State} {vars : List (String × PL.Value)} (h : PL.AllocFrame S vars S') :
    ∃ bs : List PL.BlockId, bs.length = vars.length ∧
      S'.env = List.zipWith PL.EnvElem.binding (vars.map Prod.fst) bs ++ .frame :: S.env := by
  induction h with
  | empty hS hv hS' => subst hS hv hS'; exact ⟨[], rfl, rfl⟩
  | @cons S S'' vars vars' H H' H'' Ω Ω' Ω'' x v id_block hS hv _ _ _ hΩ hS'' ih =>
    subst hS hv hS'' hΩ
    obtain ⟨bs, hl, he⟩ := ih
    exact ⟨id_block :: bs, by simp [hl], by simp only at he ⊢; simp [he]⟩

/-- `E'` is `E` under a new frame that binds exactly `xs`, the last one on top. -/
def FrameOn (E : PL.Env) (xs : List String) (E' : PL.Env) : Prop :=
  ∃ bs : List PL.BlockId, bs.length = xs.length ∧ E' = List.zipWith PL.EnvElem.binding xs.reverse bs ++ .frame :: E

theorem lookup_frame {E : PL.Env} : ∀ {xs : List String} {bs : List PL.BlockId}, xs.Nodup →
    ∀ (hl : xs.length = bs.length) i (hi : i < xs.length),
      PL.Env.lookup (List.zipWith PL.EnvElem.binding xs bs ++ .frame :: E) xs[i] = some (bs[i]'(hl ▸ hi))
  | [], _, _, _, i, hi => by simp at hi
  | _ :: _, [], _, hl, _, _ => by simp at hl
  | x :: xs, b :: bs, hn, hl, 0, _ => by simp [PL.Env.lookup]
  | x :: xs, b :: bs, hn, hl, i + 1, hi => by
    have hne : xs[i]'(by simpa using hi) ≠ x := fun h => (List.nodup_cons.1 hn).1 (h ▸ List.getElem_mem _)
    have := lookup_frame (E := E) (List.nodup_cons.1 hn).2 (by simpa using hl) i (by simpa using hi)
    simp only [List.zipWith_cons_cons, List.cons_append, PL.Env.lookup, List.getElem_cons_succ, hne,
      ite_false]
    exact this

theorem frameOn_lookup {E E_f : PL.Env} {xs : List String} (hfr : FrameOn E xs E_f) (hnd : xs.Nodup) {y : String}
    (hy : y ∈ xs) : (E_f.lookup y).isSome := by
  obtain ⟨bs, hbl, rfl⟩ := hfr
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_reverse.2 hy)
  rw [lookup_frame (List.nodup_reverse.2 hnd) (by simp [hbl]) k hk]
  rfl

theorem tyVarCtx_nil {f_d : FunDecl} (htv : f_d.typeVars = []) :
    f_d.tyVarCtx.names = ∅ ∧ f_d.tyVarCtx.constraints = ∅ := by
  refine ⟨?_, ?_⟩ <;> ext <;> simp [FunDecl.tyVarCtx, htv]

end BorrowCheck.BL
