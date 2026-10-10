/-
  BorrowCheck.BC.Proofs.DeepTF.FnVarsSubst — the type variables (`tyvars`) and
  the type variables used inside a function pointer (`fn_vars`) of an
  instantiated declared type.

  Instantiating a type `g` that is well formed at the binders of `U_d` with the
  arguments `υs` only produces type variables of the arguments
  (`Value.tyvars_substDecl`); and if `g` satisfies the well-formed callability
  condition of `U_d`, the `fn_vars` it produces are `fn_vars` of the ADT
  `U⟨β̄, ῡ⟩` (`Value.fnVars_substDecl`). These keep the guards of the deep
  substitution transport (`DeepTF/Header.lean`) stable under ADT unfolding.
-/
module

public import BorrowCheck.BC.Proofs.DeepTF.Variance

@[expose] public section

namespace BorrowCheck.BC

private theorem Values.mem_fnVars {D : DeclCtx} {x : String} :
    ∀ {τs : List Value}, x ∈ Values.fnVars D τs → ∃ τ ∈ τs, x ∈ τ.fnVars D
  | [], h => by simp [Values.fnVars] at h
  | τ :: τs, h => by
      simp only [Values.fnVars, Finset.mem_union] at h
      rcases h with h | h
      · exact ⟨τ, List.mem_cons_self, h⟩
      · obtain ⟨τ', hτ', h⟩ := Values.mem_fnVars h
        exact ⟨τ', List.mem_cons_of_mem _ hτ', h⟩

theorem Values.mem_fnVarsAdt {D : DeclCtx} {x : String} :
    ∀ {C : List Bool} {τs : List Value}, x ∈ Values.fnVarsAdt D C τs →
      ∃ k, ∃ hk : k < τs.length,
        ((C[k]?).getD false = true ∧ x ∈ τs[k].tyvars) ∨
          ((C[k]?).getD false = false ∧ x ∈ τs[k].fnVars D)
  | _, [], h => by simp [Values.fnVarsAdt] at h
  | C, τ :: τs, h => by
      simp only [Values.fnVarsAdt, Finset.mem_union] at h
      rcases h with h | h
      · refine ⟨0, by simp, ?_⟩
        cases C with
        | nil => exact .inr ⟨by simp, by simpa using h⟩
        | cons c C =>
            cases c with
            | true => exact .inl ⟨by simp, by simpa using h⟩
            | false => exact .inr ⟨by simp, by simpa using h⟩
      · obtain ⟨k, hk, h⟩ := Values.mem_fnVarsAdt h
        refine ⟨k + 1, by simpa using hk, ?_⟩
        cases C with
        | nil =>
            rcases h with h | h
            · simp at h
            · exact .inr ⟨by simp, by simpa using h.2⟩
        | cons c C =>
            rcases h with h | h
            · exact .inl ⟨by simpa using h.1, by simpa using h.2⟩
            · exact .inr ⟨by simpa using h.1, by simpa using h.2⟩

/-- The position of a bound type variable. -/
theorem TypeDecl.tyArg_of_bound {D : DeclCtx} {U_d : TypeDecl} {υs : List Value}
    (hlen : U_d.typeVars.length ≤ υs.length) {a : String}
    (ha : (Value.var a).WellFormed D U_d.boundTyVarCtx) :
    ∃ j, ∃ hj : j < U_d.typeVars.length, (U_d.typeVars[j]).name = a ∧
      (U_d.tyArg υs a).getD (.var a) = υs[j]'(by omega) := by
  rw [Value.WellFormed.var_iff] at ha
  change a ∈ U_d.boundTypeVars at ha
  simp only [TypeDecl.boundTypeVars, List.mem_toFinset, List.mem_map] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  have hsome : (U_d.typeVars.findIdx? (fun x => x.name = b.name)).isSome := by
    rw [List.findIdx?_isSome, List.any_eq_true]
    exact ⟨b, hb, by simp⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hsome
  have hj' := List.findIdx?_eq_some_iff_getElem.mp hj
  obtain ⟨hjlt, hjname, -⟩ := hj'
  refine ⟨j, hjlt, by simpa using hjname, ?_⟩
  simp only [TypeDecl.tyArg, hj, List.getElem?_eq_getElem (show j < υs.length by omega),
    Option.getD_some]

/-- Every type variable of an instantiated declared type is a type variable of
    the argument at a binder used by the declared type. -/
theorem Value.tyvars_substDecl {D : DeclCtx} {U_d : TypeDecl}
    {βs : List (Option Lifetime)} {υs : List Value}
    (hlen : U_d.typeVars.length ≤ υs.length) :
    ∀ g : Value, g.WellFormed D U_d.boundTyVarCtx →
      ∀ x ∈ (g.substDecl U_d βs υs).tyvars,
        ∃ j, ∃ hj : j < U_d.typeVars.length,
          (U_d.typeVars[j]).name ∈ g.tyvars ∧ x ∈ (υs[j]'(by omega)).tyvars := by
  have hlist : ∀ {gs : List Value},
      (∀ g ∈ gs, g.WellFormed D U_d.boundTyVarCtx →
        ∀ x ∈ (g.substDecl U_d βs υs).tyvars,
          ∃ j, ∃ hj : j < U_d.typeVars.length,
            (U_d.typeVars[j]).name ∈ g.tyvars ∧ x ∈ (υs[j]'(by omega)).tyvars) →
      (∀ g ∈ gs, g.WellFormed D U_d.boundTyVarCtx) →
      ∀ x ∈ (gs.map (Value.substDecl U_d βs υs)).foldl (fun acc τ => acc ∪ τ.tyvars) ∅,
        ∃ j, ∃ hj : j < U_d.typeVars.length,
          (U_d.typeVars[j]).name ∈ gs.foldl (fun acc τ => acc ∪ τ.tyvars) ∅ ∧
            x ∈ (υs[j]'(by omega)).tyvars := by
    intro gs ih hw x hx
    obtain (hx | ⟨τ, hτ, hx⟩) := foldl_union_mem.mp hx
    · simp at hx
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hτ
      obtain ⟨j, hj, hn, hx⟩ := ih g hg (hw g hg) x hx
      exact ⟨j, hj, foldl_union_mem.mpr (.inr ⟨g, hg, hn⟩), hx⟩
  have hsub : ∀ {g g' : Value}, g.tyvars ⊆ g'.tyvars →
      (∀ x ∈ (g.substDecl U_d βs υs).tyvars, ∃ j, ∃ hj : j < U_d.typeVars.length,
        (U_d.typeVars[j]).name ∈ g.tyvars ∧ x ∈ (υs[j]'(by omega)).tyvars) →
      ∀ x ∈ (g.substDecl U_d βs υs).tyvars, ∃ j, ∃ hj : j < U_d.typeVars.length,
        (U_d.typeVars[j]).name ∈ g'.tyvars ∧ x ∈ (υs[j]'(by omega)).tyvars := by
    intro g g' hgg' h x hx
    obtain ⟨j, hj, hn, hx⟩ := h x hx
    exact ⟨j, hj, hgg' hn, hx⟩
  refine Value.induct ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intro _ _ x hx; simp [Value.substDecl, Value.tyvars] at hx
  case var =>
    intro a hw x hx
    obtain ⟨j, hj, hn, he⟩ := TypeDecl.tyArg_of_bound (υs := υs) hlen hw
    simp only [Value.substDecl, he] at hx
    exact ⟨j, hj, by simp [Value.tyvars, hn], hx⟩
  case tuple =>
    intro gs ih hw x hx
    simp only [Value.substDecl, Value.tyvars] at hx ⊢
    exact hlist ih (Value.WellFormed.tuple_iff.mp hw) x hx
  case mutBorrow =>
    intro α gp gc ihp ihc hw x hx
    rw [Value.WellFormed.mutBorrow_iff] at hw
    simp only [Value.substDecl, Value.tyvars, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact hsub (by simp [Value.tyvars]) (ihp hw.2.1) x hx
    · exact hsub (by simp [Value.tyvars]) (ihc hw.2.2) x hx
  case shrBorrow =>
    intro α g ih hw x hx
    simp only [Value.substDecl, Value.tyvars] at hx
    exact hsub (by simp [Value.tyvars]) (ih (Value.WellFormed.shrBorrow_iff.mp hw)) x hx
  case mutLoan =>
    intro α g ih hw x hx
    simp only [Value.substDecl, Value.tyvars] at hx
    exact hsub (by simp [Value.tyvars]) (ih (Value.WellFormed.mutLoan_iff.mp hw)) x hx
  case shrLoan =>
    intro α g ih hw x hx
    simp only [Value.substDecl, Value.tyvars] at hx
    exact hsub (by simp [Value.tyvars]) (ih (Value.WellFormed.shrLoan_iff.mp hw)) x hx
  case resLoan =>
    intro α gp gc β gf ihp ihc ihf hw x hx
    rw [Value.WellFormed.resLoan_iff] at hw
    simp only [Value.substDecl, Value.tyvars, Finset.mem_union] at hx
    rcases hx with (hx | hx) | hx
    · exact hsub (fun y hy => by simp [Value.tyvars, hy]) (ihp hw.2.2.1) x hx
    · exact hsub (fun y hy => by simp [Value.tyvars, hy]) (ihc hw.2.2.2.1) x hx
    · exact hsub (fun y hy => by simp [Value.tyvars, hy]) (ihf hw.2.2.2.2) x hx
  case resBorrow =>
    intro α gp β gf ihp ihf hw x hx
    rw [Value.WellFormed.resBorrow_iff] at hw
    simp only [Value.substDecl, Value.tyvars, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact hsub (by simp [Value.tyvars]) (ihp hw.2.1) x hx
    · exact hsub (by simp [Value.tyvars]) (ihf hw.2.2) x hx
  case box =>
    intro g ih hw x hx
    simp only [Value.substDecl, Value.tyvars] at hx
    exact hsub (by simp [Value.tyvars]) (ih (Value.WellFormed.box_iff.mp hw)) x hx
  case adt =>
    intro U cs gs ih hw x hx
    simp only [Value.substDecl, Value.tyvars] at hx ⊢
    exact hlist ih (Value.WellFormed.adt_iff.mp hw).2 x hx
  case cons =>
    intro U n ts gs _ ih hw x hx
    simp only [Value.substDecl, Value.tyvars] at hx ⊢
    exact hlist ih (Value.WellFormed.cons_iff.mp hw).2.2 x hx
  case bot => intro _ _ _ x hx; simp [Value.substDecl, Value.tyvars] at hx
  case fnPtr =>
    intro gs g ihs ih hw x hx
    rw [Value.WellFormed.fnPtr_iff] at hw
    simp only [Value.substDecl, Value.tyvars, Finset.mem_union] at hx
    rcases hx with hx | hx
    · obtain ⟨j, hj, hn, hx⟩ := hlist ihs hw.1 x hx
      exact ⟨j, hj, by simp only [Value.tyvars, Finset.mem_union]; exact .inl hn, hx⟩
    · exact hsub Value.tyvars_fnPtr_out_sub (ih hw.2) x hx
  case symbolic => intro _ _ _ x hx; simp [Value.substDecl, Value.tyvars] at hx
  case ifThenElse =>
    intro s g₀ g₁ ih₀ ih₁ hw x hx
    rw [Value.WellFormed.ifThenElse_iff] at hw
    simp only [Value.substDecl, Value.tyvars, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact hsub (by simp [Value.tyvars]) (ih₀ hw.2.1) x hx
    · exact hsub (by simp [Value.tyvars]) (ih₁ hw.2.2) x hx

/-- The `fn_vars` of an instantiated declared type that satisfies the
    well-formed callability condition of its declaration are `fn_vars` of the
    ADT itself. -/
theorem Value.fnVars_substDecl {D : DeclCtx} {U : String} {U_d : TypeDecl}
    (hd : D.HasTypeDecl U U_d) {βs : List (Option Lifetime)} {υs : List Value}
    (hlen : U_d.typeVars.length ≤ υs.length) :
    ∀ g : Value, g.WellFormed D U_d.boundTyVarCtx →
      (∀ j (hj : j < U_d.typeVars.length),
        (U_d.typeVars[j]).name ∈ g.fnVars D → U_d.callableClause j = true) →
      (g.substDecl U_d βs υs).fnVars D ⊆ (Value.adt U βs υs).fnVars D := by
  have hvarFn : ∀ j (hj : j < U_d.typeVars.length),
      (υs[j]'(by omega)).fnVars D ⊆ (Value.adt U βs υs).fnVars D := by
    intro j hj
    cases hc : U_d.callableClause j with
    | true =>
        exact (Value.fnVars_sub_tyvars _).trans
          (Value.tyvars_sub_fnVars_adt hd (show j < υs.length by omega) hc)
    | false => exact Value.fnVars_sub_fnVars_adt hd (show j < υs.length by omega) hc
  have hvarTy : ∀ j (hj : j < U_d.typeVars.length), U_d.callableClause j = true →
      (υs[j]'(by omega)).tyvars ⊆ (Value.adt U βs υs).fnVars D :=
    fun j hj hc => Value.tyvars_sub_fnVars_adt hd (show j < υs.length by omega) hc
  have hviaTy : ∀ g : Value, g.WellFormed D U_d.boundTyVarCtx →
      (∀ j (hj : j < U_d.typeVars.length),
        (U_d.typeVars[j]).name ∈ g.tyvars → U_d.callableClause j = true) →
      (g.substDecl U_d βs υs).tyvars ⊆ (Value.adt U βs υs).fnVars D := by
    intro g hw hc x hx
    obtain ⟨j, hj, hn, hx⟩ := Value.tyvars_substDecl (βs := βs) hlen g hw x hx
    exact hvarTy j hj (hc j hj hn) hx
  have hlist : ∀ {gs : List Value},
      (∀ g ∈ gs, g.WellFormed D U_d.boundTyVarCtx →
        (∀ j (hj : j < U_d.typeVars.length),
          (U_d.typeVars[j]).name ∈ g.fnVars D → U_d.callableClause j = true) →
        (g.substDecl U_d βs υs).fnVars D ⊆ (Value.adt U βs υs).fnVars D) →
      (∀ g ∈ gs, g.WellFormed D U_d.boundTyVarCtx) →
      (∀ j (hj : j < U_d.typeVars.length),
        (U_d.typeVars[j]).name ∈ Values.fnVars D gs → U_d.callableClause j = true) →
      Values.fnVars D (gs.map (Value.substDecl U_d βs υs)) ⊆
        (Value.adt U βs υs).fnVars D := by
    intro gs ih hw hc x hx
    obtain ⟨τ, hτ, hx⟩ := Values.mem_fnVars hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hτ
    exact ih g hg (hw g hg) (fun j hj hm => hc j hj (Values.fnVars_sub hg hm)) hx
  have hsub : ∀ {g g' : Value}, g.fnVars D ⊆ g'.fnVars D →
      (∀ j (hj : j < U_d.typeVars.length),
        (U_d.typeVars[j]).name ∈ g'.fnVars D → U_d.callableClause j = true) →
      ∀ j (hj : j < U_d.typeVars.length),
        (U_d.typeVars[j]).name ∈ g.fnVars D → U_d.callableClause j = true :=
    fun hgg' hc j hj hm => hc j hj (hgg' hm)
  refine Value.induct ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intro _ _ _ x hx; simp [Value.substDecl, Value.fnVars] at hx
  case var =>
    intro a hw _ x hx
    obtain ⟨j, hj, _, he⟩ := TypeDecl.tyArg_of_bound (υs := υs) hlen hw
    simp only [Value.substDecl, he] at hx
    exact hvarFn j hj hx
  case tuple =>
    intro gs ih hw hc
    simp only [Value.substDecl, Value.fnVars]
    exact hlist ih (Value.WellFormed.tuple_iff.mp hw) hc
  case mutBorrow =>
    intro α gp gc ihp ihc hw hc
    rw [Value.WellFormed.mutBorrow_iff] at hw
    simp only [Value.substDecl, Value.fnVars]
    exact Finset.union_subset
      (ihp hw.2.1 (hsub Finset.subset_union_left hc))
      (ihc hw.2.2 (hsub Finset.subset_union_right hc))
  case shrBorrow =>
    intro α g ih hw hc
    simp only [Value.substDecl, Value.fnVars]
    exact ih (Value.WellFormed.shrBorrow_iff.mp hw) hc
  case mutLoan =>
    intro α g ih hw hc
    simp only [Value.substDecl, Value.fnVars]
    exact ih (Value.WellFormed.mutLoan_iff.mp hw) hc
  case shrLoan =>
    intro α g ih hw hc
    simp only [Value.substDecl, Value.fnVars]
    exact ih (Value.WellFormed.shrLoan_iff.mp hw) hc
  case resLoan =>
    intro α gp gc β gf ihp ihc ihf hw hc
    rw [Value.WellFormed.resLoan_iff] at hw
    simp only [Value.substDecl, Value.fnVars]
    refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
    · exact ihp hw.2.2.1 (hsub (fun y hy => by simp [Value.fnVars, hy]) hc)
    · exact ihc hw.2.2.2.1 (hsub (fun y hy => by simp [Value.fnVars, hy]) hc)
    · exact ihf hw.2.2.2.2 (hsub (fun y hy => by simp [Value.fnVars, hy]) hc)
  case resBorrow =>
    intro α gp β gf ihp ihf hw hc
    rw [Value.WellFormed.resBorrow_iff] at hw
    simp only [Value.substDecl, Value.fnVars]
    exact Finset.union_subset
      (ihp hw.2.1 (hsub Finset.subset_union_left hc))
      (ihf hw.2.2 (hsub Finset.subset_union_right hc))
  case box =>
    intro g ih hw hc
    simp only [Value.substDecl, Value.fnVars]
    exact ih (Value.WellFormed.box_iff.mp hw) hc
  case adt =>
    intro V cs hs ih hw hc x hx
    have hws := (Value.WellFormed.adt_iff.mp hw).2
    simp only [Value.substDecl, Value.fnVars] at hx
    obtain ⟨k, hk, hx⟩ := Values.mem_fnVarsAdt hx
    have hk' : k < hs.length := by simpa using hk
    have hC : ((((D.types V).map TypeDecl.callable).getD
          ((hs.map (Value.substDecl U_d βs υs)).map fun _ => true))[k]?).getD false =
        ((((D.types V).map TypeDecl.callable).getD (hs.map fun _ => true))[k]?).getD false := by
      cases D.types V with
      | none => simp [hk']
      | some V_d => rfl
    have hfn := Values.fnVarsAdt_sub (D := D)
      (C := ((D.types V).map TypeDecl.callable).getD (hs.map fun _ => true)) hk'
    simp only [List.getElem_map] at hx
    rcases hx with ⟨hct, hx⟩ | ⟨hcf, hx⟩
    · rw [hC] at hct
      rw [if_pos hct] at hfn
      exact hviaTy hs[k] (hws _ (List.getElem_mem hk'))
        (fun j hj hm => hc j hj (by simp only [Value.fnVars]; exact hfn hm)) hx
    · rw [hC] at hcf
      rw [if_neg (by rw [hcf]; exact Bool.false_ne_true)] at hfn
      exact ih hs[k] (List.getElem_mem hk') (hws _ (List.getElem_mem hk'))
        (fun j hj hm => hc j hj (by simp only [Value.fnVars]; exact hfn hm)) hx
  case cons =>
    intro V n ts gs _ ih hw hc
    simp only [Value.substDecl, Value.fnVars]
    exact hlist ih (Value.WellFormed.cons_iff.mp hw).2.2 hc
  case bot => intro _ _ _ _ x hx; simp [Value.substDecl, Value.fnVars] at hx
  case fnPtr =>
    intro gs g _ _ hw hc
    have hfn : (Value.fnPtr gs g).fnVars D = (Value.fnPtr gs g).tyvars := by
      simp only [Value.fnVars]
    have hfn' : ((Value.fnPtr gs g).substDecl U_d βs υs).fnVars D =
        ((Value.fnPtr gs g).substDecl U_d βs υs).tyvars := by
      simp only [Value.substDecl, Value.fnVars]
    rw [hfn']
    exact hviaTy _ hw (fun j hj hm => hc j hj (hfn ▸ hm))
  case symbolic => intro _ _ _ _ x hx; simp [Value.substDecl, Value.fnVars] at hx
  case ifThenElse =>
    intro s g₀ g₁ ih₀ ih₁ hw hc
    rw [Value.WellFormed.ifThenElse_iff] at hw
    simp only [Value.substDecl, Value.fnVars]
    exact Finset.union_subset
      (ih₀ hw.2.1 (hsub Finset.subset_union_left hc))
      (ih₁ hw.2.2 (hsub Finset.subset_union_right hc))

end BorrowCheck.BC

end
