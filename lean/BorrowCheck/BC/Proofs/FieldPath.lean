module

public import BorrowCheck.BC.Proofs.EndableFolded
public import BorrowCheck.BC.Proofs.SubtypeInvNodes

@[expose] public section

/-! # Instantiated field types along the recursion of `Forgettable` (proof lemmas, round 29)

`reports/bc3-w2-r29.md`. The path-following twins, through loan contents (`Value.ForgetAt`), of
`Value.StructAt.substDecl_inv` and `Value.Endable.structAt_dead`, and the dead headers of an
instantiated field type of a **non-pending** endable ADT type, read through loan contents. No BC
rule is changed. -/

namespace BorrowCheck.BC

/-- `f.substDecl` is a box: `f` is a type variable, or a box of a declared type. -/
private theorem substDecl_eq_box {T_d : TypeDecl} {L : List (Option LftVar)} {τs : List Value}
    {f τ : Value} (hv : ∀ a, f ≠ .var a) (h : f.substDecl T_d L τs = .box τ) :
    ∃ g, f = .box g ∧ g.substDecl T_d L τs = τ := by
  cases f with
  | box g =>
      simp only [Value.substDecl, Value.box.injEq] at h
      exact ⟨g, rfl, h⟩
  | var a => exact absurd rfl (hv a)
  | _ => simp [Value.substDecl] at h

private theorem substDecl_eq_tuple {T_d : TypeDecl} {L : List (Option LftVar)}
    {τs : List Value} {f : Value} {us : List Value} (hv : ∀ a, f ≠ .var a)
    (h : f.substDecl T_d L τs = .tuple us) :
    ∃ gs, f = .tuple gs ∧ gs.map (Value.substDecl T_d L τs) = us := by
  cases f with
  | tuple gs =>
      simp only [Value.substDecl, Value.tuple.injEq] at h
      exact ⟨gs, rfl, h⟩
  | var a => exact absurd rfl (hv a)
  | _ => simp [Value.substDecl] at h

private theorem substDecl_eq_cons {T_d : TypeDecl} {L : List (Option LftVar)}
    {τs : List Value} {f : Value} {T : String} {n : Nat} {ts us : List Value}
    (hv : ∀ a, f ≠ .var a) (h : f.substDecl T_d L τs = .cons T n ts us) :
    ∃ gs ws, f = .cons T n gs ws ∧ ws.map (Value.substDecl T_d L τs) = us := by
  cases f with
  | cons U m gs ws =>
      simp only [Value.substDecl, Value.cons.injEq] at h
      obtain ⟨rfl, rfl, -, h⟩ := h
      exact ⟨gs, ws, rfl, h⟩
  | var a => exact absurd rfl (hv a)
  | _ => simp [Value.substDecl] at h

private theorem substDecl_eq_mutBorrow {T_d : TypeDecl} {L : List (Option LftVar)}
    {τs : List Value} {f : Value} {β : Option LftVar} {p c : Value} (hv : ∀ a, f ≠ .var a)
    (h : f.substDecl T_d L τs = .mutBorrow β p c) :
    ∃ β_d p_d c_d, f = .mutBorrow β_d p_d c_d ∧ c_d.substDecl T_d L τs = c := by
  cases f with
  | mutBorrow β_d p_d c_d =>
      simp only [Value.substDecl, Value.mutBorrow.injEq] at h
      exact ⟨β_d, p_d, c_d, rfl, h.2.2⟩
  | var a => exact absurd rfl (hv a)
  | _ => simp [Value.substDecl] at h

private theorem substDecl_eq_mutLoan {T_d : TypeDecl} {L : List (Option LftVar)}
    {τs : List Value} {f : Value} {β : Option LftVar} {t : Value} (hv : ∀ a, f ≠ .var a)
    (h : f.substDecl T_d L τs = .mutLoan β t) :
    ∃ β_d t_d, f = .mutLoan β_d t_d ∧ t_d.substDecl T_d L τs = t := by
  cases f with
  | mutLoan β_d t_d =>
      simp only [Value.substDecl, Value.mutLoan.injEq] at h
      exact ⟨β_d, t_d, rfl, h.2⟩
  | var a => exact absurd rfl (hv a)
  | _ => simp [Value.substDecl] at h

private theorem substDecl_eq_shrLoan {T_d : TypeDecl} {L : List (Option LftVar)}
    {τs : List Value} {f : Value} {β : Option LftVar} {t : Value} (hv : ∀ a, f ≠ .var a)
    (h : f.substDecl T_d L τs = .shrLoan β t) :
    ∃ β_d t_d, f = .shrLoan β_d t_d ∧ t_d.substDecl T_d L τs = t := by
  cases f with
  | shrLoan β_d t_d =>
      simp only [Value.substDecl, Value.shrLoan.injEq] at h
      exact ⟨β_d, t_d, rfl, h.2⟩
  | var a => exact absurd rfl (hv a)
  | _ => simp [Value.substDecl] at h

/-- **The `ForgetAt` twin of `Value.StructAt.substDecl_inv`**: a node of an instantiated declared
    type reached through structural steps and loan contents is reached in a type argument (the
    declared type reaches a type variable `a` first), or is the instantiation of a node of the
    declared type that is no type variable. -/
theorem Value.ForgetAt.substDecl_inv {T_d : TypeDecl} {L : List (Option LftVar)}
    {τs : List Value} :
    ∀ {u m : Value}, Value.ForgetAt u m → ∀ {f : Value}, u = f.substDecl T_d L τs →
      (∃ a, Value.ForgetAt f (.var a) ∧ Value.ForgetAt ((T_d.tyArg τs a).getD (.var a)) m) ∨
      (∃ m_d, Value.ForgetAt f m_d ∧ (∀ a, m_d ≠ .var a) ∧ m = m_d.substDecl T_d L τs) := by
  intro u m h
  induction h with
  | nil =>
      intro f hu
      by_cases hv : ∃ a, f = .var a
      · obtain ⟨a, rfl⟩ := hv
        simp only [Value.substDecl] at hu
        exact .inl ⟨a, .nil, hu ▸ .nil⟩
      · exact .inr ⟨f, .nil, fun a ha => hv ⟨a, ha⟩, hu⟩
  | @box τ m' h' ih =>
      intro f hu
      by_cases hv : ∃ a, f = .var a
      · obtain ⟨a, rfl⟩ := hv
        simp only [Value.substDecl] at hu
        exact .inl ⟨a, .nil, hu ▸ .box h'⟩
      obtain ⟨g, rfl, hg⟩ := substDecl_eq_box (fun a ha => hv ⟨a, ha⟩) hu.symm
      rcases ih hg.symm with ⟨a, h₁, h₂⟩ | ⟨m_d, h₁, hv', hm⟩
      · exact .inl ⟨a, .box h₁, h₂⟩
      · exact .inr ⟨m_d, .box h₁, hv', hm⟩
  | @tuple us τ m' hmem h' ih =>
      intro f hu
      by_cases hv : ∃ a, f = .var a
      · obtain ⟨a, rfl⟩ := hv
        simp only [Value.substDecl] at hu
        exact .inl ⟨a, .nil, hu ▸ .tuple hmem h'⟩
      obtain ⟨gs, rfl, hg⟩ := substDecl_eq_tuple (fun a ha => hv ⟨a, ha⟩) hu.symm
      rw [← hg] at hmem
      obtain ⟨g, hgm, rfl⟩ := List.mem_map.mp hmem
      rcases ih rfl with ⟨a, h₁, h₂⟩ | ⟨m_d, h₁, hv', hm⟩
      · exact .inl ⟨a, .tuple hgm h₁, h₂⟩
      · exact .inr ⟨m_d, .tuple hgm h₁, hv', hm⟩
  | @cons T n ts us υ m' hmem h' ih =>
      intro f hu
      by_cases hv : ∃ a, f = .var a
      · obtain ⟨a, rfl⟩ := hv
        simp only [Value.substDecl] at hu
        exact .inl ⟨a, .nil, hu ▸ .cons hmem h'⟩
      obtain ⟨gs, ws, rfl, hg⟩ := substDecl_eq_cons (fun a ha => hv ⟨a, ha⟩) hu.symm
      rw [← hg] at hmem
      obtain ⟨g, hgm, rfl⟩ := List.mem_map.mp hmem
      rcases ih rfl with ⟨a, h₁, h₂⟩ | ⟨m_d, h₁, hv', hm⟩
      · exact .inl ⟨a, .cons hgm h₁, h₂⟩
      · exact .inr ⟨m_d, .cons hgm h₁, hv', hm⟩
  | @mutBorrow β p c m' h' ih =>
      intro f hu
      by_cases hv : ∃ a, f = .var a
      · obtain ⟨a, rfl⟩ := hv
        simp only [Value.substDecl] at hu
        exact .inl ⟨a, .nil, hu ▸ .mutBorrow h'⟩
      obtain ⟨β_d, p_d, c_d, rfl, hg⟩ := substDecl_eq_mutBorrow (fun a ha => hv ⟨a, ha⟩) hu.symm
      rcases ih hg.symm with ⟨a, h₁, h₂⟩ | ⟨m_d, h₁, hv', hm⟩
      · exact .inl ⟨a, .mutBorrow h₁, h₂⟩
      · exact .inr ⟨m_d, .mutBorrow h₁, hv', hm⟩
  | @mutLoan β t m' h' ih =>
      intro f hu
      by_cases hv : ∃ a, f = .var a
      · obtain ⟨a, rfl⟩ := hv
        simp only [Value.substDecl] at hu
        exact .inl ⟨a, .nil, hu ▸ .mutLoan h'⟩
      obtain ⟨β_d, t_d, rfl, hg⟩ := substDecl_eq_mutLoan (fun a ha => hv ⟨a, ha⟩) hu.symm
      rcases ih hg.symm with ⟨a, h₁, h₂⟩ | ⟨m_d, h₁, hv', hm⟩
      · exact .inl ⟨a, .mutLoan h₁, h₂⟩
      · exact .inr ⟨m_d, .mutLoan h₁, hv', hm⟩
  | @shrLoan β t m' h' ih =>
      intro f hu
      by_cases hv : ∃ a, f = .var a
      · obtain ⟨a, rfl⟩ := hv
        simp only [Value.substDecl] at hu
        exact .inl ⟨a, .nil, hu ▸ .shrLoan h'⟩
      obtain ⟨β_d, t_d, rfl, hg⟩ := substDecl_eq_shrLoan (fun a ha => hv ⟨a, ha⟩) hu.symm
      rcases ih hg.symm with ⟨a, h₁, h₂⟩ | ⟨m_d, h₁, hv', hm⟩
      · exact .inl ⟨a, .shrLoan h₁, h₂⟩
      · exact .inr ⟨m_d, .shrLoan h₁, hv', hm⟩

/-- **The `ForgetAt` twin of `Value.Endable.structAt_dead`**: endability reaches a dead mutable
    borrow through structural steps and loan contents (Endable-MutableLoan, -SharedLoan recurse
    into the content), and Endable-MutableBorrow's dead clause gives `C ≤ P`. -/
theorem Value.Endable.forgetAt_dead {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ {τ m}, Value.ForgetAt τ m → ∀ {β : Option Lifetime} {P C : Value},
      m = .mutBorrow (LftVar.ofOpt β) P C → τ.Endable D Δ Γ → LftDead Γ β →
      Subtype D Δ Γ ∅ C P := by
  intro τ m h
  induction h with
  | nil =>
      intro β P C hm hend hβ
      subst hm
      exact (Value.Endable_mutBorrow.mp hend).1 hβ
  | box _ ih =>
      intro β P C hm hend hβ
      exact ih hm (Value.Endable_box.mp hend) hβ
  | tuple hmem _ ih =>
      intro β P C hm hend hβ
      exact ih hm (Value.Endable_tuple.mp hend _ hmem) hβ
  | cons hmem _ ih =>
      intro β P C hm hend hβ
      exact ih hm (Value.Endable_cons.mp hend _ hmem) hβ
  | mutBorrow _ ih =>
      intro β P C hm hend hβ
      cases hend with
      | mutBorrow heq _ hc =>
          injection heq with _ _ h3
          subst h3
          exact ih hm hc hβ
      | _ => cases ‹_ = _›
  | mutLoan _ ih =>
      intro β P C hm hend hβ
      exact ih hm (SubtypeInvNodes.endable_mutLoan_inner hend) hβ
  | shrLoan _ ih =>
      intro β P C hm hend hβ
      exact ih hm (SubtypeInvNodes.endable_shrLoan_inner hend) hβ

/-- A node reached through structural steps and loan contents names only lifetimes of its
    source. -/
theorem Value.ForgetAt.lifetimes_subset : ∀ {τ m : Value}, Value.ForgetAt τ m →
    m.lifetimes ⊆ τ.lifetimes := by
  intro τ m h
  induction h with
  | nil => exact Finset.Subset.refl _
  | box _ ih => simpa only [Value.lifetimes] using ih
  | @tuple τs τ u hmem _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Value.lifetimes]
      exact (Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨τ, hmem, hx⟩)
  | @cons T n τs υs υ u hmem _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Value.lifetimes]
      exact (Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨υ, hmem, hx⟩)
  | mutBorrow _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Value.lifetimes, Finset.mem_union]
      exact .inr hx
  | mutLoan _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Value.lifetimes, Finset.mem_union]
      exact .inr hx
  | shrLoan _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Value.lifetimes, Finset.mem_union]
      exact .inr hx

/-- The `ForgetAt` twin of the declared-region facts: a declared type with no empty lifetime
    reaches, through structural steps and loan contents, a mutable-borrow type whose region is
    nonempty, and a free region is a lifetime of the declared type. -/
theorem Value.ForgetAt.mutBorrow_lft {β_d : Option LftVar} {p c : Value} :
    ∀ {f m : Value}, Value.ForgetAt f m → m = .mutBorrow β_d p c → f.noEmptyLifetime →
      β_d ≠ none ∧ ∀ a, β_d = some (.free a) → a ∈ f.allLifetimes := by
  intro f m h
  induction h with
  | nil =>
      intro hm hne
      subst hm
      simp only [Value.noEmptyLifetime] at hne
      refine ⟨hne.1, fun a ha => ?_⟩
      subst ha
      simp [Value.allLifetimes, LftVar.freeLifetimes, LftVar.toFree?]
  | box _ ih =>
      intro hm hne
      simp only [Value.noEmptyLifetime] at hne
      obtain ⟨h1, h2⟩ := ih hm hne
      exact ⟨h1, fun a ha => by simpa [Value.allLifetimes] using h2 a ha⟩
  | @tuple τs τ u hmem _ ih =>
      intro hm hne
      simp only [Value.noEmptyLifetime] at hne
      obtain ⟨h1, h2⟩ := ih hm (hne τ hmem)
      refine ⟨h1, fun a ha => ?_⟩
      simp only [Value.allLifetimes]
      exact (Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨τ, hmem, h2 a ha⟩)
  | @cons T n τs υs υ u hmem _ ih =>
      intro hm hne
      simp only [Value.noEmptyLifetime] at hne
      obtain ⟨h1, h2⟩ := ih hm (hne.2 υ hmem)
      refine ⟨h1, fun a ha => ?_⟩
      simp only [Value.allLifetimes, Finset.mem_union]
      exact .inr ((Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨υ, hmem, h2 a ha⟩))
  | mutBorrow _ ih =>
      intro hm hne
      simp only [Value.noEmptyLifetime] at hne
      obtain ⟨h1, h2⟩ := ih hm hne.2.2
      refine ⟨h1, fun a ha => ?_⟩
      simp only [Value.allLifetimes, Finset.mem_union]
      exact .inr (h2 a ha)
  | mutLoan _ ih =>
      intro hm hne
      simp only [Value.noEmptyLifetime] at hne
      obtain ⟨h1, h2⟩ := ih hm hne.2
      refine ⟨h1, fun a ha => ?_⟩
      simp only [Value.allLifetimes, Finset.mem_union]
      exact .inr (h2 a ha)
  | shrLoan _ ih =>
      intro hm hne
      simp only [Value.noEmptyLifetime] at hne
      obtain ⟨h1, h2⟩ := ih hm hne.2
      refine ⟨h1, fun a ha => ?_⟩
      simp only [Value.allLifetimes, Finset.mem_union]
      exact .inr (h2 a ha)

/-- **The dead headers of an instantiated field type of a non-pending endable ADT type, through
    loan contents** (round 29). Let `T<αs, τs>` be well formed and endable in `Γ` with no dead
    lifetime argument, and let the field type `k` of its constructor `n`, instantiated with
    existentials `γs` that are not dead, reach (`Value.ForgetAt`: structural steps and loan
    contents) a mutable-borrow type `&β mut (P | C)` with `β` dead. Then the node lies in a type
    argument `τs[j]` (a declared node has a region instantiated by a lifetime argument or an
    existential, neither dead), forget-selected (WfForgettable's descent), hence endable
    (Endable-Adt), so `C ≤ P`. -/
theorem Value.Endable.adt_fieldHeader_np {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)}
    {τs : List Value} {n : Nat} {γs : List (Option Lifetime)} {k : Nat} {τf : Value}
    {β : Option Lifetime} {P C : Value}
    (hwf : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ)
    (hend : (Value.adt T (αs.map LftVar.ofOpt) τs).Endable D Δ Γ)
    (hnp : ¬ AdtLftPending Γ αs) (hγ : ∀ g ∈ γs, ¬ LftDead Γ g)
    (hd : D.HasTypeDecl T T_d) (hγl : γs.length = (T_d.ctorExists n).length)
    (hτf : (T_d.fieldTypes n αs τs γs)[k]? = some τf)
    (hS : Value.ForgetAt τf (.mutBorrow (LftVar.ofOpt β) P C)) (hβ : LftDead Γ β) :
    Subtype D Δ Γ ∅ C P ∧ ∃ j, ∃ hj : j < τs.length,
      C.lifetimes ⊆ τs[j].lifetimes ∧ P.lifetimes ⊆ τs[j].lifetimes := by
  obtain ⟨T_d', hd', hcase⟩ := Value.Endable_adt.mp hend
  obtain rfl := hd.unique hd'
  rw [if_neg hnp] at hcase
  obtain ⟨⟨T_d'', hd'', hlenα, hlenτ⟩, -, -⟩ := Value.WellFormed.adt_iff.mp hwf
  obtain rfl := hd.unique hd''
  simp only [List.length_map] at hlenα
  have hcons := (hD.typeDecl hd).1
  have hτf' := hτf
  simp only [TypeDecl.fieldTypes, List.getElem?_map] at hτf'
  obtain ⟨f, hf, hfτ⟩ := Option.map_eq_some_iff.mp hτf'
  have hn : n < T_d.constructors.length := by
    by_contra hn
    simp [TypeDecl.ctor, List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
      Constructor.types] at hf
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor, List.getElem?_eq_getElem hn, Option.getD_some]
    exact List.getElem_mem hn
  have hfmem : f ∈ (T_d.ctor n).types := List.mem_of_getElem? hf
  have hfw : f.WellFormed D T_d.tyVarCtx := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hfmem
    exact (hD.wellFormedCtors hd).types hctor i hi
  rw [← hfτ] at hS
  rcases Value.ForgetAt.substDecl_inv hS rfl with ⟨a, hfa, hta⟩ | ⟨m_d, hfm, hv, hm⟩
  · have hdecl : Forgettable D T_d.tyVarCtx (T_d.ctorLftCtx n hcons) ∅ false f :=
      (hD.typeDecl hd).forgettable hn hfmem
    obtain ⟨Α', ins, hva⟩ := Forgettable.descend hD hfa hfw hdecl
    have hha := hva.forgetHead hD (hfa.wellFormed hfw)
    simp only [ForgetHead] at hha
    have hha' := hha
    simp only [TyVarForget, TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at hha'
    obtain ⟨j, hj, hvj, heq⟩ := hha'
    simp only [TyVarConstraint.mk.injEq, and_true] at heq
    have hjτ : j < τs.length := by omega
    have harg : (T_d.tyArg τs a).getD (.var a) = τs[j] := by
      subst heq
      rw [TypeDecl.tyArg_getElem hcons.typeVars_nodup hj, List.getElem?_eq_getElem hjτ,
        Option.getD_some]
    have hta' : Value.ForgetAt τs[j] (.mutBorrow (LftVar.ofOpt β) P C) := by
      rw [← harg]
      exact hta
    have hlts := hta'.lifetimes_subset
    have hsubs : C.lifetimes ⊆ τs[j].lifetimes ∧ P.lifetimes ⊆ τs[j].lifetimes := by
      refine ⟨fun x hx => hlts ?_, fun x hx => hlts ?_⟩
      · simp only [Value.lifetimes, Finset.mem_union]
        exact .inr hx
      · simp only [Value.lifetimes, Finset.mem_union]
        exact .inl (.inr hx)
    have hea := Value.Endable.tyArg hcons.typeVars_nodup hlenτ hcase hha
    exact ⟨Value.Endable.forgetAt_dead hta rfl hea hβ, j, hjτ, hsubs⟩
  · exfalso
    cases m_d with
    | mutBorrow β_d p c =>
        simp only [Value.substDecl, Value.mutBorrow.injEq] at hm
        obtain ⟨hβd, -, -⟩ := hm
        obtain ⟨hne, hfree⟩ := hfm.mutBorrow_lft rfl (hcons.2.2.1 _ hctor f hfmem)
        rcases β_d with _ | ⟨a | b⟩
        · exact hne rfl
        · have hall := (hcons.1 _ hctor f hfmem).1 (hfree a rfl)
          have hmemB : a ∈ (T_d.ctorBinders n).lifetimes.map LftBinder.name := by
            simp only [TypeDecl.ctorBinders, List.map_append, List.map_map, List.mem_append]
            rcases Finset.mem_union.mp hall with h | h
            · exact .inl (by simpa [TypeDecl.boundLifetimes] using h)
            · exact .inr (by simpa [TypeDecl.ctorExists, Function.comp_def] using h)
          obtain ⟨l, hl, hla⟩ := List.getElem_of_mem hmemB
          simp only [List.getElem_map] at hla
          have hl' : l < (T_d.ctorBinders n).lifetimes.length := by simpa using hl
          simp only [TypeDecl.substLftVar] at hβd
          rw [← hla, TypeDecl.lftArg_getElem (TypeDecl.ctorBinders_lifetimes_nodup hcons hn)
            hl'] at hβd
          have hlen : (T_d.ctorBinders n).lifetimes.length =
              T_d.lifetimes.length + (T_d.ctorExists n).length := by
            simp [TypeDecl.ctorBinders]
          by_cases hlp : l < T_d.lifetimes.length
          · have hlα : l < αs.length := by omega
            rw [List.getElem?_map, List.getElem?_append_left (by simpa using hlp),
              List.getElem?_mapIdx, List.getElem?_eq_getElem hlp] at hβd
            simp only [Option.map_some, Option.getD_some, List.getElem?_eq_getElem hlα,
              LftVar.ofOpt_inj] at hβd
            subst hβd
            exact hnp ⟨l, hlα, hβ⟩
          · have hj : l - T_d.lifetimes.length < γs.length := by omega
            rw [List.getElem?_map, List.getElem?_append_right (by simpa using Nat.le_of_not_lt hlp),
              List.length_mapIdx, List.getElem?_eq_getElem hj] at hβd
            simp only [Option.map_some, Option.getD_some, LftVar.ofOpt_inj] at hβd
            exact hγ _ (List.getElem_mem hj) (hβd ▸ hβ)
        · simp only [TypeDecl.substLftVar] at hβd
          cases β with
          | none => simp [LftVar.ofOpt] at hβd
          | some x => simp [LftVar.ofOpt] at hβd
    | var a => exact hv a rfl
    | _ => simp only [Value.substDecl, reduceCtorEq] at hm

end BorrowCheck.BC

end
