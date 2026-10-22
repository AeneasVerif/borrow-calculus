module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Operations.BodyPath
public import BorrowCheck.BC.Proofs.Path
public import BorrowCheck.BC.Proofs.HR.WellFormedVOps
public import BorrowCheck.BC.Proofs.HR.LayoutRename

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem access_read {Γ : BC.LftCtx} {τ τ' : BC.Value}
    {P : List BC.Proj} {k : BC.Capa} {Pi : BC.PathElems}
    (h : BC.Access Γ τ P k τ' Pi) : BC.Read τ Pi τ' := by
  induction h with
  | base hp he hPi => exact .base hPi he
  | derefBox hv hp hPi hs ih => exact .derefBox hv hPi ih
  | derefMutBorrow hv hp hPi hk hs ih => exact .derefMutBorrow (α := some _) hv hPi ih
  | derefSharedBorrow hv hp hPi hk hs ih => exact .derefShrBorrow (α := some _) hv hPi ih
  | enterMutableLoan hv hd hp hPi hs ih => exact .mutLoan hv hPi ih
  | enterSharedLoan hv hk hp hPi hs ih => exact .shrLoan hv hPi ih
  | enterReservedLoan hv hl hk hp hPi hs ih => exact .resLoan hv hPi ih
  | fieldTuple hv hg hp hPi hs ih => exact .fieldTuple hv hg hPi ih
  | fieldCons hv hg hp hPi hs ih => exact .fieldCons hv hg hPi ih

theorem envAccess_read {Γ : BC.LftCtx} {Ω : BC.Env} {p : BC.Place}
    {k : BC.Capa} {τ : BC.Value} {π : BC.Path}
    (h : BC.EnvAccess Γ Ω p k τ π) : BC.EnvRead Ω π τ := by
  cases h with
  | base hf hl ha hπ =>
      subst π
      exact .base hl (access_read ha)

theorem read_wellFormedL {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {τ τ' : BC.Value} {Pi : BC.PathElems} (h : BC.Read τ Pi τ') :
    τ.WellFormedL D Δ → τ'.WellFormedL D Δ := by
  induction h with
  | base hp he => subst he; exact id
  | derefBox hv hp hs ih => subst hv; simpa only [BC.Value.WellFormedL] using ih
  | derefMutBorrow hv hp hs ih =>
      subst hv
      intro hw
      simp only [BC.Value.WellFormedL] at hw
      exact ih hw.2.2
  | derefShrBorrow hv hp hs ih => subst hv; simpa only [BC.Value.WellFormedL] using ih
  | mutLoan hv hp hs ih => subst hv; simpa only [BC.Value.WellFormedL] using ih
  | shrLoan hv hp hs ih => subst hv; simpa only [BC.Value.WellFormedL] using ih
  | resLoan hv hp hs ih =>
      subst hv
      intro hw
      exact ih (BC.Value.WellFormedL.resLoan_iff.mp hw).2.2.2.1
  | fieldTuple hv hg hp hs ih =>
      subst hv
      intro hw
      simp only [BC.Value.WellFormedL] at hw
      exact ih (hw _ (List.mem_of_getElem? hg))
  | fieldCons hv hg hp hs ih =>
      subst hv
      intro hw
      simp only [BC.Value.WellFormedL] at hw
      exact ih (hw.2.2 _ (List.mem_of_getElem? hg))

theorem read_lc {τ τ' : BC.Value} {Pi : BC.PathElems} (h : BC.Read τ Pi τ') :
    τ.ClosedIn [] → τ'.ClosedIn [] := by
  induction h with
  | base hp he => subst he; exact id
  | derefBox hv hp hs ih => subst hv; exact ih
  | derefMutBorrow hv hp hs ih => subst hv; exact fun hl => ih hl.2.2
  | derefShrBorrow hv hp hs ih => subst hv; exact fun hl => ih hl.2
  | mutLoan hv hp hs ih => subst hv; exact fun hl => ih hl.2
  | shrLoan hv hp hs ih => subst hv; exact fun hl => ih hl.2
  | resLoan hv hp hs ih => subst hv; exact fun hl => ih hl.2.2.1
  | fieldTuple hv hg hp hs ih =>
      subst hv
      exact fun hl => ih (BC.Values.LC_iff.mp hl _ (List.mem_of_getElem? hg))
  | fieldCons hv hg hp hs ih =>
      subst hv
      exact fun hl => ih (BC.Values.LC_iff.mp hl.2 _ (List.mem_of_getElem? hg))

theorem read_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {τ τ' : BC.Value} {Pi : BC.PathElems} (h : BC.Read τ Pi τ')
    (hw : τ.WellFormedV D Δ) : τ'.WellFormedV D Δ :=
  ⟨read_lc h hw.1, read_wellFormedL h hw.2.1, read_wellFormedCS h hw.2.2⟩

theorem lookup_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Ω : BC.Env} {i : Nat} {τ : BC.Value}
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) (h : Ω.lookup i = some τ) :
    τ.WellFormedV D Δ := by
  cases hg : Ω.bindings[i]? with
  | none => simp only [BC.Env.lookup, hg, Option.map_none, reduceCtorEq] at h
  | some p =>
      have he : p.2 = τ := by simpa only [BC.Env.lookup, hg, Option.map_some, Option.some.injEq] using h
      exact he ▸ hw p (List.mem_of_getElem? hg)

theorem envRead_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Ω : BC.Env} {π : BC.Path} {τ : BC.Value}
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) (h : BC.EnvRead Ω π τ) :
    τ.WellFormedV D Δ := by
  cases h with
  | base hl hr => exact read_wellFormed hr (lookup_wellFormed hw hl)

theorem envAccess_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω : BC.Env} {p : BC.Place} {k : BC.Capa} {τ : BC.Value} {π : BC.Path}
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) (h : BC.EnvAccess Γ Ω p k τ π) :
    τ.WellFormedV D Δ :=
  envRead_wellFormed hw (envAccess_read h)

theorem envAccess_wellFormedL {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω : BC.Env} {p : BC.Place} {k : BC.Capa} {τ : BC.Value} {π : BC.Path}
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedL D Δ) (h : BC.EnvAccess Γ Ω p k τ π) :
    τ.WellFormedL D Δ := by
  cases envAccess_read h with
  | @base τ₀ hl hr =>
      cases hg : Ω.bindings[π.pos]? with
      | none => simp only [BC.Env.lookup, hg, Option.map_none, reduceCtorEq] at hl
      | some q =>
          have he : q.2 = τ₀ := by
            simpa only [BC.Env.lookup, hg, Option.map_some, Option.some.injEq] using hl
          exact read_wellFormedL hr (he ▸ hw q (List.mem_of_getElem? hg))

theorem update_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Ω : BC.Env} {i : Nat} {τ : BC.Value}
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) (hτ : τ.WellFormedV D Δ) :
    ∀ p ∈ (Ω.update i τ).bindings, p.2.WellFormedV D Δ := by
  cases hg : Ω.bindings[i]? with
  | none => simpa only [BC.Env.update, hg] using hw
  | some p =>
      obtain ⟨x, υ⟩ := p
      simp only [BC.Env.update, hg]
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
      by_cases he : i = j
      · simpa only [List.getElem_set, if_pos he] using hτ
      · simp only [List.getElem_set, if_neg he]
        exact hw _ (List.getElem_mem (by simpa using hj))

private theorem set_compat {D : BC.DeclCtx} {τs : List BC.Value} {i : Nat}
    {τ τ' : BC.Value} (hg : τs[i]? = some τ) (hc : BC.Compat D τ' τ) :
    ∀ j (hj : j < τs.length),
      BC.Compat D ((τs.set i τ')[j]'(by simpa using hj)) τs[j] := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hg
  intro j hj
  by_cases hij : i = j
  · subst j
    simpa only [List.getElem_set, ite_true, he] using hc
  · simp only [List.getElem_set, if_neg hij]
    exact .refl rfl

private theorem cons_fields_compat {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {T : String} {n : Nat} {τs υs υs' : List BC.Value}
    (hw : (BC.Value.cons T n τs υs).WellFormedL D Δ)
    (hlen : υs'.length = υs.length)
    (hc : ∀ j (hj : j < υs'.length),
      BC.Compat D υs'[j] (υs[j]'(by omega))) :
    BC.Compat D (.cons T n τs υs') (.cons T n τs υs) := by
  obtain ⟨hargs, ⟨T_d, hd, hτ, hn, hf, hfields⟩, hwfields⟩ :=
    BC.Value.WellFormedL.cons_iff.mp hw
  have hold : BC.Compat D (.cons T n τs υs)
      (.adt T (List.replicate T_d.lifetimes.length none) τs) := by
    refine .consAdt rfl (by simp only [List.map_replicate, BC.LftVar.ofOpt_none]) hd (by simp) rfl (fun j hj => .refl rfl) hn rfl hf.symm ?_
    intro j hj
    exact (hfields j (by omega) hj).symm
  have hnew : BC.Compat D (.cons T n τs υs')
      (.adt T (List.replicate T_d.lifetimes.length none) τs) := by
    refine .consAdt rfl (by simp only [List.map_replicate, BC.LftVar.ofOpt_none]) hd (by simp) rfl (fun j hj => .refl rfl)
      hn rfl (hlen.trans hf.symm) ?_
    intro j hj
    exact .trans (hc j hj) (hfields j (by omega) (by omega)).symm
  exact .trans hnew hold.symm

/-- Compatibility at the actual written path preserves the enclosing layout.
In particular, raw Write alone is not treated as a well-formedness guarantee. -/
theorem write_compat {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {τ τ_n out : BC.Value} {Pi : BC.PathElems} (h : BC.Write τ Pi τ_n out) :
    ∀ {old : BC.Value}, BC.Read τ Pi old → τ.WellFormedL D Δ →
      BC.Compat D τ_n old → BC.Compat D out τ := by
  induction h with
  | base hp ho =>
      subst hp; subst ho
      intro old hr hw hc
      have he := BC.Read.eq_of_nil hr
      subst old
      exact hc
  | derefBox hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      intro old hr hw hc
      simp only [BC.Value.WellFormedL] at hw
      have ht := BC.Read.tail_of_prefix (.derefBox rfl rfl (.base rfl rfl)) hr
      exact .box rfl rfl (ih ht hw hc)
  | derefMutBorrow hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      intro old hr hw hc
      simp only [BC.Value.WellFormedL] at hw
      have ht := BC.Read.tail_of_prefix (.derefMutBorrow rfl rfl (.base rfl rfl)) hr
      exact .mutBorrow rfl rfl (.refl rfl) (ih ht hw.2.2 hc)
  | derefShrBorrow hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      intro old hr hw hc
      simp only [BC.Value.WellFormedL] at hw
      have ht := BC.Read.tail_of_prefix (.derefShrBorrow rfl rfl (.base rfl rfl)) hr
      exact .shrBorrow rfl rfl (ih ht hw hc)
  | mutLoan hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      intro old hr hw hc
      simp only [BC.Value.WellFormedL] at hw
      have ht := BC.Read.tail_of_prefix (.mutLoan rfl rfl (.base rfl rfl)) hr
      exact .mutLoan rfl (.trans (ih ht hw hc) (BC.Compat.mutLoan rfl (.refl rfl)).symm)
  | shrLoan hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      intro old hr hw hc
      simp only [BC.Value.WellFormedL] at hw
      have ht := BC.Read.tail_of_prefix (.shrLoan rfl rfl (.base rfl rfl)) hr
      exact .shrLoan rfl (.trans (ih ht hw hc) (BC.Compat.shrLoan rfl (.refl rfl)).symm)
  | resLoan hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      intro old hr hw hc
      have hw := BC.Value.WellFormedL.resLoan_iff.mp hw
      have ht := BC.Read.tail_of_prefix (.resLoan rfl rfl (.base rfl rfl)) hr
      have hchild := ih ht hw.2.2.2.1 hc
      have hcf := hw.1.symm.trans hw.2.1
      exact .resLoan rfl (hw.1.trans hchild.symm) (hchild.trans hcf)
        (hchild.trans (BC.Compat.resLoan rfl hw.1 hcf (.refl rfl)).symm)
  | fieldTuple hv hg hp ho hs ih =>
      subst hv; subst hp; subst ho
      intro old hr hw hc
      simp only [BC.Value.WellFormedL] at hw
      have ht := BC.Read.tail_of_prefix (.fieldTuple rfl hg rfl (.base rfl rfl)) hr
      have hchild := ih ht (hw _ (List.mem_of_getElem? hg)) hc
      refine .tuple rfl rfl List.length_set ?_
      intro j hj
      exact set_compat hg hchild j (by simpa using hj)
  | fieldCons hv hg hp ho hs ih =>
      subst hv; subst hp; subst ho
      intro old hr hw hc
      have hfields := (BC.Value.WellFormedL.cons_iff.mp hw).2.2
      have ht := BC.Read.tail_of_prefix (.fieldCons rfl hg rfl (.base rfl rfl)) hr
      have hchild := ih ht (hfields _ (List.mem_of_getElem? hg)) hc
      exact cons_fields_compat hw List.length_set
        (fun j hj => set_compat hg hchild j (by simpa using hj))

theorem write_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {τ τ_n out old : BC.Value} {Pi : BC.PathElems}
    (h : BC.Write τ Pi τ_n out) (hr : BC.Read τ Pi old)
    (hw : τ.WellFormedV D Δ) (hc : BC.Compat D τ_n old) (hn : τ_n.WellFormedCS D Δ) :
    out.WellFormedV D Δ :=
  have hcl := (BC.Compat.closed_iff hD (write_compat h hr hw.2.1 hc)).mpr hw.1
  ⟨hcl, ((write_compat h hr hw.2.1 hc).wellFormedL_iff hD hcl).mpr hw.2.1,
    write_wellFormedCS h hn hw.2.2⟩

/-- The constructor form written by Eval-MatchAdt satisfies the `callable` part of
    well-formedness when the matched ADT is well formed. -/
theorem cons_fieldTypes_wellFormedCS {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {T : String} {T_d : BC.TypeDecl} {αs : List (Option BC.Lifetime)} {τs : List BC.Value}
    {k : Nat} (hd : D.HasTypeDecl T T_d)
    (hw : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormedV D Δ) :
    (BC.Value.cons T k τs (T_d.fieldTypes k αs τs)).WellFormedCS D Δ := by
  refine BC.Value.WellFormedCS.cons_iff.mpr
    ⟨(BC.Value.WellFormedCS.adt_iff.mp hw.toCS).2, fun υ hυ => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hυ
  exact (BC.TypeDecl.fieldTypes_wellFormed (n := k) hD hd hw.toWF i hi).toCS

theorem envWrite_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {Ω Ω' : BC.Env} {π : BC.Path} {τ old : BC.Value}
    (h : BC.EnvWrite Ω π τ Ω') (hr : BC.EnvRead Ω π old)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) (hc : BC.Compat D τ old)
    (hn : τ.WellFormedCS D Δ) :
    ∀ q ∈ Ω'.bindings, q.2.WellFormedV D Δ := by
  cases h with
  | @base root out hl hs he =>
      cases hr with
      | @base root' hl' hr =>
          have heq : root' = root := Option.some.inj (hl'.symm.trans hl)
          subst root'
          subst Ω'
          exact update_wellFormed hw
            (write_wellFormed hD hs hr (lookup_wellFormed hw hl) hc hn)

end BorrowCheck.LLBCA.Call

end
