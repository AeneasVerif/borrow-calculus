module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyRenaming
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
import BorrowCheck.BC.Proofs.Path
public import BorrowCheck.BC.Proofs.HR.WellFormedVOps
import all BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem directReorg_frozen_eq {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Ξ Ξ' : BC.LftCtx} {Ω Ω' : BC.Env}
    (h : BC.DirectReorg D Δ Ξ Ω Ξ' Ω') : Ξ'.frozen = Ξ.frozen := by
  cases h with
  | freshSymbolic hf ha hw hΓ
  | addIfThenElseTrue hg ha hc hl hv hw hΓ
  | addIfThenElseFalse hg ha hc hl hv hw hΓ =>
      exact congrArg BC.LftCtx.frozen hΓ
  | subtype hΓ hs hv => exact congrArg BC.LftCtx.frozen hΓ
  | equiv hle hge hΩ =>
      ext α
      exact ⟨hge.2.1 α, hle.2.1 α⟩
  | freshLifetime hf hΓ hΩ => subst Ξ'; rfl
  | addConstraint ha hb hΓ hΩ => subst Ξ'; rfl
  | @collapseLifetimes ρ α β hm he hn hfixed hΓ hΩ =>
      subst Ξ'
      change Ξ.frozen.image ρ = Ξ.frozen
      calc
        _ = Ξ.frozen.image id := by
          apply Finset.image_congr
          intro γ hγ
          exact hfixed γ (fun he => hn (he ▸ hγ))
        _ = Ξ.frozen := by simp
  | substLifetimes hinj hfixed hΓ hΩ =>
      subst Ξ'
      calc
        _ = Ξ.frozen.image id := Finset.image_congr hfixed
        _ = Ξ.frozen := by simp
  | endLifetimes hgroup he hfinish hΓ =>
      subst Ξ'
      exact hgroup.killSet_frozen

private theorem forall₂_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {R : (String × BC.Value) → (String × BC.Value) → Prop}
    {xs ys : List (String × BC.Value)}
    (hmap : ∀ p q, R p q → p.2.WellFormedV D Δ → q.2.WellFormedV D Δ)
    (h : List.Forall₂ R xs ys) :
    (∀ p ∈ xs, p.2.WellFormedV D Δ) → ∀ q ∈ ys, q.2.WellFormedV D Δ := by
  induction h with
  | nil => intro hw q hq; simp at hq
  | @cons p q xs ys hp ht ih =>
      intro hw r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hmap p r hp (hw p (List.mem_cons_self ..))
      · exact ih (fun s hs => hw s (List.mem_cons_of_mem _ hs)) r hr

theorem envSubtype_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Ξ : BC.LftCtx} {Ω Ω' : BC.Env} (hD : D.WellFormed)
    (h : BC.EnvSubtype D Δ Ξ Ω Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) :
    ∀ q ∈ Ω'.bindings, q.2.WellFormedV D Δ :=
  forall₂_wellFormed (fun _ _ hs hw => (hs.2.wf_fwd hD hw.toWF).toV) h hw

/-- Reading a subvalue keeps the `callable` part of well-formedness: reads only descend
    into components. -/
theorem read_wellFormedCS {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {τ τ' : BC.Value} {Pi : BC.PathElems} (h : BC.Read τ Pi τ') :
    τ.WellFormedCS D Δ → τ'.WellFormedCS D Δ := by
  induction h with
  | base hp he => subst he; exact id
  | derefBox hv hp hs ih =>
      subst hv
      exact fun hw => ih (BC.Value.WellFormedCS.box_iff.mp hw)
  | derefMutBorrow hv hp hs ih =>
      subst hv
      exact fun hw => ih (BC.Value.WellFormedCS.mutBorrow_iff.mp hw).2
  | mutLoan hv hp hs ih =>
      subst hv
      exact fun hw => ih (BC.Value.WellFormedCS.mutLoan_iff.mp hw)
  | derefShrBorrow hv hp hs ih =>
      subst hv
      exact fun hw => ih (BC.Value.WellFormedCS.shrBorrow_iff.mp hw)
  | shrLoan hv hp hs ih =>
      subst hv
      exact fun hw => ih (BC.Value.WellFormedCS.shrLoan_iff.mp hw)
  | resLoan hv hp hs ih =>
      subst hv
      exact fun hw => ih (BC.Value.WellFormedCS.resLoan_iff.mp hw).2.1
  | fieldTuple hv hg hp hs ih =>
      subst hv
      exact fun hw => ih (BC.Value.WellFormedCS.tuple_iff.mp hw _ (List.mem_of_getElem? hg))
  | fieldCons hv hg hp hs ih =>
      subst hv
      exact fun hw => ih ((BC.Value.WellFormedCS.cons_iff.mp hw).2 _ (List.mem_of_getElem? hg))

/-- Writing a subvalue satisfying the `callable` part of well-formedness keeps it: writes
    only replace a component. -/
theorem write_wellFormedCS {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {τ τ_n out : BC.Value} {Pi : BC.PathElems} (h : BC.Write τ Pi τ_n out)
    (hn : τ_n.WellFormedCS D Δ) : τ.WellFormedCS D Δ → out.WellFormedCS D Δ := by
  induction h with
  | base hp ho => subst ho; exact fun _ => hn
  | derefBox hv hp ho hs ih =>
      subst hv; subst ho
      exact fun hw => BC.Value.WellFormedCS.box_iff.mpr (ih hn (BC.Value.WellFormedCS.box_iff.mp hw))
  | derefMutBorrow hv hp ho hs ih =>
      subst hv; subst ho
      intro hw
      have hw' := BC.Value.WellFormedCS.mutBorrow_iff.mp hw
      exact BC.Value.WellFormedCS.mutBorrow_iff.mpr ⟨hw'.1, ih hn hw'.2⟩
  | mutLoan hv hp ho hs ih =>
      subst hv; subst ho
      exact fun hw =>
        BC.Value.WellFormedCS.mutLoan_iff.mpr (ih hn (BC.Value.WellFormedCS.mutLoan_iff.mp hw))
  | derefShrBorrow hv hp ho hs ih =>
      subst hv; subst ho
      intro hw
      exact BC.Value.WellFormedCS.shrBorrow_iff.mpr
        (ih hn (BC.Value.WellFormedCS.shrBorrow_iff.mp hw))
  | shrLoan hv hp ho hs ih =>
      subst hv; subst ho
      exact fun hw =>
        BC.Value.WellFormedCS.shrLoan_iff.mpr (ih hn (BC.Value.WellFormedCS.shrLoan_iff.mp hw))
  | resLoan hv hp ho hs ih =>
      subst hv; subst ho
      intro hw
      have hw' := BC.Value.WellFormedCS.resLoan_iff.mp hw
      exact BC.Value.WellFormedCS.resLoan_iff.mpr ⟨hw'.1, ih hn hw'.2.1, hw'.2.2⟩
  | fieldTuple hv hg hp ho hs ih =>
      subst hv; subst ho
      intro hw
      have hw' := BC.Value.WellFormedCS.tuple_iff.mp hw
      refine BC.Value.WellFormedCS.tuple_iff.mpr fun υ hυ => ?_
      rcases List.mem_or_eq_of_mem_set hυ with hυ | rfl
      · exact hw' υ hυ
      · exact ih hn (hw' _ (List.mem_of_getElem? hg))
  | fieldCons hv hg hp ho hs ih =>
      subst hv; subst ho
      intro hw
      have hw' := BC.Value.WellFormedCS.cons_iff.mp hw
      refine BC.Value.WellFormedCS.cons_iff.mpr ⟨hw'.1, fun υ hυ => ?_⟩
      rcases List.mem_or_eq_of_mem_set hυ with hυ | rfl
      · exact hw'.2 υ hυ
      · exact ih hn (hw'.2 _ (List.mem_of_getElem? hg))

private theorem reorg_access_read {Γ : BC.LftCtx} {τ τ' : BC.Value}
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

private theorem reorg_set_compat {D : BC.DeclCtx} {τs : List BC.Value} {i : Nat}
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

/- BodyPathWellFormed is downstream of this module; only the lower-level
path argument needed by direct reorganization is established here. -/
private theorem reorg_write_compat {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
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
      have ht := BC.Read.tail_of_prefix (.derefBox rfl rfl (.base rfl rfl)) hr
      exact .box rfl rfl (ih ht (BC.Value.WellFormedL.box_iff.mp hw) hc)
  | derefMutBorrow hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      intro old hr hw hc
      have ht := BC.Read.tail_of_prefix (.derefMutBorrow rfl rfl (.base rfl rfl)) hr
      exact .mutBorrow rfl rfl (.refl rfl)
        (ih ht (BC.Value.WellFormedL.mutBorrow_iff.mp hw).2.2 hc)
  | derefShrBorrow hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      intro old hr hw hc
      have ht := BC.Read.tail_of_prefix (.derefShrBorrow rfl rfl (.base rfl rfl)) hr
      exact .shrBorrow rfl rfl (ih ht (BC.Value.WellFormedL.shrBorrow_iff.mp hw) hc)
  | mutLoan hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      intro old hr hw hc
      have ht := BC.Read.tail_of_prefix (.mutLoan rfl rfl (.base rfl rfl)) hr
      exact .mutLoan rfl ((ih ht (BC.Value.WellFormedL.mutLoan_iff.mp hw) hc).trans
        (BC.Compat.mutLoan rfl (.refl rfl)).symm)
  | shrLoan hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      intro old hr hw hc
      have ht := BC.Read.tail_of_prefix (.shrLoan rfl rfl (.base rfl rfl)) hr
      exact .shrLoan rfl ((ih ht (BC.Value.WellFormedL.shrLoan_iff.mp hw) hc).trans
        (BC.Compat.shrLoan rfl (.refl rfl)).symm)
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
      have hfields := BC.Value.WellFormedL.tuple_iff.mp hw
      have ht := BC.Read.tail_of_prefix (.fieldTuple rfl hg rfl (.base rfl rfl)) hr
      have hchild := ih ht (hfields _ (List.mem_of_getElem? hg)) hc
      exact .tuple rfl rfl List.length_set
        (fun j hj => reorg_set_compat hg hchild j (by simpa using hj))
  | fieldCons hv hg hp ho hs ih =>
      subst hv; subst hp; subst ho
      intro old hr hw hc
      have hfields := (BC.Value.WellFormedL.cons_iff.mp hw).2.2
      have ht := BC.Read.tail_of_prefix (.fieldCons rfl hg rfl (.base rfl rfl)) hr
      have hchild := ih ht (hfields _ (List.mem_of_getElem? hg)) hc
      exact (BC.Compat.cons_of_wellFormedL hw rfl (fun _ _ => .refl rfl)
        List.length_set.symm (fun j hj => (reorg_set_compat hg hchild j hj).symm)).symm

private theorem reorg_envWrite_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : BC.Env} {p : BC.Place} {k : BC.Capa}
    {π : BC.Path} {old new : BC.Value} (hD : D.WellFormed)
    (ha : BC.EnvAccess Γ Ω p k old π) (h : BC.EnvWrite Ω π new Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) (hc : BC.Compat D new old)
    (hn : old.WellFormedCS D Δ → new.WellFormedCS D Δ) :
    ∀ q ∈ Ω'.bindings, q.2.WellFormedV D Δ := by
  cases ha with
  | @base i τ Pi hf hl ha hπ =>
      subst π
      cases h with
      | @base root out hl' hwrite hΩ =>
          have he := Option.some.inj (hl'.symm.trans hl)
          subst root
          cases hg : Ω.bindings[i]? with
          | none => simp [BC.Env.lookup, hg] at hl
          | some q =>
              have hroot : q.2 = τ := by
                simpa only [BC.Env.lookup, hg, Option.map_some, Option.some.injEq] using hl
              have hwroot := hroot ▸ hw q (List.mem_of_getElem? hg)
              have hcomp := reorg_write_compat hwrite (reorg_access_read ha) hwroot.2.1 hc
              have hcl := (BC.Compat.closed_iff hD hcomp).mpr hwroot.1
              have hout : out.WellFormedV D Δ :=
                ⟨hcl, (BC.Compat.wellFormedL_iff hD hcomp hcl).mpr hwroot.2.1,
                  write_wellFormedCS hwrite
                    (hn (read_wellFormedCS (reorg_access_read ha) hwroot.2.2)) hwroot.2.2⟩
              subst Ω'
              simp only [BC.Env.update, hg]
              intro r hr
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
              by_cases he : i = j
              · simpa only [List.getElem_set, if_pos he] using hout
              · simp only [List.getElem_set, if_neg he]
                exact hw _ (List.getElem_mem (by simpa using hj))

theorem directReorg_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Ξ Ξ' : BC.LftCtx} {Ω Ω' : BC.Env} (hD : D.WellFormed)
    (h : BC.DirectReorg D Δ Ξ Ω Ξ' Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) :
    ∀ q ∈ Ω'.bindings, q.2.WellFormedV D Δ := by
  cases h with
  | freshSymbolic hf ha hwrite hΓ =>
      exact reorg_envWrite_wellFormed hD ha hwrite hw (.symbolic rfl (.refl rfl))
        (fun _ => by simp)
  | addIfThenElseTrue hg ha hc hl hv hwrite hΓ =>
      exact reorg_envWrite_wellFormed hD ha hwrite hw (.ifThenElse rfl (.refl rfl) hc.symm)
        (fun hold => BC.Value.WellFormedCS.ifThenElse_iff.mpr ⟨hold, hv.toCS⟩)
  | addIfThenElseFalse hg ha hc hl hv hwrite hΓ =>
      exact reorg_envWrite_wellFormed hD ha hwrite hw (.ifThenElse rfl hc.symm (.refl rfl))
        (fun hold => BC.Value.WellFormedCS.ifThenElse_iff.mpr ⟨hv.toCS, hold⟩)
  | subtype hΓ hs hv =>
      exact envSubtype_wellFormed hD hs hw
  | equiv hle hge hΩ => subst Ω'; exact hw
  | freshLifetime hf hΓ hΩ => subst Ω'; exact hw
  | addConstraint ha hb hΓ hΩ => subst Ω'; exact hw
  | collapseLifetimes hm he hn hfixed hΓ hΩ =>
      subst Ω'
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact ((hw p hp).toWF.substLifetimes _).toV
  | substLifetimes hinj hfixed hΓ hΩ =>
      subst Ω'
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact ((hw p hp).toWF.substLifetimes _).toV
  | endLifetimes hgroup he hfinish hΓ =>
      exact forall₂_wellFormed
        (fun _ _ hs hw => (hs.2.wf_fwd hD hw.toWF).toV)
        hfinish hw

end BorrowCheck.LLBCA.Call

end
