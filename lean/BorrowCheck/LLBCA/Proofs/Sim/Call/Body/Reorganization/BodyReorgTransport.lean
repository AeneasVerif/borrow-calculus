module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyRenaming
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
import BorrowCheck.BC.Proofs.Path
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
    (hmap : ∀ p q, R p q → p.2.WellFormed D Δ → q.2.WellFormed D Δ)
    (h : List.Forall₂ R xs ys) :
    (∀ p ∈ xs, p.2.WellFormed D Δ) → ∀ q ∈ ys, q.2.WellFormed D Δ := by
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
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ) :
    ∀ q ∈ Ω'.bindings, q.2.WellFormed D Δ :=
  forall₂_wellFormed (fun _ _ hs hw => (BC.Subtype.wellFormed_iff hD hs.2).mp hw) h hw

private theorem reorg_access_read {Γ : BC.LftCtx} {τ τ' : BC.Value}
    {P : List BC.Proj} {k : BC.Capa} {Pi : BC.PathElems}
    (h : BC.Access Γ τ P k τ' Pi) : BC.Read τ Pi τ' := by
  induction h with
  | base hp he hPi => exact .base hPi he
  | derefBox hv hp hPi hs ih => exact .derefBox hv hPi ih
  | derefMutBorrow hv hp hPi hk hs ih => exact .derefMutBorrow hv hPi ih
  | derefSharedBorrow hv hp hPi hk hs ih => exact .derefShrBorrow hv hPi ih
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
    ∀ {old : BC.Value}, BC.Read τ Pi old → τ.WellFormed D Δ →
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
      exact .box rfl rfl (ih ht (BC.Value.WellFormed.box_iff.mp hw) hc)
  | derefMutBorrow hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      intro old hr hw hc
      have ht := BC.Read.tail_of_prefix (.derefMutBorrow rfl rfl (.base rfl rfl)) hr
      exact .mutBorrow rfl rfl (.refl rfl)
        (ih ht (BC.Value.WellFormed.mutBorrow_iff.mp hw).2.2 hc)
  | derefShrBorrow hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      intro old hr hw hc
      have ht := BC.Read.tail_of_prefix (.derefShrBorrow rfl rfl (.base rfl rfl)) hr
      exact .shrBorrow rfl rfl (ih ht (BC.Value.WellFormed.shrBorrow_iff.mp hw) hc)
  | mutLoan hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      intro old hr hw hc
      have ht := BC.Read.tail_of_prefix (.mutLoan rfl rfl (.base rfl rfl)) hr
      exact .mutLoan rfl ((ih ht (BC.Value.WellFormed.mutLoan_iff.mp hw) hc).trans
        (BC.Compat.mutLoan rfl (.refl rfl)).symm)
  | shrLoan hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      intro old hr hw hc
      have ht := BC.Read.tail_of_prefix (.shrLoan rfl rfl (.base rfl rfl)) hr
      exact .shrLoan rfl ((ih ht (BC.Value.WellFormed.shrLoan_iff.mp hw) hc).trans
        (BC.Compat.shrLoan rfl (.refl rfl)).symm)
  | resLoan hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      intro old hr hw hc
      have hw := BC.Value.WellFormed.resLoan_iff.mp hw
      have ht := BC.Read.tail_of_prefix (.resLoan rfl rfl (.base rfl rfl)) hr
      have hchild := ih ht hw.2.2.2.1 hc
      have hcf := hw.1.symm.trans hw.2.1
      exact .resLoan rfl (hw.1.trans hchild.symm) (hchild.trans hcf)
        (hchild.trans (BC.Compat.resLoan rfl hw.1 hcf (.refl rfl)).symm)
  | fieldTuple hv hg hp ho hs ih =>
      subst hv; subst hp; subst ho
      intro old hr hw hc
      have hfields := BC.Value.WellFormed.tuple_iff.mp hw
      have ht := BC.Read.tail_of_prefix (.fieldTuple rfl hg rfl (.base rfl rfl)) hr
      have hchild := ih ht (hfields _ (List.mem_of_getElem? hg)) hc
      exact .tuple rfl rfl List.length_set
        (fun j hj => reorg_set_compat hg hchild j (by simpa using hj))
  | fieldCons hv hg hp ho hs ih =>
      subst hv; subst hp; subst ho
      intro old hr hw hc
      have hfields := (BC.Value.WellFormed.cons_iff.mp hw).2.2
      have ht := BC.Read.tail_of_prefix (.fieldCons rfl hg rfl (.base rfl rfl)) hr
      have hchild := ih ht (hfields _ (List.mem_of_getElem? hg)) hc
      exact (BC.Compat.cons_of_wellFormed hw rfl (fun _ _ => .refl rfl)
        List.length_set.symm (fun j hj => (reorg_set_compat hg hchild j hj).symm)).symm

private theorem reorg_envWrite_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : BC.Env} {p : BC.Place} {k : BC.Capa}
    {π : BC.Path} {old new : BC.Value} (hD : D.WellFormed)
    (ha : BC.EnvAccess Γ Ω p k old π) (h : BC.EnvWrite Ω π new Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ) (hc : BC.Compat D new old) :
    ∀ q ∈ Ω'.bindings, q.2.WellFormed D Δ := by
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
              have hout := (BC.Compat.wellFormed_iff hD
                (reorg_write_compat hwrite (reorg_access_read ha) hwroot hc)).mpr hwroot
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
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ) :
    ∀ q ∈ Ω'.bindings, q.2.WellFormed D Δ := by
  cases h with
  | freshSymbolic hf ha hwrite hΓ =>
      exact reorg_envWrite_wellFormed hD ha hwrite hw (.symbolic rfl (.refl rfl))
  | addIfThenElseTrue hg ha hc hl hv hwrite hΓ =>
      exact reorg_envWrite_wellFormed hD ha hwrite hw (.ifThenElse rfl (.refl rfl) hc.symm)
  | addIfThenElseFalse hg ha hc hl hv hwrite hΓ =>
      exact reorg_envWrite_wellFormed hD ha hwrite hw (.ifThenElse rfl hc.symm (.refl rfl))
  | subtype hΓ hs hv =>
      exact envSubtype_wellFormed hD hs hw
  | equiv hle hge hΩ => subst Ω'; exact hw
  | freshLifetime hf hΓ hΩ => subst Ω'; exact hw
  | addConstraint ha hb hΓ hΩ => subst Ω'; exact hw
  | collapseLifetimes hm he hn hfixed hΓ hΩ =>
      subst Ω'
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact BC.Value.WellFormed.renameLifetimes _ (hw p hp)
  | substLifetimes hinj hfixed hΓ hΩ =>
      subst Ω'
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact BC.Value.WellFormed.renameLifetimes _ (hw p hp)
  | endLifetimes hgroup he hfinish hΓ =>
      exact forall₂_wellFormed
        (fun _ _ hs hw => (BC.Value.EndLifetimes.wellFormed_compat hD hs.2).1.mp hw)
        hfinish hw

/-- Transport the actual source closure, deriving every intermediate signature
and value premise from preservation rather than assuming them for the chain. -/
theorem callee_reorg_preserving_source {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Ξ Ξ' : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst}
    {αs : List Lifetime} {τs : List BC.Value} {Ω_r : Env} {Ω Ω' : BC.Env}
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d Γ αs τs Ω_r)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hl : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ Γ ∅ false τ)
    (hΩ : ∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx)
    (h : BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    BC.Reorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (liftContext Γ Ξ' σ.applyLft) (substEnv σ Ω') ∧
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ'.frozen) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormed D f_d.tyVarCtx) := by
  have key : ∀ {s t : BC.LftCtx × BC.Env},
      Relation.ReflTransGen (fun s t : BC.LftCtx × BC.Env =>
        BC.DirectReorg D f_d.tyVarCtx s.1 s.2 t.1 t.2) s t →
      (∀ α ∈ f_d.lifetimes, α ∈ s.1.frozen) →
      (∀ p ∈ s.2.bindings, p.2.WellFormed D f_d.tyVarCtx) →
      BC.Reorg D Δ (liftContext Γ s.1 σ.applyLft) (substEnv σ s.2)
        (liftContext Γ t.1 σ.applyLft) (substEnv σ t.2) ∧
        (∀ α ∈ f_d.lifetimes, α ∈ t.1.frozen) ∧
        (∀ p ∈ t.2.bindings, p.2.WellFormed D f_d.tyVarCtx) := by
    intro s t hr
    induction hr with
    | refl => intro hs hw; exact ⟨.refl, hs, hw⟩
    | @tail t u hpre hstep ih =>
        intro hs hw₀
        obtain ⟨hpre', hs', hw'⟩ := ih hs hw₀
        have hstep' := callee_directReorg hD hσlft hσty hfallback hfresh hs'
          hw hl heargs hf (fun p hp => (hw' p hp).arityOk) hstep
        refine ⟨hpre'.tail hstep', ?_, directReorg_wellFormed hD hstep hw'⟩
        intro α ha
        rw [directReorg_frozen_eq hstep]
        exact hs' α ha
  exact key h hsig hΩ

theorem callee_reorg {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Ξ Ξ' : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst}
    {αs : List Lifetime} {τs : List BC.Value} {Ω_r : Env} {Ω Ω' : BC.Env}
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d Γ αs τs Ω_r)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hl : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ Γ ∅ false τ)
    (hΩ : ∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx)
    (h : BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    BC.Reorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (liftContext Γ Ξ' σ.applyLft) (substEnv σ Ω') :=
  (callee_reorg_preserving_source hD hσlft hσty hfallback hfresh hsig hw hl heargs hf hΩ h).1

end BorrowCheck.LLBCA.Call

end
