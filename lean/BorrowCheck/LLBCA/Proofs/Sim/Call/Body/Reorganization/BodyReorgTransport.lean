module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyRenaming
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
import BorrowCheck.BC.Proofs.Path
public import BorrowCheck.BC.Proofs.HR.WellFormedVOps
import all BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- A lifetime of `A`, which no constraint with distinct endpoints mentions, outlives
    only itself and the dead lifetimes. -/
private theorem lftLe_unconstrained {Γ : BC.LftCtx} {A : Finset BC.Lifetime}
    (hc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.shorter ∉ A ∧ c.longer ∉ A)
    {γ : BC.Lifetime} (hγ : γ ∈ A) {x : Option BC.Lifetime} (h : BC.LftLe Γ x (some γ)) :
    x = some γ ∨ BC.LftDead Γ x := by
  generalize hy : (some γ : Option BC.Lifetime) = y at h ⊢
  induction h with
  | refl he => exact .inl he
  | assum hmem =>
      rename_i α β
      injection hy with hγβ
      subst hγβ
      by_cases hαγ : α = γ
      · exact .inl (by rw [hαγ])
      · exact absurd hγ (hc _ hmem hαγ).2
  | trans h₁ h₂ ih₁ ih₂ =>
      rcases ih₂ hy with he | hd
      · subst he
        exact ih₁ hy
      · exact .inr (hd.leDead h₁)
  | deadLe hd => exact .inr hd

/-- Killing unconstrained, unfrozen lifetimes keeps the frozen set. -/
private theorem killSet_frozen_of_unconstrained {Γ : BC.LftCtx} {A : Finset BC.Lifetime}
    (hfr : A ∩ Γ.frozen = ∅)
    (hc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.shorter ∉ A ∧ c.longer ∉ A) :
    (Γ.kill A).frozen = Γ.frozen := by
  classical
  simp only [BC.LftCtx.kill]
  apply Finset.filter_true_of_mem
  rintro β hβ ⟨γ, hγ, hle⟩
  rcases lftLe_unconstrained hc hγ hle with h | h
  · injection h with hβγ
    subst hβγ
    have hmem : β ∈ A ∩ Γ.frozen := Finset.mem_inter.mpr ⟨hγ, hβ⟩
    rw [hfr] at hmem
    exact Finset.notMem_empty β hmem
  · cases h with
    | dead hdeq hn => cases hdeq; exact hn (Γ.frozenLive hβ)
    | emptyDead hdeq => cases hdeq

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
  | eliminateLifetime hfr _ hΓ _ _ =>
      subst Ξ'
      exact Finset.erase_eq_of_notMem hfr
  | substLifetimes hinj hfixed hΓ hΩ =>
      subst Ξ'
      calc
        _ = Ξ.frozen.image id := Finset.image_congr hfixed
        _ = Ξ.frozen := by simp
  | endLifetimes hgroup he hfinish hΓ =>
      subst Ξ'
      exact hgroup.killSet_frozen
  | fold _ _ _ hfr hc _ _ hΓ _ =>
      subst Ξ'
      exact killSet_frozen_of_unconstrained hfr hc
  | unfold _ _ _ _ hΓ _ =>
      subst Ξ'
      simp [BC.LftCtx.extend, BC.LftCtx.kill]
  | forgetMutBorrow _ _ _ _ _ _ _ _ _ _ _ hfr _ hc _ _ _ _ _ hΓ _ =>
      subst Ξ'
      exact killSet_frozen_of_unconstrained hfr hc

private theorem forall₂_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {R : (String × BC.Ty) → (String × BC.Ty) → Prop}
    {xs ys : List (String × BC.Ty)}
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
    (h : BC.Env.Subtype D Δ Ξ Ω Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) :
    ∀ q ∈ Ω'.bindings, q.2.WellFormedV D Δ :=
  forall₂_wellFormed (fun _ _ hs hw => (hs.2.wf_fwd hD hw.toWF).toV)
    (BC.Env.Subtype.iff_forall₂.mp h) hw

private theorem reorg_access_read {Γ : BC.LftCtx} {τ τ' : BC.Ty}
    {P : List BC.Proj} {k : BC.Capa} {Pi : BC.PathElems}
    (h : BC.Ty.PlaceProj Γ τ P k τ' Pi) : BC.Ty.Read τ Pi τ' := by
  induction h with
  | base hp he hPi => exact .emptyOld hPi he
  | derefBox hv hp hPi hs ih => exact .derefBox hv hPi ih
  | derefMutBorrow hv hp hPi hk hs ih => exact .mutBorrow (α := some _) hv hPi ih
  | derefShrBorrow hv hp hPi hk hs ih => exact .shrBorrow (α := some _) hv hPi ih
  | enterMutLoan hv hd hp hPi hs ih => exact .mutLoan hv hPi ih
  | enterShrLoan hv hk hp hPi hs ih => exact .shrLoan hv hPi ih
  | enterResLoan hv hl hk hp hPi hs ih => exact .resLoan hv hPi ih
  | fieldTuple hv hg hp hPi hs ih => exact .fieldTupleOld hv hg hPi ih
  | fieldCons hv hg hp hPi hs ih => exact .fieldConsOld hv hg hPi ih

private theorem reorg_set_compat {D : BC.DeclCtx} {τs : List BC.Ty} {i : Nat}
    {τ τ' : BC.Ty} (hg : τs[i]? = some τ) (hc : BC.Compat D τ' τ) :
    ∀ j (hj : j < τs.length),
      BC.Compat D ((τs.set i τ')[j]'(by simpa using hj)) τs[j] := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hg
  intro j hj
  by_cases hij : i = j
  · subst j
    simpa only [List.getElem_set, ite_true, he] using hc
  · simp only [List.getElem_set, if_neg hij]
    exact .refl

/- BodyPathWellFormed is downstream of this module; only the lower-level
path argument needed by direct reorganization is established here. -/
private theorem reorg_write_compat {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {τ τ_n out : BC.Ty} {Pi : BC.PathElems} (h : BC.Ty.Write τ Pi τ_n out) :
    ∀ {old : BC.Ty}, BC.Ty.Read τ Pi old → τ.WellFormedL D Δ →
      BC.Compat D τ_n old → BC.Compat D out τ := by
  induction h with
  | empty hp ho =>
      subst hp; subst ho
      intro old hr hw hc
      have he := BC.Ty.Read.eq_of_nil hr
      subst old
      exact hc
  | derefBox hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      intro old hr hw hc
      have ht := BC.Ty.Read.tail_of_prefix (.derefBox rfl rfl (.empty rfl)) hr
      exact .box rfl rfl (ih ht (BC.Ty.WellFormedL.box_iff.mp hw) hc)
  | mutBorrow hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      intro old hr hw hc
      have ht := BC.Ty.Read.tail_of_prefix (.mutBorrow rfl rfl (.empty rfl)) hr
      exact .mutBorrow rfl rfl (.refl)
        (ih ht (BC.Ty.WellFormedL.mutBorrow_iff.mp hw).2.2 hc)
  | shrBorrow hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      intro old hr hw hc
      have ht := BC.Ty.Read.tail_of_prefix (.shrBorrow rfl rfl (.empty rfl)) hr
      exact .shrBorrow rfl rfl (ih ht (BC.Ty.WellFormedL.shrBorrow_iff.mp hw) hc)
  | mutLoan hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      intro old hr hw hc
      have ht := BC.Ty.Read.tail_of_prefix (.mutLoan rfl rfl (.empty rfl)) hr
      exact .mutLoan rfl ((ih ht (BC.Ty.WellFormedL.mutLoan_iff.mp hw) hc).trans
        (BC.Compat.mutLoan rfl (.refl)).symm)
  | shrLoan hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      intro old hr hw hc
      have ht := BC.Ty.Read.tail_of_prefix (.shrLoan rfl rfl (.empty rfl)) hr
      exact .shrLoan rfl ((ih ht (BC.Ty.WellFormedL.shrLoan_iff.mp hw) hc).trans
        (BC.Compat.shrLoan rfl (.refl)).symm)
  | resLoan hv hp ho hs ih =>
      subst hv; subst hp; subst ho
      intro old hr hw hc
      have hw := BC.Ty.WellFormedL.resLoan_iff.mp hw
      have ht := BC.Ty.Read.tail_of_prefix (.resLoan rfl rfl (.empty rfl)) hr
      have hchild := ih ht hw.2.2.2.1 hc
      have hcf := hw.1.symm.trans hw.2.1
      exact .resLoan rfl (hw.1.trans hchild.symm) (hchild.trans hcf)
        (hchild.trans (BC.Compat.resLoan rfl hw.1 hcf (.refl)).symm)
  | fieldTuple hv hg hp ho hs ih =>
      subst hv; subst hp; subst ho
      intro old hr hw hc
      have hfields := BC.Ty.WellFormedL.tuple_iff.mp hw
      have ht := BC.Ty.Read.tail_of_prefix (.fieldTupleOld rfl hg rfl (.empty rfl)) hr
      have hchild := ih ht (hfields _ (List.mem_of_getElem? hg)) hc
      exact .tuple rfl rfl List.length_set
        (fun j hj => reorg_set_compat hg hchild j (by simpa using hj))
  | fieldCons hv hg hp ho hs ih =>
      subst hv; subst hp; subst ho
      intro old hr hw hc
      have hfields := (BC.Ty.WellFormedL.cons_iff.mp hw).2.2
      have ht := BC.Ty.Read.tail_of_prefix (.fieldConsOld rfl hg rfl (.empty rfl)) hr
      have hchild := ih ht (hfields _ (List.mem_of_getElem? hg)) hc
      exact (BC.Compat.cons_of_wellFormedL hw rfl (fun _ _ => .refl)
        List.length_set.symm (fun j hj => (reorg_set_compat hg hchild j hj).symm)).symm

/-- A value read along a path of a closed, well-formed value is closed and well formed. -/
private theorem reorg_read_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {τ old : BC.Ty} {Pi : BC.PathElems} (h : BC.Ty.Read τ Pi old) :
    τ.WellFormedL D Δ → τ.Closed → old.WellFormedL D Δ ∧ old.Closed := by
  induction h with
  | empty hp he =>
      subst he
      exact fun hw hc => ⟨hw, hc⟩
  | derefBox hv hp hr ih =>
      subst hv
      exact fun hw hc => ih (BC.Ty.WellFormedL.box_iff.mp hw) hc
  | mutBorrow hv hp hr ih =>
      subst hv
      exact fun hw hc => ih (BC.Ty.WellFormedL.mutBorrow_iff.mp hw).2.2 hc.2.2
  | mutLoan hv hp hr ih =>
      subst hv
      exact fun hw hc => ih (BC.Ty.WellFormedL.mutLoan_iff.mp hw) hc.2
  | shrBorrow hv hp hr ih =>
      subst hv
      exact fun hw hc => ih (BC.Ty.WellFormedL.shrBorrow_iff.mp hw) hc.2
  | shrLoan hv hp hr ih =>
      subst hv
      exact fun hw hc => ih (BC.Ty.WellFormedL.shrLoan_iff.mp hw) hc.2
  | resLoan hv hp hr ih =>
      subst hv
      exact fun hw hc => ih (BC.Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.1 hc.2.2.1
  | fieldTuple hv hg hp hr ih =>
      subst hv
      exact fun hw hc => ih (BC.Ty.WellFormedL.tuple_iff.mp hw _ (List.mem_of_getElem? hg))
        (BC.Tys.LC_iff.mp hc _ (List.mem_of_getElem? hg))
  | fieldCons hv hg hp hr ih =>
      subst hv
      exact fun hw hc => ih ((BC.Ty.WellFormedL.cons_iff.mp hw).2.2 _ (List.mem_of_getElem? hg))
        (BC.Tys.LC_iff.mp hc.2 _ (List.mem_of_getElem? hg))

private theorem reorg_envWrite_wellFormed_of {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : BC.Env} {p : BC.Place} {k : BC.Capa}
    {π : BC.Path} {old new : BC.Ty} (hD : D.WellFormed)
    (ha : BC.Env.PlaceProj Γ Ω p k old π) (h : BC.Env.Write Ω π new Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (hc' : old.WellFormedL D Δ → old.Closed → BC.Compat D new old) :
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
              have hold := reorg_read_wellFormed (reorg_access_read ha) hwroot.2 hwroot.1
              have hcomp := reorg_write_compat hwrite (reorg_access_read ha) hwroot.2
                (hc' hold.1 hold.2)
              have hcl := (BC.Compat.closed_iff hD hcomp).mpr hwroot.1
              have hout : out.WellFormedV D Δ :=
                ⟨hcl, (BC.Compat.wellFormedL_iff hD hcomp hcl).mpr hwroot.2⟩
              subst Ω'
              simp only [BC.Env.update, hg]
              intro r hr
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
              by_cases he : i = j
              · simpa only [List.getElem_set, if_pos he] using hout
              · simp only [List.getElem_set, if_neg he]
                exact hw _ (List.getElem_mem (by simpa using hj))

private theorem reorg_envWrite_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : BC.Env} {p : BC.Place} {k : BC.Capa}
    {π : BC.Path} {old new : BC.Ty} (hD : D.WellFormed)
    (ha : BC.Env.PlaceProj Γ Ω p k old π) (h : BC.Env.Write Ω π new Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) (hc : BC.Compat D new old) :
    ∀ q ∈ Ω'.bindings, q.2.WellFormedV D Δ :=
  reorg_envWrite_wellFormed_of hD ha h hw (fun _ _ => hc)

/-- Fold-Cons: the folded type is compatible with the constructor application (the fields
    are compatible with the declared fields at `∅⃗`, which are compatible with those of the
    folded arguments; Compat-Cons-Adt). -/
theorem fold_compat {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {γs : List BC.Lifetime}
    {τ τ' : BC.Ty} (hD : D.WellFormed) (h : BC.Fold D Δ Γ γs τ τ')
    (hwo : τ.WellFormedL D Δ) (hco : τ.Closed) : BC.Compat D τ' τ := by
  cases h with
  | @cons T T_d n αs' τs τs' υs τf hv₀ hv₁ hd hn hαs hlenτ hτs _ _ hτf hlenυ _ =>
      subst hv₀; subst hv₁; subst hτf
      obtain ⟨hτsW, ⟨T_d', hd', hlenTV, -, hlenF, hcomp⟩, -⟩ :=
        BC.Ty.WellFormedL.cons_iff.mp hwo
      have hdeq : T_d' = T_d := BC.DeclCtx.HasTypeDecl.unique hd' hd
      subst T_d'
      have hτsWF : ∀ τ ∈ τs, τ.WellFormed D Δ := fun τ hτ =>
        BC.Ty.WellFormed.iff_closed_L.mpr
          ⟨BC.Tys.LC_iff.mp hco.1 τ hτ, hτsW τ hτ⟩
      have hτs'WF : ∀ τ ∈ τs', τ.WellFormed D Δ := by
        intro τ hτ
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
        have hj' : j < τs.length := hlenτ ▸ hj
        have hw₀ := hτsWF _ (List.getElem_mem hj')
        exact BC.Ty.WellFormed.iff_closed_L.mpr
          ⟨(BC.Compat.closed_iff hD (hτs j hj')).mp hw₀.closed,
            (BC.Compat.wellFormedL_iff hD (hτs j hj') hw₀.closed).mp hw₀.toL⟩
      have hlenυ' : υs.length = (T_d.fieldTypes n αs' τs').length := by
        simp only [hlenυ, BC.TypeDecl.length_fieldTypesExists, BC.TypeDecl.length_fieldTypes,
          BC.Constructor.types, List.length_map]
      have harity : τs'.length = T_d.typeVars.length := by rw [← hlenτ, hlenTV]
      refine (BC.Compat.consAdtOld rfl rfl hd hαs hlenτ hτs hn rfl hlenυ' ?_ harity).symm
      intro k hk
      have hk₀ : k < (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs).length := hlenF ▸ hk
      exact (hcomp k hk₀ hk).symm.trans
        (BC.TypeDecl.fieldTypes_compat_of_args hD hd hlenTV hlenτ
          (fun τ hτ => (hτsWF τ hτ).toLayout) (fun τ hτ => (hτs'WF τ hτ).toLayout)
          hτs k hk₀ (hlenυ' ▸ hk))

theorem directReorg_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Ξ Ξ' : BC.LftCtx} {Ω Ω' : BC.Env} (hD : D.WellFormed)
    (h : BC.DirectReorg D Δ Ξ Ω Ξ' Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) :
    ∀ q ∈ Ω'.bindings, q.2.WellFormedV D Δ := by
  cases h with
  | freshSymbolic hf ha hwrite hΓ =>
      exact reorg_envWrite_wellFormed hD ha hwrite hw (.symbolic rfl (.refl))
  | addIfThenElseTrue hg ha hc hl hv hwrite hΓ =>
      exact reorg_envWrite_wellFormed hD ha hwrite hw (.ifThenElse rfl (.refl) hc.symm)
  | addIfThenElseFalse hg ha hc hl hv hwrite hΓ =>
      exact reorg_envWrite_wellFormed hD ha hwrite hw (.ifThenElse rfl hc.symm (.refl))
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
  | eliminateLifetime _ _ _ _ hΩ => subst Ω'; exact hw
  | substLifetimes hinj hfixed hΓ hΩ =>
      subst Ω'
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact ((hw p hp).toWF.substLifetimes _).toV
  | endLifetimes hgroup he hfinish hΓ =>
      exact forall₂_wellFormed
        (fun _ _ hs hw => (hs.2.wf_fwd hD hw.toWF).toV)
        hfinish hw
  | forgetMutBorrow ha _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hwrite _ _ =>
      exact reorg_envWrite_wellFormed hD ha hwrite hw (.bot rfl (.reflOld rfl))
  | fold ha hfold _ _ _ _ hwrite _ _ =>
      exact reorg_envWrite_wellFormed_of hD ha hwrite hw (fold_compat hD hfold)
  | @unfold _ _ T αs τs T_d γs ha hd hone _ _ hwrite =>
      /- The field types at the fresh `γ⃗` are compatible with those at `∅⃗`
         (Compat-Cons-Adt). -/
      apply reorg_envWrite_wellFormed_of hD ha hwrite hw
      intro hwo hco
      obtain ⟨⟨T_d', hd', hlenα, hlenTV⟩, hτsW⟩ := BC.Ty.WellFormedL.adt_iff.mp hwo
      have hdeq : T_d' = T_d := BC.DeclCtx.HasTypeDecl.unique hd' hd
      subst T_d'
      have hτsL : ∀ τ ∈ τs, τ.WellFormedLayout D Δ := fun τ hτ =>
        (BC.Ty.WellFormed.iff_closed_L.mpr
          ⟨BC.Tys.LC_iff.mp hco.2 τ hτ, hτsW τ hτ⟩).toLayout
      refine BC.Compat.consAdtOld rfl rfl hd (by simpa using hlenα.symm) rfl
        (fun j _ => .reflOld rfl) (by omega) rfl
        (by simp only [BC.TypeDecl.length_fieldTypesExists, BC.TypeDecl.length_fieldTypes,
          BC.Constructor.types, List.length_map]) ?_ hlenTV.symm
      intro k hk
      exact BC.TypeDecl.fieldTypesExists_compat_fieldTypes hD hd hlenTV hτsL k hk
        (by simpa only [BC.TypeDecl.length_fieldTypesExists, BC.TypeDecl.length_fieldTypes,
          BC.Constructor.types, List.length_map] using hk)

end BorrowCheck.LLBCA.Call

end
