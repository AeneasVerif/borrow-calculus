module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedStatements
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedStatementBranches
public import BorrowCheck.BC.Proofs.EndRename
public import BorrowCheck.BC.Proofs.EndReopen
public import BorrowCheck.BC.Proofs.ConservativeExt
import all BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedOperands


/-! # Evaluation along a layout equivalence

The checking map of a callee body under a symbol renaming (`renamedCheckingBodyMap`)
replays the source evaluation in an environment which is only layout-equivalent to the
renamed source environment. This file transports the reorganizations along such a layout
equivalence (`Reorg.layoutEquivalent`); the lifetime-ending part keeps the very same
result (`Ty.LayoutEquivalent.endLifetimes_left`): ending may replace the layout
annotations by any compatible ones. Proof-only. -/

@[expose] public section

namespace BorrowCheck.BC

/-- `Ty.LayoutEquivalent.endLifetimes_left`, binding by binding. -/
theorem Env.LayoutEquivalent.endLifetimes_left
    {D : DeclCtx} {Γ : LftCtx} {Ω_a Ω Ω' : Env}
    (h : LayoutEquivalent D Ω_a Ω) (he : Env.EndLifetimes D Γ Ω Ω') :
    Env.EndLifetimes D Γ Ω_a Ω' := by
  unfold LayoutEquivalent Env.EndLifetimes at *
  generalize Ω_a.bindings = ps, Ω.bindings = qs, Ω'.bindings = rs at *
  induction h generalizing rs with
  | nil =>
      cases he with
      | nil => exact .nil
  | cons hp hs ih =>
      cases he with
      | cons hq ht =>
          exact .cons ⟨hp.1.trans hq.1, hp.2.endLifetimes_left hq.2⟩ (ih _ ht)

/-- Validity is invariant under a layout equivalence of environments. -/
theorem Env.LayoutEquivalent.allValidLifetimes {D : DeclCtx} {Γ : LftCtx} {Ω_a Ω : Env}
    (h : LayoutEquivalent D Ω_a Ω) (hv : Env.ValidLifetimes Γ Ω) :
    Env.ValidLifetimes Γ Ω_a := by
  unfold LayoutEquivalent at h
  unfold Env.ValidLifetimes at hv ⊢
  generalize Ω_a.bindings = ps at *
  generalize Ω.bindings = qs at *
  induction h with
  | nil => intro x τ hp; cases hp
  | cons hp _ ih =>
      intro x τ hm
      rcases List.mem_cons.mp hm with he | hm
      · subst he
        exact (hp.2.allValidLifetimes Γ).mpr (hv _ _ List.mem_cons_self)
      · exact ih (fun y σ hq => hv y σ (List.mem_cons_of_mem _ hq)) x τ hm

private theorem Ty.LayoutEquivalent.tuple_right' {D : DeclCtx} {v : Ty}
    {ws : List Ty} (h : LayoutEquivalent D v (.tuple ws)) :
    ∃ vs, v = .tuple vs ∧ ∃ hlen : vs.length = ws.length,
      ∀ i (hi : i < vs.length), LayoutEquivalent D vs[i] (ws[i]'(hlen ▸ hi)) := by
  cases h with
  | refl he => exact ⟨ws, he, rfl, fun _ _ => .refl rfl⟩
  | tuple hv hw hlen hs =>
      cases hw
      exact ⟨_, hv, hlen, hs⟩
  | mutBorrow hv hw | shrBorrow hv hw | mutLoan hv hw | shrLoan hv hw | resBorrow hv hw
  | resLoan hv hw | box hv hw | adt hv hw | cons hv hw | bot hv hw | ifThenElse hv hw
  | fnPtr hv hw | variants hv hw => cases hw

private theorem Ty.LayoutEquivalent.cons_right' {D : DeclCtx} {v : Ty} {T : String}
    {n : Nat} {us ws : List Ty} (h : LayoutEquivalent D v (.cons T n us ws)) :
    ∃ ts vs, v = .cons T n ts vs ∧ ∃ hlenτ : ts.length = us.length,
      (∀ i (hi : i < ts.length), Compat D ts[i] (us[i]'(hlenτ ▸ hi))) ∧
      ∃ hlen : vs.length = ws.length,
        ∀ i (hi : i < vs.length), LayoutEquivalent D vs[i] (ws[i]'(hlen ▸ hi)) := by
  cases h with
  | refl he => exact ⟨us, ws, he, rfl, fun _ _ => .reflOld rfl, rfl, fun _ _ => .refl rfl⟩
  | cons hv hw hlenτ ht hlen hs =>
      cases hw
      exact ⟨_, _, hv, hlenτ, ht, hlen, hs⟩
  | tuple hv hw | mutBorrow hv hw | shrBorrow hv hw | mutLoan hv hw | shrLoan hv hw
  | resBorrow hv hw | resLoan hv hw | box hv hw | adt hv hw | bot hv hw | ifThenElse hv hw
  | fnPtr hv hw | variants hv hw => cases hw

theorem Ty.LayoutEquivalent.mutBorrow_right' {D : DeclCtx} {v : Ty}
    {α : Option LftVar} {p c : Ty} (h : LayoutEquivalent D v (.mutBorrow α p c)) :
    ∃ p' c', v = .mutBorrow α p' c' ∧ LayoutEquivalent D p' p ∧ LayoutEquivalent D c' c := by
  cases h with
  | refl he => exact ⟨p, c, he, .refl rfl, .refl rfl⟩
  | mutBorrow hv hw hp hc =>
      cases hw
      exact ⟨_, _, hv, hp, hc⟩
  | tuple hv hw | shrBorrow hv hw | mutLoan hv hw | shrLoan hv hw | resBorrow hv hw
  | resLoan hv hw | box hv hw | adt hv hw | cons hv hw | bot hv hw | ifThenElse hv hw
  | fnPtr hv hw | variants hv hw => cases hw

/-- Fold-Cons along a layout equivalence of the folded constructor application. -/
theorem Fold.layoutEquivalent {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {γs : List Lifetime} {v τ τ' : Ty} (hD : D.WellFormed) (h : Fold D Δ Γ γs τ τ')
    (hv : Ty.LayoutEquivalent D v τ) (hwv : v.WellFormedV D Δ) (hwτ : τ.WellFormedV D Δ) :
    Fold D Δ Γ γs v τ' := by
  cases h with
  | cons hv₀ hv₁ hd hn hαs hlenτ hτs hγ hnd hτf hlenυ hsub =>
      subst hv₀
      obtain ⟨ts, vs, rfl, hlent, ht, hlen, hs⟩ := hv.cons_right'
      obtain ⟨-, -, hfs⟩ := Ty.WellFormedV.cons_iff.mp hwv
      obtain ⟨-, -, hυs⟩ := Ty.WellFormedV.cons_iff.mp hwτ
      refine .cons rfl hv₁ hd hn hαs (hlent.trans hlenτ)
        (fun j hj => (ht j hj).trans (hτs j (hlent ▸ hj))) hγ hnd hτf (hlen.trans hlenυ) ?_
      intro k hk
      exact Subtype.trans ((hs k hk).subtypeV hD Δ Γ ∅ (hfs _ (List.getElem_mem hk))
        (hυs _ (List.getElem_mem _))).1 (hsub k (hlen ▸ hk))

/-- A borrow-free path and the value read along it, transported along a layout
    equivalence. -/
private theorem NoBorrowLoanPath.layoutEquivalent {D : DeclCtx} {τ : Ty} {P : PathElems}
    (hp : NoBorrowLoanPath τ P) : ∀ {v u : Ty}, Ty.Read τ P u → Ty.LayoutEquivalent D v τ →
      NoBorrowLoanPath v P ∧ ∃ u', Ty.Read v P u' ∧ Ty.LayoutEquivalent D u' u := by
  induction hp with
  | empty he =>
      subst he
      intro v u hr h
      have hu := Ty.Read.eq_of_nil hr
      subst hu
      exact ⟨.empty rfl, v, .emptyOld rfl rfl, h⟩
  | box hv hp _ ih =>
      subst hv; subst hp
      intro v u hr h
      obtain ⟨a, rfl, ha⟩ := h.box_right
      obtain ⟨hfp, u', hr', hu⟩ :=
        ih (Ty.Read.tail_of_prefix (.derefBox rfl rfl (.emptyOld rfl rfl)) hr) ha
      exact ⟨.box rfl rfl hfp, u', .derefBox rfl rfl hr', hu⟩
  | fieldTuple hv hg hp _ ih =>
      subst hv; subst hp
      intro v u hr h
      obtain ⟨hi, hge⟩ := List.getElem?_eq_some_iff.mp hg
      subst hge
      obtain ⟨vs, rfl, hlen, hs⟩ := h.tuple_right'
      have hi' := hlen ▸ hi
      obtain ⟨hfp, u', hr', hu⟩ :=
        ih (Ty.Read.tail_of_prefix (.fieldTupleOld rfl hg rfl (.emptyOld rfl rfl)) hr) (hs _ hi')
      exact ⟨.fieldTuple rfl (List.getElem?_eq_getElem hi') rfl hfp, u',
        .fieldTupleOld rfl (List.getElem?_eq_getElem hi') rfl hr', hu⟩
  | fieldCons hv hg hp _ ih =>
      subst hv; subst hp
      intro v u hr h
      obtain ⟨hi, hge⟩ := List.getElem?_eq_some_iff.mp hg
      subst hge
      obtain ⟨ts, vs, rfl, -, -, hlen, hs⟩ := h.cons_right'
      have hi' := hlen ▸ hi
      obtain ⟨hfp, u', hr', hu⟩ :=
        ih (Ty.Read.tail_of_prefix (.fieldConsOld rfl hg rfl (.emptyOld rfl rfl)) hr) (hs _ hi')
      exact ⟨.fieldCons rfl (List.getElem?_eq_getElem hi') rfl hfp, u',
        .fieldConsOld rfl (List.getElem?_eq_getElem hi') rfl hr', hu⟩

/-- The fold chain of Reorg-Forget-MutableBorrow, replayed from a layout-equivalent
    borrowed value: the first `m` folds, with the same paths, hidden lifetimes and folded
    types. -/
theorem forget_chain_layoutEquivalent {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) {n : Nat} {Pis : List PathElems} {γss : List (List Lifetime)}
    {τs υs υs' : List Ty} {τ_a : Ty}
    (hlenPi : Pis.length = n) (hlenγ : γss.length = n) (hlenτ : τs.length = n + 1)
    (hlenυ : υs.length = n) (hlenυ' : υs'.length = n)
    (hsteps : ∀ k (hk : k < n),
      NoBorrowLoanPath τs[k] Pis[k] ∧
      Ty.Read τs[k] Pis[k] υs[k] ∧
      Fold D Δ Γ γss[k] υs[k] υs'[k] ∧
      Ty.Write τs[k] Pis[k] υs'[k] τs[k + 1])
    (hwτ : (τs[0]'(by omega)).WellFormedV D Δ) (hwa : τ_a.WellFormedV D Δ)
    (h0 : Ty.LayoutEquivalent D τ_a (τs[0]'(by omega))) :
    ∀ m (hm : m ≤ n), ∃ (τs_a υs_a : List Ty) (hlτ : τs_a.length = m + 1)
      (hlυ : υs_a.length = m),
      τs_a[0] = τ_a ∧
      (∀ k (hk : k ≤ m), Ty.LayoutEquivalent D τs_a[k] (τs[k]'(by omega)) ∧
        τs_a[k].WellFormedV D Δ ∧ (τs[k]'(by omega)).WellFormedV D Δ) ∧
      ∀ k (hk : k < m),
        NoBorrowLoanPath τs_a[k] (Pis[k]'(by omega)) ∧
        Ty.Read τs_a[k] (Pis[k]'(by omega)) υs_a[k] ∧
        Fold D Δ Γ (γss[k]'(by omega)) υs_a[k] (υs'[k]'(by omega)) ∧
        Ty.Write τs_a[k] (Pis[k]'(by omega)) (υs'[k]'(by omega)) τs_a[k + 1] := by
  intro m
  induction m with
  | zero =>
      intro _
      refine ⟨[τ_a], [], rfl, rfl, rfl, ?_, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
      intro k hk
      obtain rfl : k = 0 := by omega
      exact ⟨h0, hwa, hwτ⟩
  | succ m ih =>
      intro hm
      obtain ⟨τa, υa, hlτ, hlυ, h0', hrel, hstep⟩ := ih (by omega)
      have hmn : m < n := by omega
      obtain ⟨hfp, hrd, hfold, hwr⟩ := hsteps m hmn
      obtain ⟨hrelm, hwam, hwm⟩ := hrel m le_rfl
      obtain ⟨hfp', u, hrd', hu⟩ := NoBorrowLoanPath.layoutEquivalent hfp hrd hrelm
      have hwu := LLBCA.Call.read_wellFormed hrd' hwam
      have hwυ := LLBCA.Call.read_wellFormed hrd hwm
      have hfold' := Fold.layoutEquivalent hD hfold hu hwu hwυ
      obtain ⟨out, hwr', hout⟩ := hrelm.write (.refl rfl) hwr
      have hwout := LLBCA.Call.write_wellFormed hD hwr' hrd' hwam
        (LLBCA.Call.fold_compat hD hfold' hwu.2 hwu.1)
      have hwnext := LLBCA.Call.write_wellFormed hD hwr hrd hwm
        (LLBCA.Call.fold_compat hD hfold hwυ.2 hwυ.1)
      refine ⟨τa ++ [out], υa ++ [u], by simp [hlτ], by simp [hlυ], ?_, ?_, ?_⟩
      · rw [List.getElem_append_left (by omega)]
        exact h0'
      · intro k hk
        by_cases hkm : k ≤ m
        · rw [List.getElem_append_left (by omega)]
          exact hrel k hkm
        · obtain rfl : k = m + 1 := by omega
          rw [List.getElem_append_right (by omega)]
          simp only [hlτ, Nat.sub_self, List.getElem_cons_zero]
          exact ⟨hout, hwout, hwnext⟩
      · intro k hk
        by_cases hkm : k < m
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_append_left (by omega)]
          exact hstep k hkm
        · obtain rfl : k = m := by omega
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
            List.getElem_append_right (by omega)]
          simp only [hlτ, hlυ, Nat.sub_self, List.getElem_cons_zero]
          exact ⟨hfp', hrd', hfold', hwr'⟩

/-- One reorganization step transported along a layout equivalence of the source
    environment. -/
theorem DirectReorg.layoutEquivalent
    {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' Ω_a : Env}
    (hD : D.WellFormed) (he : DirectReorg D Δ Γ Ω Γ' Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : Env.LayoutEquivalent D Ω_a Ω) :
    ∃ Ω_a', DirectReorg D Δ Γ Ω_a Γ' Ω_a' ∧
      Env.LayoutEquivalent D Ω_a' Ω' ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ) := by
  suffices h : ∃ Ω_a', DirectReorg D Δ Γ Ω_a Γ' Ω_a' ∧
      Env.LayoutEquivalent D Ω_a' Ω' from by
    obtain ⟨Ω_a', he, hr⟩ := h
    exact ⟨Ω_a', he, hr, LLBCA.Call.directReorg_wellFormed_full hD he hwa⟩
  cases he with
  | fold ha hf hlive hfr hc hend hwrite hΓ hvalid =>
      obtain ⟨v, ha', hv⟩ := hr.access ha
      have hf' := Fold.layoutEquivalent hD hf hv (LLBCA.Call.envAccess_wellFormed hwa ha')
        (LLBCA.Call.envAccess_wellFormed hw ha)
      obtain ⟨Ω_a', hwrite', hr'⟩ := hr.write (.refl rfl) hwrite
      exact ⟨Ω_a', .fold ha' hf' hlive hfr hc (fun h => hr.symm.endable hD hw hwa (hend h))
        hwrite' hΓ (hr'.allValidLifetimes hvalid), hr'⟩
  | @unfold p π T αs τs T_d γs ha hd hone hfresh hΓ hwrite =>
      obtain ⟨v, ha', hv⟩ := hr.access ha
      obtain ⟨us, hlen, rfl, hargs⟩ := hv.adt_right
      have hwv := LLBCA.Call.envAccess_wellFormed hwa ha'
      have hwτ := LLBCA.Call.envAccess_wellFormed hw ha
      obtain ⟨Ω_a', hwrite', hr'⟩ :=
        hr.write (LLBCA.Call.unfold_cons_layout hD hd hwv hwτ.2 hlen hargs) hwrite
      exact ⟨Ω_a', .unfold ha' hd hone hfresh hΓ hwrite', hr'⟩
  | forgetMutBorrow ha hlenPi hlenγ hlenτ hlenυ hlenυ' hτ0 hH hsteps hnd hHlive hHfr hβ hcons
      hHlif hend hsub hforg hwrite hΓ hvalid =>
      obtain ⟨v, ha', hv⟩ := hr.access ha
      obtain ⟨τ_p_a, τ_c_a, rfl, hp, hc⟩ := hv.mutBorrow_right'
      have hwv := LLBCA.Call.envAccess_wellFormed hwa ha'
      have hwτ := LLBCA.Call.envAccess_wellFormed hw ha
      obtain ⟨-, hwpa, hwca, -⟩ := Ty.WellFormedV.mutBorrow_iff.mp hwv
      obtain ⟨-, hwp, hwc, -⟩ := Ty.WellFormedV.mutBorrow_iff.mp hwτ
      subst hτ0
      obtain ⟨τs_a, υs_a, hlτa, hlυa, h0, hrel, hsteps'⟩ :=
        forget_chain_layoutEquivalent hD (hlenPi.trans hlenγ) hlenγ hlenτ hlenυ hlenυ' hsteps
          hwc hwca hc _ le_rfl
      obtain ⟨hreln, hwan, hwn⟩ := hrel _ le_rfl
      have hsub' := Subtype.trans (hreln.subtypeV hD Δ _ ∅ hwan hwn).1
        (Subtype.trans hsub (hp.subtypeV hD Δ _ ∅ hwpa hwp).2)
      have hlif := hHlif
      rw [← LLBCA.BC.Ty.LayoutEquivalent.lifetimes_eq hreln,
        ← LLBCA.BC.Ty.LayoutEquivalent.lifetimes_eq hp] at hlif
      have hforg' := hc.symm.forgettableV hD hwc hwca hforg
      obtain ⟨Ω_a', hwrite', hr'⟩ := hr.write (.bot rfl rfl (hv.compatV hD hwv.2 hwτ)) hwrite
      exact ⟨Ω_a', .forgetMutBorrow ha' hlenPi hlenγ hlτa hlυa hlenυ' h0 hH hsteps' hnd hHlive
        hHfr hβ hcons hlif (fun h => hr.symm.endable hD hw hwa (hend h)) hsub' hforg' hwrite'
        hΓ (hr'.allValidLifetimes hvalid), hr'⟩
  | endLifetimes hg hend hfinish hΓ =>
      exact ⟨Ω', .endLifetimes hg (hr.symm.endable hD hw hwa hend)
        (hr.endLifetimes_left hfinish) hΓ, .refl Ω'⟩
  | subtype hΓ hs hv =>
      exact ⟨Ω', .subtype hΓ (hr.subtype_leftV hD hwa hw hs) hv,
        .refl Ω'⟩
  | equiv hle hge hΩ =>
      subst Ω'
      exact ⟨Ω_a, .equiv hle hge rfl, hr⟩
  | freshLifetime hf hΓ hΩ =>
      subst Ω'
      exact ⟨Ω_a, .freshLifetime hf hΓ rfl, hr⟩
  | addConstraint hα hβ hΓ hΩ =>
      subst Ω'
      exact ⟨Ω_a, .addConstraint hα hβ hΓ rfl, hr⟩
  | collapseLifetimes hm he hn hf hΓ hΩ =>
      subst Ω'
      exact ⟨_, .collapseLifetimes hm he hn hf hΓ rfl,
        hr.substLifetimes hD _ (fun p hp => (hwa p hp).toL) (fun p hp => (hw p hp).toL)⟩
  | eliminateLifetime hfr hα hΓ hcons hΩ =>
      rename_i α
      subst Ω'
      have hα_a : α ∉ Ω_a.lifetimes := by
        intro hm
        obtain ⟨p, hp, hαp⟩ := Env.mem_lifetimes_iff.mp hm
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
        obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hr
        have hrel := (hget i hi (hlen ▸ hi)).2
        simp only [List.get_eq_getElem] at hrel
        rw [LLBCA.BC.Ty.LayoutEquivalent.lifetimes_eq hrel] at hαp
        exact hα (Env.mem_lifetimes_iff.mpr ⟨Ω.bindings[i]'(hlen ▸ hi), List.getElem_mem _, hαp⟩)
      exact ⟨Ω_a, .eliminateLifetime hfr hα_a hΓ hcons rfl, hr⟩
  | substLifetimes hi hf hΓ hΩ =>
      subst Ω'
      exact ⟨_, .substLifetimes hi hf hΓ rfl,
        hr.substLifetimes hD _ (fun p hp => (hwa p hp).toL) (fun p hp => (hw p hp).toL)⟩
  | freshSymbolic hf ha hwrite hΓ =>
      obtain ⟨v, ha', hv⟩ := hr.access ha
      obtain rfl := hv.eq_of_lit_right
      obtain ⟨Ω_a', hwrite', hr'⟩ := hr.write (.refl rfl) hwrite
      exact ⟨Ω_a', .freshSymbolic (hr.symbolicIds ▸ hf) ha' hwrite' hΓ, hr'⟩
  | addIfThenElseTrue hg ha hc hl hwτ hwrite hΓ =>
      obtain ⟨guard, hg', hguard⟩ := hr.access hg
      obtain rfl := hguard.eq_of_symbolic_right
      obtain ⟨v, ha', hτ⟩ := hr.access ha
      have hv' := LLBCA.Call.envAccess_wellFormed hwa ha'
      have hτw := LLBCA.Call.envAccess_wellFormed hw ha
      have hc' := (hτ.compatV hD hv'.toL hτw).trans hc
      obtain ⟨Ω_a', hwrite', hr'⟩ :=
        hr.write (.ifThenElse rfl rfl hτ (.refl rfl)) hwrite
      exact ⟨Ω_a', .addIfThenElseTrue hg' ha' hc' hl hwτ hwrite' hΓ, hr'⟩
  | addIfThenElseFalse hg ha hc hl hwτ hwrite hΓ =>
      obtain ⟨guard, hg', hguard⟩ := hr.access hg
      obtain rfl := hguard.eq_of_symbolic_right
      obtain ⟨v, ha', hτ⟩ := hr.access ha
      have hv' := LLBCA.Call.envAccess_wellFormed hwa ha'
      have hτw := LLBCA.Call.envAccess_wellFormed hw ha
      have hc' := (hτ.compatV hD hv'.toL hτw).trans hc
      obtain ⟨Ω_a', hwrite', hr'⟩ :=
        hr.write (.ifThenElse rfl rfl (.refl rfl) hτ) hwrite
      exact ⟨Ω_a', .addIfThenElseFalse hg' ha' hc' hl hwτ hwrite' hΓ, hr'⟩

/-- A reorganization transported along a layout equivalence of the source
    environment. -/
theorem Reorg.layoutEquivalent
    {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' Ω_a : Env}
    (hD : D.WellFormed) (he : Reorg D Δ Γ Ω Γ' Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : Env.LayoutEquivalent D Ω_a Ω) :
    ∃ Ω_a', Reorg D Δ Γ Ω_a Γ' Ω_a' ∧
      Env.LayoutEquivalent D Ω_a' Ω' ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ) := by
  have key : ∀ {s t : LftCtx × Env},
      Relation.ReflTransGen (fun s t : LftCtx × Env =>
        DirectReorg D Δ s.1 s.2 t.1 t.2) s t →
      (∀ p ∈ s.2.bindings, p.2.WellFormedV D Δ) →
      ∀ Ω_a, (∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ) →
      Env.LayoutEquivalent D Ω_a s.2 →
      ∃ Ω_a', Reorg D Δ s.1 Ω_a t.1 Ω_a' ∧
        Env.LayoutEquivalent D Ω_a' t.2 ∧
        (∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ) ∧
        (∀ p ∈ t.2.bindings, p.2.WellFormedV D Δ) := by
    intro s t h
    induction h with
    | refl =>
        intro hw Ω_a hwa hr
        exact ⟨Ω_a, .refl, hr, hwa, hw⟩
    | tail hpre hstep ih =>
        intro hw Ω_a hwa hr
        obtain ⟨Ω_i, hi, hri, hwi, hws⟩ := ih hw Ω_a hwa hr
        obtain ⟨Ω_a', he', hr', hw'⟩ := hstep.layoutEquivalent hD hws hwi hri
        exact ⟨Ω_a', hi.tail he', hr', hw',
          LLBCA.Call.directReorg_wellFormed_full hD hstep hws⟩
  obtain ⟨Ω_a', he', hr', hw', -⟩ := key he.toRTG hw Ω_a hwa hr
  exact ⟨Ω_a', he', hr', hw'⟩

/-- Inversion of a layout equivalence with a function pointer on the right. -/
theorem Ty.LayoutEquivalent.fnPtr_right {D : DeclCtx} {v : Ty} {n : Nat}
    {C : List LftVarConstraint} {τs : List Ty} {τ : Ty}
    (h : LayoutEquivalent D v (.fnPtr n C τs τ)) :
    ∃ τs' τ', v = .fnPtr n C τs' τ' ∧ τs'.length = τs.length ∧
      (∀ βs : List Lifetime, βs.length = n → ∀ i (hi : i < τs'.length) (hi' : i < τs.length),
        LayoutEquivalent D (τs'[i].open (βs.map some)) (τs[i].open (βs.map some))) ∧
      (∀ βs : List Lifetime, βs.length = n →
        LayoutEquivalent D (τ'.open (βs.map some)) (τ.open (βs.map some))) := by
  cases h with
  | refl he => exact ⟨τs, τ, he, rfl, fun _ _ _ _ _ => .refl rfl, fun _ _ => .refl rfl⟩
  | fnPtr hv hw hlen hs ht =>
      cases hw
      exact ⟨_, _, hv, hlen, fun βs hβ i hi _ => hs βs hβ i hi, ht⟩
  | tuple hv hw | mutBorrow hv hw | shrBorrow hv hw | mutLoan hv hw | shrLoan hv hw
  | resBorrow hv hw | resLoan hv hw | box hv hw | adt hv hw | cons hv hw
  | bot hv hw | ifThenElse hv hw | variants hv hw => cases hw

end BorrowCheck.BC

namespace BorrowCheck.LLBCA.Call

/-- Rvalue evaluation preserves the well-formedness of the environment and produces a
    well-formed value. -/
theorem evalRv_wellFormed
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : BC.Env} {rv : BC.Rvalue} {τ : BC.Ty}
    (hD : D.WellFormed) (he : BC.EvalRv D Δ Γ Ω rv τ Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) :
    τ.WellFormedV D Δ ∧ ∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ := by
  cases he with
  | op hrv hop =>
      subst hrv
      exact evalOp_wellFormed hD hop hw
  | mutBorrow hrv ha hc hl hb hge hwrite hτ =>
      subst hrv; subst hτ
      have hwc := envAccess_wellFormed hw ha
      have hwpF := hc.wf_bwd hD hwc.toWF
      refine ⟨BC.Ty.WellFormedV.mutBorrow_iff.mpr ⟨hc, hwpF.toV, hwc, trivial⟩,
        envWrite_wellFormed hD hwrite (envAccess_read ha) hw (.mutLoan (α := some _) rfl hc)⟩
  | resBorrow hrv ha hα hge hpc hpf hlp hlf hwrite hτ =>
      subst hrv; subst hτ
      have hwc := envAccess_wellFormed hw ha
      have hwpF := hpc.wf_bwd hD hwc.toWF
      have hwfF := hpf.wf_fwd hD hwpF
      refine ⟨BC.Ty.WellFormedV.resBorrow_iff.mpr ⟨hpf, hwpF.toV, hwfF.toV, trivial,
        trivial⟩, envWrite_wellFormed hD hwrite (envAccess_read ha) hw
          (.resLoan (α := some _) (β := some _) rfl hpc (hpc.symm.trans hpf) .refl)⟩
  | shrBorrowFresh hrv ha hb hge hl hwrite hτ =>
      subst hrv; subst hτ
      have hwa := envAccess_wellFormed hw ha
      exact ⟨BC.Ty.WellFormedV.shrBorrow_iff.mpr ⟨hwa, trivial⟩,
        envWrite_wellFormed hD hwrite (envAccess_read ha) hw (.shrLoan (α := some _) rfl (.refl
            ))⟩
  | shrBorrowBorrow hrv ha hb hge hproj hl hτ =>
      subst hrv; subst hτ
      have hwl := (BC.Ty.WellFormedV.shrBorrow_iff.mp (envAccess_wellFormed hw ha)).1
      have hwa := read_wellFormed (access_read hproj) hwl
      exact ⟨BC.Ty.WellFormedV.shrBorrow_iff.mpr ⟨hwa, trivial⟩, hw⟩
  | shrBorrowLoan hrv ha hb hge hproj hl hτ =>
      subst hrv; subst hτ
      have hwl := (BC.Ty.WellFormedV.shrLoan_iff.mp (envAccess_wellFormed hw ha)).1
      have hwa := read_wellFormed (access_read hproj) hwl
      exact ⟨BC.Ty.WellFormedV.shrBorrow_iff.mpr ⟨hwa, trivial⟩, hw⟩
  | boolNot hrv hop hτ =>
      subst hrv; subst hτ
      exact evalOp_wellFormed hD hop hw
  | binOpArith hrv hop₁ hop₂ hτ =>
      subst hrv; subst hτ
      exact evalOp_wellFormed hD hop₂ (evalOp_wellFormed hD hop₁ hw).2
  | binOpCmp hrv hop₁ hop₂ hτ =>
      subst hrv; subst hτ
      have hlit : (BC.Ty.lit .bool).WellFormedV D Δ := by
        simp [BC.Ty.WellFormedV, BC.Ty.Closed, BC.Ty.ClosedIn]
      exact ⟨hlit, (evalOp_wellFormed hD hop₂ (evalOp_wellFormed hD hop₁ hw).2).2⟩
  | binOpBoolCmp hrv hop₁ hop₂ hτ =>
      subst hrv; subst hτ
      exact evalOp_wellFormed hD hop₂ (evalOp_wellFormed hD hop₁ hw).2
  | intNot hrv hop hτ | intNeg hrv hop _ hτ =>
      subst hrv; subst hτ
      exact evalOp_wellFormed hD hop hw
  | binOpBit hrv hop₁ hop₂ hτ | binOpBoolBit hrv hop₁ hop₂ hτ =>
      subst hrv; subst hτ
      exact evalOp_wellFormed hD hop₂ (evalOp_wellFormed hD hop₁ hw).2
  | binOpShift hrv hop₁ hop₂ hτ =>
      subst hrv; subst hτ
      exact ⟨(evalOp_wellFormed hD hop₁ hw).1,
        (evalOp_wellFormed hD hop₂ (evalOp_wellFormed hD hop₁ hw).2).2⟩
  | intCast hrv hop hτ | boolCast hrv hop hτ =>
      subst hrv; subst hτ
      refine ⟨?_, (evalOp_wellFormed hD hop hw).2⟩
      simp [BC.Ty.WellFormedV, BC.Ty.Closed, BC.Ty.ClosedIn]
  | new hrv hop hτ =>
      subst hrv; subst hτ
      obtain ⟨hwτ, hwΩ⟩ := evalOp_wellFormed hD hop hw
      exact ⟨BC.Ty.WellFormedV.box_iff.mpr hwτ, hwΩ⟩
  | fnPtr hrv hf hlα hlτ hfresh hsig hshape hαs hCo hΓ' hτl hτw hmove hcopy hforget hsym =>
      subst hrv
      rw [hsig, hf.fnSig_eq]
      refine ⟨(BC.FunDecl.sig_wellFormed hD hf _ _ hlτ fun τ hτ => ?_).toV, hw⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
      exact hτw j hj

/-- The symbol-renaming compatibility condition of the namespace transports. -/
theorem compat_substSymbolicIds_cond (ρ : SymbolicId → SymbolicId) {D : BC.DeclCtx} :
    ∀ {Δ : BC.TyVarCtx} {τ : BC.Ty}, τ.WellFormedL D Δ → τ.LCv [] →
      BC.Compat D τ (τ.substSymbolicIds ρ) :=
  fun hw hc => hw.compat_substSymbolicIds hc ρ

/-- `BC.Compat.substSymbolicIds` for values that are only closed and recursively well formed. -/
private theorem compat_substSymbolicIdsV {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {v w : BC.Ty}
    (h : BC.Compat D v w) (hv : v.WellFormedV D Δ) (hw : w.WellFormedV D Δ)
    (σ : SymbolicId → SymbolicId) :
    BC.Compat D (v.substSymbolicIds σ) (w.substSymbolicIds σ) :=
  h.substSymbolicIdsRec hv.toL hw.toL (BC.Ty.ClosedIn.toLCv hv.1) (BC.Ty.ClosedIn.toLCv hw.1) σ

/-- **Rvalue evaluation under a symbol renaming, along a layout equivalence.** -/
theorem evalRv_renameSymbolicIds_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : BC.Env} {rv : BC.Rvalue} {τ : BC.Ty}
    (ρ : SymbolicId → SymbolicId) (hD : D.WellFormed)
    (he : BC.EvalRv D Δ Γ Ω rv τ Ω') (hsym : RvalueFnArgsSymbolFree rv)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (Ω.substSymbolicIds ρ)) :
    ∃ τ_a Ω_a', BC.EvalRv D Δ Γ Ω_a (rvalueWithSymbolicIds ρ rv) τ_a Ω_a' ∧
      BC.Ty.LayoutEquivalent D τ_a (τ.substSymbolicIds ρ) ∧
      BC.Env.LayoutEquivalent D Ω_a' (Ω'.substSymbolicIds ρ) ∧
      τ_a.WellFormedV D Δ ∧ ∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ := by
  suffices h : ∃ τ_a Ω_a', BC.EvalRv D Δ Γ Ω_a (rvalueWithSymbolicIds ρ rv) τ_a Ω_a' ∧
      BC.Ty.LayoutEquivalent D τ_a (τ.substSymbolicIds ρ) ∧
      BC.Env.LayoutEquivalent D Ω_a' (Ω'.substSymbolicIds ρ) from by
    obtain ⟨τ_a, Ω_a', he, hτ, hΩ⟩ := h
    obtain ⟨hwτ, hwΩ⟩ := evalRv_wellFormed hD he hwa
    exact ⟨τ_a, Ω_a', he, hτ, hΩ, hwτ, hwΩ⟩
  cases he with
  | op hrv hop =>
      subst hrv
      obtain ⟨τ_a, Ω_a', he, hτ, hΩ, -, -⟩ :=
        evalOp_renameSymbolicIds_layout ρ hD hop hw Ω_a hwa hr
      simp only [rvalueWithSymbolicIds]
      exact ⟨τ_a, Ω_a', .op rfl he, hτ, hΩ⟩
  | mutBorrow hrv ha hc hl hb hge hwrite hτ =>
      subst hrv; subst hτ
      obtain ⟨v, ha', hv⟩ := hr.access (ha.substSymbolicIds ρ)
      have hwc := envAccess_wellFormed hw ha
      have hwp : BC.Ty.WellFormedV D Δ _ := (hc.wf_bwd hD hwc.toWF).toV
      have hwv := envAccess_wellFormed hwa ha'
      have hc' := (compat_substSymbolicIdsV hc hwp hwc ρ).trans
        (hv.compatV hD hwv.toL (hwc.substSymbolicIds ρ)).symm
      have hl' := (allValidLifetimes_substSymbolicIds ρ _ _).mpr hl
      have hwriteρ := hwrite.substSymbolicIds ρ
      simp only [BC.Ty.substSymbolicIds] at hwriteρ
      obtain ⟨Ω_a', hwrite', hΩ⟩ := hr.write (.refl rfl) hwriteρ
      simp only [rvalueWithSymbolicIds, BC.Ty.substSymbolicIds]
      exact ⟨_, Ω_a', .mutBorrow rfl ha' hc' hl' hb hge hwrite' rfl,
        .mutBorrow rfl rfl (.refl rfl) hv, hΩ⟩
  | resBorrow hrv ha hα hge hpc hpf hlp hlf hwrite hτ =>
      subst hrv; subst hτ
      obtain ⟨v, ha', hv⟩ := hr.access (ha.substSymbolicIds ρ)
      have hwc := envAccess_wellFormed hw ha
      have hwp : BC.Ty.WellFormedV D Δ _ := (hpc.wf_bwd hD hwc.toWF).toV
      have hwf : BC.Ty.WellFormedV D Δ _ := (hpf.wf_fwd hD hwp.toWF).toV
      have hwv := envAccess_wellFormed hwa ha'
      have hpc' := (compat_substSymbolicIdsV hpc hwp hwc ρ).trans
        (hv.compatV hD hwv.toL (hwc.substSymbolicIds ρ)).symm
      have hwriteρ := hwrite.substSymbolicIds ρ
      simp only [BC.Ty.substSymbolicIds] at hwriteρ
      obtain ⟨Ω_a', hwrite', hΩ⟩ :=
        hr.write (.resLoan rfl rfl (.refl rfl) hv (.refl rfl)) hwriteρ
      simp only [rvalueWithSymbolicIds, BC.Ty.substSymbolicIds]
      exact ⟨_, Ω_a', .resBorrow rfl ha' hα hge hpc'
        (compat_substSymbolicIdsV hpf hwp hwf ρ)
        ((allValidLifetimes_substSymbolicIds ρ _ _).mpr hlp)
        ((allValidLifetimes_substSymbolicIds ρ _ _).mpr hlf) hwrite' rfl, .refl rfl, hΩ⟩
  | shrBorrowFresh hrv ha hb hge hl hwrite hτ =>
      subst hrv; subst hτ
      obtain ⟨v, ha', hv⟩ := hr.access (ha.substSymbolicIds ρ)
      have hwriteρ := hwrite.substSymbolicIds ρ
      simp only [BC.Ty.substSymbolicIds] at hwriteρ
      obtain ⟨Ω_a', hwrite', hΩ⟩ := hr.write (.shrLoan rfl rfl hv) hwriteρ
      simp only [rvalueWithSymbolicIds, BC.Ty.substSymbolicIds]
      exact ⟨_, Ω_a', .shrBorrowFresh rfl ha' hb hge
        ((hv.allValidLifetimes Γ).mpr ((allValidLifetimes_substSymbolicIds ρ _ _).mpr hl))
        hwrite' rfl, .shrBorrow rfl rfl hv, hΩ⟩
  | shrBorrowBorrow hrv ha hb hge hproj hl hτ =>
      subst hrv; subst hτ
      obtain ⟨v, ha', hv⟩ := hr.access (ha.substSymbolicIds ρ)
      simp only [BC.Ty.substSymbolicIds] at hv
      obtain ⟨u, rfl, hu⟩ := hv.shrBorrow_right
      obtain ⟨w, hproj', hwrel⟩ := hu.access (hproj.substSymbolicIds ρ)
      simp only [rvalueWithSymbolicIds, BC.Ty.substSymbolicIds]
      exact ⟨_, Ω_a, .shrBorrowBorrow rfl ha' hb hge hproj'
        ((hwrel.allValidLifetimes Γ).mpr ((allValidLifetimes_substSymbolicIds ρ _ _).mpr hl))
        rfl, .shrBorrow rfl rfl hwrel, hr⟩
  | shrBorrowLoan hrv ha hb hge hproj hl hτ =>
      subst hrv; subst hτ
      obtain ⟨v, ha', hv⟩ := hr.access (ha.substSymbolicIds ρ)
      simp only [BC.Ty.substSymbolicIds] at hv
      obtain ⟨u, rfl, hu⟩ := hv.shrLoan_right
      obtain ⟨w, hproj', hwrel⟩ := hu.access (hproj.substSymbolicIds ρ)
      simp only [rvalueWithSymbolicIds, BC.Ty.substSymbolicIds]
      exact ⟨_, Ω_a, .shrBorrowLoan rfl ha' hb hge hproj'
        ((hwrel.allValidLifetimes Γ).mpr ((allValidLifetimes_substSymbolicIds ρ _ _).mpr hl))
        rfl, .shrBorrow rfl rfl hwrel, hr⟩
  | boolNot hrv hop hτ =>
      subst hrv; subst hτ
      obtain ⟨v, Ω_a', he', hv, hΩ, -, -⟩ :=
        evalOp_renameSymbolicIds_layout ρ hD hop hw Ω_a hwa hr
      simp only [BC.Ty.substSymbolicIds] at hv
      obtain rfl := hv.eq_of_lit_right
      simp only [rvalueWithSymbolicIds, BC.Ty.substSymbolicIds]
      exact ⟨_, Ω_a', .boolNot rfl he' rfl, .refl rfl, hΩ⟩
  | binOpArith hrv hop₁ hop₂ hτ =>
      subst hrv; subst hτ
      obtain ⟨v, Ω₁, he₁', hv, hΩ₁, -, hwΩ₁⟩ :=
        evalOp_renameSymbolicIds_layout ρ hD hop₁ hw Ω_a hwa hr
      obtain ⟨w, Ω₂, he₂', hwrel, hΩ₂, -, -⟩ :=
        evalOp_renameSymbolicIds_layout ρ hD hop₂ (evalOp_wellFormed hD hop₁ hw).2
          Ω₁ hwΩ₁ hΩ₁
      simp only [BC.Ty.substSymbolicIds] at hv hwrel
      obtain rfl := hv.eq_of_lit_right
      obtain rfl := hwrel.eq_of_lit_right
      simp only [rvalueWithSymbolicIds, BC.Ty.substSymbolicIds]
      exact ⟨_, Ω₂, .binOpArith rfl he₁' he₂' rfl, .refl rfl, hΩ₂⟩
  | binOpCmp hrv hop₁ hop₂ hτ =>
      subst hrv; subst hτ
      obtain ⟨v, Ω₁, he₁', hv, hΩ₁, -, hwΩ₁⟩ :=
        evalOp_renameSymbolicIds_layout ρ hD hop₁ hw Ω_a hwa hr
      obtain ⟨w, Ω₂, he₂', hwrel, hΩ₂, -, -⟩ :=
        evalOp_renameSymbolicIds_layout ρ hD hop₂ (evalOp_wellFormed hD hop₁ hw).2
          Ω₁ hwΩ₁ hΩ₁
      simp only [BC.Ty.substSymbolicIds] at hv hwrel
      obtain rfl := hv.eq_of_lit_right
      obtain rfl := hwrel.eq_of_lit_right
      simp only [rvalueWithSymbolicIds, BC.Ty.substSymbolicIds]
      exact ⟨_, Ω₂, .binOpCmp rfl he₁' he₂' rfl, .refl rfl, hΩ₂⟩
  | binOpBoolCmp hrv hop₁ hop₂ hτ =>
      subst hrv; subst hτ
      obtain ⟨v, Ω₁, he₁', hv, hΩ₁, -, hwΩ₁⟩ :=
        evalOp_renameSymbolicIds_layout ρ hD hop₁ hw Ω_a hwa hr
      obtain ⟨w, Ω₂, he₂', hwrel, hΩ₂, -, -⟩ :=
        evalOp_renameSymbolicIds_layout ρ hD hop₂ (evalOp_wellFormed hD hop₁ hw).2
          Ω₁ hwΩ₁ hΩ₁
      simp only [BC.Ty.substSymbolicIds] at hv hwrel
      obtain rfl := hv.eq_of_lit_right
      obtain rfl := hwrel.eq_of_lit_right
      simp only [rvalueWithSymbolicIds, BC.Ty.substSymbolicIds]
      exact ⟨_, Ω₂, .binOpBoolCmp rfl he₁' he₂' rfl, .refl rfl, hΩ₂⟩
  | intNot hrv hop hτ =>
      subst hrv; subst hτ
      obtain ⟨v, Ω_a', he', hv, hΩ, -, -⟩ :=
        evalOp_renameSymbolicIds_layout ρ hD hop hw Ω_a hwa hr
      simp only [BC.Ty.substSymbolicIds] at hv
      obtain rfl := hv.eq_of_lit_right
      simp only [rvalueWithSymbolicIds, BC.Ty.substSymbolicIds]
      exact ⟨_, Ω_a', .intNot rfl he' rfl, .refl rfl, hΩ⟩
  | intNeg hrv hop hsigned hτ =>
      subst hrv; subst hτ
      obtain ⟨v, Ω_a', he', hv, hΩ, -, -⟩ :=
        evalOp_renameSymbolicIds_layout ρ hD hop hw Ω_a hwa hr
      simp only [BC.Ty.substSymbolicIds] at hv
      obtain rfl := hv.eq_of_lit_right
      simp only [rvalueWithSymbolicIds, BC.Ty.substSymbolicIds]
      exact ⟨_, Ω_a', .intNeg rfl he' hsigned rfl, .refl rfl, hΩ⟩
  | intCast hrv hop hτ =>
      subst hrv; subst hτ
      obtain ⟨v, Ω_a', he', hv, hΩ, -, -⟩ :=
        evalOp_renameSymbolicIds_layout ρ hD hop hw Ω_a hwa hr
      simp only [BC.Ty.substSymbolicIds] at hv
      obtain rfl := hv.eq_of_lit_right
      simp only [rvalueWithSymbolicIds, BC.Ty.substSymbolicIds]
      exact ⟨_, Ω_a', .intCast rfl he' rfl, .refl rfl, hΩ⟩
  | boolCast hrv hop hτ =>
      subst hrv; subst hτ
      obtain ⟨v, Ω_a', he', hv, hΩ, -, -⟩ :=
        evalOp_renameSymbolicIds_layout ρ hD hop hw Ω_a hwa hr
      simp only [BC.Ty.substSymbolicIds] at hv
      obtain rfl := hv.eq_of_lit_right
      simp only [rvalueWithSymbolicIds, BC.Ty.substSymbolicIds]
      exact ⟨_, Ω_a', .boolCast rfl he' rfl, .refl rfl, hΩ⟩
  | binOpBit hrv hop₁ hop₂ hτ =>
      subst hrv; subst hτ
      obtain ⟨v, Ω₁, he₁', hv, hΩ₁, -, hwΩ₁⟩ :=
        evalOp_renameSymbolicIds_layout ρ hD hop₁ hw Ω_a hwa hr
      obtain ⟨w, Ω₂, he₂', hwrel, hΩ₂, -, -⟩ :=
        evalOp_renameSymbolicIds_layout ρ hD hop₂ (evalOp_wellFormed hD hop₁ hw).2
          Ω₁ hwΩ₁ hΩ₁
      simp only [BC.Ty.substSymbolicIds] at hv hwrel
      obtain rfl := hv.eq_of_lit_right
      obtain rfl := hwrel.eq_of_lit_right
      simp only [rvalueWithSymbolicIds, BC.Ty.substSymbolicIds]
      exact ⟨_, Ω₂, .binOpBit rfl he₁' he₂' rfl, .refl rfl, hΩ₂⟩
  | binOpBoolBit hrv hop₁ hop₂ hτ =>
      subst hrv; subst hτ
      obtain ⟨v, Ω₁, he₁', hv, hΩ₁, -, hwΩ₁⟩ :=
        evalOp_renameSymbolicIds_layout ρ hD hop₁ hw Ω_a hwa hr
      obtain ⟨w, Ω₂, he₂', hwrel, hΩ₂, -, -⟩ :=
        evalOp_renameSymbolicIds_layout ρ hD hop₂ (evalOp_wellFormed hD hop₁ hw).2
          Ω₁ hwΩ₁ hΩ₁
      simp only [BC.Ty.substSymbolicIds] at hv hwrel
      obtain rfl := hv.eq_of_lit_right
      obtain rfl := hwrel.eq_of_lit_right
      simp only [rvalueWithSymbolicIds, BC.Ty.substSymbolicIds]
      exact ⟨_, Ω₂, .binOpBoolBit rfl he₁' he₂' rfl, .refl rfl, hΩ₂⟩
  | binOpShift hrv hop₁ hop₂ hτ =>
      subst hrv; subst hτ
      obtain ⟨v, Ω₁, he₁', hv, hΩ₁, -, hwΩ₁⟩ :=
        evalOp_renameSymbolicIds_layout ρ hD hop₁ hw Ω_a hwa hr
      obtain ⟨w, Ω₂, he₂', hwrel, hΩ₂, -, -⟩ :=
        evalOp_renameSymbolicIds_layout ρ hD hop₂ (evalOp_wellFormed hD hop₁ hw).2
          Ω₁ hwΩ₁ hΩ₁
      simp only [BC.Ty.substSymbolicIds] at hv hwrel
      obtain rfl := hv.eq_of_lit_right
      obtain rfl := hwrel.eq_of_lit_right
      simp only [rvalueWithSymbolicIds, BC.Ty.substSymbolicIds]
      exact ⟨_, Ω₂, .binOpShift rfl he₁' he₂' rfl, .refl rfl, hΩ₂⟩
  | new hrv hop hτ =>
      subst hrv; subst hτ
      obtain ⟨v, Ω_a', he', hv, hΩ, -, -⟩ :=
        evalOp_renameSymbolicIds_layout ρ hD hop hw Ω_a hwa hr
      simp only [rvalueWithSymbolicIds, BC.Ty.substSymbolicIds]
      exact ⟨_, Ω_a', .new rfl he' rfl, .box rfl rfl hv, hΩ⟩
  | fnPtr hrv hf hlα hlτ hfresh hsig hshape hαs hCo hΓ' hτl hτw hmove hcopy hforget hτsyms =>
      subst hrv
      have hτsym : ∀ τ ∈ _, BC.Ty.symbolicIds τ = ∅ := hsym
      simp only [rvalueWithSymbolicIds]
      refine ⟨_, Ω_a, .fnPtr rfl hf hlα hlτ hfresh hsig hshape hαs hCo hΓ' hτl hτw hmove hcopy
        hforget hτsyms, ?_, hr⟩
      rw [hsig, hf.fnSig_eq, BC.Ty.substSymbolicIds_eq_self_of_symbolicIds _
        (BC.FunDecl.sig_symbolicIds_empty (hD.funDecl hf) hτsym)]
      exact .refl rfl

/-- `Eval-Assign` under a symbol renaming, along a layout equivalence. -/
theorem evalAssign_renameSymbolicIds_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω : BC.Env} {p : BC.Place} {rv : BC.Rvalue} {Out : Set BC.Outcome}
    (ρ : SymbolicId → SymbolicId) (hD : D.WellFormed)
    (he : BC.EvalStmt D Δ Γ Ω (.assign p rv) Out) (hsym : RvalueFnArgsSymbolFree rv)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (Ω.substSymbolicIds ρ)) :
    ∃ Ω' Ω_a',
      Out = {.state .unit Γ Ω'} ∧
      BC.EvalStmt D Δ Γ Ω_a (statementWithSymbolicIds ρ (.assign p rv))
        {.state .unit Γ Ω_a'} ∧
      BC.Env.LayoutEquivalent D Ω_a' (Ω'.substSymbolicIds ρ) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ) ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ) := by
  cases he with
  | assign he hrv ha hf hc hwrite hOut =>
      cases he
      obtain ⟨hwτ, hw₁⟩ := evalRv_wellFormed hD hrv hw
      have hwdest := envAccess_wellFormed hw₁ ha
      obtain ⟨τ_a, Ω_a₁, hrv_a, hτ_a, hΩ_a₁, hwτ_a, hwΩ_a₁⟩ :=
        evalRv_renameSymbolicIds_layout ρ hD hrv hsym hw Ω_a hwa hr
      obtain ⟨dest, ha_a, hdest⟩ := hΩ_a₁.access (ha.substSymbolicIds ρ)
      have hwdest_a := envAccess_wellFormed hwΩ_a₁ ha_a
      have hfρ := hf.substSymbolicIds_of_compatRec hD (compat_substSymbolicIds_cond ρ)
        hwdest.toL hwdest.closed
      have hf_a := hdest.symm.forgettableV hD (hwdest.substSymbolicIds ρ) hwdest_a hfρ
      have hc_a := (hτ_a.compatV hD hwτ_a.toL (hwτ.substSymbolicIds ρ)).trans
        ((compat_substSymbolicIdsV hc hwτ hwdest ρ).trans
          (hdest.compatV hD hwdest_a.toL (hwdest.substSymbolicIds ρ)).symm)
      obtain ⟨Ω_a₂, hwrite_a, hΩ_a₂⟩ := hΩ_a₁.write hτ_a (hwrite.substSymbolicIds ρ)
      refine ⟨_, Ω_a₂, hOut, ?_, hΩ_a₂,
        envWrite_wellFormed hD hwrite (envAccess_read ha) hw₁ hc,
        envWrite_wellFormed hD hwrite_a (envAccess_read ha_a) hwΩ_a₁ hc_a⟩
      simp only [statementWithSymbolicIds]
      exact .assign rfl hrv_a ha_a hf_a hc_a hwrite_a rfl
  | abort he | nop he | «return» he | «break» he | «continue» he
  | free he | switch he | matchCons he | matchAdt he | matchVariants he | loop he | call he
  | switchSymbolic he | callPtr he => cases he

/-- `Eval-Free` under a symbol renaming, along a layout equivalence. -/
theorem evalFree_renameSymbolicIds_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω : BC.Env} {p : BC.Place} {Out : Set BC.Outcome}
    (ρ : SymbolicId → SymbolicId) (hD : D.WellFormed)
    (he : BC.EvalStmt D Δ Γ Ω (.free p) Out)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (Ω.substSymbolicIds ρ)) :
    ∃ Ω' Ω_a',
      Out = {.state .unit Γ Ω'} ∧
      BC.EvalStmt D Δ Γ Ω_a (statementWithSymbolicIds ρ (.free p))
        {.state .unit Γ Ω_a'} ∧
      BC.Env.LayoutEquivalent D Ω_a' (Ω'.substSymbolicIds ρ) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ) ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ) := by
  cases he with
  | free he ha hf hc hwrite hOut =>
      cases he
      rename_i τ π τ_b Ω'
      have hwbox := envAccess_wellFormed hw ha
      have hwτ := BC.Ty.WellFormedV.box_iff.mp hwbox
      have hwb : BC.Ty.WellFormedV D Δ τ_b := (hc.wf_bwd hD hwbox.toWF).toV
      obtain ⟨v, ha_a, hv⟩ := hr.access (ha.substSymbolicIds ρ)
      simp only [BC.Ty.substSymbolicIds] at hv
      obtain ⟨u, rfl, hu⟩ := hv.box_right
      have hwbox_a := envAccess_wellFormed hwa ha_a
      have hwu := BC.Ty.WellFormedV.box_iff.mp hwbox_a
      have hfρ := hf.substSymbolicIds_of_compatRec hD (compat_substSymbolicIds_cond ρ) hwτ.toL
        hwτ.closed
      have hf_a := hu.symm.forgettableV hD (hwτ.substSymbolicIds ρ) hwu hfρ
      have hbox : BC.Ty.LayoutEquivalent D (.box u) ((.box τ : BC.Ty).substSymbolicIds ρ) := by
        simp only [BC.Ty.substSymbolicIds]
        exact .box rfl rfl hu
      have hc_a := (hwb.compat_substSymbolicIds ρ).trans
        ((compat_substSymbolicIdsV hc hwb hwbox ρ).trans
          (hbox.compatV hD hwbox_a.toL (hwbox.substSymbolicIds ρ)).symm)
      have hwriteρ := hwrite.substSymbolicIds ρ
      obtain ⟨Ω_a', hwrite_a, hΩ_a⟩ := hr.write (.refl rfl) hwriteρ
      simp only [BC.Ty.substSymbolicIds] at hwrite_a
      refine ⟨Ω', Ω_a', hOut, ?_, hΩ_a,
        envWrite_wellFormed hD hwrite (envAccess_read ha) hw (.bot rfl hc),
        envWrite_wellFormed hD hwrite_a (envAccess_read ha_a) hwa (.bot rfl hc_a)⟩
      simp only [statementWithSymbolicIds]
      exact .free rfl ha_a hf_a hc_a hwrite_a rfl
  | assign he | abort he | nop he | «return» he | «break» he | «continue» he
  | switch he | matchCons he | matchAdt he | matchVariants he | loop he | call he
  | switchSymbolic he | callPtr he => cases he

/-- `Eval-Call` under a symbol renaming, along a layout equivalence, for symbol-free
    type arguments. -/
theorem evalCall_renameSymbolicIds_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω : BC.Env} {p : BC.Place} {f : String} {αs : List Lifetime}
    {τs : List BC.Ty} {ops : List BC.Operand} {Out : Set BC.Outcome}
    (ρ : SymbolicId → SymbolicId) (hD : D.WellFormed)
    (he : BC.EvalStmt D Δ Γ Ω (.call p f αs τs ops) Out)
    (hτsym : ∀ τ ∈ τs, τ.symbolicIds = ∅)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (Ω.substSymbolicIds ρ)) :
    ∃ Ω' Ω_a',
      Out = {.state .unit Γ Ω'} ∧
      BC.EvalStmt D Δ Γ Ω_a (statementWithSymbolicIds ρ (.call p f αs τs ops))
        {.state .unit Γ Ω_a'} ∧
      BC.Env.LayoutEquivalent D Ω_a' (Ω'.substSymbolicIds ρ) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ) ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ) := by
  have hmap : τs.map (BC.Ty.substSymbolicIds ρ) = τs := by
    conv_rhs => rw [← List.map_id τs]
    exact List.map_congr_left fun τ hτ => BC.Ty.substSymbolicIds_eq_self_of_symbolicIds _ (hτsym τ hτ)
  cases he with
  | call he hd hα hty hmops hinputs hσ hαlive hargsLive hargsWF
      hconstraints hmv hcp hfg hΩs hzero hυs hops hargs hout ha hdrop hc hwrite hOut =>
      cases he
      rename_i f_d m τ_out τ_dest π_dest Ω' σ Ωs υs
      subst hσ hmops
      have hargsWF' : ∀ τ ∈ τs, τ.WellFormed D Δ := by
        intro τ hτ
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
        exact hargsWF j hj
      rw [BC.Ty.subst_funSubstParams] at hout
      have hstates : ∀ k (hk : k ≤ ops.length), ∀ q ∈ Ωs[k].bindings, q.2.WellFormedV D Δ := by
        intro k
        induction k with
        | zero => intro hk; exact hzero ▸ hw
        | succ k ih =>
            intro hk
            exact (evalOp_wellFormed hD (hops k (by omega)) (ih (by omega))).2
      have hvals : ∀ k (hk : k < ops.length), υs[k].WellFormedV D Δ := by
        intro k hk
        exact (evalOp_wellFormed hD (hops k hk) (hstates k (by omega))).1
      have hwdest := envAccess_wellFormed (hstates ops.length (by omega)) ha
      have hdecltypes := (hD.funDecl hd).typesWf
      obtain ⟨-, -, -, -, -, -, -, hdeclsymbols, -⟩ := hD.funDecl hd
      have hwoutput := hdecltypes _ (List.mem_append_right _ (List.mem_singleton_self _))
      have hwout : τ_out.WellFormed D Δ := by
        rw [hout]
        exact substFunDecl_wellFormed (αs := αs) hD hty hargsWF' hwoutput
      have houtrel : BC.Ty.LayoutEquivalent D τ_out (τ_out.substSymbolicIds ρ) := by
        have h := substFunDecl_substSymbolicIds_layout (αs := αs) ρ hD hty.symm hargsWF' hwoutput
          (hdeclsymbols _ (List.mem_append_right _ (List.mem_singleton_self _)))
        rw [hmap, ← hout] at h
        exact h.symm
      obtain ⟨Es, ts, hEs, hRs, hPs⟩ := related_operand_chain
        (n := ops.length)
        (fun i E => (∀ q ∈ E.bindings, q.2.WellFormedV D Δ) ∧
          BC.Env.LayoutEquivalent D E ((Ωs[i.val]'(by omega)).substSymbolicIds ρ))
        (fun i E v E' => BC.EvalOp D Δ Γ E
          (operandWithSymbolicIds ρ ops[i.val]) v E' ∧
          BC.Ty.LayoutEquivalent D v ((υs[i.val]'(by omega)).substSymbolicIds ρ) ∧
          v.WellFormedV D Δ)
        (fun i E hi => by
          obtain ⟨v, E', he, hv, hE', hwv, hwE'⟩ :=
            evalOp_renameSymbolicIds_layout ρ hD (hops i.val i.isLt)
              (hstates i.val (by omega)) E hi.1 hi.2
          exact ⟨v, E', ⟨he, hv, hwv⟩, hwE', hE'⟩)
        Ω_a ⟨hwa, by simpa only [Fin.val_zero, hzero] using hr⟩
      have hEm : (List.ofFn Es)[ops.length]'(by simp) = Es ⟨ops.length, by omega⟩ := by
        simp only [List.getElem_ofFn]
      have hEw : ∀ q ∈ ((List.ofFn Es)[ops.length]'(by simp)).bindings,
          q.2.WellFormedV D Δ := by
        rw [hEm]
        exact (hRs ⟨ops.length, by omega⟩).1
      have hEr : BC.Env.LayoutEquivalent D ((List.ofFn Es)[ops.length]'(by simp))
          (Ωs[ops.length].substSymbolicIds ρ) := by
        rw [hEm]
        exact (hRs ⟨ops.length, by omega⟩).2
      obtain ⟨dest, ha_a, hdest⟩ := hEr.access (ha.substSymbolicIds ρ)
      have hwdest_a := envAccess_wellFormed hEw ha_a
      have hdropρ := hdrop.substSymbolicIds_of_compatRec hD (compat_substSymbolicIds_cond ρ)
        hwdest.toL hwdest.closed
      have hdrop_a := hdest.symm.forgettableV hD (hwdest.substSymbolicIds ρ) hwdest_a hdropρ
      have hc_a := (houtrel.compatV hD hwout.toL (hwout.toV.substSymbolicIds ρ)).trans
        ((compat_substSymbolicIdsV hc hwout.toV hwdest ρ).trans
          (hdest.compatV hD hwdest_a.toL (hwdest.substSymbolicIds ρ)).symm)
      obtain ⟨Ω_a', hwrite_a, hΩ_a⟩ := hEr.write houtrel (hwrite.substSymbolicIds ρ)
      refine ⟨Ω', Ω_a', hOut, ?_, hΩ_a,
        envWrite_wellFormed hD hwrite (envAccess_read ha) (hstates ops.length (by omega)) hc,
        envWrite_wellFormed hD hwrite_a (envAccess_read ha_a) hEw hc_a⟩
      simp only [statementWithSymbolicIds, hmap]
      refine .call (m := ops.length) (Ωs := List.ofFn Es) (υs := List.ofFn ts) rfl hd hα hty
        (by simp) (by simpa only [List.length_map] using hinputs) rfl hαlive hargsLive
        hargsWF hconstraints hmv hcp hfg (by simp) (by simpa using hEs) (by simp) ?_ ?_
        (by rw [BC.Ty.subst_funSubstParams]; exact hout) ha_a hdrop_a hc_a hwrite_a rfl
      · intro k hk
        have hk' : k < ops.length := by simpa only [List.length_map] using hk
        simpa only [List.getElem_ofFn, List.getElem_map, Fin.castSucc, Fin.castAdd,
          Fin.castLE, Fin.succ] using (hPs ⟨k, hk'⟩).1
      · intro k hk
        have hk' : k < ops.length := by simpa only [List.length_map] using hk
        have hki : k < f_d.inputs.length := by omega
        have hmem : f_d.inputs[k] ∈ f_d.inputs := List.getElem_mem hki
        have hwt := hdecltypes f_d.inputs[k].2
          (List.mem_append_left _ (List.mem_map.mpr
            ⟨f_d.inputs[k], List.mem_append_left _ hmem, rfl⟩))
        have hsymbol := hdeclsymbols f_d.inputs[k].2
          (List.mem_append_left _ (List.mem_map.mpr ⟨f_d.inputs[k], hmem, rfl⟩))
        have hwtarg := substFunDecl_wellFormed (αs := αs) hD hty hargsWF' hwt
        have hcl_t := hwtarg.closed
        have hargk := hargs k hk'
        rw [BC.Ty.subst_funSubstParams] at hargk
        have hsubρ := hargk.substSymbolicIds_of_compatRec hD
          (compat_substSymbolicIds_cond ρ) (hvals k hk').toL (hvals k hk').closed hcl_t
        have hargrel := substFunDecl_substSymbolicIds_layout (αs := αs) ρ hD hty.symm hargsWF' hwt
          hsymbol
        rw [hmap] at hargrel
        have h₀ := ((hPs ⟨k, hk'⟩).2.1.subtypeV hD Δ Γ ∅ (hPs ⟨k, hk'⟩).2.2
          ((hvals k hk').substSymbolicIds ρ)).1
        have h₁ := (hargrel.subtypeV hD Δ Γ ∅ (hwtarg.toV.substSymbolicIds ρ) hwtarg.toV).1
        rw [BC.Ty.subst_funSubstParams]
        simpa only [List.getElem_ofFn] using h₀.trans (hsubρ.trans h₁)
  | assign he | abort he | nop he | «return» he | «break» he | «continue» he
  | free he | switch he | matchCons he | matchAdt he | matchVariants he | loop he
  | switchSymbolic he | callPtr he => cases he

/-- `Eval-CallPtr` under a symbol renaming, along a layout equivalence. The pointer
    read in the actual environment is only layout-equivalent to the renamed one: its
    components are compared after opening at the call's lifetime arguments. -/
theorem evalCallPtr_renameSymbolicIds_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω : BC.Env} {p : BC.Place} {op : BC.Operand} {αs : List Lifetime}
    {ops : List BC.Operand} {Out : Set BC.Outcome}
    (ρ : SymbolicId → SymbolicId) (hD : D.WellFormed)
    (he : BC.EvalStmt D Δ Γ Ω (.callPtr p op αs ops) Out)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (Ω.substSymbolicIds ρ)) :
    ∃ Ω' Ω_a',
      Out = {.state .unit Γ Ω'} ∧
      BC.EvalStmt D Δ Γ Ω_a (statementWithSymbolicIds ρ (.callPtr p op αs ops))
        {.state .unit Γ Ω_a'} ∧
      BC.Env.LayoutEquivalent D Ω_a' (Ω'.substSymbolicIds ρ) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ) ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ) := by
  cases he with
  | @callPtr _ _ _ _ p₀ op₀ ops₀ m τ_out τ'_out τ_dest π_dest Ω' n C C_o αs₀ τs τs' Ωs υs
      he hΩs hop hαlen hαlive hτs' hτout hC hsat hcllive hcloutlive hmops hmτs hlenτs' hυs hops
      hargs ha hdrop hc hwrite hOut =>
      injection he with hp hopeq hαeq hopseq
      subst hp; subst hopeq; subst hαeq; subst hopseq; subst hτout; subst hmops
      have hτs'eq : τs' = τs.map (BC.Ty.open (αs.map some)) := by
        apply List.ext_getElem?
        intro k
        rw [List.getElem?_map]
        cases hk : τs[k]? with
        | none =>
            have hle := List.getElem?_eq_none_iff.mp hk
            exact List.getElem?_eq_none_iff.mpr (by omega)
        | some τ_k =>
            obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hk
            simpa only [Option.map_some] using hτs' k hk'
      subst hτs'eq
      obtain ⟨hwfn, hw₁⟩ := evalOp_wellFormed hD hop hw
      obtain ⟨-, hwτs, hwτout⟩ := hwfn.toLayout.fnPtr_at hD (γs := αs) hαlen
      have hwout : (τ_out.open (αs.map some)).WellFormedV D Δ := hwτout.toV
      have hstates : ∀ k (hk : k ≤ ops.length), ∀ q ∈ Ωs[k].bindings, q.2.WellFormedV D Δ := by
        intro k
        induction k with
        | zero => intro _; exact hw₁
        | succ k ih =>
            intro hk
            exact (evalOp_wellFormed hD (hops k (by omega)) (ih (by omega))).2
      have hvals : ∀ k (hk : k < ops.length), υs[k].WellFormedV D Δ := by
        intro k hk
        exact (evalOp_wellFormed hD (hops k hk) (hstates k (by omega))).1
      have hwdest := envAccess_wellFormed (hstates ops.length le_rfl) ha
      obtain ⟨v₀, E₁, hop_a, hv₀, hE₁, hwv₀, hwE₁⟩ :=
        evalOp_renameSymbolicIds_layout ρ hD hop hw Ω_a hwa hr
      simp only [BC.Ty.substSymbolicIds] at hv₀
      obtain ⟨τsa, τa, rfl, hlenτa, hτsa, hτa⟩ := hv₀.fnPtr_right
      simp only [List.length_map] at hlenτa
      obtain ⟨-, hwτsa, hwτa⟩ := hwv₀.toLayout.fnPtr_at hD (γs := αs) hαlen
      have houtrel : BC.Ty.LayoutEquivalent D (τa.open (αs.map some))
          ((τ_out.open (αs.map some)).substSymbolicIds ρ) := by
        rw [BC.Ty.substSymbolicIds_openBody]
        exact hτa αs hαlen
      have hwouta : (τa.open (αs.map some)).WellFormedV D Δ := hwτa.toV
      have hargrel : ∀ k (hk : k < τsa.length) (hk' : k < τs.length),
          BC.Ty.LayoutEquivalent D (τsa[k].open (αs.map some))
            ((τs[k].open (αs.map some)).substSymbolicIds ρ) := by
        intro k hk hk'
        rw [BC.Ty.substSymbolicIds_openBody]
        have h := hτsa αs hαlen k hk (by simpa using hk')
        rwa [List.getElem_map] at h
      have hcllive_a : ∀ k (hk : k < (τsa.map (BC.Ty.open (αs.map some))).length),
          BC.Ty.LiveLifetimes Γ (τsa.map (BC.Ty.open (αs.map some)))[k] := by
        intro k hk
        have hk₀ : k < τsa.length := by simpa using hk
        have hk' : k < τs.length := by omega
        have hsrc := hcllive k (by simpa using hk')
        simp only [List.getElem_map] at hsrc ⊢
        exact (LLBCA.BC.Ty.LayoutEquivalent.allLive_iff (hargrel k hk₀ hk') Γ).mpr
          (BC.Ty.allLive_substSymbolicIds ρ _ hsrc)
      have hcloutlive_a : BC.Ty.LiveLifetimes Γ (τa.open (αs.map some)) :=
        (LLBCA.BC.Ty.LayoutEquivalent.allLive_iff houtrel Γ).mpr
          (BC.Ty.allLive_substSymbolicIds ρ _ hcloutlive)
      obtain ⟨Es, ts, hEs, hRs, hPs⟩ := related_operand_chain
        (n := ops.length)
        (fun i E => (∀ q ∈ E.bindings, q.2.WellFormedV D Δ) ∧
          BC.Env.LayoutEquivalent D E ((Ωs[i.val]'(by omega)).substSymbolicIds ρ))
        (fun i E v E' => BC.EvalOp D Δ Γ E
          (operandWithSymbolicIds ρ ops[i.val]) v E' ∧
          BC.Ty.LayoutEquivalent D v ((υs[i.val]'(by omega)).substSymbolicIds ρ) ∧
          v.WellFormedV D Δ)
        (fun i E hi => by
          obtain ⟨v, E', he, hv, hE', hwv, hwE'⟩ :=
            evalOp_renameSymbolicIds_layout ρ hD (hops i.val i.isLt)
              (hstates i.val (by omega)) E hi.1 hi.2
          exact ⟨v, E', ⟨he, hv, hwv⟩, hwE', hE'⟩)
        E₁ ⟨hwE₁, hE₁⟩
      have hEm : (List.ofFn Es)[ops.length]'(by simp) = Es ⟨ops.length, by omega⟩ := by
        simp only [List.getElem_ofFn]
      have hEw : ∀ q ∈ ((List.ofFn Es)[ops.length]'(by simp)).bindings,
          q.2.WellFormedV D Δ := by
        rw [hEm]
        exact (hRs ⟨ops.length, by omega⟩).1
      have hEr : BC.Env.LayoutEquivalent D ((List.ofFn Es)[ops.length]'(by simp))
          (Ωs[ops.length].substSymbolicIds ρ) := by
        rw [hEm]
        exact (hRs ⟨ops.length, by omega⟩).2
      obtain ⟨dest, ha_a, hdest⟩ := hEr.access (ha.substSymbolicIds ρ)
      have hwdest_a := envAccess_wellFormed hEw ha_a
      have hdropρ := hdrop.substSymbolicIds_of_compatRec hD (compat_substSymbolicIds_cond ρ)
        hwdest.toL hwdest.closed
      have hdrop_a := hdest.symm.forgettableV hD (hwdest.substSymbolicIds ρ) hwdest_a hdropρ
      have hc_a := (houtrel.compatV hD hwouta.toL (hwout.substSymbolicIds ρ)).trans
        ((compat_substSymbolicIdsV hc hwout hwdest ρ).trans
          (hdest.compatV hD hwdest_a.toL (hwdest.substSymbolicIds ρ)).symm)
      obtain ⟨Ω_a', hwrite_a, hΩ_a⟩ := hEr.write houtrel (hwrite.substSymbolicIds ρ)
      refine ⟨Ω', Ω_a', hOut, ?_, hΩ_a,
        envWrite_wellFormed hD hwrite (envAccess_read ha) (hstates ops.length le_rfl) hc,
        envWrite_wellFormed hD hwrite_a (envAccess_read ha_a) hEw hc_a⟩
      simp only [statementWithSymbolicIds]
      have hE0 : (List.ofFn Es)[0]'(by simp) = E₁ := by
        simp only [List.getElem_ofFn]
        exact hEs
      refine .callPtr (m := ops.length) (Ωs := List.ofFn Es) (υs := List.ofFn ts)
        (τs' := τsa.map (BC.Ty.open (αs.map some)))
        rfl (by simp) (by rw [hE0]; exact hop_a) hαlen hαlive ?_ rfl hC hsat hcllive_a
        hcloutlive_a (by simp) (by simp only [List.length_map]; omega) (by simp) (by simp) ?_ ?_
        ha_a hdrop_a hc_a hwrite_a rfl
      · intro k hk
        simp only [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some]
      · intro k hk
        have hk' : k < ops.length := by simpa only [List.length_map] using hk
        simpa only [List.getElem_ofFn, List.getElem_map, Fin.castSucc, Fin.castAdd,
          Fin.castLE, Fin.succ] using (hPs ⟨k, hk'⟩).1
      · intro k hk
        have hk₀ : k < ops.length := by simpa only [List.length_map] using hk
        have hka : k < τsa.length := by omega
        have hk' : k < τs.length := by omega
        have hw₀_k : (τs[k].open (αs.map some)).WellFormedV D Δ :=
          (hwτs _ (List.getElem_mem hk')).toV
        have hwa_k : (τsa[k].open (αs.map some)).WellFormedV D Δ :=
          (hwτsa _ (List.getElem_mem hka)).toV
        have hargk := hargs k hk₀
        simp only [List.getElem_map] at hargk
        have hsubρ := hargk.substSymbolicIds_of_compatRec
          hD (compat_substSymbolicIds_cond ρ) (hvals k hk₀).toL (hvals k hk₀).closed hw₀_k.closed
        have h₀ := ((hPs ⟨k, hk₀⟩).2.1.subtypeV hD Δ Γ ∅ (hPs ⟨k, hk₀⟩).2.2
          ((hvals k hk₀).substSymbolicIds ρ)).1
        have h₁ := ((hargrel k hka hk').subtypeV hD Δ Γ ∅ hwa_k (hw₀_k.substSymbolicIds ρ)).2
        simpa only [List.getElem_ofFn, List.getElem_map] using h₀.trans (hsubρ.trans h₁)
  | assign he | abort he | nop he | «return» he | «break» he | «continue» he
  | free he | switch he | matchCons he | matchAdt he | matchVariants he | loop he
  | switchSymbolic he | call he => cases he

end BorrowCheck.LLBCA.Call

end
