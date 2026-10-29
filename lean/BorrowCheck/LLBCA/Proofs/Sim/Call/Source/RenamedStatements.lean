module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedStatements
public import BorrowCheck.BC.Proofs.EndRename
import all BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedOperands

/-! # Evaluation along a layout equivalence

The checking map of a callee body under a symbol renaming (`renamedCheckingBodyMap`)
replays the source evaluation in an environment which is only layout-equivalent to the
renamed source environment. This file transports the reorganizations along such a layout
equivalence (`Reorg.layoutEquivalent`); the lifetime-ending part keeps the very same
result (`Value.LayoutEquivalent.endLifetimes_left`): ending may replace the layout
annotations by any compatible ones. Proof-only. -/

@[expose] public section

namespace BorrowCheck.BC

/-- Ending the lifetimes of a layout-equivalent value may produce the same result:
    `End-Bottom` and `End-Cons` replace the layout annotations by any compatible ones,
    and the binder of a function pointer is opened at lifetimes fresh for both values
    (`Value.EndLifetimes.fnPtr_at`). -/
theorem Value.LayoutEquivalent.endLifetimes_left
    {D : DeclCtx} {v w : Value} (h : LayoutEquivalent D v w) :
    ∀ {Γ : LftCtx} {u : Value}, EndLifetimes D Γ w u → EndLifetimes D Γ v u := by
  induction h with
  | refl hv =>
      subst hv
      exact fun he => he
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | tuple he hu hl hh =>
          cases he
          exact .tuple rfl hu (hlen.trans hl) (fun i hi => ih i hi (hh i (by omega)))
      | lit he | var he | adt he | cons he | mutBorrowDead he | mutBorrowLive he
      | shrBorrowDead he | shrBorrowLive he | mutLoanDead he | mutLoanLive he
      | shrLoanDead he | shrLoanLive he | resBorrow he | resLoan he | box he
      | bot he | symbolic he | ifThenElse he | fnPtr he => cases he
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | mutBorrowDead he hu hd hep hec =>
          cases he
          exact .mutBorrowDead rfl hu hd (ihp hep) (ihc hec)
      | mutBorrowLive he hu hl hep hec =>
          cases he
          exact .mutBorrowLive rfl hu hl (ihp hep) (ihc hec)
      | lit he | var he | tuple he | adt he | cons he
      | shrBorrowDead he | shrBorrowLive he | mutLoanDead he | mutLoanLive he
      | shrLoanDead he | shrLoanLive he | resBorrow he | resLoan he | box he
      | bot he | symbolic he | ifThenElse he | fnPtr he => cases he
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | shrBorrowDead he hu hd hh =>
          cases he
          exact .shrBorrowDead rfl hu hd (ih hh)
      | shrBorrowLive he hu hl hh =>
          cases he
          exact .shrBorrowLive rfl hu hl (ih hh)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | mutLoanDead he | mutLoanLive he
      | shrLoanDead he | shrLoanLive he | resBorrow he | resLoan he | box he
      | bot he | symbolic he | ifThenElse he | fnPtr he => cases he
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | mutLoanDead he hu hd hh =>
          cases he
          exact .mutLoanDead rfl hu hd (ih hh)
      | mutLoanLive he hu hl hh =>
          cases he
          exact .mutLoanLive rfl hu hl (ih hh)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | shrLoanDead he | shrLoanLive he | resBorrow he | resLoan he | box he
      | bot he | symbolic he | ifThenElse he | fnPtr he => cases he
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | shrLoanDead he hu hd hh =>
          cases he
          exact .shrLoanDead rfl hu hd (ih hh)
      | shrLoanLive he hu hl hh =>
          cases he
          exact .shrLoanLive rfl hu hl (ih hh)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | resBorrow he | resLoan he | box he
      | bot he | symbolic he | ifThenElse he | fnPtr he => cases he
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | resBorrow he hu hα hβ hep hef =>
          cases he
          exact .resBorrow rfl hu hα hβ (ihp hep) (ihf hef)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
      | resLoan he | box he | bot he | symbolic he | ifThenElse he | fnPtr he => cases he
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | resLoan he hu hα hβ hep hec hef =>
          cases he
          exact .resLoan rfl hu hα hβ (ihp hep) (ihc hec) (ihf hef)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
      | resBorrow he | box he | bot he | symbolic he | ifThenElse he | fnPtr he => cases he
  | box hv hw h ih =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | box he hu hh =>
          cases he
          exact .box rfl hu (ih hh)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
      | resBorrow he | resLoan he | bot he | symbolic he | ifThenElse he | fnPtr he => cases he
  | adt hv hw hd hlen hs ih =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | adt he hu hlα hα hl hh =>
          cases he
          exact .adt rfl hu hlα hα (hlen.trans hl) (fun i hi => ih i hi (hh i (by omega)))
      | lit he | var he | tuple he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
      | resBorrow he | resLoan he | box he | bot he | symbolic he | ifThenElse he
      | fnPtr he => cases he
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | cons he hu hlt hh hlf hf =>
          cases he
          exact .cons rfl hu (hlent.trans hlt)
            (fun i hi => (ht i hi).trans (hh i (by omega)))
            (hlen.trans hlf) (fun i hi => ih i hi (hf i (by omega)))
      | lit he | var he | tuple he | adt he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
      | resBorrow he | resLoan he | box he | bot he | symbolic he | ifThenElse he
      | fnPtr he => cases he
  | bot hv hw hc =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | bot he hu hh =>
          cases he
          exact .bot rfl hu (hc.trans hh)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
      | resBorrow he | resLoan he | box he | symbolic he | ifThenElse he | fnPtr he => cases he
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | ifThenElse he hu hh₀ hh₁ =>
          cases he
          exact .ifThenElse rfl hu (iha hh₀) (ihb hh₁)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
      | resBorrow he | resLoan he | box he | bot he | symbolic he | fnPtr he => cases he
  | @fnPtr v w n C τs τs' τ τ' hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      intro Γ u he
      obtain ⟨βs, hfr⟩ := Fresh.exists (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
        (Value.fnPtr n C τs' τ').allLifetimes ∪ u.allLifetimes) n
      have hfr_w : Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs' τ').allLifetimes ∪
          u.allLifetimes) := hfr.mono fun x hx => by
        simp only [Finset.mem_union] at hx ⊢
        tauto
      have hfr_v : Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes) :=
        hfr.mono fun x hx => by
          simp only [Finset.mem_union] at hx ⊢
          tauto
      obtain ⟨τs'', τ''₀, hlen'', hends, hend, hC, rfl⟩ := he.fnPtr_at hfr_w
      exact .fnPtr rfl rfl hfr_v rfl (hlen.trans hlen'') (by simp only [List.length_map]; omega)
        (fun k hk => ihs βs hfr.1 k hk (hends k (by omega)))
        (fun k hk => by simp only [List.getElem_map]) (ih βs hfr.1 hend) rfl hC rfl

/-- `Value.LayoutEquivalent.endLifetimes_left`, binding by binding. -/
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

/-- A binding's lifetimes are lifetimes of its environment. -/
theorem Env.allLifetimes_of_mem {Ω : Env} {p : String × Value} (hp : p ∈ Ω.bindings) :
    p.2.allLifetimes ⊆ Ω.allLifetimes := by
  unfold Env.allLifetimes
  have hacc : ∀ (l : List (String × Value)) (acc : Finset Lifetime),
      acc ⊆ l.foldl (fun acc (_, τ) => acc ∪ τ.allLifetimes) acc := by
    intro l
    induction l with
    | nil => intro acc; exact subset_refl _
    | cons q l ih => intro acc; exact Finset.subset_union_left.trans (ih _)
  have key : ∀ (l : List (String × Value)) (acc : Finset Lifetime), p ∈ l →
      p.2.allLifetimes ⊆ l.foldl (fun acc (_, τ) => acc ∪ τ.allLifetimes) acc := by
    intro l
    induction l with
    | nil => intro acc h; cases h
    | cons q l ih =>
        intro acc h
        rcases List.mem_cons.mp h with rfl | h
        · exact Finset.subset_union_right.trans (hacc l _)
        · exact ih _ h
  exact key _ ∅ hp

/-- The lifetimes of a renamed environment are the renamed lifetimes. -/
theorem Env.allLifetimes_substLifetimes (f : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimes f).allLifetimes = Ω.allLifetimes.image f := by
  unfold Env.allLifetimes Env.substLifetimes
  simp only
  have key : ∀ (l : List (String × Value)) (acc : Finset Lifetime),
      (l.map fun p => (p.1, p.2.substLifetimes f)).foldl
          (fun acc (_, τ) => acc ∪ τ.allLifetimes) (acc.image f) =
        (l.foldl (fun acc (_, τ) => acc ∪ τ.allLifetimes) acc).image f := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons q l ih =>
        intro acc
        simp only [List.map_cons, List.foldl_cons, Value.allLifetimes_substLifetimes,
          ← Finset.image_union]
        exact ih _
  have := key Ω.bindings ∅
  simpa only [Finset.image_empty] using this

/-- **Freshening the layout annotations**: lifetimes of `Β`, fresh for `Γ` and for an
    environment `Ω`, are renamed away from a layout-equivalent environment `Ω_a` by
    Reorg-SubstLifetimes swaps with fresh lifetimes. They occur in `Ω_a` only in its layout
    annotations, so the swaps fix `Γ` and keep `Ω_a` layout-equivalent to `Ω`. -/
theorem Reorg.freshenLayout {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {Β : Finset Lifetime} (hD : D.WellFormed)
    (hΒΓ : Β ∩ Γ.lifetimes = ∅) (hΒΩ : Β ∩ Ω.allLifetimes = ∅) :
    ∀ (n : Nat) (Ω_a : Env), (Β ∩ Ω_a.allLifetimes).card = n →
      (∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ) → Env.LayoutEquivalent D Ω_a Ω →
      ∃ Ω_b, Reorg D Δ Γ Ω_a Γ Ω_b ∧ Env.LayoutEquivalent D Ω_b Ω ∧
        (∀ p ∈ Ω_b.bindings, p.2.WellFormedV D Δ) ∧ Β ∩ Ω_b.allLifetimes = ∅ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Ω_a hn hwa hr
    by_cases h0 : Β ∩ Ω_a.allLifetimes = ∅
    · exact ⟨Ω_a, .refl, hr, hwa, h0⟩
    obtain ⟨β, hβ⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    obtain ⟨hβΒ, hβΩa⟩ := Finset.mem_inter.mp hβ
    obtain ⟨β', hβ'⟩ := Infinite.exists_notMem_finset
      (Β ∪ Γ.lifetimes ∪ Ω.allLifetimes ∪ Ω_a.allLifetimes)
    simp only [Finset.mem_union, not_or] at hβ'
    obtain ⟨⟨⟨hβ'Β, hβ'Γ⟩, hβ'Ω⟩, hβ'Ωa⟩ := hβ'
    have hne : β' ≠ β := fun h => hβ'Β (h ▸ hβΒ)
    set σ : Lifetime → Lifetime := ⇑(Equiv.swap β β') with hσ
    have hinj : Function.Injective σ := (Equiv.swap β β').injective
    have hfix : ∀ x, x ≠ β → x ≠ β' → σ x = x := fun x h₁ h₂ =>
      Equiv.swap_apply_of_ne_of_ne h₁ h₂
    have hβΓ : β ∉ Γ.lifetimes := fun h =>
      Finset.notMem_empty β (hΒΓ ▸ Finset.mem_inter.mpr ⟨hβΒ, h⟩)
    have hΓfix : LftCtx.substLifetimes σ Γ = Γ :=
      LftCtx.substLifetimes_eq_self (ρ := Equiv.swap β β') fun x hx =>
        hfix x (fun h => hβΓ (h ▸ hx)) (fun h => hβ'Γ (h ▸ hx))
    have hfrozen : ∀ α ∈ Γ.frozen, σ α = α := fun α hα => by
      have hl : α ∈ Γ.lifetimes := by simp [LftCtx.lifetimes, hα]
      exact hfix α (fun h => hβΓ (h ▸ hl)) (fun h => hβ'Γ (h ▸ hl))
    have hstep : DirectReorg D Δ Γ Ω_a Γ (Ω_a.substLifetimes σ) :=
      .substLifetimes hinj hfrozen hΓfix rfl
    have hwa₁ := LLBCA.Call.directReorg_wellFormed_full hD hstep hwa
    have hΩfix : ∀ q ∈ Ω.bindings, q.2.substLifetimes σ = q.2 := by
      intro q hq
      apply Value.substLifetimes_eq_self
      intro x hx
      have hxΩ := Env.allLifetimes_of_mem hq hx
      refine hfix x (fun h => ?_) (fun h => hβ'Ω (h ▸ hxΩ))
      exact Finset.notMem_empty β (hΒΩ ▸ Finset.mem_inter.mpr ⟨hβΒ, h ▸ hxΩ⟩)
    have hr₁ : Env.LayoutEquivalent D (Ω_a.substLifetimes σ) Ω := by
      unfold Env.LayoutEquivalent at hr ⊢
      simp only [Env.substLifetimes]
      rw [List.forall₂_map_left_iff]
      have key : ∀ {ps qs : List (String × Value)},
          List.Forall₂ (fun p q => p.1 = q.1 ∧ Value.LayoutEquivalent D p.2 q.2) ps qs →
          (∀ q ∈ qs, q.2.substLifetimes σ = q.2) →
          List.Forall₂ (fun p q => p.1 = q.1 ∧
            Value.LayoutEquivalent D (p.2.substLifetimes σ) q.2) ps qs := by
        intro ps qs h
        induction h with
        | nil => intro _; exact .nil
        | @cons p q ps qs hpq _ ih =>
            intro hq
            refine .cons ⟨hpq.1, ?_⟩ (ih fun q' h' => hq q' (List.mem_cons_of_mem _ h'))
            have := hpq.2.substLifetimes σ
            rwa [hq q List.mem_cons_self] at this
      exact key hr hΩfix
    have hlt : (Β ∩ (Ω_a.substLifetimes σ).allLifetimes).card < n := by
      rw [← hn]
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun he => ?_⟩
      · intro x hx
        obtain ⟨hxΒ, hx⟩ := Finset.mem_inter.mp hx
        rw [Env.allLifetimes_substLifetimes] at hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        by_cases hyβ : y = β
        · subst hyβ
          exact absurd (by simpa [hσ] using hxΒ) hβ'Β
        by_cases hyβ' : y = β'
        · subst hyβ'
          exact absurd hy hβ'Ωa
        rw [hfix y hyβ hyβ'] at hxΒ ⊢
        exact Finset.mem_inter.mpr ⟨hxΒ, hy⟩
      · have hβmem : β ∈ Β ∩ (Ω_a.substLifetimes σ).allLifetimes := he ▸ hβ
        obtain ⟨-, hβ₁⟩ := Finset.mem_inter.mp hβmem
        rw [Env.allLifetimes_substLifetimes] at hβ₁
        obtain ⟨y, hy, hyβ⟩ := Finset.mem_image.mp hβ₁
        have : y = β' := by
          apply hinj
          rw [hyβ]
          simp [hσ]
        exact hβ'Ωa (this ▸ hy)
    obtain ⟨Ω_b, hreorg, hrb, hwb, hfresh⟩ :=
      ih _ hlt (Ω_a.substLifetimes σ) rfl hwa₁ hr₁
    exact ⟨Ω_b, Relation.ReflTransGen.head hstep hreorg, hrb, hwb, hfresh⟩

/-- One reorganization step transported along a layout equivalence of the source
    environment. -/
theorem DirectReorg.layoutEquivalent
    {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' Ω_a : Env}
    (hD : D.WellFormed) (he : DirectReorg D Δ Γ Ω Γ' Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : Env.LayoutEquivalent D Ω_a Ω) :
    ∃ Ω_a', Reorg D Δ Γ Ω_a Γ' Ω_a' ∧
      Env.LayoutEquivalent D Ω_a' Ω' ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ) := by
  have wrap : ∀ {Ω_a'}, DirectReorg D Δ Γ Ω_a Γ' Ω_a' → Env.LayoutEquivalent D Ω_a' Ω' →
      ∃ Ω_a', Reorg D Δ Γ Ω_a Γ' Ω_a' ∧ Env.LayoutEquivalent D Ω_a' Ω' ∧
        (∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ) := fun he hr =>
    ⟨_, .single he, hr, LLBCA.Call.directReorg_wellFormed_full hD he hwa⟩
  cases he with
  | endLifetimes hg hend hfinish hΓ =>
      have he' : DirectReorg D Δ Γ Ω_a Γ' Ω' :=
        .endLifetimes hg (hr.symm.endable hD hw hwa hend) (hr.endLifetimes_left hfinish) hΓ
      exact ⟨Ω', .single he', .refl Ω', LLBCA.Call.directReorg_wellFormed_full hD he' hwa⟩
  | subtype hΓ hs hv =>
      have he' : DirectReorg D Δ Γ Ω_a Γ' Ω' := .subtype hΓ (hr.subtype_leftV hD hwa hw hs) hv
      exact ⟨Ω', .single he', .refl Ω', LLBCA.Call.directReorg_wellFormed_full hD he' hwa⟩
  | @subtypeExists Α Β C Γ₁ Γ'' hΑ hΑf hcons hΒ hC hΓ₁ hsub hΓ'' hval hΓ' =>
      have hΒs := hΒ
      rw [Finset.inter_union_distrib_left, Finset.union_eq_empty] at hΒs
      -- Reorg-SubstLifetimes swaps rename `Β` away from the layout annotations of `Ω_a`.
      obtain ⟨Ω_b, hfr, hrb, hwb, hfresh⟩ :=
        Reorg.freshenLayout (Δ := Δ) hD hΒs.1 hΒs.2 _ Ω_a rfl hwa hr
      have hsub' : ExtEnvSubtype D Δ Γ₁ Ω_b Ω' := by
        -- TODO(exadt-w3): the extended environment subtyping `hsub` (in `Γ₁`) with the
        -- layout-equivalent left endpoint `Ω_b` (`hrb`): the extended counterpart of
        -- `LayoutEquivalent.subtype_leftV`. Needs a dedicated induction on `ExtSubtype` carrying
        -- "every left component copied to the right is free of the forbidden lifetimes of its
        -- split context" (rules such as ResBorrow-Activate, Shared-ResLoan(-Activate),
        -- MutBorrow-Exists copy a left component; it is then related to its layout-equivalent
        -- counterpart by `ExtSubtype.of_layout`), justified by the validity of `Ω'` in `Γ''`
        -- (no `Α` survives) and by `Β ∩ lifetimes(Ω) = ∅`; components with forbidden lifetimes
        -- occur only in positions the rules drop (Bot, Shared-Bot, dead loans), where layout
        -- equivalence suffices. The `ExpandRel` induction (`ExtRenameSymbols`) does not apply:
        -- it needs whole left endpoints free of forbidden lifetimes.
        sorry
      have hfreshb : Β ∩ (Γ.lifetimes ∪ Ω_b.allLifetimes) = ∅ := by
        rw [Finset.inter_union_distrib_left, hΒs.1, hfresh, Finset.union_empty]
      have he' : DirectReorg D Δ Γ Ω_b Γ' Ω' :=
        .subtypeExists hΑ hΑf hcons hfreshb hC hΓ₁ hsub' hΓ'' hval hΓ'
      exact ⟨Ω', hfr.tail he', .refl Ω', LLBCA.Call.directReorg_wellFormed_full hD he' hwb⟩
  | equiv hle hge hΩ =>
      subst Ω'
      exact wrap (.equiv hle hge rfl) hr
  | freshLifetime hf hΓ hΩ =>
      subst Ω'
      exact wrap (.freshLifetime hf hΓ rfl) hr
  | addConstraint hα hβ hΓ hΩ =>
      subst Ω'
      exact wrap (.addConstraint hα hβ hΓ rfl) hr
  | collapseLifetimes hm he hn hf hΓ hΩ =>
      subst Ω'
      exact wrap (.collapseLifetimes hm he hn hf hΓ rfl)
        (hr.substLifetimes hD _ (fun p hp => (hwa p hp).toL) (fun p hp => (hw p hp).toL))
  | substLifetimes hi hf hΓ hΩ =>
      subst Ω'
      exact wrap (.substLifetimes hi hf hΓ rfl)
        (hr.substLifetimes hD _ (fun p hp => (hwa p hp).toL) (fun p hp => (hw p hp).toL))
  | freshSymbolic hf ha hwrite hΓ =>
      obtain ⟨v, ha', hv⟩ := hr.access ha
      obtain rfl := hv.eq_of_lit_right
      obtain ⟨Ω_a', hwrite', hr'⟩ := hr.write (.refl rfl) hwrite
      exact wrap (.freshSymbolic (hr.symbols ▸ hf) ha' hwrite' hΓ) hr'
  | addIfThenElseTrue hg ha hc hl hwτ hwrite hΓ =>
      obtain ⟨guard, hg', hguard⟩ := hr.access hg
      obtain rfl := hguard.eq_of_symbolic_right
      obtain ⟨v, ha', hτ⟩ := hr.access ha
      have hv' := LLBCA.Call.envAccess_wellFormed hwa ha'
      have hτw := LLBCA.Call.envAccess_wellFormed hw ha
      have hc' := (hτ.compatV hD hv'.toL hτw).trans hc
      obtain ⟨Ω_a', hwrite', hr'⟩ :=
        hr.write (.ifThenElse rfl rfl hτ (.refl rfl)) hwrite
      exact wrap (.addIfThenElseTrue hg' ha' hc' hl hwτ hwrite' hΓ) hr'
  | addIfThenElseFalse hg ha hc hl hwτ hwrite hΓ =>
      obtain ⟨guard, hg', hguard⟩ := hr.access hg
      obtain rfl := hguard.eq_of_symbolic_right
      obtain ⟨v, ha', hτ⟩ := hr.access ha
      have hv' := LLBCA.Call.envAccess_wellFormed hwa ha'
      have hτw := LLBCA.Call.envAccess_wellFormed hw ha
      have hc' := (hτ.compatV hD hv'.toL hτw).trans hc
      obtain ⟨Ω_a', hwrite', hr'⟩ :=
        hr.write (.ifThenElse rfl rfl (.refl rfl) hτ) hwrite
      exact wrap (.addIfThenElseFalse hg' ha' hc' hl hwτ hwrite' hΓ) hr'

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
        exact ⟨Ω_a', hi.trans he', hr', hw',
          LLBCA.Call.directReorg_wellFormed_full hD hstep hws⟩
  obtain ⟨Ω_a', he', hr', hw', -⟩ := key he hw Ω_a hwa hr
  exact ⟨Ω_a', he', hr', hw'⟩

/-- Inversion of a layout equivalence with a function pointer on the right. -/
theorem Value.LayoutEquivalent.fnPtr_right {D : DeclCtx} {v : Value} {n : Nat}
    {C : List LftVarConstraint} {τs : List Value} {τ : Value}
    (h : LayoutEquivalent D v (.fnPtr n C τs τ)) :
    ∃ τs' τ', v = .fnPtr n C τs' τ' ∧ τs'.length = τs.length ∧
      (∀ βs : List Lifetime, βs.length = n → ∀ i (hi : i < τs'.length) (hi' : i < τs.length),
        LayoutEquivalent D (τs'[i].openBody (βs.map some)) (τs[i].openBody (βs.map some))) ∧
      (∀ βs : List Lifetime, βs.length = n →
        LayoutEquivalent D (τ'.openBody (βs.map some)) (τ.openBody (βs.map some))) := by
  cases h with
  | refl he => exact ⟨τs, τ, he, rfl, fun _ _ _ _ _ => .refl rfl, fun _ _ => .refl rfl⟩
  | fnPtr hv hw hlen hs ht =>
      cases hw
      exact ⟨_, _, hv, hlen, fun βs hβ i hi _ => hs βs hβ i hi, ht⟩
  | tuple hv hw | mutBorrow hv hw | shrBorrow hv hw | mutLoan hv hw | shrLoan hv hw
  | resBorrow hv hw | resLoan hv hw | box hv hw | adt hv hw | cons hv hw
  | bot hv hw | ifThenElse hv hw => cases hw

end BorrowCheck.BC

namespace BorrowCheck.LLBCA.Call

/-- Rvalue evaluation preserves the well-formedness of the environment and produces a
    well-formed value. -/
theorem evalRv_wellFormed
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : BC.Env} {rv : BC.Rvalue} {τ : BC.Value}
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
      refine ⟨BC.Value.WellFormedV.mutBorrow_iff.mpr ⟨hc, hwpF.toV, hwc, trivial⟩,
        envWrite_wellFormed hD hwrite (envAccess_read ha) hw (.mutLoan (α := some _) rfl hc)⟩
  | resBorrow hrv hτ ha hα hβ hge hpc hpf hlp hlf hwrite =>
      subst hrv; subst hτ
      have hwc := envAccess_wellFormed hw ha
      have hwpF := hpc.wf_bwd hD hwc.toWF
      have hwfF := hpf.wf_fwd hD hwpF
      refine ⟨BC.Value.WellFormedV.resBorrow_iff.mpr ⟨hpf, hwpF.toV, hwfF.toV, trivial,
        trivial⟩, envWrite_wellFormed hD hwrite (envAccess_read ha) hw
          (.resLoan (α := some _) (β := some _) rfl hpc (hpc.symm.trans hpf) (.refl rfl))⟩
  | shrBorrowFresh hrv ha hb hge hss hl hwrite hτ =>
      subst hrv; subst hτ
      have hwa := envAccess_wellFormed hw ha
      exact ⟨BC.Value.WellFormedV.shrBorrow_iff.mpr ⟨(hss.wf_fwd hD hwa.toWF).toV, trivial⟩,
        envWrite_wellFormed hD hwrite (envAccess_read ha) hw (.shrLoan (α := some _) rfl (.refl
            rfl))⟩
  | shrBorrowBorrow hrv ha hb hge hproj hss hl hτ hΩ =>
      subst hrv; subst hτ; subst hΩ
      have hwl := (BC.Value.WellFormedV.shrBorrow_iff.mp (envAccess_wellFormed hw ha)).1
      have hwa := read_wellFormed (access_read hproj) hwl
      exact ⟨BC.Value.WellFormedV.shrBorrow_iff.mpr ⟨(hss.wf_fwd hD hwa.toWF).toV, trivial⟩, hw⟩
  | shrBorrowLoan hrv ha hb hge hproj hss hl hτ hΩ =>
      subst hrv; subst hτ; subst hΩ
      have hwl := (BC.Value.WellFormedV.shrLoan_iff.mp (envAccess_wellFormed hw ha)).1
      have hwa := read_wellFormed (access_read hproj) hwl
      exact ⟨BC.Value.WellFormedV.shrBorrow_iff.mpr ⟨(hss.wf_fwd hD hwa.toWF).toV, trivial⟩, hw⟩
  | boolNot hrv hop hτ =>
      subst hrv; subst hτ
      exact evalOp_wellFormed hD hop hw
  | binOpArith hrv hop₁ hop₂ hτ =>
      subst hrv; subst hτ
      exact evalOp_wellFormed hD hop₂ (evalOp_wellFormed hD hop₁ hw).2
  | binOpCmp hrv hop₁ hop₂ hτ =>
      subst hrv; subst hτ
      have hlit : (BC.Value.lit .bool).WellFormedV D Δ := by
        simp [BC.Value.WellFormedV, BC.Value.Closed, BC.Value.ClosedIn]
      exact ⟨hlit, (evalOp_wellFormed hD hop₂ (evalOp_wellFormed hD hop₁ hw).2).2⟩
  | binOpBoolCmp hrv hop₁ hop₂ hτ =>
      subst hrv; subst hτ
      exact evalOp_wellFormed hD hop₂ (evalOp_wellFormed hD hop₁ hw).2
  | new hrv hop hτ =>
      subst hrv; subst hτ
      obtain ⟨hwτ, hwΩ⟩ := evalOp_wellFormed hD hop hw
      exact ⟨BC.Value.WellFormedV.box_iff.mpr hwτ, hwΩ⟩
  | fnPtr hrv hf hlα hlτ hfresh hsig hshape hαs hΓ' hτl hτw hmove hforget hsym hτ hΩ =>
      subst hrv; subst hτ; subst hΩ
      rw [hsig, hf.fnSig_eq]
      exact ⟨(BC.FunDecl.sig_wellFormed hD hf _ _ hlτ hτw).toV, hw⟩

/-- The symbol-renaming compatibility condition of the namespace transports. -/
theorem compat_substSymbols_cond (ρ : SymbolId → SymbolId) {D : BC.DeclCtx} :
    ∀ {Δ : BC.TyVarCtx} {τ : BC.Value}, τ.WellFormedL D Δ → τ.LCv [] →
      BC.Compat D τ (τ.substSymbols ρ) :=
  fun hw hc => hw.compat_substSymbols hc ρ

/-- `BC.Compat.substSymbols` for values that are only closed and recursively well formed. -/
private theorem compat_substSymbolsV {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {v w : BC.Value}
    (h : BC.Compat D v w) (hv : v.WellFormedV D Δ) (hw : w.WellFormedV D Δ)
    (σ : SymbolId → SymbolId) :
    BC.Compat D (v.substSymbols σ) (w.substSymbols σ) :=
  h.substSymbolsRec hv.toL hw.toL (BC.Value.ClosedIn.toLCv hv.1) (BC.Value.ClosedIn.toLCv hw.1) σ

/-- Shared subtyping of a renamed accessed type, from an actual type layout-equivalent
    to it. -/
private theorem shared_renamed_layout {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed) {v τ_a τ_c : BC.Value}
    (hv : BC.Value.LayoutEquivalent D v (τ_a.substSymbols ρ))
    (hwv : v.WellFormedV D Δ) (hwa : τ_a.WellFormedV D Δ)
    (hss : BC.SharedSubtype D Δ Γ τ_a τ_c) :
    BC.SharedSubtype D Δ Γ v (τ_c.substSymbols ρ) := by
  have hcc := ((hss.toCompatRec hD hwa.toL hwa.closed).closed_iff hD).mp hwa.closed
  have hbridge := (hv.subtypeV hD Δ Γ ∅ hwv (hwa.substSymbols ρ)).1.toSharedRec
  exact .transRule hbridge (hss.substSymbols_of_compatRec hD (compat_substSymbols_cond ρ)
    hwa.toL hwa.closed hcc)

/-- **Rvalue evaluation under a symbol renaming, along a layout equivalence.** -/
theorem evalRv_renameSymbols_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : BC.Env} {rv : BC.Rvalue} {τ : BC.Value}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (he : BC.EvalRv D Δ Γ Ω rv τ Ω') (hsym : RvalueFnArgsSymbolFree rv)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (Ω.substSymbols ρ)) :
    ∃ τ_a Ω_a', BC.EvalRv D Δ Γ Ω_a (rvalueWithSymbols ρ rv) τ_a Ω_a' ∧
      BC.Value.LayoutEquivalent D τ_a (τ.substSymbols ρ) ∧
      BC.Env.LayoutEquivalent D Ω_a' (Ω'.substSymbols ρ) ∧
      τ_a.WellFormedV D Δ ∧ ∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ := by
  suffices h : ∃ τ_a Ω_a', BC.EvalRv D Δ Γ Ω_a (rvalueWithSymbols ρ rv) τ_a Ω_a' ∧
      BC.Value.LayoutEquivalent D τ_a (τ.substSymbols ρ) ∧
      BC.Env.LayoutEquivalent D Ω_a' (Ω'.substSymbols ρ) from by
    obtain ⟨τ_a, Ω_a', he, hτ, hΩ⟩ := h
    obtain ⟨hwτ, hwΩ⟩ := evalRv_wellFormed hD he hwa
    exact ⟨τ_a, Ω_a', he, hτ, hΩ, hwτ, hwΩ⟩
  cases he with
  | op hrv hop =>
      subst hrv
      obtain ⟨τ_a, Ω_a', he, hτ, hΩ, -, -⟩ :=
        evalOp_renameSymbols_layout ρ hD hop hw Ω_a hwa hr
      simp only [rvalueWithSymbols]
      exact ⟨τ_a, Ω_a', .op rfl he, hτ, hΩ⟩
  | mutBorrow hrv ha hc hl hb hge hwrite hτ =>
      subst hrv; subst hτ
      obtain ⟨v, ha', hv⟩ := hr.access (ha.substSymbols ρ)
      have hwc := envAccess_wellFormed hw ha
      have hwp : BC.Value.WellFormedV D Δ _ := (hc.wf_bwd hD hwc.toWF).toV
      have hwv := envAccess_wellFormed hwa ha'
      have hc' := (compat_substSymbolsV hc hwp hwc ρ).trans
        (hv.compatV hD hwv.toL (hwc.substSymbols ρ)).symm
      have hl' := (allValidLifetimes_substSymbols ρ _ _).mpr hl
      have hwriteρ := hwrite.substSymbols ρ
      simp only [BC.Value.substSymbols] at hwriteρ
      obtain ⟨Ω_a', hwrite', hΩ⟩ := hr.write (.refl rfl) hwriteρ
      simp only [rvalueWithSymbols, BC.Value.substSymbols]
      exact ⟨_, Ω_a', .mutBorrow rfl ha' hc' hl' hb hge hwrite' rfl,
        .mutBorrow rfl rfl (.refl rfl) hv, hΩ⟩
  | resBorrow hrv hτ ha hα hβ hge hpc hpf hlp hlf hwrite =>
      subst hrv; subst hτ
      obtain ⟨v, ha', hv⟩ := hr.access (ha.substSymbols ρ)
      have hwc := envAccess_wellFormed hw ha
      have hwp : BC.Value.WellFormedV D Δ _ := (hpc.wf_bwd hD hwc.toWF).toV
      have hwf : BC.Value.WellFormedV D Δ _ := (hpf.wf_fwd hD hwp.toWF).toV
      have hwv := envAccess_wellFormed hwa ha'
      have hpc' := (compat_substSymbolsV hpc hwp hwc ρ).trans
        (hv.compatV hD hwv.toL (hwc.substSymbols ρ)).symm
      have hwriteρ := hwrite.substSymbols ρ
      simp only [BC.Value.substSymbols] at hwriteρ
      obtain ⟨Ω_a', hwrite', hΩ⟩ :=
        hr.write (.resLoan rfl rfl (.refl rfl) hv (.refl rfl)) hwriteρ
      simp only [rvalueWithSymbols, BC.Value.substSymbols]
      exact ⟨_, Ω_a', .resBorrow rfl rfl ha' hα hβ hge hpc'
        (compat_substSymbolsV hpf hwp hwf ρ)
        ((allValidLifetimes_substSymbols ρ _ _).mpr hlp)
        ((allValidLifetimes_substSymbols ρ _ _).mpr hlf) hwrite', .refl rfl, hΩ⟩
  | shrBorrowFresh hrv ha hb hge hss hl hwrite hτ =>
      subst hrv; subst hτ
      obtain ⟨v, ha', hv⟩ := hr.access (ha.substSymbols ρ)
      have hwc := envAccess_wellFormed hw ha
      have hwv := envAccess_wellFormed hwa ha'
      have hss' := shared_renamed_layout ρ hD hv hwv hwc hss
      have hwriteρ := hwrite.substSymbols ρ
      simp only [BC.Value.substSymbols] at hwriteρ
      obtain ⟨Ω_a', hwrite', hΩ⟩ := hr.write (.shrLoan rfl rfl hv) hwriteρ
      simp only [rvalueWithSymbols, BC.Value.substSymbols]
      exact ⟨_, Ω_a', .shrBorrowFresh rfl ha' hb hge hss'
        ((allValidLifetimes_substSymbols ρ _ _).mpr hl) hwrite' rfl, .refl rfl, hΩ⟩
  | shrBorrowBorrow hrv ha hb hge hproj hss hl hτ hΩ =>
      subst hrv; subst hτ; subst hΩ
      obtain ⟨v, ha', hv⟩ := hr.access (ha.substSymbols ρ)
      simp only [BC.Value.substSymbols] at hv
      obtain ⟨u, rfl, hu⟩ := hv.shrBorrow_right
      obtain ⟨w, hproj', hwrel⟩ := hu.access (hproj.substSymbols ρ)
      have hroot := (BC.Value.WellFormedV.shrBorrow_iff.mp (envAccess_wellFormed hwa ha')).1
      have hwv := read_wellFormed (access_read hproj') hroot
      have hwroot := (BC.Value.WellFormedV.shrBorrow_iff.mp (envAccess_wellFormed hw ha)).1
      have hws := read_wellFormed (access_read hproj) hwroot
      have hss' := shared_renamed_layout ρ hD hwrel hwv hws hss
      simp only [rvalueWithSymbols, BC.Value.substSymbols]
      exact ⟨_, Ω_a, .shrBorrowBorrow rfl ha' hb hge hproj' hss'
        ((allValidLifetimes_substSymbols ρ _ _).mpr hl) rfl rfl, .refl rfl, hr⟩
  | shrBorrowLoan hrv ha hb hge hproj hss hl hτ hΩ =>
      subst hrv; subst hτ; subst hΩ
      obtain ⟨v, ha', hv⟩ := hr.access (ha.substSymbols ρ)
      simp only [BC.Value.substSymbols] at hv
      obtain ⟨u, rfl, hu⟩ := hv.shrLoan_right
      obtain ⟨w, hproj', hwrel⟩ := hu.access (hproj.substSymbols ρ)
      have hroot := (BC.Value.WellFormedV.shrLoan_iff.mp (envAccess_wellFormed hwa ha')).1
      have hwv := read_wellFormed (access_read hproj') hroot
      have hwroot := (BC.Value.WellFormedV.shrLoan_iff.mp (envAccess_wellFormed hw ha)).1
      have hws := read_wellFormed (access_read hproj) hwroot
      have hss' := shared_renamed_layout ρ hD hwrel hwv hws hss
      simp only [rvalueWithSymbols, BC.Value.substSymbols]
      exact ⟨_, Ω_a, .shrBorrowLoan rfl ha' hb hge hproj' hss'
        ((allValidLifetimes_substSymbols ρ _ _).mpr hl) rfl rfl, .refl rfl, hr⟩
  | boolNot hrv hop hτ =>
      subst hrv; subst hτ
      obtain ⟨v, Ω_a', he', hv, hΩ, -, -⟩ :=
        evalOp_renameSymbols_layout ρ hD hop hw Ω_a hwa hr
      simp only [BC.Value.substSymbols] at hv
      obtain rfl := hv.eq_of_lit_right
      simp only [rvalueWithSymbols, BC.Value.substSymbols]
      exact ⟨_, Ω_a', .boolNot rfl he' rfl, .refl rfl, hΩ⟩
  | binOpArith hrv hop₁ hop₂ hτ =>
      subst hrv; subst hτ
      obtain ⟨v, Ω₁, he₁', hv, hΩ₁, -, hwΩ₁⟩ :=
        evalOp_renameSymbols_layout ρ hD hop₁ hw Ω_a hwa hr
      obtain ⟨w, Ω₂, he₂', hwrel, hΩ₂, -, -⟩ :=
        evalOp_renameSymbols_layout ρ hD hop₂ (evalOp_wellFormed hD hop₁ hw).2
          Ω₁ hwΩ₁ hΩ₁
      simp only [BC.Value.substSymbols] at hv hwrel
      obtain rfl := hv.eq_of_lit_right
      obtain rfl := hwrel.eq_of_lit_right
      simp only [rvalueWithSymbols, BC.Value.substSymbols]
      exact ⟨_, Ω₂, .binOpArith rfl he₁' he₂' rfl, .refl rfl, hΩ₂⟩
  | binOpCmp hrv hop₁ hop₂ hτ =>
      subst hrv; subst hτ
      obtain ⟨v, Ω₁, he₁', hv, hΩ₁, -, hwΩ₁⟩ :=
        evalOp_renameSymbols_layout ρ hD hop₁ hw Ω_a hwa hr
      obtain ⟨w, Ω₂, he₂', hwrel, hΩ₂, -, -⟩ :=
        evalOp_renameSymbols_layout ρ hD hop₂ (evalOp_wellFormed hD hop₁ hw).2
          Ω₁ hwΩ₁ hΩ₁
      simp only [BC.Value.substSymbols] at hv hwrel
      obtain rfl := hv.eq_of_lit_right
      obtain rfl := hwrel.eq_of_lit_right
      simp only [rvalueWithSymbols, BC.Value.substSymbols]
      exact ⟨_, Ω₂, .binOpCmp rfl he₁' he₂' rfl, .refl rfl, hΩ₂⟩
  | binOpBoolCmp hrv hop₁ hop₂ hτ =>
      subst hrv; subst hτ
      obtain ⟨v, Ω₁, he₁', hv, hΩ₁, -, hwΩ₁⟩ :=
        evalOp_renameSymbols_layout ρ hD hop₁ hw Ω_a hwa hr
      obtain ⟨w, Ω₂, he₂', hwrel, hΩ₂, -, -⟩ :=
        evalOp_renameSymbols_layout ρ hD hop₂ (evalOp_wellFormed hD hop₁ hw).2
          Ω₁ hwΩ₁ hΩ₁
      simp only [BC.Value.substSymbols] at hv hwrel
      obtain rfl := hv.eq_of_lit_right
      obtain rfl := hwrel.eq_of_lit_right
      simp only [rvalueWithSymbols, BC.Value.substSymbols]
      exact ⟨_, Ω₂, .binOpBoolCmp rfl he₁' he₂' rfl, .refl rfl, hΩ₂⟩
  | new hrv hop hτ =>
      subst hrv; subst hτ
      obtain ⟨v, Ω_a', he', hv, hΩ, -, -⟩ :=
        evalOp_renameSymbols_layout ρ hD hop hw Ω_a hwa hr
      simp only [rvalueWithSymbols, BC.Value.substSymbols]
      exact ⟨_, Ω_a', .new rfl he' rfl, .box rfl rfl hv, hΩ⟩
  | fnPtr hrv hf hlα hlτ hfresh hsig hshape hαs hΓ' hτl hτw hmove hforget hτsyms hτ hΩ =>
      subst hrv; subst hτ; subst hΩ
      have hτsym : ∀ τ ∈ _, BC.Value.symbols τ = ∅ := hsym
      simp only [rvalueWithSymbols]
      refine ⟨_, Ω_a, .fnPtr rfl hf hlα hlτ hfresh hsig hshape hαs hΓ' hτl hτw hmove hforget
        hτsyms rfl rfl, ?_, hr⟩
      rw [hsig, hf.fnSig_eq, BC.Value.substSymbols_eq_self_of_symbols _
        (BC.FunDecl.sig_symbols_empty (hD.2 _ _ hf) hτsym)]
      exact .refl rfl

/-- `Eval-Assign` under a symbol renaming, along a layout equivalence. -/
theorem evalAssign_renameSymbols_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω : BC.Env} {p : BC.Place} {rv : BC.Rvalue} {Out : Set BC.Outcome}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (he : BC.EvalStmt D Δ Γ Ω (.assign p rv) Out) (hsym : RvalueFnArgsSymbolFree rv)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (Ω.substSymbols ρ)) :
    ∃ Ω' Ω_a',
      Out = {.state .unit Γ Ω'} ∧
      BC.EvalStmt D Δ Γ Ω_a (statementWithSymbols ρ (.assign p rv))
        {.state .unit Γ Ω_a'} ∧
      BC.Env.LayoutEquivalent D Ω_a' (Ω'.substSymbols ρ) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ) ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ) := by
  cases he with
  | assign he hrv ha hf hc hwrite hOut =>
      cases he
      obtain ⟨hwτ, hw₁⟩ := evalRv_wellFormed hD hrv hw
      have hwdest := envAccess_wellFormed hw₁ ha
      obtain ⟨τ_a, Ω_a₁, hrv_a, hτ_a, hΩ_a₁, hwτ_a, hwΩ_a₁⟩ :=
        evalRv_renameSymbols_layout ρ hD hrv hsym hw Ω_a hwa hr
      obtain ⟨dest, ha_a, hdest⟩ := hΩ_a₁.access (ha.substSymbols ρ)
      have hwdest_a := envAccess_wellFormed hwΩ_a₁ ha_a
      have hfρ := hf.substSymbols_of_compatRec hD (compat_substSymbols_cond ρ)
        hwdest.toL hwdest.closed
      have hf_a := hdest.symm.forgettableV hD (hwdest.substSymbols ρ) hwdest_a hfρ
      have hc_a := (hτ_a.compatV hD hwτ_a.toL (hwτ.substSymbols ρ)).trans
        ((compat_substSymbolsV hc hwτ hwdest ρ).trans
          (hdest.compatV hD hwdest_a.toL (hwdest.substSymbols ρ)).symm)
      obtain ⟨Ω_a₂, hwrite_a, hΩ_a₂⟩ := hΩ_a₁.write hτ_a (hwrite.substSymbols ρ)
      refine ⟨_, Ω_a₂, hOut, ?_, hΩ_a₂,
        envWrite_wellFormed hD hwrite (envAccess_read ha) hw₁ hc,
        envWrite_wellFormed hD hwrite_a (envAccess_read ha_a) hwΩ_a₁ hc_a⟩
      simp only [statementWithSymbols]
      exact .assign rfl hrv_a ha_a hf_a hc_a hwrite_a rfl
  | abort he | nop he | «return» he | «break» he | «continue» he
  | free he | switch he | matchCons he | matchAdt he | loop he | call he
  | switchSymbolic he | callPtr he => cases he

/-- `Eval-Free` under a symbol renaming, along a layout equivalence. -/
theorem evalFree_renameSymbols_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω : BC.Env} {p : BC.Place} {Out : Set BC.Outcome}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (he : BC.EvalStmt D Δ Γ Ω (.free p) Out)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (Ω.substSymbols ρ)) :
    ∃ Ω' Ω_a',
      Out = {.state .unit Γ Ω'} ∧
      BC.EvalStmt D Δ Γ Ω_a (statementWithSymbols ρ (.free p))
        {.state .unit Γ Ω_a'} ∧
      BC.Env.LayoutEquivalent D Ω_a' (Ω'.substSymbols ρ) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ) ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ) := by
  cases he with
  | free he ha hf hc hwrite hOut =>
      cases he
      rename_i τ π τ_b Ω'
      have hwbox := envAccess_wellFormed hw ha
      have hwτ := BC.Value.WellFormedV.box_iff.mp hwbox
      have hwb : BC.Value.WellFormedV D Δ τ_b := (hc.wf_bwd hD hwbox.toWF).toV
      obtain ⟨v, ha_a, hv⟩ := hr.access (ha.substSymbols ρ)
      simp only [BC.Value.substSymbols] at hv
      obtain ⟨u, rfl, hu⟩ := hv.box_right
      have hwbox_a := envAccess_wellFormed hwa ha_a
      have hwu := BC.Value.WellFormedV.box_iff.mp hwbox_a
      have hfρ := hf.substSymbols_of_compatRec hD (compat_substSymbols_cond ρ) hwτ.toL
        hwτ.closed
      have hf_a := hu.symm.forgettableV hD (hwτ.substSymbols ρ) hwu hfρ
      have hbox : BC.Value.LayoutEquivalent D (.box u) ((.box τ : BC.Value).substSymbols ρ) := by
        simp only [BC.Value.substSymbols]
        exact .box rfl rfl hu
      have hc_a := (hwb.compat_substSymbols ρ).trans
        ((compat_substSymbolsV hc hwb hwbox ρ).trans
          (hbox.compatV hD hwbox_a.toL (hwbox.substSymbols ρ)).symm)
      have hwriteρ := hwrite.substSymbols ρ
      obtain ⟨Ω_a', hwrite_a, hΩ_a⟩ := hr.write (.refl rfl) hwriteρ
      simp only [BC.Value.substSymbols] at hwrite_a
      refine ⟨Ω', Ω_a', hOut, ?_, hΩ_a,
        envWrite_wellFormed hD hwrite (envAccess_read ha) hw (.bot rfl hc),
        envWrite_wellFormed hD hwrite_a (envAccess_read ha_a) hwa (.bot rfl hc_a)⟩
      simp only [statementWithSymbols]
      exact .free rfl ha_a hf_a hc_a hwrite_a rfl
  | assign he | abort he | nop he | «return» he | «break» he | «continue» he
  | switch he | matchCons he | matchAdt he | loop he | call he
  | switchSymbolic he | callPtr he => cases he

/-- `Eval-Call` under a symbol renaming, along a layout equivalence, for symbol-free
    type arguments. -/
theorem evalCall_renameSymbols_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω : BC.Env} {p : BC.Place} {f : String} {αs : List Lifetime}
    {τs : List BC.Value} {ops : List BC.Operand} {Out : Set BC.Outcome}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (he : BC.EvalStmt D Δ Γ Ω (.call p f αs τs ops) Out)
    (hτsym : ∀ τ ∈ τs, τ.symbols = ∅)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (Ω.substSymbols ρ)) :
    ∃ Ω' Ω_a',
      Out = {.state .unit Γ Ω'} ∧
      BC.EvalStmt D Δ Γ Ω_a (statementWithSymbols ρ (.call p f αs τs ops))
        {.state .unit Γ Ω_a'} ∧
      BC.Env.LayoutEquivalent D Ω_a' (Ω'.substSymbols ρ) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ) ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ) := by
  have hmap : τs.map (BC.Value.substSymbols ρ) = τs := by
    conv_rhs => rw [← List.map_id τs]
    exact List.map_congr_left fun τ hτ => BC.Value.substSymbols_eq_self_of_symbols _ (hτsym τ hτ)
  cases he with
  | call he hd hα hty hmops hinputs hαlive hargsLive hargsWF
      hconstraints hmv hfg hzero hops hargs hout ha hdrop hc hwrite hOut =>
      cases he
      rename_i f_d m τ_out τ_dest π_dest Ω' Ωs υs
      have hstates : ∀ k, k ≤ m → ∀ q ∈ (Ωs k).bindings, q.2.WellFormedV D Δ := by
        intro k
        induction k with
        | zero => intro hk; exact hzero ▸ hw
        | succ k ih =>
            intro hk
            exact (evalOp_wellFormed hD
              (hops k (by omega) ops[k] (List.getElem?_eq_getElem (by omega)))
              (ih (by omega))).2
      have hvals : ∀ k < m, (υs k).WellFormedV D Δ := by
        intro k hk
        exact (evalOp_wellFormed hD
          (hops k hk ops[k] (List.getElem?_eq_getElem (by omega)))
          (hstates k (by omega))).1
      have hwdest := envAccess_wellFormed (hstates m (by omega)) ha
      obtain ⟨-, -, -, -, -, -, -, -, -, hdecltypes, -, -, -, hdeclsymbols, -⟩ := hD.2 _ _ hd
      have hwoutput := hdecltypes _ (List.mem_append_right _ (List.mem_singleton_self _))
      have hwout : τ_out.WellFormed D Δ := by
        rw [hout]
        exact substFunDecl_wellFormed (αs := αs) hD hty hargsWF
          hwoutput
      have houtrel : BC.Value.LayoutEquivalent D τ_out (τ_out.substSymbols ρ) := by
        have h := substFunDecl_substSymbols_layout (αs := αs) ρ hD hty.symm hargsWF hwoutput
          (hdeclsymbols _ (List.mem_append_right _ (List.mem_singleton_self _)))
        rw [hmap, ← hout] at h
        exact h.symm
      obtain ⟨Es, ts, hEs, hRs, hPs⟩ := related_operand_chain
        (n := m)
        (fun i E => (∀ q ∈ E.bindings, q.2.WellFormedV D Δ) ∧
          BC.Env.LayoutEquivalent D E ((Ωs i.val).substSymbols ρ))
        (fun i E v E' => BC.EvalOp D Δ Γ E
          (operandWithSymbols ρ (ops[i.val]'(by omega))) v E' ∧
          BC.Value.LayoutEquivalent D v ((υs i.val).substSymbols ρ) ∧
          v.WellFormedV D Δ)
        (fun i E hi => by
          obtain ⟨v, E', he, hv, hE', hwv, hwE'⟩ :=
            evalOp_renameSymbols_layout ρ hD
              (hops i.val i.isLt ops[i.val] (List.getElem?_eq_getElem (by omega)))
              (hstates i.val (by omega)) E hi.1 hi.2
          exact ⟨v, E', ⟨he, hv, hwv⟩, hwE', hE'⟩)
        Ω_a ⟨hwa, by simpa only [Fin.val_zero, hzero] using hr⟩
      let E : Nat → BC.Env := fun k => if h : k ≤ m then Es ⟨k, by omega⟩ else Ω_a
      let values : Nat → BC.Value := fun k => if h : k < m then ts ⟨k, h⟩ else .lit .bool
      have hEm : E m = Es ⟨m, by omega⟩ := by simp only [E, le_refl, ↓reduceDIte]
      have hEw : ∀ q ∈ (E m).bindings, q.2.WellFormedV D Δ := by
        rw [hEm]
        exact (hRs ⟨m, by omega⟩).1
      have hEr : BC.Env.LayoutEquivalent D (E m) ((Ωs m).substSymbols ρ) := by
        rw [hEm]
        exact (hRs ⟨m, by omega⟩).2
      obtain ⟨dest, ha_a, hdest⟩ := hEr.access (ha.substSymbols ρ)
      have hwdest_a := envAccess_wellFormed hEw ha_a
      have hdropρ := hdrop.substSymbols_of_compatRec hD (compat_substSymbols_cond ρ)
        hwdest.toL hwdest.closed
      have hdrop_a := hdest.symm.forgettableV hD (hwdest.substSymbols ρ) hwdest_a hdropρ
      have hc_a := (houtrel.compatV hD hwout.toL (hwout.toV.substSymbols ρ)).trans
        ((compat_substSymbolsV hc hwout.toV hwdest ρ).trans
          (hdest.compatV hD hwdest_a.toL (hwdest.substSymbols ρ)).symm)
      obtain ⟨Ω_a', hwrite_a, hΩ_a⟩ := hEr.write houtrel (hwrite.substSymbols ρ)
      refine ⟨Ω', Ω_a', hOut, ?_, hΩ_a,
        envWrite_wellFormed hD hwrite (envAccess_read ha) (hstates m (by omega)) hc,
        envWrite_wellFormed hD hwrite_a (envAccess_read ha_a) hEw hc_a⟩
      simp only [statementWithSymbols, hmap]
      refine .call (Ωs := E) (υs := values) rfl hd hα hty
        (by simpa only [List.length_map] using hmops) hinputs hαlive hargsLive hargsWF
        hconstraints hmv hfg ?_ ?_ ?_ hout ha_a hdrop_a hc_a hwrite_a rfl
      · simpa [E] using hEs
      · intro k hk op hget
        rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)] at hget
        have hop : operandWithSymbols ρ ops[k] = op := Option.some.inj hget
        rw [← hop]
        simpa only [E, values, dif_pos (Nat.le_of_lt hk), dif_pos hk,
          dif_pos (Nat.succ_le_of_lt hk), Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] using
            (hPs ⟨k, hk⟩).1
      · intro k hk x τ_k hget
        have hmem := List.mem_of_getElem? hget
        have hwt := hdecltypes τ_k
          (List.mem_append_left _ (List.mem_map.mpr
            ⟨(x, τ_k), List.mem_append_left _ hmem, rfl⟩))
        have hsymbol := hdeclsymbols τ_k
          (List.mem_append_left _ (List.mem_map.mpr ⟨(x, τ_k), hmem, rfl⟩))
        have hwtarg := substFunDecl_wellFormed (αs := αs) hD hty hargsWF
          hwt
        have hcl_t := hwtarg.closed
        have hsubρ := (hargs k hk x τ_k hget).substSymbols_of_compatRec hD
          (compat_substSymbols_cond ρ) (hvals k hk).toL (hvals k hk).closed hcl_t
        have hargrel := substFunDecl_substSymbols_layout (αs := αs) ρ hD hty.symm hargsWF hwt
          hsymbol
        rw [hmap] at hargrel
        have h₀ := ((hPs ⟨k, hk⟩).2.1.subtypeV hD Δ Γ ∅ (hPs ⟨k, hk⟩).2.2
          ((hvals k hk).substSymbols ρ)).1
        have h₁ := (hargrel.subtypeV hD Δ Γ ∅ (hwtarg.toV.substSymbols ρ) hwtarg.toV).1
        simpa only [values, dif_pos hk] using h₀.trans (hsubρ.trans h₁)
  | assign he | abort he | nop he | «return» he | «break» he | «continue» he
  | free he | switch he | matchCons he | matchAdt he | loop he
  | switchSymbolic he | callPtr he => cases he

/-- `Eval-CallPtr` under a symbol renaming, along a layout equivalence. The pointer
    read in the actual environment is only layout-equivalent to the renamed one: its
    components are compared after opening at the call's lifetime arguments. -/
theorem evalCallPtr_renameSymbols_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω : BC.Env} {p : BC.Place} {op : BC.Operand} {αs : List Lifetime}
    {ops : List BC.Operand} {Out : Set BC.Outcome}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (he : BC.EvalStmt D Δ Γ Ω (.callPtr p op αs ops) Out)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (Ω.substSymbols ρ)) :
    ∃ Ω' Ω_a',
      Out = {.state .unit Γ Ω'} ∧
      BC.EvalStmt D Δ Γ Ω_a (statementWithSymbols ρ (.callPtr p op αs ops))
        {.state .unit Γ Ω_a'} ∧
      BC.Env.LayoutEquivalent D Ω_a' (Ω'.substSymbols ρ) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ) ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ) := by
  cases he with
  | @callPtr _ _ _ _ p₀ op₀ ops₀ m τ_out τ'_out τ_dest π_dest Ω' n C αs₀ τs τs' Ωs υs
      he hzero hop hαlen hαlive hlenτs' hτs' hτout hC hsat hcllive hcloutlive hmops hmτs hops hargs
          ha
      hdrop hc hwrite hOut =>
      injection he with hp hopeq hαeq hopseq
      subst hp; subst hopeq; subst hαeq; subst hopseq; subst hτout
      have hτs'eq : τs' = τs.map (BC.Value.openBody (αs.map some)) := by
        apply List.ext_getElem?
        intro k
        rw [List.getElem?_map]
        cases hk : τs[k]? with
        | none =>
            have hle := List.getElem?_eq_none_iff.mp hk
            exact List.getElem?_eq_none_iff.mpr (by omega)
        | some τ_k => exact hτs' k τ_k hk
      subst hτs'eq
      have hw₀ : ∀ q ∈ (Ωs 0).bindings, q.2.WellFormedV D Δ := hzero ▸ hw
      obtain ⟨hwfn, hw₁⟩ := evalOp_wellFormed hD hop hw₀
      obtain ⟨-, hwτs, hwτout⟩ := hwfn.toLayout.fnPtr_at hD (γs := αs) hαlen
      have hwout : (τ_out.openBody (αs.map some)).WellFormedV D Δ := hwτout.toV
      have hstates : ∀ k, k ≤ m → ∀ q ∈ (Ωs (k + 1)).bindings, q.2.WellFormedV D Δ := by
        intro k
        induction k with
        | zero => intro _; exact hw₁
        | succ k ih =>
            intro hk
            exact (evalOp_wellFormed hD
              (hops k (by omega) ops[k] (List.getElem?_eq_getElem (by omega)))
              (ih (by omega))).2
      have hvals : ∀ k < m, (υs k).WellFormedV D Δ := by
        intro k hk
        exact (evalOp_wellFormed hD
          (hops k hk ops[k] (List.getElem?_eq_getElem (by omega)))
          (hstates k (by omega))).1
      have hwdest := envAccess_wellFormed (hstates m le_rfl) ha
      obtain ⟨v₀, E₁, hop_a, hv₀, hE₁, hwv₀, hwE₁⟩ :=
        evalOp_renameSymbols_layout ρ hD hop hw₀ Ω_a hwa (by simpa only [hzero] using hr)
      simp only [BC.Value.substSymbols] at hv₀
      obtain ⟨τsa, τa, rfl, hlenτa, hτsa, hτa⟩ := hv₀.fnPtr_right
      simp only [List.length_map] at hlenτa
      obtain ⟨-, hwτsa, hwτa⟩ := hwv₀.toLayout.fnPtr_at hD (γs := αs) hαlen
      have houtrel : BC.Value.LayoutEquivalent D (τa.openBody (αs.map some))
          ((τ_out.openBody (αs.map some)).substSymbols ρ) := by
        rw [BC.Value.substSymbols_openBody]
        exact hτa αs hαlen
      have hwouta : (τa.openBody (αs.map some)).WellFormedV D Δ := hwτa.toV
      have hargrel : ∀ k (hk : k < τsa.length) (hk' : k < τs.length),
          BC.Value.LayoutEquivalent D (τsa[k].openBody (αs.map some))
            ((τs[k].openBody (αs.map some)).substSymbols ρ) := by
        intro k hk hk'
        rw [BC.Value.substSymbols_openBody]
        have h := hτsa αs hαlen k hk (by simpa using hk')
        rwa [List.getElem_map] at h
      have hcllive_a : ∀ τ'_k ∈ τsa.map (BC.Value.openBody (αs.map some)),
          BC.Value.AllLiveLifetimes Γ τ'_k := by
        intro τ'_k hτ'_k
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ'_k
        have hk₀ : k < τsa.length := by simpa using hk
        have hk' : k < τs.length := by omega
        have hsrc := hcllive _ (List.mem_map.mpr ⟨τs[k], List.getElem_mem hk', rfl⟩)
        simp only [List.getElem_map]
        exact (LLBCA.BC.Value.LayoutEquivalent.allLive_iff (hargrel k hk₀ hk') Γ).mpr (BC.Value.allLive_substSymbols ρ _ hsrc)
      have hcloutlive_a : BC.Value.AllLiveLifetimes Γ (τa.openBody (αs.map some)) :=
        (LLBCA.BC.Value.LayoutEquivalent.allLive_iff houtrel Γ).mpr (BC.Value.allLive_substSymbols ρ _ hcloutlive)
      obtain ⟨Es, ts, hEs, hRs, hPs⟩ := related_operand_chain
        (n := m)
        (fun i E => (∀ q ∈ E.bindings, q.2.WellFormedV D Δ) ∧
          BC.Env.LayoutEquivalent D E ((Ωs (i.val + 1)).substSymbols ρ))
        (fun i E v E' => BC.EvalOp D Δ Γ E
          (operandWithSymbols ρ (ops[i.val]'(by omega))) v E' ∧
          BC.Value.LayoutEquivalent D v ((υs i.val).substSymbols ρ) ∧
          v.WellFormedV D Δ)
        (fun i E hi => by
          obtain ⟨v, E', he, hv, hE', hwv, hwE'⟩ :=
            evalOp_renameSymbols_layout ρ hD
              (hops i.val i.isLt ops[i.val] (List.getElem?_eq_getElem (by omega)))
              (hstates i.val (by omega)) E hi.1 hi.2
          exact ⟨v, E', ⟨he, hv, hwv⟩, hwE', hE'⟩)
        E₁ ⟨hwE₁, hE₁⟩
      let E : Nat → BC.Env := fun k =>
        if k = 0 then Ω_a else if h : k - 1 ≤ m then Es ⟨k - 1, by omega⟩ else Ω_a
      have hEsucc : ∀ k (hk : k ≤ m), E (k + 1) = Es ⟨k, by omega⟩ := by
        intro k hk
        simp only [E, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, hk, dif_pos]
      let values : Nat → BC.Value := fun k => if h : k < m then ts ⟨k, h⟩ else .lit .bool
      have hEw : ∀ q ∈ (E (m + 1)).bindings, q.2.WellFormedV D Δ := by
        rw [hEsucc m le_rfl]
        exact (hRs ⟨m, by omega⟩).1
      have hEr : BC.Env.LayoutEquivalent D (E (m + 1)) ((Ωs (m + 1)).substSymbols ρ) := by
        rw [hEsucc m le_rfl]
        exact (hRs ⟨m, by omega⟩).2
      obtain ⟨dest, ha_a, hdest⟩ := hEr.access (ha.substSymbols ρ)
      have hwdest_a := envAccess_wellFormed hEw ha_a
      have hdropρ := hdrop.substSymbols_of_compatRec hD (compat_substSymbols_cond ρ)
        hwdest.toL hwdest.closed
      have hdrop_a := hdest.symm.forgettableV hD (hwdest.substSymbols ρ) hwdest_a hdropρ
      have hc_a := (houtrel.compatV hD hwouta.toL (hwout.substSymbols ρ)).trans
        ((compat_substSymbolsV hc hwout hwdest ρ).trans
          (hdest.compatV hD hwdest_a.toL (hwdest.substSymbols ρ)).symm)
      obtain ⟨Ω_a', hwrite_a, hΩ_a⟩ := hEr.write houtrel (hwrite.substSymbols ρ)
      refine ⟨Ω', Ω_a', hOut, ?_, hΩ_a,
        envWrite_wellFormed hD hwrite (envAccess_read ha) (hstates m le_rfl) hc,
        envWrite_wellFormed hD hwrite_a (envAccess_read ha_a) hEw hc_a⟩
      simp only [statementWithSymbols]
      have hE0 : E 0 = Ω_a := by simp only [E, if_true]
      have hE1 : E 1 = E₁ := by
        rw [hEsucc 0 (Nat.zero_le _)]
        exact hEs
      refine .callPtr (Ωs := E) (υs := values) (τs' := τsa.map (BC.Value.openBody (αs.map some)))
        rfl hE0 (by rw [hE0, hE1]; exact hop_a) hαlen hαlive
        (by simp only [List.length_map]) ?_ rfl hC hsat hcllive_a hcloutlive_a
        (by simpa only [List.length_map] using hmops)
        (by rw [hlenτa]; exact hmτs) ?_ ?_ ha_a hdrop_a hc_a hwrite_a rfl
      · intro k τ_k hget
        rw [List.getElem?_map, hget, Option.map_some]
      · intro k hk o hget
        rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)] at hget
        have hop : operandWithSymbols ρ ops[k] = o := Option.some.inj hget
        rw [← hop, hEsucc k (by omega), hEsucc (k + 1) (by omega)]
        simpa only [values, dif_pos hk, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] using
          (hPs ⟨k, hk⟩).1
      · intro k hk τ_k hget
        have hka : k < τsa.length := by omega
        have hk' : k < τs.length := by omega
        rw [List.getElem?_map, List.getElem?_eq_getElem hka, Option.map_some,
          Option.some.injEq] at hget
        subst hget
        have hw₀_k : (τs[k].openBody (αs.map some)).WellFormedV D Δ :=
          (hwτs _ (List.getElem_mem hk')).toV
        have hwa_k : (τsa[k].openBody (αs.map some)).WellFormedV D Δ :=
          (hwτsa _ (List.getElem_mem hka)).toV
        have hsubρ := (hargs k hk (τs[k].openBody (αs.map some))
          (by rw [List.getElem?_map, List.getElem?_eq_getElem hk', Option.map_some])).substSymbols_of_compatRec
          hD (compat_substSymbols_cond ρ) (hvals k hk).toL (hvals k hk).closed hw₀_k.closed
        have h₀ := ((hPs ⟨k, hk⟩).2.1.subtypeV hD Δ Γ ∅ (hPs ⟨k, hk⟩).2.2
          ((hvals k hk).substSymbols ρ)).1
        have h₁ := ((hargrel k hka hk').subtypeV hD Δ Γ ∅ hwa_k (hw₀_k.substSymbols ρ)).2
        simpa only [values, dif_pos hk] using h₀.trans (hsubρ.trans h₁)
  | assign he | abort he | nop he | «return» he | «break» he | «continue» he
  | free he | switch he | matchCons he | matchAdt he | loop he
  | switchSymbolic he | call he => cases he

end BorrowCheck.LLBCA.Call

end
