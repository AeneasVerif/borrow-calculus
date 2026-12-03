module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.EndContext
public import BorrowCheck.BC.Proofs.OpenClose
public import BorrowCheck.BC.Proofs.WFReopen
public import BorrowCheck.BC.StrongReorganization

@[expose] public section

namespace BorrowCheck.BC


/-! ### Composing ADT rules with the lifetime-ending judgements

The delicate point for the results below is that `Subtype-Cons-Adt` and
`SharedSubtype-Cons-Adt` compare the field values against the *instantiated
declared* field types
`subst({T_d.lifetimes[i] ↦ α'?_i, T_d.typeVars[j] ↦ τ'_j}, T_d.C_n.fields)`,
which come from `𝒟` and are unrelated to the size of either compared value, and
that transporting those premises along `End-Adt`/`StrongEnd-Adt` (which rewrite
the lifetime arguments through `endLftArgs`) needs the soundness of the declared
variances (`WfVariance`, doc/BC/15-adt.typ). See the header of
`BC/Proofs/Subtyping.lean`.

`Ty.EndLifetimes.refl_of_noLifetime` avoids both: `noLifetimeFor` lists an
ADT's lifetime arguments, so on a value it holds of, `endLftArgs` is the
identity (`endLftArgs_eq_self`) and no variance reasoning is needed. -/

/-- Optional validity preserves the field, including the legal empty field. -/
theorem Ty.EndLifetimes.mutBorrow_valid {D : DeclCtx} {Γ : LftCtx}
    {α : Option Lifetime} {τ_p τ_c τ'_p τ'_c : Ty}
    (hα : LftValid Γ α) (hp : τ_p.EndLifetimes D Γ τ'_p)
    (hc : τ_c.EndLifetimes D Γ τ'_c) :
    (Ty.mutBorrow α τ_p τ_c).EndLifetimes D Γ (.mutBorrow α τ'_p τ'_c) := by
  cases α with
  | none => exact .mutBorrowDead (α := none) rfl rfl (.emptyDead rfl) hp hc
  | some a => exact .mutBorrowLive rfl rfl (LftValid.liveNonempty hα) hp hc

theorem Ty.EndLifetimes.shrBorrow_valid {D : DeclCtx} {Γ : LftCtx}
    {α : Option Lifetime} {τ τ' : Ty}
    (hα : LftValid Γ α) (h : τ.EndLifetimes D Γ τ') :
    (Ty.shrBorrow α τ).EndLifetimes D Γ (.shrBorrow α τ') := by
  cases α with
  | none => exact .shrBorrowDead (α := none) rfl rfl (.emptyDead rfl) h
  | some a => exact .shrBorrowLive rfl rfl (LftValid.liveNonempty hα) h

theorem Ty.EndLifetimes.mutLoan_valid {D : DeclCtx} {Γ : LftCtx}
    {α : Option Lifetime} {τ τ' : Ty}
    (hα : LftValid Γ α) (h : τ.EndLifetimes D Γ τ') :
    (Ty.mutLoan α τ).EndLifetimes D Γ (.mutLoan α τ') := by
  cases α with
  | none => exact .mutLoanDead (α := none) rfl rfl (.emptyDead rfl) h
  | some a => exact .mutLoanLive rfl rfl (LftValid.liveNonempty hα) h

theorem Ty.EndLifetimes.shrLoan_valid {D : DeclCtx} {Γ : LftCtx}
    {α : Option Lifetime} {τ τ' : Ty}
    (hα : LftValid Γ α) (h : τ.EndLifetimes D Γ τ') :
    (Ty.shrLoan α τ).EndLifetimes D Γ (.shrLoan α τ') := by
  cases α with
  | none => exact .shrLoanDead (α := none) rfl rfl (.emptyDead rfl) h
  | some a => exact .shrLoanLive rfl rfl (LftValid.liveNonempty hα) h

/-- A well-formed value whose inspected lifetimes are all valid is its own
    ending (well-formedness gives the `well_formed` premises of End-Bottom and
    End-Cons on the annotations). -/
theorem Ty.EndLifetimes.refl_of_noLifetime (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {τ : Ty} (hnone : τ.NoLifetimeFor Γ) (hwf : τ.WellFormed D Δ) :
    τ.EndLifetimes D Γ τ := by
  -- by induction on the size: the opening lifetimes of a function pointer are re-chosen
  -- fresh for the lifetimes of its layout annotations too, so that closing gives it back
  induction hsz : τ.size using Nat.strong_induction_on generalizing τ Γ with
  | _ N ih =>
  subst hsz
  have ih' : ∀ {Γ' : LftCtx} (τ₁ : Ty), τ₁.size < τ.size → τ₁.NoLifetimeFor Γ' →
      τ₁.WellFormed D Δ → τ₁.EndLifetimes D Γ' τ₁ :=
    fun τ₁ hlt h₁ h₂ => ih _ hlt h₁ h₂ rfl
  cases hnone with
  | lit hv => subst hv; exact .lit rfl rfl
  | var hv => subst hv; exact .var rfl rfl
  | symbolic hv => subst hv; exact .symbolic rfl rfl
  | bot hv =>
      subst hv
      exact .bot rfl rfl (.refl)
  | tuple hv hτs =>
      subst hv
      have h := Ty.WellFormed.tuple_iff.mp hwf
      exact .tuple rfl rfl rfl (fun i hi => ih' _
        (by have := Tys.size_getElem_lt hi; simp only [Ty.size]; omega)
        (hτs i hi) (h _ (List.getElem_mem hi)))
  | box hv h₀ =>
      subst hv
      exact .box rfl rfl (ih' _ (by simp only [Ty.size]; omega) h₀
        (Ty.WellFormed.box_iff.mp hwf))
  | ifThenElse hv h₀ h₁ =>
      subst hv
      have h := Ty.WellFormed.ifThenElse_iff.mp hwf
      exact .ifThenElse rfl rfl (ih' _ (by simp only [Ty.size]; omega) h₀ h.2.1)
        (ih' _ (by simp only [Ty.size]; omega) h₁ h.2.2)
  | mutBorrow hv hα hp hc =>
      subst hv
      have h := Ty.WellFormed.mutBorrow_iff.mp hwf
      exact .mutBorrow_valid hα (ih' _ (by simp only [Ty.size]; omega) hp h.2.1)
        (ih' _ (by simp only [Ty.size]; omega) hc h.2.2.1)
  | shrBorrow hv hα h₀ =>
      subst hv
      exact .shrBorrow_valid hα (ih' _ (by simp only [Ty.size]; omega) h₀
        (Ty.WellFormed.shrBorrow_iff.mp hwf).1)
  | mutLoan hv hα h₀ =>
      subst hv
      exact .mutLoan_valid hα (ih' _ (by simp only [Ty.size]; omega) h₀
        (Ty.WellFormed.mutLoan_iff.mp hwf).1)
  | shrLoan hv hα h₀ =>
      subst hv
      exact .shrLoan_valid hα (ih' _ (by simp only [Ty.size]; omega) h₀
        (Ty.WellFormed.shrLoan_iff.mp hwf).1)
  | resBorrow hv hα hβ hp hf =>
      subst hv
      have h := Ty.WellFormed.resBorrow_iff.mp hwf
      exact .resBorrow rfl rfl (LftCtx.endLft_eq_self hα).symm (LftCtx.endLft_eq_self hβ).symm
        (ih' _ (by simp only [Ty.size]; omega) hp h.2.1)
        (ih' _ (by simp only [Ty.size]; omega) hf h.2.2.1)
  | resLoan hv hα hβ hp hc hf =>
      subst hv
      have h := Ty.WellFormed.resLoan_iff.mp hwf
      exact .resLoan rfl rfl (LftCtx.endLft_eq_self hα).symm (LftCtx.endLft_eq_self hβ).symm
        (ih' _ (by simp only [Ty.size]; omega) hp h.2.2.1)
        (ih' _ (by simp only [Ty.size]; omega) hc h.2.2.2.1)
        (ih' _ (by simp only [Ty.size]; omega) hf h.2.2.2.2.1)
  | adt hv hαs hτs =>
      subst hv
      have h := (Ty.WellFormed.adt_iff.mp hwf).2.1
      exact .adt rfl rfl rfl (fun i hi => (LftCtx.endLft_eq_self (hαs i hi)).symm) rfl
        (fun j hj => ih' _ (by have := Tys.size_getElem_lt hj; simp only [Ty.size]; omega)
          (hτs j hj) (h _ (List.getElem_mem hj)))
  | cons hv hυs =>
      subst hv
      have h := Ty.WellFormed.cons_iff.mp hwf
      exact .cons rfl rfl rfl (fun _ _ => .refl) rfl
        (fun k hk => ih' _ (by have := Tys.size_getElem_lt hk; simp only [Ty.size]; omega)
          (hυs k hk) (h.2.2 _ (List.getElem_mem hk)))
  | @fnPtr _ _ n C τs τ₀ βs₀ hv hfr₀ hC₀ hτs₀ hτ₀ =>
      subst hv
      have hnone : (Ty.fnPtr n C τs τ₀).NoLifetimeFor Γ := .fnPtr rfl hfr₀ hC₀ hτs₀ hτ₀
      -- the opening lifetimes, fresh for the lifetimes of the layout annotations too
      obtain ⟨βs, hfr'⟩ := Fresh.exists (Γ.lifetimes ∪ (Ty.fnPtr n C τs τ₀).fullLifetimes) n
      have hfr : Fresh n βs (Γ.lifetimes ∪ (Ty.fnPtr n C τs τ₀).lifetimes) :=
        hfr'.mono (Finset.union_subset_union subset_rfl (Ty.lifetimes_subset_fullLifetimes _))
      have hnd := hfr.2.1
      have hβ : ∀ β ∈ βs, β ∉ (Ty.fnPtr n C τs τ₀).fullLifetimes := fun β hβ =>
        hfr'.not_mem_right hβ
      obtain ⟨hC, hτs, hτ⟩ := hnone.fnPtr_forall hfr
      obtain ⟨-, hwτs, hwτ⟩ := Ty.WellFormed.fnPtr_at hD hwf hfr.1
      obtain ⟨hCl, hτsl, hτl⟩ := Ty.fullLifetimes_fnPtr_components (n := n) (C := C)
        (τs := τs) (τ := τ₀)
      refine .fnPtrOld (τs'' := τs.map (·.open (βs.map some))) rfl rfl hfr rfl (by simp) rfl
        (fun k hk => ?_) (fun k hk => ?_)
        (ih' _ (by rw [Ty.size_openBody]; simp only [Ty.size]; omega) hτ hwτ)
        (Ty.closeBody_openBody hnd fun β hβ' h' => hβ β hβ' (hτl β h')).symm hC.closed ?_
      · simp only [List.getElem_map]
        exact ih' _ (by
            rw [Ty.size_openBody]
            have := Tys.size_getElem_lt hk
            simp only [Ty.size]
            omega)
          (hτs _ (List.getElem_mem hk)) (hwτs _ (List.getElem_mem hk))
      · simp only [List.getElem_map]
        exact (Ty.closeBody_openBody hnd fun β hβ' h' =>
          hβ β hβ' (hτsl _ (List.getElem_mem hk) β h')).symm
      · rw [endConstraints_eq_self hC.openFree, LftOptConstraint.closeBody_openFree hnd
          (fun β hβ' h' => hβ β hβ' (hCl β h')) hC.closed]
  | @variants _ _ T τs V hv hυs =>
      subst hv
      have hwV := (Ty.WellFormedLayout.variants_iff.mp hwf.toLayout).2.2
      refine .variants rfl rfl rfl (fun _ _ => .refl) rfl (fun _ => Iff.rfl) ?_ ?_
      · rintro n υs υs' ⟨h₁, h₂⟩
        rw [h₁] at h₂
        cases h₂
        rfl
      · rintro n υs υs' ⟨h₁, h₂⟩ k hk hk'
        rw [h₁] at h₂
        cases h₂
        exact ih' _ (by
            have := Tys.size_getElem_lt hk
            have := Variants.size_lt_of_mem (Variants.lookup_mem h₁)
            simp only [Ty.size]
            omega)
          (hυs n υs h₁ k hk) (hwV υs (Variants.lookup_mem h₁) _ (List.getElem_mem hk)).toWF

/-- Ending lifetimes makes every lifetime outside the layout annotations valid,
    and keeps the value closed outside its layout annotations: the lifetimes it
    introduces are free rule metavariables. -/
private theorem Ty.EndLifetimes.noLifetimeFor_closed
    {Γ : LftCtx} {τ τ' : Ty} (hend : τ.EndLifetimes D Γ τ') :
    τ'.NoLifetimeFor Γ ∧ τ'.eraseLayout.ClosedIn [] := by
  induction hend with
  | symbolic he he' =>
      subst_vars
      exact ⟨.symbolic rfl, by simp only [Ty.eraseLayout, Ty.ClosedIn]⟩
  | lit he he' =>
      subst_vars
      exact ⟨.lit rfl, by simp only [Ty.eraseLayout, Ty.ClosedIn]⟩
  | var he he' =>
      subst_vars
      exact ⟨.var rfl, by simp only [Ty.eraseLayout, Ty.ClosedIn]⟩
  | bot he he' =>
      subst_vars
      exact ⟨.bot rfl, by simp only [Ty.eraseLayout, Ty.ClosedIn, Tys.ClosedIn]⟩
  | ifThenElse he he' _ _ ih₀ ih₁ =>
      subst_vars
      refine ⟨.ifThenElse rfl ih₀.1 ih₁.1, ?_⟩
      simp only [Ty.eraseLayout, Ty.ClosedIn]
      exact ⟨ih₀.2, ih₁.2⟩
  | resLoan hτ hτ' hα hβ _ _ _ ihp ihc ihf =>
      subst_vars
      refine ⟨.resLoan rfl (LftCtx.endLft_valid _ _) (LftCtx.endLft_valid _ _) ihp.1 ihc.1
        ihf.1, ?_⟩
      simp only [Ty.eraseLayout, Ty.ClosedIn, LftVar.monadLift_eq_ofOpt,
        LftVar.closedIn_ofOpt, true_and]
      exact ⟨ihp.2, ihc.2, ihf.2⟩
  | resBorrow hτ hτ' hα hβ _ _ ihp ihf =>
      subst_vars
      refine ⟨.resBorrow rfl (LftCtx.endLft_valid _ _) (LftCtx.endLft_valid _ _) ihp.1 ihf.1,
        ?_⟩
      simp only [Ty.eraseLayout, Ty.ClosedIn, LftVar.monadLift_eq_ofOpt,
        LftVar.closedIn_ofOpt, true_and]
      exact ⟨ihp.2, ihf.2⟩
  | tuple hτ hτ' hlen _ ih =>
      subst_vars
      refine ⟨.tuple rfl fun i hi => (ih i (by omega)).1, ?_⟩
      simp only [Ty.eraseLayout, Ty.ClosedIn, Tys.LC_iff, List.forall_mem_map]
      intro out hmem
      obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hmem
      exact (ih k (by omega)).2
  | mutBorrowDead hτ hτ' _ _ _ ihp ihc =>
      subst_vars
      refine ⟨.mutBorrow (α := none) rfl LftValid_none ihp.1 ihc.1, ?_⟩
      simp only [Ty.eraseLayout, Ty.ClosedIn]
      exact ⟨LftVar.closedIn_ofOpt [] none, ihp.2, ihc.2⟩
  | mutBorrowLive hτ hτ' hnot _ _ ihp ihc =>
      subst_vars
      refine ⟨.mutBorrow rfl (LftLiveOpt.liveOpt hnot) ihp.1 ihc.1, ?_⟩
      simp only [Ty.eraseLayout, Ty.ClosedIn, LftVar.monadLift_eq_ofOpt,
        LftVar.closedIn_ofOpt, true_and]
      exact ⟨ihp.2, ihc.2⟩
  | shrBorrowDead hτ hτ' _ _ ih =>
      subst_vars
      refine ⟨.shrBorrow (α := none) rfl LftValid_none ih.1, ?_⟩
      simp only [Ty.eraseLayout, Ty.ClosedIn]
      exact ⟨LftVar.closedIn_ofOpt [] none, ih.2⟩
  | shrBorrowLive hτ hτ' hnot _ ih =>
      subst_vars
      refine ⟨.shrBorrow rfl (LftLiveOpt.liveOpt hnot) ih.1, ?_⟩
      simp only [Ty.eraseLayout, Ty.ClosedIn, LftVar.monadLift_eq_ofOpt,
        LftVar.closedIn_ofOpt, true_and]
      exact ih.2
  | mutLoanDead hτ hτ' _ _ ih =>
      subst_vars
      refine ⟨.mutLoan (α := none) rfl LftValid_none ih.1, ?_⟩
      simp only [Ty.eraseLayout, Ty.ClosedIn]
      exact ⟨LftVar.closedIn_ofOpt [] none, ih.2⟩
  | mutLoanLive hτ hτ' hnot _ ih =>
      subst_vars
      refine ⟨.mutLoan rfl (LftLiveOpt.liveOpt hnot) ih.1, ?_⟩
      simp only [Ty.eraseLayout, Ty.ClosedIn, LftVar.monadLift_eq_ofOpt,
        LftVar.closedIn_ofOpt, true_and]
      exact ih.2
  | shrLoanDead hτ hτ' _ _ ih =>
      subst_vars
      refine ⟨.shrLoan (α := none) rfl LftValid_none ih.1, ?_⟩
      simp only [Ty.eraseLayout, Ty.ClosedIn]
      exact ⟨LftVar.closedIn_ofOpt [] none, ih.2⟩
  | shrLoanLive hτ hτ' hnot _ ih =>
      subst_vars
      refine ⟨.shrLoan rfl (LftLiveOpt.liveOpt hnot) ih.1, ?_⟩
      simp only [Ty.eraseLayout, Ty.ClosedIn, LftVar.monadLift_eq_ofOpt,
        LftVar.closedIn_ofOpt, true_and]
      exact ih.2
  | box hτ hτ' _ ih =>
      subst_vars
      refine ⟨.box rfl ih.1, ?_⟩
      simp only [Ty.eraseLayout, Ty.ClosedIn]
      exact ih.2
  | adt hτ hτ' hlenα hαs hlen _ ih =>
      subst_vars
      refine ⟨.adt rfl (fun i hi => ?_) (fun j hj => (ih j (by omega)).1), ?_⟩
      · rw [hαs i (by omega)]
        exact LftCtx.endLft_valid _ _
      · simp only [Ty.eraseLayout, Ty.ClosedIn, Tys.LC_iff, List.forall_mem_map,
          LftVar.closedIn_ofOpt, implies_true, true_and]
        intro out hmem
        obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hmem
        exact (ih k (by omega)).2
  | cons hτ hτ' _ _ hlenυ _ ihυ =>
      subst_vars
      refine ⟨.cons rfl fun k hk => (ihυ k (by omega)).1, ?_⟩
      simp only [Ty.eraseLayout, Ty.ClosedIn, Tys.LC_iff, List.forall_mem_map,
        List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_and]
      intro out hmem
      obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hmem
      exact (ihυ k (by omega)).2
  | @fnPtr Γ Γ' τ τ' τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs hτ hτ' hfr hΓ' hlen hlen' _ hcl _ hcl₀ _ hC'
      ihs ih =>
      subst hτ hτ' hΓ' hcl₀ hC'
      have hβlen : βs.length = n := hfr.1
      have hks : ∀ k (hk : k < τs.length),
          τs''[k].NoLifetimeFor (Γ.addLives βs) ∧ τs''[k].eraseLayout.ClosedIn [] :=
        fun k hk => ihs k hk
      have hE := LftVarConstraint.closed_map_toVar
        (endConstraints (Γ.addLives βs) (LftVarConstraint.openFree (βs.map some) C))
      have hopenclose : ∀ X : Ty, X.eraseLayout.ClosedIn [] →
          X.NoLifetimeFor (Γ.addLives βs) →
          ((X.close βs).open (βs.map some)).NoLifetimeFor (Γ.addLives βs) := by
        intro X hX hnl
        rw [← Ty.noLifetimeFor_eraseLayout_iff, Ty.eraseLayout_openLft, Ty.eraseLayout_closeLft]
        have := Ty.openLft_closeLft βs X.eraseLayout [] hX
        simp only [List.length_nil] at this
        rw [this]
        exact (Ty.noLifetimeFor_eraseLayout_iff X).mpr hnl
      have hfr' : Fresh n βs (Γ.lifetimes ∪ (Ty.fnPtr n (LftOptConstraint.close βs
          (endConstraints (Γ.addLives βs) (LftVarConstraint.openFree (βs.map some) C)))
          τs' (τ''₀.close βs)).lifetimes) := by
        refine Fresh.of_forall hβlen hfr.2.1 fun β hβ' hx => ?_
        simp only [Ty.lifetimes, Finset.mem_union] at hx
        rcases hx with hx | (hx | hx) | hx
        · exact hfr.not_mem hβ' (Finset.mem_union_left _ hx)
        · exact LftVarConstraint.not_mem_lifetimes_closeLft hβ' _ hx
        · obtain ⟨v, hv, hxv⟩ := (Tys.mem_foldl_lifetimes_iff.mp hx).resolve_left
            (Finset.notMem_empty β)
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
          rw [hcl k (by omega)] at hxv
          exact Ty.not_mem_lifetimes_closeLft hβ' _ 0 hxv
        · exact Ty.not_mem_lifetimes_closeLft hβ' _ 0 hx
      have h₀ := ih
      refine ⟨.fnPtr rfl hfr' ?_ (fun k hk => ?_) (hopenclose τ''₀ h₀.2 h₀.1), ?_⟩
      · rw [LftOptConstraint.close, LftVarConstraint.openBody_closeBody βs hE]
        exact LftVarConstraint.allValid_map_toVar (endConstraints_valid _ _)
      · rw [hcl k (by omega)]
        exact hopenclose _ (hks k (by omega)).2 (hks k (by omega)).1
      · simp only [Ty.eraseLayout, Ty.ClosedIn, Tys.LC_iff, List.forall_mem_map]
        refine ⟨?_, fun τ' hτ' => ?_, ?_⟩
        · have := LftVarConstraint.closedIn_closeLft (A := []) βs hE
          simp only [List.nil_append, hβlen] at this
          exact this
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ'
          rw [hcl k (by omega), Ty.eraseLayout_closeLft]
          have := Ty.closedIn_closeLft βs _ [] (hks k (by omega)).2
          simp only [List.nil_append, List.length_nil, hβlen] at this
          exact this
        · rw [Ty.eraseLayout_closeLft]
          have := Ty.closedIn_closeLft βs _ [] h₀.2
          simp only [List.nil_append, List.length_nil, hβlen] at this
          exact this
  | @variants _ _ _ T τs τs' V V' hτ hτ' _ _ _ hnone hlenυ _ ih =>
      subst hτ hτ'
      have hex : ∀ n υs', Variants.lookup V' n = some υs' →
          ∃ υs, Variants.lookup V n = some υs := by
        intro n υs' hn'
        cases h : Variants.lookup V n with
        | none =>
            rw [(hnone n).mp h] at hn'
            cases hn'
        | some υs => exact ⟨υs, rfl⟩
      refine ⟨.variants rfl fun n υs' hn' k hk => ?_, ?_⟩
      · obtain ⟨υs, hn⟩ := hex n υs' hn'
        exact (ih n υs υs' ⟨hn, hn'⟩ k (by have := hlenυ n υs υs' ⟨hn, hn'⟩; omega) hk).1
      · rw [Ty.eraseLayout_variants]
        simp only [Ty.ClosedIn, Tys.ClosedIn]
        refine ⟨trivial, Variants.LC_iff.mpr fun ws hws w hw => ?_⟩
        obtain ⟨υs', hυs', rfl⟩ := Variants.some_mem_map_optMap.mp hws
        obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
        obtain ⟨n, hn'⟩ := Variants.exists_lookup_of_mem hυs'
        obtain ⟨υs, hn⟩ := hex n υs' hn'
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw₀
        exact (ih n υs υs' ⟨hn, hn'⟩ k (by have := hlenυ n υs υs' ⟨hn, hn'⟩; omega) hk).2

/-- Ending makes every inspected lifetime valid. -/
theorem Ty.EndLifetimes.noLifetimeFor_right {Γ : LftCtx} {τ τ' : Ty}
    (hend : τ.EndLifetimes D Γ τ') : τ'.NoLifetimeFor Γ :=
  hend.noLifetimeFor_closed.1

/-- Ending makes every lifetime valid. -/
theorem Ty.EndLifetimes.allValid_right {Γ : LftCtx} {τ τ' : Ty}
    (h : τ.EndLifetimes D Γ τ') : τ'.ValidLifetimes Γ :=
  h.noLifetimeFor_right.allValid

theorem Ty.EndLifetimes.shape {Γ : LftCtx}
    {τ τ' : Ty} (h : τ.EndLifetimes D Γ τ') :
    τ'.shape = τ.shape := by
  induction h with
  | symbolic he he' => subst_vars; rfl
  | ifThenElse he he' h₀ h₁ ih₀ ih₁ =>
      subst_vars
      simpa only [Ty.shape] using ih₀
  | resLoan hτ hτ' _ _ _ _ _ _ ihc _ =>
      subst hτ; subst hτ'
      simpa only [Ty.shape] using ihc
  | resBorrow hτ hτ' _ _ _ _ ihp ihf =>
      subst hτ; subst hτ'
      simp only [Ty.shape, ihp, ihf]
  | lit hτ hτ' =>
      subst_vars
      rfl
  | var hτ hτ' =>
      subst_vars
      rfl
  | tuple hτ hτ' hlen hends ih =>
      subst_vars
      simp only [Ty.shape, Shape.tuple.injEq]
      apply List.ext_getElem
      · simpa using hlen.symm
      · intro i hi hi'
        simpa only [List.getElem_map] using
          ih i (by simpa using hi')
  | mutBorrowDead hτ hτ' _ _ _ ihp ihc
  | mutBorrowLive hτ hτ' _ _ _ ihp ihc =>
      subst_vars
      simp only [Ty.shape, ihp, ihc]
  | shrBorrowDead hτ hτ' _ _ ih
  | shrBorrowLive hτ hτ' _ _ ih =>
      subst_vars
      simp only [Ty.shape, ih]
  | mutLoanDead hτ hτ' _ _ ih =>
      subst_vars
      simpa only [Ty.shape] using ih
  | mutLoanLive hτ hτ' _ _ ih =>
      subst_vars
      simp only [Ty.shape, ih]
  | shrLoanDead hτ hτ' _ _ ih =>
      subst_vars
      simpa only [Ty.shape] using ih
  | shrLoanLive hτ hτ' _ _ ih =>
      subst_vars
      simp only [Ty.shape, ih]
  | adt hτ hτ' _ _ hlen _ ih =>
      subst_vars
      simp only [Ty.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlen.symm
      · intro j hj hj'
        simpa only [List.getElem_map] using ih j (by simpa using hj')
  | cons hτ hτ' hlenτ hcompat _ _ _ =>
      subst_vars
      -- `Ty.shape` sends a constructor application to the shape of its ADT
      simp only [Ty.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlenτ.symm
      · intro j hj hj'
        simpa only [List.getElem_map] using (hcompat j (by simpa using hj')).toShape.symm
  | box hτ hτ' _ ih =>
      subst_vars
      simp only [Ty.shape, ih]
  | bot hτ hτ' hc =>
      subst_vars
      simpa only [Ty.shape] using hc.toShape.symm
  | fnPtr hτ hτ' _ _ _ hlen' _ hcl _ hcl₀ _ _ ihs ih =>
      subst_vars
      simp only [Ty.shape, Shape.fnPtr.injEq]
      refine ⟨List.ext_getElem (by simpa using hlen'.symm) fun k hk hk' => ?_, ?_⟩
      · simp only [List.getElem_map]
        rw [hcl k (by simpa using hk'), Ty.shape_closeBody, ihs k (by simpa using hk'),
          Ty.shape_openBody]
      · rw [Ty.shape_closeBody, ih, Ty.shape_openBody]
  | variants hτ hτ' hlenτ hcompat _ _ _ _ _ =>
      subst_vars
      simp only [Ty.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlenτ.symm
      · intro j hj hj'
        simpa only [List.getElem_map] using (hcompat j (by simpa using hj')).toShape.symm

/-- **Ending is deterministic up to compatibility.**

    `End-Bottom` may replace a bottom's annotation by any compatible type, so
    two endings of the same type need not be syntactically equal; but ending
    preserves the memory layout (`Ty.EndLifetimes.shape`), so they are always
    compatible. -/
theorem Ty.EndLifetimes.mutBorrow_inv {Γ : LftCtx}
    {α : Option Lifetime} {τ_p τ_c out : Ty}
    (h : (Ty.mutBorrow α τ_p τ_c).EndLifetimes D Γ out) :
    ∃ τ'_p τ'_c,
      out = .mutBorrow (LftCtx.endLft Γ α) τ'_p τ'_c ∧
      τ_p.EndLifetimes D Γ τ'_p ∧
      τ_c.EndLifetimes D Γ τ'_c := by
  cases h with
  | mutBorrowDead hτ hτ' hmem hp hc =>
      injection hτ with hα
      rw [LftVar.monadLift_inj] at hα
      subst_vars
      exact ⟨_, _, by simp [LftCtx.endLft, hmem], hp, hc⟩
  | mutBorrowLive hτ hτ' hnot hp hc =>
      injection hτ with hα
      rw [LftVar.monadLift_inj] at hα
      subst_vars
      exact ⟨_, _, by simp [LftCtx.endLft, LftLiveOpt.not_dead hnot], hp, hc⟩
  | _ => simp only [reduceCtorEq] at *

theorem Ty.EndLifetimes.lit_inv {Γ : LftCtx}
    {l : Literal.Ty} {out : Ty}
    (h : (Ty.lit l).EndLifetimes D Γ out) :
    out = .lit l := by
  cases h with
  | lit hsource hout =>
      injection hsource
      subst_vars
      rfl
  | _ => simp only [reduceCtorEq] at *

theorem Ty.EndLifetimes.var_inv {Γ : LftCtx}
    {name : String} {out : Ty}
    (h : (Ty.var name).EndLifetimes D Γ out) :
    out = .var name := by
  cases h with
  | var hsource hout =>
      injection hsource
      subst_vars
      rfl
  | _ => simp only [reduceCtorEq] at *

theorem Ty.EndLifetimes.tuple_inv {Γ : LftCtx}
    {τs : List Ty} {out : Ty}
    (h : (Ty.tuple τs).EndLifetimes D Γ out) :
    ∃ τe, out = .tuple τe ∧
      ∃ _hlen : τs.length = τe.length,
        ∀ i (hi : i < τs.length),
          τs[i].EndLifetimes D Γ (τe[i]'(by omega)) := by
  cases h with
  | tuple hsource hout hlen hcomponents =>
      injection hsource with hτ
      subst_vars
      exact ⟨_, rfl, hlen, hcomponents⟩
  | _ => simp only [reduceCtorEq] at *

theorem Ty.EndLifetimes.fnPtr_inv {Γ : LftCtx}
    {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ out : Ty}
    (h : (Ty.fnPtr n C τs τ).EndLifetimes D Γ out) :
    ∃ C' τe τ', out = .fnPtr n C' τe τ' ∧ τs.length = τe.length := by
  cases h with
  | fnPtr hsource hout _ _ _ hlen' =>
      injection hsource
      subst_vars
      exact ⟨_, _, _, rfl, hlen'⟩
  | _ => simp only [reduceCtorEq] at *

theorem Ty.EndLifetimes.box_inv {Γ : LftCtx}
    {τ out : Ty}
    (h : (Ty.box τ).EndLifetimes D Γ out) :
    ∃ τ', out = .box τ' ∧ τ.EndLifetimes D Γ τ' := by
  cases h with
  | box hsource hout hinner =>
      injection hsource with hτ
      subst_vars
      exact ⟨_, rfl, hinner⟩
  | _ => simp only [reduceCtorEq] at *

theorem Ty.EndLifetimes.bot_inv {Γ : LftCtx}
    {τ out : Ty}
    (h : (Ty.bot τ).EndLifetimes D Γ out) :
    ∃ τ', out = .bot τ' ∧ Compat D τ τ' := by
  cases h with
  | bot hsource hout hcompat =>
      injection hsource with hτ
      subst_vars
      exact ⟨_, rfl, hcompat⟩
  | _ => simp only [reduceCtorEq] at *

theorem Ty.EndLifetimes.shrBorrow_inv {Γ : LftCtx}
    {α : Option Lifetime} {τ out : Ty}
    (h : (Ty.shrBorrow α τ).EndLifetimes D Γ out) :
    ∃ τ', out = .shrBorrow (LftCtx.endLft Γ α) τ' ∧
      τ.EndLifetimes D Γ τ' := by
  cases h with
  | shrBorrowDead hsource hout hmem hinner =>
      injection hsource with hα
      rw [LftVar.monadLift_inj] at hα
      subst_vars
      exact ⟨_, by simp [LftCtx.endLft, hmem], hinner⟩
  | shrBorrowLive hsource hout hnot hinner =>
      injection hsource with hα
      rw [LftVar.monadLift_inj] at hα
      subst_vars
      exact ⟨_, by simp [LftCtx.endLft, LftLiveOpt.not_dead hnot], hinner⟩
  | _ => simp only [reduceCtorEq] at *

theorem Ty.EndLifetimes.mutLoan_inv {Γ : LftCtx}
    {α : Option Lifetime} {τ out : Ty}
    (h : (Ty.mutLoan α τ).EndLifetimes D Γ out) :
    ∃ τ', out = .mutLoan (LftCtx.endLft Γ α) τ' ∧
      τ.EndLifetimes D Γ τ' := by
  cases h with
  | mutLoanDead hsource hout hmem hinner =>
      injection hsource with hα
      rw [LftVar.monadLift_inj] at hα
      subst_vars
      exact ⟨_, by simp [LftCtx.endLft, hmem], hinner⟩
  | mutLoanLive hsource hout hnot hinner =>
      injection hsource with hα
      rw [LftVar.monadLift_inj] at hα
      subst_vars
      exact ⟨_, by simp [LftCtx.endLft, LftLiveOpt.not_dead hnot], hinner⟩
  | _ => simp only [reduceCtorEq] at *

theorem Ty.EndLifetimes.shrLoan_inv {Γ : LftCtx}
    {α : Option Lifetime} {τ out : Ty}
    (h : (Ty.shrLoan α τ).EndLifetimes D Γ out) :
    ∃ τ', out = .shrLoan (LftCtx.endLft Γ α) τ' ∧
      τ.EndLifetimes D Γ τ' := by
  cases h with
  | shrLoanDead hsource hout hmem hinner =>
      injection hsource with hα
      rw [LftVar.monadLift_inj] at hα
      subst_vars
      exact ⟨_, by simp [LftCtx.endLft, hmem], hinner⟩
  | shrLoanLive hsource hout hnot hinner =>
      injection hsource with hα
      rw [LftVar.monadLift_inj] at hα
      subst_vars
      exact ⟨_, by simp [LftCtx.endLft, LftLiveOpt.not_dead hnot], hinner⟩
  | _ => simp only [reduceCtorEq] at *

theorem Ty.EndLifetimes.adt_inv {Γ : LftCtx}
    {T : String} {αs : List (Option Lifetime)} {τs : List Ty} {out : Ty}
    (h : (Ty.adt T (αs.map LftVar.ofOpt) τs).EndLifetimes D Γ out) :
    ∃ τe, out = .adt T ((endLftArgs Γ αs).map LftVar.ofOpt) τe ∧
      ∃ _hlen : τs.length = τe.length,
        ∀ j (hj : j < τs.length),
          τs[j].EndLifetimes D Γ (τe[j]'(by omega)) := by
  cases h with
  | adt hsource hout hlenα hαs hlen hargs =>
      injection hsource with hT hα hτ
      rw [LftVar.map_ofOpt_inj] at hα
      subst_vars
      exact ⟨_, by rw [endLftArgs_of_pointwise hlenα hαs], hlen, hargs⟩
  | _ => simp only [reduceCtorEq] at *

theorem Ty.EndLifetimes.cons_inv {Γ : LftCtx}
    {T : String} {n : Nat}
    {τs υs : List Ty} {out : Ty}
    (h : (Ty.cons T n τs υs).EndLifetimes D Γ out) :
    ∃ τe υe, out = .cons T n τe υe ∧
      ∃ _hlenτ : τs.length = τe.length,
      ∃ _hlenυ : υs.length = υe.length,
        (∀ j (hj : j < τs.length),
          Compat D τs[j] (τe[j]'(by omega))) ∧
        ∀ k (hk : k < υs.length),
          υs[k].EndLifetimes D Γ (υe[k]'(by omega)) := by
  cases h with
  | cons hsource hout hlenτ hargs hlenυ hfields =>
      injection hsource with hT hn hτ hυ
      subst_vars
      exact ⟨_, _, rfl, hlenτ, hlenυ, hargs, hfields⟩
  | _ => simp only [reduceCtorEq] at *

/-- The folded-ADT WF step, shared by ordinary and strong ending. -/
private theorem adtEnd_wellFormedL_iff {D : DeclCtx} {Δ : TyVarCtx}
    {T : String} {αs αs' : List (Option LftVar)} (hlenα₀ : αs.length = αs'.length)
    {τs τs' : List Ty} (hlen : τs.length = τs'.length)
    (ih : ∀ j (hj : j < τs.length), τs[j].WellFormedL D Δ ↔ τs'[j].WellFormedL D Δ) :
    (Ty.adt T αs τs).WellFormedL D Δ ↔
      (Ty.adt T αs' τs').WellFormedL D Δ := by
  simp only [Ty.WellFormedL.adt_iff]
  constructor
  · rintro ⟨⟨T_d, hd, hlenα, hlenτ⟩, hwf⟩
    refine ⟨⟨T_d, hd, by omega, by omega⟩, fun w hw' => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
    exact (ih j (by omega)).mp (hwf τs[j] (List.getElem_mem (by omega)))
  · rintro ⟨⟨T_d, hd, hlenα, hlenτ⟩, hwf⟩
    refine ⟨⟨T_d, hd, by omega, by omega⟩, fun w hw' => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
    exact (ih j hj).mpr (hwf τs'[j] (List.getElem_mem (by omega)))

theorem consEnd_wellFormedL_compat (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {n : Nat} {τs τs' υs υs' : List Ty}
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlenυ : υs.length = υs'.length)
    (ih : ∀ k (hk : k < υs.length),
      (υs[k].WellFormedL D Δ ↔ υs'[k].WellFormedL D Δ) ∧
        (υs[k].WellFormedL D Δ → Compat D υs[k] υs'[k]))
    (hc : (Ty.cons T n τs υs).Closed) :
    ((Ty.cons T n τs υs).WellFormedL D Δ ↔
      (Ty.cons T n τs' υs').WellFormedL D Δ) ∧
      ((Ty.cons T n τs υs).WellFormedL D Δ →
        Compat D (.cons T n τs υs) (.cons T n τs' υs')) := by
  have fwd : (Ty.cons T n τs υs).WellFormedL D Δ →
      Compat D (.cons T n τs υs) (.cons T n τs' υs') := by
    intro hw
    obtain ⟨-, ⟨T_d, hd, harity, hn, hlenf, hlayout⟩, hfields⟩ :=
      Ty.WellFormedL.cons_iff.mp hw
    apply Compat.trans (τ'' := .adt T ((List.replicate T_d.lifetimes.length none).map LftVar.ofOpt) τs)
    · exact .consAdtOld (αs' := List.replicate T_d.lifetimes.length none) rfl rfl hd (by simp) rfl (fun _ _ => .refl)
        hn rfl hlenf.symm (fun k hk => (hlayout k (by omega) hk).symm) harity.symm
    · apply Compat.symm
      refine .consAdtOld (αs' := List.replicate T_d.lifetimes.length none) rfl rfl hd (by simp) hlenτ.symm
        (fun j hj => (hτ j (by omega)).symm) hn rfl (by omega) ?_ harity.symm
      intro k hk
      exact ((ih k (by omega)).2 (hfields _ (List.getElem_mem (by omega)))).symm.trans
        (hlayout k (by omega) (by omega)).symm
  have bwd : (Ty.cons T n τs' υs').WellFormedL D Δ →
      Compat D (.cons T n τs υs) (.cons T n τs' υs') := by
    intro hw
    obtain ⟨-, ⟨T_d, hd, harity, hn, hlenf, hlayout⟩, hfields⟩ :=
      Ty.WellFormedL.cons_iff.mp hw
    apply Compat.trans (τ'' := .adt T ((List.replicate T_d.lifetimes.length none).map LftVar.ofOpt) τs')
    · refine .consAdtOld (αs' := List.replicate T_d.lifetimes.length none) rfl rfl hd (by simp) hlenτ hτ hn rfl (by omega) ?_ harity.symm
      intro k hk
      have hwk := (ih k hk).1.mpr (hfields _ (List.getElem_mem (by omega)))
      exact ((ih k hk).2 hwk).trans (hlayout k (by omega) (by omega)).symm
    · exact Compat.symm (.consAdtOld (αs' := List.replicate T_d.lifetimes.length none) rfl rfl hd (by simp) rfl (fun _ _ => .refl)
        hn rfl hlenf.symm (fun k hk => (hlayout k (by omega) hk).symm) harity.symm)
  exact ⟨⟨fun hw => (Compat.wellFormedL_iff hD (fwd hw)).mp hw,
    fun hw => (Compat.wellFormedL_iff hD (bwd hw)).mpr hw⟩, fwd⟩

/-- The set-of-variants WF step of ending: both sides are compatible with the
    folded ADT at the ended layout arguments. -/
theorem variantsEnd_wellFormedL_compat (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {τs τs' : List Ty} {V V' : List (Option (List Ty))}
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hV : V.length = V'.length)
    (hnone : ∀ n, Variants.lookup V n = none ↔ Variants.lookup V' n = none)
    (hlenυ : ∀ n υs υs', Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' →
      υs.length = υs'.length)
    (ih : ∀ n υs υs', Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' →
      ∀ k (hk : k < υs.length) (hk' : k < υs'.length),
        (υs[k].WellFormedL D Δ ↔ υs'[k].WellFormedL D Δ) ∧
          (υs[k].WellFormedL D Δ → Compat D υs[k] υs'[k]))
    (hc : (Ty.variants T τs V).Closed) :
    ((Ty.variants T τs V).WellFormedL D Δ ↔ (Ty.variants T τs' V').WellFormedL D Δ) ∧
      ((Ty.variants T τs V).WellFormedL D Δ →
        Compat D (.variants T τs V) (.variants T τs' V')) := by
  have hc' := hc
  simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at hc'
  have hτc' : ∀ v ∈ τs', v.Closed := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    exact (Compat.closed_iff hD (hτ j (by omega))).mp (hc'.1 _ (List.getElem_mem (by omega)))
  have hsome : ∀ n υs, Variants.lookup V n = some υs →
      ∃ υs', Variants.lookup V' n = some υs' := by
    intro n υs hn
    cases hn' : Variants.lookup V' n with
    | none =>
        rw [(hnone n).mpr hn'] at hn
        cases hn
    | some υs' => exact ⟨υs', rfl⟩
  have hsome' : ∀ n υs', Variants.lookup V' n = some υs' →
      ∃ υs, Variants.lookup V n = some υs := by
    intro n υs' hn'
    cases hn : Variants.lookup V n with
    | none =>
        rw [(hnone n).mp hn] at hn'
        cases hn'
    | some υs => exact ⟨υs, rfl⟩
  have hFF : ∀ {T_d : TypeDecl}, D.HasTypeDecl T T_d → T_d.typeVars.length = τs.length →
      (∀ v ∈ τs, v.WellFormedL D Δ) → ∀ n k (hk' : k < (T_d.ctor n).fields.length),
      Compat D (Ty.subst (T_d.substParams T_d.emptyLftArgs τs) (T_d.ctor n).fields[k])
        (Ty.subst (T_d.substParams T_d.emptyLftArgs τs') (T_d.ctor n).fields[k]) := by
    intro T_d hd harity hw n k hk'
    have hw' : ∀ v ∈ τs', v.WellFormedL D Δ := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
      exact (Compat.wellFormedL_iff hD (hτ j (by omega))
        (hc'.1 _ (List.getElem_mem (by omega)))).mp (hw _ (List.getElem_mem (by omega)))
    have hkf : k < (T_d.fieldTypes n T_d.emptyLftArgs τs).length := by
      simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
    have hkf' : k < (T_d.fieldTypes n T_d.emptyLftArgs τs').length := by
      simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
    have h := TypeDecl.fieldTypes_compat_of_args hD hd harity hlenτ
      (fun v hv => (hw v hv).toLayout (hc'.1 v hv))
      (fun v hv => (hw' v hv).toLayout (hτc' v hv)) hτ k hkf hkf'
    rwa [TypeDecl.getElem_fieldTypes hkf hk', TypeDecl.getElem_fieldTypes hkf' hk'] at h
  have fwd : (Ty.variants T τs V).WellFormedL D Δ →
      Compat D (.variants T τs V) (.variants T τs' V') := by
    intro hw
    obtain ⟨hargs, ⟨T_d, hd, harity, hVc, hne, hlenF, hcomp⟩, hυwf⟩ :=
      Ty.WellFormedL.variants_iff.mp hw
    have hne' := Variants.exists_ne_none_of_none_iff hnone hne
    apply Compat.trans (τ'' := .adt T (T_d.emptyLftArgs.map LftVar.ofOpt) τs')
    · exact .variantsAdt rfl rfl hd (by simp [TypeDecl.emptyLftArgs]) hlenτ (by omega) hτ
        hVc.symm hne rfl (fun n υs hn => (hlenF n υs hn).symm)
        (fun n υs hn k hk hk' =>
          (hcomp n υs hn k hk hk').symm.trans (hFF hd harity hargs n k hk'))
    · apply Compat.symm
      refine .variantsAdt rfl rfl hd (by simp [TypeDecl.emptyLftArgs]) rfl (by omega)
        (fun _ _ => .refl) (by omega) hne' rfl ?_ ?_
      · intro n υs' hn'
        obtain ⟨υs, hn⟩ := hsome' n υs' hn'
        rw [← hlenυ n υs υs' ⟨hn, hn'⟩]
        exact (hlenF n υs hn).symm
      · intro n υs' hn' k hk hk'
        obtain ⟨υs, hn⟩ := hsome' n υs' hn'
        have hk₀ : k < υs.length := by have := hlenυ n υs υs' ⟨hn, hn'⟩; omega
        have hwk := hυwf υs (Variants.lookup_mem hn) _ (List.getElem_mem hk₀)
        exact ((ih n υs υs' ⟨hn, hn'⟩ k hk₀ hk).2 hwk).symm.trans
          ((hcomp n υs hn k hk₀ hk').symm.trans (hFF hd harity hargs n k hk'))
  have bwd : (Ty.variants T τs' V').WellFormedL D Δ →
      Compat D (.variants T τs V) (.variants T τs' V') := by
    intro hw
    obtain ⟨-, ⟨T_d, hd, harity, hVc, hne', hlenF, hcomp⟩, hυwf⟩ :=
      Ty.WellFormedL.variants_iff.mp hw
    have hne := Variants.exists_ne_none_of_none_iff (fun n => (hnone n).symm) hne'
    apply Compat.trans (τ'' := .adt T (T_d.emptyLftArgs.map LftVar.ofOpt) τs')
    · refine .variantsAdt rfl rfl hd (by simp [TypeDecl.emptyLftArgs]) hlenτ harity.symm hτ
        (by omega) hne rfl ?_ ?_
      · intro n υs hn
        obtain ⟨υs', hn'⟩ := hsome n υs hn
        rw [hlenυ n υs υs' ⟨hn, hn'⟩]
        exact (hlenF n υs' hn').symm
      · intro n υs hn k hk hk'
        obtain ⟨υs', hn'⟩ := hsome n υs hn
        have hk₁ : k < υs'.length := by have := hlenυ n υs υs' ⟨hn, hn'⟩; omega
        have hwk' := hυwf υs' (Variants.lookup_mem hn') _ (List.getElem_mem hk₁)
        have hih := ih n υs υs' ⟨hn, hn'⟩ k hk hk₁
        exact (hih.2 (hih.1.mpr hwk')).trans (hcomp n υs' hn' k hk₁ hk').symm
    · exact Compat.symm (.variantsAdt rfl rfl hd (by simp [TypeDecl.emptyLftArgs]) rfl
        harity.symm (fun _ _ => .refl) hVc.symm hne' rfl (fun n υs hn => (hlenF n υs hn).symm)
        (fun n υs hn k hk hk' => (hcomp n υs hn k hk hk').symm))
  exact ⟨⟨fun hw => (Compat.wellFormedL_iff hD (fwd hw) hc).mp hw,
    fun hw => (Compat.wellFormedL_iff hD (bwd hw) hc).mpr hw⟩, fwd⟩

private theorem resLoanEnd_wellFormedL_compat {D : DeclCtx} {Δ : TyVarCtx}
    {α α' β β' : Option Lifetime} {p p' c c' f f' : Ty}
    (ihp : (p.WellFormedL D Δ ↔ p'.WellFormedL D Δ) ∧ (p.WellFormedL D Δ → Compat D p p'))
    (ihc : (c.WellFormedL D Δ ↔ c'.WellFormedL D Δ) ∧ (c.WellFormedL D Δ → Compat D c c'))
    (ihf : (f.WellFormedL D Δ ↔ f'.WellFormedL D Δ) ∧ (f.WellFormedL D Δ → Compat D f f')) :
    ((Ty.resLoan α p c β f).WellFormedL D Δ ↔
      (Ty.resLoan α' p' c' β' f').WellFormedL D Δ) ∧
    ((Ty.resLoan α p c β f).WellFormedL D Δ →
      Compat D (.resLoan α p c β f) (.resLoan α' p' c' β' f')) := by
  refine ⟨?_, ?_⟩
  · simp only [Ty.WellFormedL.resLoan_iff]
    constructor
    · intro hw
      exact ⟨(ihp.2 hw.2.2.1).symm.trans (hw.1.trans (ihc.2 hw.2.2.2.1)),
        (ihp.2 hw.2.2.1).symm.trans (hw.2.1.trans (ihf.2 hw.2.2.2.2)),
        ihp.1.mp hw.2.2.1, ihc.1.mp hw.2.2.2.1, ihf.1.mp hw.2.2.2.2⟩
    · intro hw
      exact ⟨(ihp.2 (ihp.1.mpr hw.2.2.1)).trans
          (hw.1.trans (ihc.2 (ihc.1.mpr hw.2.2.2.1)).symm),
        (ihp.2 (ihp.1.mpr hw.2.2.1)).trans
          (hw.2.1.trans (ihf.2 (ihf.1.mpr hw.2.2.2.2)).symm),
        ihp.1.mpr hw.2.2.1, ihc.1.mpr hw.2.2.2.1, ihf.1.mpr hw.2.2.2.2⟩
  · intro hw
    have h := Ty.WellFormedL.resLoan_iff.mp hw
    have hp := ihp.2 h.2.2.1
    have hc := ihc.2 h.2.2.2.1
    have hf := ihf.2 h.2.2.2.2
    have hpc := hp.symm.trans (h.1.trans hc)
    have hcf := hc.symm.trans ((h.1.symm.trans h.2.1).trans hf)
    exact .resLoan rfl h.1 (h.1.symm.trans h.2.1)
      (hc.trans (.symm (.resLoan rfl hpc hcf (.refl))))

private theorem resBorrowEnd_wellFormedL_compat {D : DeclCtx} {Δ : TyVarCtx}
    {α α' β β' : Option Lifetime} {p p' f f' : Ty}
    (ihp : (p.WellFormedL D Δ ↔ p'.WellFormedL D Δ) ∧ (p.WellFormedL D Δ → Compat D p p'))
    (ihf : (f.WellFormedL D Δ ↔ f'.WellFormedL D Δ) ∧ (f.WellFormedL D Δ → Compat D f f')) :
    ((Ty.resBorrow α p β f).WellFormedL D Δ ↔
      (Ty.resBorrow α' p' β' f').WellFormedL D Δ) ∧
    ((Ty.resBorrow α p β f).WellFormedL D Δ →
      Compat D (.resBorrow α p β f) (.resBorrow α' p' β' f')) := by
  refine ⟨?_, ?_⟩
  · simp only [Ty.WellFormedL.resBorrow_iff]
    constructor
    · exact fun hw => ⟨(ihp.2 hw.2.1).symm.trans (hw.1.trans (ihf.2 hw.2.2)),
        ihp.1.mp hw.2.1, ihf.1.mp hw.2.2⟩
    · exact fun hw => ⟨(ihp.2 (ihp.1.mpr hw.2.1)).trans
        (hw.1.trans (ihf.2 (ihf.1.mpr hw.2.2)).symm),
        ihp.1.mpr hw.2.1, ihf.1.mpr hw.2.2⟩
  · intro hw
    have hw' := Ty.WellFormedL.resBorrow_iff.mp hw
    exact .resBorrow rfl ((Compat.mutBorrow rfl rfl (ihf.2 hw'.2.2) (ihp.2 hw'.2.1)).trans
      (.symm (.resBorrow rfl (.refl))))

/-- **Ending lifetimes keeps a type closed.** The lifetimes it produces are free,
    and `End-Bottom`/`End-Cons` only replace layout annotations by compatible
    types. -/
theorem Ty.EndLifetimes.closed {D : DeclCtx} (hD : D.WellFormed) {Γ : LftCtx}
    {τ τ' : Ty} (h : τ.EndLifetimes D Γ τ') : τ.Closed → τ'.Closed := by
  induction h with
  | lit hτ hτ' => subst hτ hτ'; exact id
  | var hτ hτ' => subst hτ hτ'; exact id
  | symbolic hτ hτ' => subst hτ hτ'; exact id
  | tuple hτ hτ' hlen _ ih =>
      subst hτ hτ'
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff,
        List.forall_mem_iff_forall_getElem]
      intro hc i hi
      exact ih i (by omega) (hc i (by omega))
  | adt hτ hτ' _ _ hlen _ ih =>
      subst hτ hτ'
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff, List.forall_mem_map,
        LftVar.LC_ofOpt, implies_true, true_and, List.forall_mem_iff_forall_getElem]
      intro hc i hi
      exact ih i (by omega) (hc i (by omega))
  | cons hτ hτ' hlenτ hcompat hlenυ _ ih =>
      subst hτ hτ'
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff,
        List.forall_mem_iff_forall_getElem]
      rintro ⟨hτs, hυs⟩
      exact ⟨fun j hj => (Compat.closed_iff hD (hcompat j (by omega))).mp (hτs j (by omega)),
        fun k hk => ih k (by omega) (hυs k (by omega))⟩
  | mutBorrowDead hτ hτ' _ _ _ ihp ihc =>
      subst hτ hτ'
      simp only [Ty.Closed, Ty.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ihp ihc ⊢
      exact fun hc => ⟨trivial, ihp hc.1, ihc hc.2⟩
  | mutBorrowLive hτ hτ' _ _ _ ihp ihc =>
      subst hτ hτ'
      simp only [Ty.Closed, Ty.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ihp ihc ⊢
      exact fun hc => ⟨ihp hc.1, ihc hc.2⟩
  | shrBorrowDead hτ hτ' _ _ ih =>
      subst hτ hτ'
      simp only [Ty.Closed, Ty.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact fun hc => ⟨trivial, ih hc⟩
  | shrBorrowLive hτ hτ' _ _ ih =>
      subst hτ hτ'
      simp only [Ty.Closed, Ty.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | mutLoanDead hτ hτ' _ _ ih =>
      subst hτ hτ'
      simp only [Ty.Closed, Ty.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact fun hc => ⟨trivial, ih hc⟩
  | mutLoanLive hτ hτ' _ _ ih =>
      subst hτ hτ'
      simp only [Ty.Closed, Ty.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | shrLoanDead hτ hτ' _ _ ih =>
      subst hτ hτ'
      simp only [Ty.Closed, Ty.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact fun hc => ⟨trivial, ih hc⟩
  | shrLoanLive hτ hτ' _ _ ih =>
      subst hτ hτ'
      simp only [Ty.Closed, Ty.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | resBorrow hτ hτ' hα hβ _ _ ihp ihf =>
      subst hτ hτ' hα hβ
      simp only [Ty.Closed, Ty.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ihp ihf ⊢
      exact fun hc => ⟨ihp hc.1, ihf hc.2⟩
  | resLoan hτ hτ' hα hβ _ _ _ ihp ihc ihf =>
      subst hτ hτ' hα hβ
      simp only [Ty.Closed, Ty.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ihp ihc ihf ⊢
      exact fun hc => ⟨ihp hc.1, ihc hc.2.1, ihf hc.2.2⟩
  | box hτ hτ' _ ih =>
      subst hτ hτ'
      simp only [Ty.Closed, Ty.ClosedIn] at ih ⊢
      exact ih
  | bot hτ hτ' hc =>
      subst hτ hτ'
      simp only [Ty.Closed, Ty.ClosedIn]
      exact (Compat.closed_iff hD hc).mp
  | @fnPtr _ _ _ _ _ _ _ n C C' τs τs' τs'' βs hτ hτ' hfr _ hlen hlen' _ hcl _ hcl' _ hC' ihs ih =>
      subst hτ hτ' hcl' hC'
      have hβ : βs.length = n := hfr.1
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff,
        List.forall_mem_iff_forall_getElem]
      rintro ⟨_, hτs, hτ₀⟩
      have hclose : ∀ X : Ty, X.Closed → (X.close βs).ClosedIn [n] := fun X hX => by
        have := Ty.closedIn_closeLft βs X [] hX
        rw [hβ] at this
        exact this
      refine ⟨?_, fun k hk => ?_, hclose _ (ih (Ty.LC_openBody (by simpa using hβ) hτ₀))⟩
      · have hgen : ∀ (L : List LftOptConstraint), ∀ c ∈ LftOptConstraint.close βs L,
            LftVar.ClosedIn [n] c.shorter ∧ LftVar.ClosedIn [n] c.longer := by
          intro L
          have := LftVarConstraint.closedIn_closeLft (A := []) βs
            (C := L.map LftOptConstraint.toVar) (fun c hc => by
              obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hc
              exact ⟨LftVar.LC_ofOpt [] _, LftVar.LC_ofOpt [] _⟩)
          rw [hβ] at this
          exact this
        exact fun i hi => hgen _ _ (List.getElem_mem hi)
      · rw [hcl k (by omega)]
        exact hclose _ (ihs k (by omega)
          (Ty.LC_openBody (by simpa using hβ) (hτs k (by omega))))
  | ifThenElse hτ hτ' _ _ ih₀ ih₁ =>
      subst hτ hτ'
      simp only [Ty.Closed, Ty.ClosedIn] at ih₀ ih₁ ⊢
      exact fun hc => ⟨ih₀ hc.1, ih₁ hc.2⟩
  | @variants _ _ _ T τs τs' V V' hτ hτ' hlenτ hcompat _ hnone hlenυ _ ih =>
      subst hτ hτ'
      simp only [Ty.Closed, Ty.ClosedIn, Variants.closedIn_iff_tys, Tys.LC_iff,
        List.forall_mem_iff_forall_getElem]
      rintro ⟨hτs, hυs⟩
      refine ⟨fun j hj => (Compat.closed_iff hD (hcompat j (by omega))).mp (hτs j (by omega)),
        fun υs' hυs' => ?_⟩
      obtain ⟨n, hn'⟩ := Variants.exists_lookup_of_mem hυs'
      cases hn : Variants.lookup V n with
      | none =>
          rw [(hnone n).mp hn] at hn'
          cases hn'
      | some υs =>
          have hl := hlenυ n υs υs' ⟨hn, hn'⟩
          intro k hk
          exact ih n υs υs' ⟨hn, hn'⟩ k (by omega) hk
            (hυs υs (Variants.lookup_mem hn) k (by omega))

/-- **Lifetime ending preserves well-formedness and compatibility.**
Constructor annotations are compared by compatibility; only fields are ended.
The simultaneous induction supplies field compatibility at strict sub-derivations,
and the constructor case routes through its declared empty-lifetime layout. -/
theorem Ty.EndLifetimes.wellFormedL_compat (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {τ τ' : Ty} (h : τ.EndLifetimes D Γ τ')
    (hc : τ.Closed := by lcv_close) :
    (τ.WellFormedL D Δ ↔ τ'.WellFormedL D Δ) ∧
      (τ.WellFormedL D Δ → Compat D τ τ') := by
  revert hc
  induction h with
  | symbolic he he' => intro _; subst_vars; exact ⟨Iff.rfl, fun _ => .refl⟩
  | @ifThenElse _ τ τ' τ₀ τ₁ τ'₀ τ'₁ s he he' h₀ h₁ ih₀ ih₁ =>
      intro hc
      subst he; subst he'
      have ih₀ := ih₀ (by lcv_close)
      have ih₁ := ih₁ (by lcv_close)
      have hw : (Ty.ifThenElse s τ₀ τ₁).WellFormedL D Δ ↔
          (Ty.ifThenElse s τ'₀ τ'₁).WellFormedL D Δ := by
        simp only [Ty.WellFormedL.ifThenElse_iff]
        constructor
        · intro hw
          exact ⟨(ih₀.2 hw.2.1).symm.trans (hw.1.trans (ih₁.2 hw.2.2)),
            ih₀.1.mp hw.2.1, ih₁.1.mp hw.2.2⟩
        · intro hw
          exact ⟨(ih₀.2 (ih₀.1.mpr hw.2.1)).trans
              (hw.1.trans (ih₁.2 (ih₁.1.mpr hw.2.2)).symm),
            ih₀.1.mpr hw.2.1, ih₁.1.mpr hw.2.2⟩
      refine ⟨hw, fun h => ?_⟩
      have hr := Ty.WellFormedL.ifThenElse_iff.mp h
      have hc₀ := ih₀.2 hr.2.1
      have hc₁ := ih₁.2 hr.2.2
      exact .ifThenElse rfl (Compat.ifThenElse rfl hc₀.symm (hc₁.symm.trans hr.1.symm)).symm
        (Compat.ifThenElse rfl (hc₀.symm.trans hr.1) hc₁.symm).symm
  | resLoan he he' _ _ _ _ _ ihp ihc ihf =>
      intro hc
      subst he; subst he'
      have ihp := ihp (by lcv_close)
      have ihc := ihc (by lcv_close)
      have ihf := ihf (by lcv_close)
      exact resLoanEnd_wellFormedL_compat ihp ihc ihf
  | resBorrow he he' _ _ _ _ ihp ihf =>
      intro hc
      subst he; subst he'
      have ihp := ihp (by lcv_close)
      have ihf := ihf (by lcv_close)
      exact resBorrowEnd_wellFormedL_compat ihp ihf
  | lit he he' => intro _; subst he; subst he'; exact ⟨Iff.rfl, fun _ => .refl⟩
  | var he he' => intro _; subst he; subst he'; exact ⟨Iff.rfl, fun _ => .refl⟩
  | @tuple _ _ _ τs τs' he he' hlen _ ih =>
      intro hc
      subst he; subst he'
      have ih := fun j hj => ih j hj (by lcv_close)
      refine ⟨?_, fun hw => .tuple rfl rfl hlen (fun i hi =>
        (ih i hi).2 (Ty.WellFormedL.tuple_iff.mp hw τs[i] (List.getElem_mem hi)))⟩
      simp only [Ty.WellFormedL.tuple_iff]
      constructor
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i (by omega)).1.mp (hw τs[i] (List.getElem_mem (by omega)))
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i hi).1.mpr (hw τs'[i] (List.getElem_mem (by omega)))
  | @adt _ _ _ T αs αs' τs τs' he he' hlenα _ hlen _ ih =>
      intro hc
      subst he; subst he'
      have ih := fun j hj => ih j hj (by lcv_close)
      exact ⟨adtEnd_wellFormedL_iff (by simpa using hlenα) hlen (fun j hj => (ih j hj).1),
        fun hw => .adt rfl rfl hlenα hlen (fun j hj =>
          (ih j hj).2 ((Ty.WellFormedL.adt_iff.mp hw).2 τs[j]
            (List.getElem_mem hj)))⟩
  | @cons _ _ _ T n τs τs' υs υs' he he' hlenτ hτ hlenυ _ ihυ =>
      intro hc
      subst he; subst he'
      have ihυ := fun k hk => ihυ k hk (by lcv_close)
      exact consEnd_wellFormedL_compat hD hlenτ hτ hlenυ ihυ hc
  | mutBorrowDead he he' _ _ _ ihp ihc =>
      intro hc
      subst he; subst he'
      have ihp := ihp (by lcv_close)
      have ihc := ihc (by lcv_close)
      refine ⟨?_, fun hw => ?_⟩
      · simp only [Ty.WellFormedL.mutBorrow_iff]
        constructor
        · exact fun hw => ⟨(ihp.2 hw.2.1).symm.trans (hw.1.trans (ihc.2 hw.2.2)),
            ihp.1.mp hw.2.1, ihc.1.mp hw.2.2⟩
        · exact fun hw => ⟨(ihp.2 (ihp.1.mpr hw.2.1)).trans
            (hw.1.trans (ihc.2 (ihc.1.mpr hw.2.2)).symm),
            ihp.1.mpr hw.2.1, ihc.1.mpr hw.2.2⟩
      · rw [Ty.WellFormedL.mutBorrow_iff] at hw
        exact .mutBorrow (β := none) rfl rfl (ihp.2 hw.2.1) (ihc.2 hw.2.2)
  | mutBorrowLive he he' _ _ _ ihp ihc =>
      intro hc
      subst he; subst he'
      have ihp := ihp (by lcv_close)
      have ihc := ihc (by lcv_close)
      refine ⟨?_, fun hw => ?_⟩
      · simp only [Ty.WellFormedL.mutBorrow_iff]
        constructor
        · exact fun hw => ⟨(ihp.2 hw.2.1).symm.trans (hw.1.trans (ihc.2 hw.2.2)),
            ihp.1.mp hw.2.1, ihc.1.mp hw.2.2⟩
        · exact fun hw => ⟨(ihp.2 (ihp.1.mpr hw.2.1)).trans
            (hw.1.trans (ihc.2 (ihc.1.mpr hw.2.2)).symm),
            ihp.1.mpr hw.2.1, ihc.1.mpr hw.2.2⟩
      · rw [Ty.WellFormedL.mutBorrow_iff] at hw
        exact .mutBorrow rfl rfl (ihp.2 hw.2.1) (ihc.2 hw.2.2)
  | shrBorrowDead he he' _ _ ih =>
      intro hc
      subst he; subst he'
      have ih := ih (by lcv_close)
      exact ⟨by simpa only [Ty.WellFormedL.shrBorrow_iff] using ih.1,
        fun hw => .shrBorrow (β := none) rfl rfl (ih.2 (Ty.WellFormedL.shrBorrow_iff.mp hw))⟩
  | shrBorrowLive he he' _ _ ih =>
      intro hc
      subst he; subst he'
      have ih := ih (by lcv_close)
      exact ⟨by simpa only [Ty.WellFormedL.shrBorrow_iff] using ih.1,
        fun hw => .shrBorrow rfl rfl (ih.2 (Ty.WellFormedL.shrBorrow_iff.mp hw))⟩
  | mutLoanDead he he' _ _ ih =>
      intro hc
      subst he; subst he'
      have ih := ih (by lcv_close)
      refine ⟨by simpa only [Ty.WellFormedL.mutLoan_iff] using ih.1, fun hw => ?_⟩
      exact .mutLoan rfl ((ih.2 (Ty.WellFormedL.mutLoan_iff.mp hw)).trans
        (Compat.mutLoan (α := none) rfl (.refl)).symm)
  | mutLoanLive he he' _ _ ih =>
      intro hc
      subst he; subst he'
      have ih := ih (by lcv_close)
      refine ⟨by simpa only [Ty.WellFormedL.mutLoan_iff] using ih.1, fun hw => ?_⟩
      exact .mutLoan rfl ((ih.2 (Ty.WellFormedL.mutLoan_iff.mp hw)).trans
        (Compat.mutLoan rfl (.refl)).symm)
  | shrLoanDead he he' _ _ ih =>
      intro hc
      subst he; subst he'
      have ih := ih (by lcv_close)
      refine ⟨by simpa only [Ty.WellFormedL.shrLoan_iff] using ih.1, fun hw => ?_⟩
      exact .shrLoan rfl ((ih.2 (Ty.WellFormedL.shrLoan_iff.mp hw)).trans
        (Compat.shrLoan (α := none) rfl (.refl)).symm)
  | shrLoanLive he he' _ _ ih =>
      intro hc
      subst he; subst he'
      have ih := ih (by lcv_close)
      refine ⟨by simpa only [Ty.WellFormedL.shrLoan_iff] using ih.1, fun hw => ?_⟩
      exact .shrLoan rfl ((ih.2 (Ty.WellFormedL.shrLoan_iff.mp hw)).trans
        (Compat.shrLoan rfl (.refl)).symm)
  | box he he' _ ih =>
      intro hc
      subst he; subst he'
      have ih := ih (by lcv_close)
      exact ⟨by simpa only [Ty.WellFormedL.box_iff] using ih.1,
        fun hw => .box rfl rfl (ih.2 (Ty.WellFormedL.box_iff.mp hw))⟩
  | bot he he' hcompat =>
      intro hc
      subst he; subst he'
      exact ⟨by simpa only [Ty.WellFormedL.bot_iff] using Compat.wellFormedL_iff hD hcompat,
        fun _ => (Compat.bot rfl (Compat.symm (Compat.bot rfl hcompat))).symm⟩
  | @fnPtr Γ Γ' τf τf' τ₀ _ τ''₀ n C _ τs τs' τs'' βs hτ hτ' hfr hΓ' hlen hlen' hends hcl hend₀ hcl₀
      hC hC' ihs ih =>
      intro hc
      have hc' : τf'.Closed := (Ty.EndLifetimes.fnPtrOld hτ hτ' hfr hΓ' hlen hlen' hends hcl
        hend₀ hcl₀ hC hC').closed hD hc
      subst hτ hτ' hcl₀ hC'
      have hβ : βs.length = n := hfr.1
      have hβs : (βs.map some).length = n := by simpa using hβ
      have hcl' := hc
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at hcl'
      have hcs : ∀ k (hk : k < τs.length), (τs[k].open (βs.map some)).Closed :=
        fun k hk => Ty.LC_openBody hβs (hcl'.2.1 _ (List.getElem_mem hk))
      have hc₀ : (τ₀.open (βs.map some)).Closed := Ty.LC_openBody hβs hcl'.2.2
      have hopen : ∀ k (hk : k < τs'.length),
          τs'[k].open (βs.map some) = τs''[k]'(by omega) := by
        intro k hk
        rw [hcl k (by omega)]
        exact Ty.openBody_closeBody βs ((hends k (by omega)).closed hD (hcs k (by omega)))
      have hopen₀ : (τ''₀.close βs).open (βs.map some) = τ''₀ :=
        Ty.openBody_closeBody βs (hend₀.closed hD hc₀)
      have hCc : LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0
          (LftOptConstraint.close βs
            (endConstraints Γ' (LftVarConstraint.openFree (βs.map some) C)))) := by
        simp only [LftOptConstraint.close]
        rw [LftVarConstraint.openBody_closeBody βs (LftVarConstraint.closed_map_toVar _)]
        exact LftVarConstraint.closed_map_toVar _
      have hw : (Ty.fnPtr n C τs τ₀).WellFormedL D Δ ↔
          (∀ k (hk : k < τs.length), (τs[k].open (βs.map some)).WellFormedL D Δ) ∧
            (τ₀.open (βs.map some)).WellFormedL D Δ := by
        rw [Ty.WellFormedL.fnPtr_iff_at hD βs hβ hc, List.forall_mem_iff_forall_getElem]
        exact ⟨fun h => h.2, fun h => ⟨hC, h⟩⟩
      have hw' : (Ty.fnPtr n (LftOptConstraint.close βs
            (endConstraints Γ' (LftVarConstraint.openFree (βs.map some) C))) τs'
            (τ''₀.close βs)).WellFormedL D Δ ↔
          (∀ k (hk : k < τs.length), (τs''[k]'(by omega)).WellFormedL D Δ) ∧
            τ''₀.WellFormedL D Δ := by
        rw [Ty.WellFormedL.fnPtr_iff_at hD βs hβ hc', List.forall_mem_iff_forall_getElem,
          hopen₀]
        constructor
        · intro h
          refine ⟨fun k hk => ?_, h.2.2⟩
          have := h.2.1 k (by omega)
          rwa [hopen k (by omega)] at this
        · intro h
          refine ⟨hCc, fun k hk => ?_, h.2⟩
          rw [hopen k hk]
          exact h.1 k (by omega)
      have hiff : (Ty.fnPtr n C τs τ₀).WellFormedL D Δ ↔
          (Ty.fnPtr n (LftOptConstraint.close βs
            (endConstraints Γ' (LftVarConstraint.openFree (βs.map some) C))) τs'
            (τ''₀.close βs)).WellFormedL D Δ := by
        rw [hw, hw']
        constructor
        · intro h
          exact ⟨fun k hk => (ihs k hk (hcs k hk)).1.mp (h.1 k hk), (ih hc₀).1.mp h.2⟩
        · intro h
          exact ⟨fun k hk => (ihs k hk (hcs k hk)).1.mpr (h.1 k hk), (ih hc₀).1.mpr h.2⟩
      refine ⟨hiff, fun h => ?_⟩
      have h' := hw.mp h
      refine .fnPtr (γs := βs) (γs' := βs) rfl rfl hβ hβ hlen' hC hCc (fun k hk => ?_) ?_
      · rw [hopen k (by omega)]
        exact (ihs k hk (hcs k hk)).2 (h'.1 k hk)
      · rw [hopen₀]
        exact (ih hc₀).2 h'.2
  | @variants _ _ _ T τs τs' V V' he he' hlenτ hτ hV hnone hlenυ _ ih =>
      intro hc
      subst he; subst he'
      have hc' := hc
      simp only [Ty.Closed, Ty.ClosedIn] at hc'
      exact variantsEnd_wellFormedL_compat hD hlenτ hτ hV hnone hlenυ
        (fun n υs υs' h k hk hk' => ih n υs υs' h k hk hk'
          (Tys.LC_iff.mp (Variants.closedIn_iff_tys.mp hc'.2 υs (Variants.lookup_mem h.1)) _
            (List.getElem_mem hk))) hc

/-- Well-formedness is preserved by lifetime ending. -/
theorem Ty.EndLifetimes.wellFormedL_iff (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {τ τ' : Ty} (h : τ.EndLifetimes D Γ τ')
    (hc : τ.Closed := by lcv_close) :
    τ.WellFormedL D Δ ↔ τ'.WellFormedL D Δ :=
  (h.wellFormedL_compat hD hc).1

theorem Compat.endLifetimes (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx}
    {τ₀ τ₁ τ'₀ τ'₁ : Ty} (h : Compat D τ₀ τ₁) (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Γ τ'₀)
    (h₁ : τ₁.EndLifetimes D Γ τ'₁) :
    Compat D τ'₀ τ'₁ :=
  Compat.trans ((h₀.wellFormedL_compat hD (Δ := Δ)).2 hw.toL).symm
    (h.trans ((h₁.wellFormedL_compat hD (Δ := Δ) ((h.closed_iff hD).mp (hw.closed τ₀))).2
      ((Compat.wellFormedL_iff hD h).mp hw.toL)))


end BorrowCheck.BC

end
