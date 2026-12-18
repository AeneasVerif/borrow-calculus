module

public import BorrowCheck.BC.Proofs.StrongEnd.Transport
public import BorrowCheck.BC.Proofs.EndableInv

/-!
# `endable` survives lifetime ending

`endable(Γ', τ)` and `End(Γ', τ, τ')` give `endable(Γ', τ')`, in the same context `Γ'`. End keeps
the shape of `τ`, sends a dead lifetime to `∅` and keeps the others, so it keeps which lifetimes
are dead; the subtyping obligations of the dead clauses and the forgettability of the pending ADTs
are transported by `Subtype.endLifetimesCtx` and `Forgettable.endLifetimesCtx` at
`EndCtx.refl Γ'`. Used after BC's Reorg-EndLifetimes, whose premise `endable(kill(Γ, Α), Ω)`
then holds of the ended environment (`reports/bc3-cea2mb.md` §2.2).
-/

@[expose] public section

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- End keeps the deadness of an optional lifetime. -/
theorem LftCtx.lftDead_endLft_iff {Γ : LftCtx} {α : Option Lifetime} :
    LftDead Γ (Γ.endLft α) ↔ LftDead Γ α := by
  by_cases hd : LftDead Γ α
  · simp only [LftCtx.endLft, ite_eq_left hd]
    exact ⟨fun _ => hd, fun _ => .emptyDead rfl⟩
  · simp only [LftCtx.endLft, ite_eq_right hd]

/-- End keeps whether an ADT has a dead lifetime argument. -/
theorem AdtLftPending.endLft_iff {Γ : LftCtx} {αs αs' : List (Option Lifetime)}
    (hlen : αs.length = αs'.length) (hα : ∀ i (hi : i < αs.length), αs'[i] = Γ.endLft αs[i]) :
    AdtLftPending Γ αs' ↔ AdtLftPending Γ αs := by
  constructor
  · rintro ⟨i, hi, hd⟩
    have hi' : i < αs.length := hlen ▸ hi
    rw [hα i hi', LftCtx.lftDead_endLft_iff] at hd
    exact ⟨i, hi', hd⟩
  · rintro ⟨i, hi, hd⟩
    refine ⟨i, hlen ▸ hi, ?_⟩
    rw [hα i hi, LftCtx.lftDead_endLft_iff]
    exact hd

/-- **`endable` survives lifetime ending**, in the context of the ending. -/
theorem Ty.Endable.endLifetimes (hD : D.WellFormed) {Γ : LftCtx} {τ τ' : Ty}
    (hend : τ.EndLifetimes D Γ τ') : τ.Endable D Δ Γ → τ.WellFormed D Δ → τ'.Endable D Δ Γ := by
  induction hend with
  | lit _ hτ' => exact fun _ _ => .lit hτ'
  | var _ hτ' => exact fun _ _ => .var hτ'
  | @tuple Γ τ τ' τs τs' hτ hτ' hlen _ ih =>
      intro he hw
      subst hτ hτ'
      have he' := Ty.Endable_tuple.mp he
      have hw' := Ty.WellFormed.tuple_iff.mp hw
      refine .tuple rfl fun i hi => ?_
      have hi' : i < τs.length := hlen ▸ hi
      exact ih i hi' (he' _ (List.getElem_mem hi')) (hw' _ (List.getElem_mem hi'))
  | @adt Γ τ τ' T αs αs' τs τs' hτ hτ' hlenα hα hlen hτs ih =>
      intro he hw
      subst hτ hτ'
      obtain ⟨T_d, hd, he'⟩ := Ty.Endable_adt.mp he
      have hpend := AdtLftPending.endLft_iff hlenα hα
      by_cases hp : AdtLftPending Γ αs
      · rw [ite_eq_left hp] at he'
        exact .adtPending rfl hd (hpend.mpr hp)
          (Forgettable.endLifetimesCtx hD (EndCtx.refl Γ) he' hw
            (.adt rfl rfl hlenα hα hlen hτs))
      · rw [ite_eq_right hp] at he'
        have hτw : ∀ τ ∈ τs, τ.WellFormed D Δ := by
          cases hw with
          | adt hv _ _ _ hτs' =>
              injection hv with _ _ hv
              subst hv
              exact hτs'
          | _ => simp_all
        refine .adt rfl hd (fun h => hp (hpend.mp h)) fun j hj hfc => ?_
        have hj' : j < τs.length := hlen ▸ hj
        exact ih j hj' (he' j hj' hfc) (hτw _ (List.getElem_mem hj'))
  | @cons Γ τ τ' T n τs τs' υs υs' hτ hτ' _ _ hlenυ _ ih =>
      intro he hw
      subst hτ hτ'
      have he' := Ty.Endable_cons.mp he
      have hυw : ∀ υ ∈ υs, υ.WellFormed D Δ := by
        cases hw with
        | cons hv _ _ _ _ _ _ hυs =>
            injection hv with _ _ _ hv
            subst hv
            exact hυs
        | _ => simp_all
      refine .cons rfl fun k hk => ?_
      have hk' : k < υs.length := hlenυ ▸ hk
      exact ih k hk' (he' _ (List.getElem_mem hk')) (hυw _ (List.getElem_mem hk'))
  | @mutBorrowDead Γ τ τ' α τ_p τ_c τ'_p τ'_c hτ hτ' hdead hp hc _ ihc =>
      intro he hw
      subst hτ hτ'
      rw [LftVar.monadLift_eq_ofOpt] at he
      obtain ⟨hsub, hce⟩ := Ty.Endable_mutBorrow.mp he
      obtain ⟨-, hpw, hcw, -⟩ := Ty.WellFormed.mutBorrow_iff.mp hw
      have hsub' : Subtype D Δ Γ ∅ τ'_c τ'_p :=
        Subtype.endLifetimesCtx hD (EndCtx.refl Γ) (hsub hdead) hcw hc hp hpw.closed
      exact .mutBorrow (α := none) rfl (fun _ => hsub') (ihc hce hcw)
  | @mutBorrowLive Γ τ τ' α τ_p τ_c τ'_p τ'_c hτ hτ' hlive _ _ _ ihc =>
      intro he hw
      subst hτ hτ'
      rw [LftVar.monadLift_eq_ofOpt] at he
      obtain ⟨-, hce⟩ := Ty.Endable_mutBorrow.mp he
      obtain ⟨-, -, hcw, -⟩ := Ty.WellFormed.mutBorrow_iff.mp hw
      exact .mutBorrow rfl (fun h => absurd h hlive.not_dead) (ihc hce hcw)
  | shrBorrowDead _ hτ' _ _ _ => exact fun _ _ => .shrBorrow (α := none) hτ'
  | shrBorrowLive _ hτ' _ _ _ => exact fun _ _ => .shrBorrow hτ'
  | @mutLoanDead Γ τ τ' α τ₀ τ'₀ hτ hτ' _ _ ih =>
      intro he hw
      subst hτ hτ'
      rw [LftVar.monadLift_eq_ofOpt] at he
      cases hw with
      | mutLoan hv hw₀ =>
          injection hv with _ hv
          subst hv
          exact .mutLoan (α := none) rfl (ih (Ty.Endable_mutLoan.mp he) hw₀)
      | _ => simp_all
  | @mutLoanLive Γ τ τ' α τ₀ τ'₀ hτ hτ' _ _ ih =>
      intro he hw
      subst hτ hτ'
      rw [LftVar.monadLift_eq_ofOpt] at he
      cases hw with
      | mutLoan hv hw₀ =>
          injection hv with _ hv
          subst hv
          exact .mutLoan rfl (ih (Ty.Endable_mutLoan.mp he) hw₀)
      | _ => simp_all
  | @shrLoanDead Γ τ τ' α τ₀ τ'₀ hτ hτ' _ _ ih =>
      intro he hw
      subst hτ hτ'
      rw [LftVar.monadLift_eq_ofOpt] at he
      cases hw with
      | shrLoan hv hw₀ =>
          injection hv with _ hv
          subst hv
          exact .shrLoan (α := none) rfl (ih (Ty.Endable_shrLoan.mp he) hw₀)
      | _ => simp_all
  | @shrLoanLive Γ τ τ' α τ₀ τ'₀ hτ hτ' _ _ ih =>
      intro he hw
      subst hτ hτ'
      rw [LftVar.monadLift_eq_ofOpt] at he
      cases hw with
      | shrLoan hv hw₀ =>
          injection hv with _ hv
          subst hv
          exact .shrLoan rfl (ih (Ty.Endable_shrLoan.mp he) hw₀)
      | _ => simp_all
  | @resBorrow Γ τ τ' τ_p τ'_p τ_f τ'_f α α' β β' hτ hτ' _ hβ hp hf ihp _ =>
      intro he hw
      subst hτ hτ'
      rw [LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt] at he
      obtain ⟨hpe, hsub⟩ := Ty.Endable_resBorrow.mp he
      cases hw with
      | resBorrow hv _ hpw hfw =>
          injection hv with _ hv₁ _ hv₂
          subst hv₁ hv₂
          refine .resBorrow rfl (ihp hpe hpw) fun hd => ?_
          rw [hβ, LftCtx.lftDead_endLft_iff] at hd
          exact Subtype.endLifetimesCtx hD (EndCtx.refl Γ) (hsub hd) hpw hp hf hfw.closed
      | _ => simp_all
  | @resLoan Γ τ τ' τ_p τ'_p τ_c τ'_c τ_f τ'_f α α' β β' hτ hτ' hα _ hp hc hf _ ihc ihf =>
      intro he hw
      subst hτ hτ'
      rw [LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt] at he
      obtain ⟨hce, hfe, hsub⟩ := Ty.Endable_resLoan.mp he
      rw [← LftVar.monadLift_eq_ofOpt] at hsub
      cases hw with
      | resLoan hv hpc _ hpw hcw hfw =>
          injection hv with _ hv₁ hv₂ _ hv₃
          subst hv₁ hv₂ hv₃
          refine .resLoan rfl (ihc hce hcw) (ihf hfe hfw) fun hd => ?_
          rw [hα, LftCtx.lftDead_endLft_iff] at hd
          have hα' : α' = none := by rw [hα, LftCtx.endLft, ite_eq_left hd]
          subst hα'
          have hmw : (Ty.mutBorrow α τ_p τ_c).WellFormed D Δ := .mutBorrow rfl hpc hpw hcw
          have hm : (Ty.mutBorrow α τ_p τ_c).EndLifetimes D Γ (.mutBorrow none τ'_p τ'_c) :=
            .mutBorrowDead rfl rfl hd hp hc
          have hbw : (Ty.bot (.mutBorrow α τ_p τ_c)).WellFormed D Δ := .bot rfl hmw
          exact Subtype.endLifetimesCtx hD (EndCtx.refl Γ) (hsub hd) hmw hm
            (.bot rfl rfl ((hm.wellFormedL_compat hD hmw.closed).2 hmw.toL)) hbw.closed
      | _ => simp_all
  | @box Γ τ τ' τ₀ τ'₀ hτ hτ' _ ih =>
      intro he hw
      subst hτ hτ'
      exact .box rfl (ih (Ty.Endable_box.mp he) (Ty.WellFormed.box_iff.mp hw))
  | bot _ hτ' _ => exact fun _ _ => .bot hτ'
  | fnPtr _ hτ' => exact fun _ _ => .fnPtr hτ'
  | symbolic _ hτ' => exact fun _ _ => .symbolic hτ'
  | @ifThenElse Γ τ τ' τ₀ τ₁ τ'₀ τ'₁ s hτ hτ' _ _ ih₀ ih₁ =>
      intro he hw
      subst hτ hτ'
      obtain ⟨he₀, he₁⟩ := Ty.Endable_ifThenElse.mp he
      cases hw with
      | ifThenElse hv _ hw₀ hw₁ =>
          injection hv with _ hv₀ hv₁
          subst hv₀ hv₁
          exact .ifThenElse rfl (ih₀ he₀ hw₀) (ih₁ he₁ hw₁)
      | _ => simp_all
  | @variants Γ τ τ' T τs τs' V V' hτ hτ' _ _ _ hnone hlenυ _ ih =>
      intro he hw
      subst hτ hτ'
      obtain ⟨-, hwυ⟩ := Ty.WellFormed.variants_inv hw
      have he' : ∀ n υs, Variants.lookup V n = some υs →
          ∀ k (hk : k < υs.length), υs[k].Endable D Δ Γ := by
        cases he with
        | variants e h =>
            injection e with _ _ hV
            subst hV
            exact h
        | _ => cases ‹_ = _›
      refine .variants rfl fun n υs' hn' k hk => ?_
      obtain ⟨υs, hn⟩ := Option.ne_none_iff_exists'.mp fun e => by
        rw [(hnone n).mp e] at hn'
        cases hn'
      have hk₀ : k < υs.length := (hlenυ n υs υs' ⟨hn, hn'⟩) ▸ hk
      exact ih n υs υs' ⟨hn, hn'⟩ k hk₀ hk (he' n υs hn k hk₀) (hwυ n υs hn k hk₀)

/-- **`endable` of an environment survives lifetime ending** (BC Reorg-EndLifetimes: its premise
    `endable(kill(Γ, Α), Ω)` holds of `End(kill(Γ, Α), Ω)`). -/
theorem Endable.endLifetimes (hD : D.WellFormed) {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.Endable D Δ Γ Ω) (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ)
    (hend : Env.EndLifetimes D Γ Ω Ω') : Env.Endable D Δ Γ Ω' := by
  unfold Env.Endable at h ⊢
  unfold Env.EndLifetimes at hend
  generalize Ω.bindings = l at h hw hend
  generalize Ω'.bindings = l' at hend ⊢
  revert h hw
  induction hend with
  | nil => exact fun _ _ _ _ hp => absurd hp List.not_mem_nil
  | @cons p p' l l' hpp _ ih =>
      intro h hw x τ hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Ty.Endable.endLifetimes hD hpp.2 (h p.1 p.2 List.mem_cons_self)
          (hw p List.mem_cons_self)
      · exact ih (fun y σ hr => h y σ (List.mem_cons_of_mem _ hr))
          (fun r hr => hw r (List.mem_cons_of_mem _ hr)) x τ hq

end BorrowCheck.BC

end
