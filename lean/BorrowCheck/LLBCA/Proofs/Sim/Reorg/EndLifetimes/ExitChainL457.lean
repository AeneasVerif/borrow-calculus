module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.DescTrack457

/-!
# R4c (start): the loan-spine chain's leaf (round m460A)

`reports/bc3-wA-m460.md`, round R4c of `reports/bc3-wI-m457.md` (the chain over loan-spine paths,
`Env.ExitChainFPL_m457I`). This file holds the chain's LEAF over an `SLPathFP` path, at ANY
unanchored folded value `K` of the chain (the generalization of `Env.chainNormData_m432A`, which
asks a structural path):

* **`Env.chainNormDataL_m460A`** — with the field descent TRACKED (`Value.fieldDescTr_of_wf_m457I`)
  and the goodness facts of VIS-NO-HBV at `K` (no `Hd` lifetime below the view `a` is below a
  member of `K`'s index, a lifetime of the field type, or `∅`; every live lifetime below `a` is
  `Hd`): the field with `M` NORMED re-checks at `K`'s index; or a prefix node judgement of the
  descent (`BC.SubtypeTF.ArlPreJ`: Subtype-Bot, RightForget at a live region, Dead-Right) with
  its tracking and rebuild; or such a node judgement at `M` itself after the target peels.
  HID-BELOW-VIEW is impossible (`Env.visNoHbv_core_m457I`).

At the chain's leaf below a VISIBLE `K₀`, `hGI` is `Env.alphaAt_good_nested_m457I` (INDEX-GOOD)
and `hGF` comes down the chain (header lifetimes are lifetimes of the parent's field type,
existentials by `Env.existential_noHbv_m457I`). Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-- **The loan-spine chain's leaf** (round m460A, R4c of `reports/bc3-wI-m457.md`; the
    generalization of `Env.chainNormData_m432A` from a structural path to an `SLPathFP` path): at
    a well-formed unanchored folded value `K` (index `Α`), `M` (view `a`) read along the `SLPathFP`
    path `Q` of `K`'s field `k`, under the goodness facts of VIS-NO-HBV (`hGI` at `K`'s index,
    `hGF` at the field type's lifetimes, `hnone`) and with every live lifetime below `a` in `Hd`:
    * the field with `M` NORMED re-checks at `K`'s index; or
    * the TRACKED field descent ends at a prefix node judgement (`BC.SubtypeTF.ArlPreJ`) with its
      rebuild; or
    * after the target peels at `M`, `M`'s view is judged by such a node judgement (Subtype-Bot,
      RightForget at a live region, Dead-Right), with the rebuild (round m461A: and, outside the
      Bot / RightForget shapes, the target's `DescTgt_m186B`, for the Dead-Right route).
    The tracked HID-BELOW-VIEW is refuted by `Env.visNoHbv_core_m457I`. -/
theorem Env.chainNormDataL_m460A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {Hd : Lifetime → Prop} (hD : D.WellFormed) {Α : BC.LftSet} {ad : Bool} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool}
    (hwfK : (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).WellFormed D Δ Γh Α ad)
    {k : Nat} (hk : k < vs.length) {Q : PathElems} {Q' : BC.PathElems}
    (hsQ : vs[k].SLPathFP Q Q') {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hrM : Read vs[k] Q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) {T_d : BC.TypeDecl}
    (hT : D.HasTypeDecl T T_d) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hlive : ∀ γ ∈ Γh.live, BC.LftLe Γh (some γ) (some a) → Hd γ)
    (hGI : ∀ μ ∈ Α, ∀ γ, Hd γ → BC.LftLe Γh (some γ) (some a) → ¬ BC.LftLe Γh (some γ) μ)
    (hGF : ∀ l ∈ (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes, ∀ γ, Hd γ →
      BC.LftLe Γh (some γ) (some a) → ¬ BC.LftLe Γh (some γ) (some l))
    (hnone : ∀ γ, Hd γ → ¬ BC.LftLe Γh (some γ) none) :
    (∃ c', Write vs[k] Q (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) c' ∧
      BC.Subtype D Δ.toBC Γh Α c'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∨
    (∃ (P₁ P₂ : BC.PathElems) (u₁ t : BC.Ty) (Α' : BC.LftSet), Q' = P₁ ++ P₂ ∧
      BC.Ty.LoanAtFP vs[k].toBC P₁ u₁ ∧ BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' u₁ t ∧
      BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] t ∧
      BC.Ty.TgtAlong_m457I D (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P₁ t ∧
      BC.LftSet.ArlBound Γh Α (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Α' ∧
      ∀ w' σ', BC.Ty.LoanReplaceFP vs[k].toBC P₁ u₁ w' σ' → BC.SubtypeTF D Δ.toBC Γh Α' w' t →
        BC.SubtypeTF D Δ.toBC Γh Α σ' (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∨
    (∃ (t : BC.Ty) (Α' : BC.LftSet),
      ((∃ A, t = .bot A) ∨ (∃ (ρ : Option Lifetime) (τ' : BC.Ty),
          t = .mutLoan (BC.LftVar.ofOpt ρ) τ') ∨
        BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] t) ∧
      BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC t ∧
      ∀ w' σ', BC.Ty.LoanReplaceFP vs[k].toBC Q' (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC
          w' σ' → BC.SubtypeTF D Δ.toBC Γh Α' w' t →
        BC.SubtypeTF D Δ.toBC Γh Α σ' (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) := by
  obtain ⟨T_d₁, hT₁, hk₁, hres⟩ := Value.fieldDescTr_of_wf_m457I hD hwfK hk hsQ hrM
  cases hT.unique hT₁
  obtain ⟨T_d₂, hT₂, -, -, hτs, -, -, -, -, -, -, -, hτwf⟩ := hwfK
  cases hT.unique hT₂
  have hfty : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC :=
    BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
  have hto : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC =
      .mutBorrow (some a : Option Lifetime) τ_p w.toBC := by rw [Value.toBC]
  have hton : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).toBC =
      .mutBorrow (none : Option Lifetime) τ_p w.toBC := by rw [Value.toBC]
  rcases hres with ⟨t, Β, hs, ht, hTt, hB, -, hr⟩ |
    ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, ht, hTt, hB, -, hr⟩
  · rw [hto] at hs hr ⊢
    rcases BC.SubtypeTF.reachedMBTr_m460A _ (Nat.lt_succ_self t.size) hs ht hTt hB hr with
      ⟨A, Β', hjb, hrbb⟩ | ⟨ρ, τ', Β', hρ, hkill, hfg, hrbr⟩ |
        ⟨t', Β', hdt, hrb', ⟨β, τ', rfl, hd⟩, hf, hc⟩ | ⟨β, P, C, Β', hjc, htg', hT', hB', hrb'⟩
    · exact .inr (.inr ⟨.bot A, Β', .inl ⟨A, rfl⟩, .inl ⟨A, rfl, hjb⟩, hrbb⟩)
    · exact .inr (.inr ⟨.mutLoan (BC.LftVar.ofOpt ρ) τ', Β', .inr (.inl ⟨ρ, τ', rfl⟩),
        .inr (.inl ⟨ρ, τ', rfl, hρ, hkill, hfg⟩), hrbr⟩)
    · exact .inr (.inr ⟨_, Β', .inr (.inr hdt), .inr (.inr ⟨.inr ⟨β, τ', rfl, hd⟩, hf, hc⟩), hrb'⟩)
    · have hPwf : P.WellFormed D Δ.toBC :=
        (BC.Ty.WellFormed.mutBorrow_iff.mp (htg'.1 hD hfty)).2.1
      rcases BC.SubtypeTF.reachedCongr_m413B hjc hPwf hlive with hbv | ⟨hβ, hf, hcomp⟩ | hN
      · exact (Env.visNoHbv_core_m457I (D := D) (Δ := Δ.toBC) (σ := vs[k].toBC) (P := Q')
          (u := .mutBorrow (some a : Option Lifetime) τ_p w.toBC) hGI hGF hnone
          ⟨β, P, C, Β', hjc, htg', hT', hB', hrb', hbv⟩).elim
      · exact .inr (.inr ⟨_, Β', .inr (.inr htg'), .inr (.inr ⟨.inl ⟨β, P, C, rfl, hβ⟩, hf, hcomp⟩),
          hrb'⟩)
      · obtain ⟨c', hW⟩ := read_write_exists hrM (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
        have hrep := hsQ.write_toBC hrM hW
        rw [hto, hton] at hrep
        exact .inl ⟨c', hW, (hrb' _ _ hrep hN).toSubtype⟩
  · exact .inr (.inl ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, ht, hTt, hB, hr⟩)

/-- **The target peels at a reached folded ADT, tracked** (round m460A, R4c: the chain step's
    twin of `BC.SubtypeTF.reachedMBTr_m460A`): a TRACKED reached outcome of the field descent at a
    node whose BC view is a folded ADT `T<αs, τs>` (a nested fold `K` of the chain) is, after the
    target peels (MutableLoan-Right, RightForget at a dead region, SharedLoan-Right — its region
    a lifetime of `τ` —, ReservedLoan-Right, ReservedBorrow-Right) are undone with the tracking
    kept: a node judgement (`BC.SubtypeTF.ArlPreJ`: Subtype-Bot, RightForget at a live region,
    Dead-Right), or a HEAD image of the same declaration — an ADT `T<αs', τs'>` (Refl,
    Subtype-Adt, the structure round trip Subtype-Adt-Struct-Adt), a constructed `T::0<τs', υs>`
    (Subtype-Adt-Struct) or (merge m638, round m639A) a set of variants `T<τs'>.V'` (a structure
    below a set of variants, `BC.SubtypeTF.adtVariants`) — a tracked target node with its bounded index: the NRAISE-B image `K'`
    of the chain's `step` (or its structure unfolding). -/
theorem BC.SubtypeTF.reachedAdtTr_m460A {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {σ τ : BC.Ty} {P : BC.PathElems} {T : String} {αs : List (Option Lifetime)}
    {τs : List BC.Ty} :
    ∀ (m : Nat) {Α' : BC.LftSet} {t : BC.Ty}, t.size < m →
      BC.SubtypeTF D Δ Γ Α' (.adt T (αs.map BC.LftVar.ofOpt) τs) t →
      BC.SubtypeTF.DescTgt_m186B D Δ τ t →
      BC.Ty.TgtAlong_m457I D τ P t → BC.LftSet.ArlBound Γ Α τ Α' →
      (∀ w σ', BC.Ty.LoanReplaceFP σ P (.adt T (αs.map BC.LftVar.ofOpt) τs) w σ' →
        BC.SubtypeTF D Δ Γ Α' w t → BC.SubtypeTF D Δ Γ Α σ' τ) →
      (∃ (t' : BC.Ty) (Α'' : BC.LftSet),
        BC.SubtypeTF.ArlPreJ D Δ Γ Α'' (.adt T (αs.map BC.LftVar.ofOpt) τs) t' ∧
        ∀ w σ', BC.Ty.LoanReplaceFP σ P (.adt T (αs.map BC.LftVar.ofOpt) τs) w σ' →
          BC.SubtypeTF D Δ Γ Α'' w t' → BC.SubtypeTF D Δ Γ Α σ' τ) ∨
      (∃ (t' : BC.Ty) (Α'' : BC.LftSet),
        ((∃ (αs' : List (Option Lifetime)) (τs' : List BC.Ty),
            t' = .adt T (αs'.map BC.LftVar.ofOpt) τs') ∨
          (∃ (τs' υs : List BC.Ty), t' = .cons T 0 τs' υs) ∨
          ∃ (τs' : List BC.Ty) (V' : List (Option (List BC.Ty))), t' = .variants T τs' V') ∧
        BC.SubtypeTF D Δ Γ Α'' (.adt T (αs.map BC.LftVar.ofOpt) τs) t' ∧
        BC.SubtypeTF.DescTgt_m186B D Δ τ t' ∧ BC.Ty.TgtAlong_m457I D τ P t' ∧
        BC.LftSet.ArlBound Γ Α τ Α'' ∧
        ∀ w σ', BC.Ty.LoanReplaceFP σ P (.adt T (αs.map BC.LftVar.ofOpt) τs) w σ' →
          BC.SubtypeTF D Δ Γ Α'' w t' → BC.SubtypeTF D Δ Γ Α σ' τ) := by
  intro m
  induction m with
  | zero =>
      intro Α' t ht
      exact absurd ht (Nat.not_lt_zero _)
  | succ m ih =>
  intro Α' t ht h htg hT hB hrb
  have h₀ := h
  cases h with
  | refl he =>
      subst he
      exact .inr ⟨_, Α', .inl ⟨αs, τs, rfl⟩, h₀, htg, hT, hB, hrb⟩
  | adt h0 h1 =>
      simp only [BC.Ty.adt.injEq] at h0
      obtain ⟨rfl, -, -⟩ := h0
      subst h1
      exact .inr ⟨_, Α', .inl ⟨_, _, rfl⟩, h₀, htg, hT, hB, hrb⟩
  | adtStructAdt _ h0 h1 =>
      simp only [BC.Ty.adt.injEq] at h0
      obtain ⟨rfl, -, -⟩ := h0
      subst h1
      exact .inr ⟨_, Α', .inl ⟨_, _, rfl⟩, h₀, htg, hT, hB, hrb⟩
  | adtStruct _ h0 h1 =>
      simp only [BC.Ty.adt.injEq] at h0
      obtain ⟨rfl, -, -⟩ := h0
      subst h1
      exact .inr ⟨_, Α', .inr (.inl ⟨_, _, rfl⟩), h₀, htg, hT, hB, hrb⟩
  | adtVariants h0 h1 =>
      simp only [BC.Ty.adt.injEq] at h0
      obtain ⟨rfl, -, -⟩ := h0
      subst h1
      exact .inr ⟨_, Α', .inr (.inr ⟨_, _, rfl⟩), h₀, htg, hT, hB, hrb⟩
  | bot h0 h1 =>
      subst h1
      exact .inl ⟨_, Α', .inl ⟨_, rfl, h₀⟩, hrb⟩
  | mutBorrowDeadRight h1 hd hf _ hcomp =>
      subst h1
      exact .inl ⟨_, Α', .inr (.inr ⟨.inl ⟨_, _, _, rfl, hd⟩, hf, hcomp⟩), hrb⟩
  | shrBorrowDeadRight h1 hd hf hcomp =>
      subst h1
      exact .inl ⟨_, Α', .inr (.inr ⟨.inr ⟨_, _, rfl, hd⟩, hf, hcomp⟩), hrb⟩
  | @mutLoanRightForget _ _ _ _ ρ _ τ' h0 h1 hsub hf =>
      subst h1
      by_cases hρ : BC.LftDead Γ ρ
      · rw [BC.LftCtx.kill_eq_of_dead hρ] at hsub
        have hlt : τ'.size < m := by
          simp only [BC.Ty.size] at ht
          omega
        rw [← h0] at hsub
        exact ih hlt hsub (htg.trans .mutLoan) (hT.append_nil (.peelMut .nil)) hB
          fun w σ' hr hw => hrb w σ' hr (.mutLoanRight rfl rfl hw)
      · rw [← h0] at hsub hf
        exact .inl ⟨_, Α', .inr (.inl ⟨ρ, τ', by simp only [BC.LftVar.monadLift_eq_ofOpt], hρ,
          hsub, hf⟩), hrb⟩
  | @mutLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
      subst h1
      rw [← h0] at hsub
      have hlt : τ'.size < m := by
        simp only [BC.Ty.size] at ht
        omega
      exact ih hlt hsub (htg.trans .mutLoan) (hT.append_nil (.peelMut .nil)) hB
        fun w σ' hr hw => hrb w σ' hr (.mutLoanRight rfl rfl hw)
  | @shrLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
      subst h1
      rw [← h0] at hsub
      have hlt : τ'.size < m := by
        simp only [BC.Ty.size] at ht
        omega
      refine ih hlt hsub (htg.trans .shrLoan) (hT.append_nil (.peelShr .nil))
        (hB.insert_of_mem_m457I fun z hz => hT.lifetimes_subset ?_)
        fun w σ' hr hw => hrb w σ' hr (.shrLoanRight rfl rfl hw)
      subst hz
      simp [BC.Ty.lifetimes]
  | @resLoanRight _ _ _ _ α β τ_p τ_c τ_f h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
      subst h1
      have hlt : BC.Ty.size (.mutLoan (β >>= fun b => pure (BC.LftVar.free b)) τ_f) < m := by
        simp only [BC.Ty.size] at ht ⊢
        omega
      exact ih hlt hsub (htg.trans .resLoan) (hT.append_nil (.peelRes .nil)) hB
        fun w σ' hr hw => hrb w σ' hr (.resLoanRight rfl hd hc₁ hc₂ hw hw₁ hw₂)
  | @resBorrowRight _ _ _ _ α β τ_p τ_f h1 hsub hwτ =>
      subst h1
      have hlt : BC.Ty.size (.mutBorrow β τ_f τ_p) < m := by
        simp only [BC.Ty.size] at ht ⊢
        omega
      exact ih hlt hsub (htg.trans .resBorrow) (hT.append_nil (.peelRB .nil)) hB
        fun w σ' hr hw => hrb w σ' hr (.resBorrowRight rfl hw hwτ)
  | _ => simp only [reduceCtorEq] at *

/-- **A folded ADT typed below a set of variants is a one-constructor existential-free struct**
    (round m639A, the twin of `BC.SubtypeTF.adt_cons_struct_m476A`: the only trans-free rule from
    an ADT to a set of variants is `BC.SubtypeTF.adtVariants`). -/
theorem BC.SubtypeTF.adt_variants_struct_m639 {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {T : String} {αs : List (Option Lifetime)} {τs : List BC.Ty} {T' : String}
    {τs' : List BC.Ty} {V' : List (Option (List BC.Ty))} {T_d : BC.TypeDecl}
    (hT : D.HasTypeDecl T T_d)
    (h : BC.SubtypeTF D Δ Γ Α (.adt T (αs.map BC.LftVar.ofOpt) τs) (.variants T' τs' V')) :
    T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = [] := by
  cases h with
  | adtVariants h0 _ _ hd hone hex =>
      simp only [BC.Ty.adt.injEq] at h0
      obtain ⟨rfl, -, -⟩ := h0
      cases hd.unique hT
      exact ⟨hone, hex⟩
  | _ => simp_all

end BorrowCheck.LLBCA

end
