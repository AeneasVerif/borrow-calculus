/-
  BorrowCheck.BC.Proofs.StrongEnd.Transport — transporting subtyping,
  shared subtyping and forgettability along lifetime ending, and the
  comparison of regular with strong lifetime ending.

  **These theorems exist solely to support strong ending.** That is what
  licenses them to assume `Value.WellFormed`: since `End-Bottom` may replace a
  bottom's annotation by any compatible type, relating two endings of the same
  ADT needs the declaration to exist. Do not use `BC.Value.WellFormed` outside
  this development.
-/
import BorrowCheck.BC.Proofs.StrongEnd.SubstDecl

namespace BorrowCheck.BC

theorem Value.EndLifetimes.compat (hD : D.WellFormed) {Δ : TyVarCtx}
    {Alpha : Finset Lifetime} {τ τ₀ τ₁ : Value} (hw : τ.WellFormed D Δ)
    (h₀ : τ.EndLifetimes D Alpha τ₀)
    (h₁ : τ.EndLifetimes D Alpha τ₁) :
    Compat D τ₀ τ₁ :=
  Compat.trans ((h₀.wellFormed_compat hD (Δ := Δ)).2 hw).symm
    ((h₁.wellFormed_compat hD (Δ := Δ)).2 hw)

private theorem tupleComponents_size_lt {as bs : List Value}
    {n i : Nat}
    (hsize : sizeOf (Value.tuple as) + sizeOf (Value.tuple bs) < n + 1)
    (hia : i < as.length) (hib : i < bs.length) :
    sizeOf as[i] + sizeOf bs[i] < n := by
  have ha := Value.getElem_size_lt as i hia
  have hb := Value.getElem_size_lt bs i hib
  omega

private theorem tupleComponent_size_lt {as : List Value}
    {n i : Nat}
    (hsize : sizeOf (Value.tuple as) < n + 1)
    (hi : i < as.length) :
    sizeOf as[i] < n := by
  have ha := Value.getElem_size_lt as i hi
  omega

/-- **Two endings of the same type are related, in both directions, by
    subtyping and by shared subtyping.**

    `End-Bottom` may replace a bottom's annotation by any compatible type, so
    two endings of the same type need not be syntactically equal: they differ
    only inside bottom annotations, which `Subtype-Bottom` and
    `SharedSubtype-Bottom` absorb. Both directions are proved simultaneously
    because the ADT rules compare type arguments at their declared variance.

    The source has to be well formed: `SharedSubtype-MutableBorrow` compares the
    two promise types with `Compat`, which the `Compat` rules only derive for a
    constructor application whose fields match its declaration. -/
theorem Value.EndLifetimes.related {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {τ τ₀ : Value}
    (h₀ : τ.EndLifetimes D Alpha τ₀) :
    τ.WellFormed D Δ → ∀ {τ₁ : Value}, τ.EndLifetimes D Alpha τ₁ →
      Subtype D Δ Γ τ₀ τ₁ ∧ Subtype D Δ Γ τ₁ τ₀ ∧
      SharedSubtype D Δ Γ τ₀ τ₁ ∧ SharedSubtype D Δ Γ τ₁ τ₀ := by
  induction h₀ with
  | lit he₀ he₁ =>
      subst_vars
      intro hw τ₁ h₁
      cases h₁ with
      | lit hs ho =>
          injection hs with hs
          subst_vars
          exact ⟨.refl rfl, .refl rfl, .refl rfl, .refl rfl⟩
      | _ => simp only [reduceCtorEq] at *
  | var he₀ he₁ =>
      subst_vars
      intro hw τ₁ h₁
      cases h₁ with
      | var hs ho =>
          injection hs with hs
          subst_vars
          exact ⟨.refl rfl, .refl rfl, .refl rfl, .refl rfl⟩
      | _ => simp only [reduceCtorEq] at *
  | bot he₀ he₁ hc =>
      subst_vars
      intro hw τ₁ h₁
      cases h₁ with
      | bot hs ho hc' =>
          injection hs with hs
          subst_vars
          have hcc := hc.symm.trans hc'
          have hs₀ : Compat D (Value.bot _) _ := Compat.bot rfl hcc
          have hs₁ : Compat D (Value.bot _) _ := Compat.bot rfl hcc.symm
          exact ⟨.bot rfl rfl (.bot rfl) hs₀.symm,
            .bot rfl rfl (.bot rfl) hs₁.symm,
            .bot rfl rfl hs₀, .bot rfl rfl hs₁⟩
      | _ => simp only [reduceCtorEq] at *
  | box he₀ he₁ _ ih =>
      subst_vars
      intro hw τ₁ h₁
      cases h₁ with
      | box hs ho hi =>
          injection hs with hs
          subst_vars
          obtain ⟨s₀, s₁, ss₀, ss₁⟩ := ih (Value.WellFormed.box_iff.mp hw) hi
          exact ⟨.box rfl rfl s₀, .box rfl rfl s₁,
            .box rfl rfl ss₀, .box rfl rfl ss₁⟩
      | _ => simp only [reduceCtorEq] at *
  | mutBorrowDead he₀ he₁ hm hep _ ihp ihc
  | mutBorrowLive he₀ he₁ hm hep _ ihp ihc =>
      subst_vars
      intro hw τ₁ h₁
      have hwb := Value.WellFormed.mutBorrow_iff.mp hw
      obtain ⟨p₁, c₁, ho, hp₁, hc₁⟩ := Value.EndLifetimes.mutBorrow_inv h₁
      subst ho
      obtain ⟨sp₀, sp₁, ssp₀, _⟩ := ihp hwb.2.1 hp₁
      obtain ⟨sc₀, sc₁, ssc₀, ssc₁⟩ := ihc hwb.2.2 hc₁
      have hcp := Value.EndLifetimes.compat (Δ := Δ) hD hwb.2.1 hep hp₁
      exact ⟨.mutBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) sp₁ sc₀,
        .mutBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) sp₀ sc₁,
        .mutBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) hcp ssc₀,
        .mutBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) hcp.symm ssc₁⟩
  | shrBorrowDead he₀ he₁ hm _ ih
  | shrBorrowLive he₀ he₁ hm _ ih =>
      subst_vars
      intro hw τ₁ h₁
      obtain ⟨b, ho, hb⟩ := Value.EndLifetimes.shrBorrow_inv h₁
      subst ho
      obtain ⟨_, _, ss₀, ss₁⟩ := ih (Value.WellFormed.shrBorrow_iff.mp hw) hb
      exact ⟨.shrBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) ss₀,
        .shrBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) ss₁,
        .shrBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) ss₀,
        .shrBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) ss₁⟩
  | mutLoanDead he₀ he₁ hm _ ih
  | mutLoanLive he₀ he₁ hm _ ih =>
      subst_vars
      intro hw τ₁ h₁
      obtain ⟨b, ho, hb⟩ := Value.EndLifetimes.mutLoan_inv h₁
      subst ho
      obtain ⟨s₀, s₁, ss₀, ss₁⟩ := ih (Value.WellFormed.mutLoan_iff.mp hw) hb
      exact ⟨.mutLoan rfl rfl (LftLe.refl (by simp [endLifetime, hm])) s₀,
        .mutLoan rfl rfl (LftLe.refl (by simp [endLifetime, hm])) s₁,
        .mutLoan rfl rfl (LftLe.refl (by simp [endLifetime, hm])) ss₀,
        .mutLoan rfl rfl (LftLe.refl (by simp [endLifetime, hm])) ss₁⟩
  | shrLoanDead he₀ he₁ hm _ ih
  | shrLoanLive he₀ he₁ hm _ ih =>
      subst_vars
      intro hw τ₁ h₁
      obtain ⟨b, ho, hb⟩ := Value.EndLifetimes.shrLoan_inv h₁
      subst ho
      obtain ⟨s₀, s₁, ss₀, ss₁⟩ := ih (Value.WellFormed.shrLoan_iff.mp hw) hb
      exact ⟨.shrLoan rfl rfl (LftLe.refl (by simp [endLifetime, hm])) s₀,
        .shrLoan rfl rfl (LftLe.refl (by simp [endLifetime, hm])) s₁,
        .shrLoan rfl rfl ss₀, .shrLoan rfl rfl ss₁⟩
  | tuple he₀ he₁ hlen _ ih =>
      subst_vars
      intro hw τ₁ h₁
      cases h₁ with
      | tuple hs ho hlen₁ hends₁ =>
          injection hs with hs
          subst_vars
          have key : ∀ i (hi : i < _), _ := fun i hi =>
            ih i hi (Value.WellFormed.tuple_iff.mp hw _ (List.getElem_mem hi))
              (hends₁ i hi)
          exact ⟨.tuple rfl rfl (by omega) (fun i hi => (key i (by omega)).1),
            .tuple rfl rfl (by omega) (fun i hi => (key i (by omega)).2.1),
            .tuple rfl rfl (by omega) (fun i hi => (key i (by omega)).2.2.1),
            .tuple rfl rfl (by omega) (fun i hi => (key i (by omega)).2.2.2)⟩
      | _ => simp only [reduceCtorEq] at *
  | adt he₀ he₁ hlen _ ih =>
      subst_vars
      intro hw τ₁ h₁
      obtain ⟨τe, ho, hlen₁, hends₁⟩ := Value.EndLifetimes.adt_inv h₁
      subst ho
      have key : ∀ j (hj : j < _), _ := fun j hj =>
        ih j hj ((Value.WellFormed.adt_iff.mp hw).2 _ (List.getElem_mem hj))
          (hends₁ j hj)
      exact ⟨.adt rfl rfl (by omega) (fun i _ => LftComp.refl_self)
          (by omega) (fun j hj => SubtypeV.of_both (key j (by omega)).1 (key j (by omega)).2.1),
        .adt rfl rfl (by omega) (fun i _ => LftComp.refl_self)
          (by omega) (fun j hj =>
            SubtypeV.of_both (key j (by omega)).2.1 (key j (by omega)).1),
        .adt rfl rfl (by omega) (fun i _ => LftComp.refl_self)
          (by omega) (fun j hj =>
            SharedSubtypeV.of_both (key j (by omega)).2.2.1 (key j (by omega)).2.2.2),
        .adt rfl rfl (by omega) (fun i _ => LftComp.refl_self)
          (by omega) (fun j hj =>
            SharedSubtypeV.of_both (key j (by omega)).2.2.2
              (key j (by omega)).2.2.1)⟩
  | cons he₀ he₁ hlenτ _ hlenυ _ ihτ ihυ =>
      subst_vars
      intro hw τ₁ h₁
      obtain ⟨τe, υe, ho, hlenτ₁, hlenυ₁, hendsτ₁, hendsυ₁⟩ :=
        Value.EndLifetimes.cons_inv h₁
      subst ho
      have hwc := Value.WellFormed.cons_iff.mp hw
      have keyτ : ∀ j (hj : j < _), _ := fun j hj =>
        ihτ j hj ((Value.WellFormed.adt_iff.mp hwc.1).2 _ (List.getElem_mem hj))
          (hendsτ₁ j hj)
      have keyυ : ∀ k (hk : k < _), _ := fun k hk =>
        ihυ k hk (hwc.2.2 _ (List.getElem_mem hk)) (hendsυ₁ k hk)
      refine ⟨.cons rfl rfl ?_ (by omega) (fun k hk => (keyυ k (by omega)).1),
        .cons rfl rfl ?_ (by omega) (fun k hk => (keyυ k (by omega)).2.1),
        .cons rfl rfl ?_ (by omega) (fun k hk => (keyυ k (by omega)).2.2.1),
        .cons rfl rfl ?_ (by omega) (fun k hk => (keyυ k (by omega)).2.2.2)⟩
      · exact .adt rfl rfl (by omega) (fun i _ => LftComp.refl_self)
          (by omega) (fun j hj => SubtypeV.of_both (keyτ j (by omega)).1 (keyτ j (by omega)).2.1)
      · exact .adt rfl rfl (by omega) (fun i _ => LftComp.refl_self)
          (by omega) (fun j hj =>
            SubtypeV.of_both (keyτ j (by omega)).2.1 (keyτ j (by omega)).1)
      · exact .adt rfl rfl (by omega) (fun i _ => LftComp.refl_self)
          (by omega) (fun j hj =>
            SharedSubtypeV.of_both (keyτ j (by omega)).2.2.1 (keyτ j (by omega)).2.2.2)
      · exact .adt rfl rfl (by omega) (fun i _ => LftComp.refl_self)
          (by omega) (fun j hj =>
            SharedSubtypeV.of_both (keyτ j (by omega)).2.2.2
              (keyτ j (by omega)).2.2.1)

/-! ### Transporting subtyping along lifetime ending

The theorems in this section exist solely to support the strong-ending
development below (`Value.endLifetimes_strongEnd` and
`Env.regularEndingBelowStrongEnding`); they have no other consumers.

`End-Bottom` may replace a bottom's annotation by any compatible type, so two
endings of the same type need not be equal and these transport theorems can no
longer rely on determinism. They need the source to be well formed: the
`Compat` premises of the borrow rules are only derivable for a constructor
application whose fields match its declaration. **Do not use
`BC.Value.WellFormed` outside the strong-ending development.** -/

theorem SharedSubtype.endLifetimes {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Alpha : Finset Lifetime} (hctx : EndCtx Γ Γ' Alpha)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : SharedSubtype D Δ Γ τ₀ τ₁)
    (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Alpha τ'₀)
    (h₁ : τ₁.EndLifetimes D Alpha τ'₁) :
    SharedSubtype D Δ Γ' τ'₀ τ'₁ := by
  induction h using SharedSubtype.rec
    (motive_2 := fun Γ p τ τ' _ =>
      ∀ {Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Alpha → τ.WellFormed D Δ →
        τ.EndLifetimes D Alpha σ₀ → τ'.EndLifetimes D Alpha σ₁ →
        SharedSubtypeV D Δ Γ' p σ₀ σ₁)
    generalizing Γ' τ'₀ τ'₁ with
  | refl heq =>
      subst heq
      -- `End-Bottom` is non-deterministic, so the two endings need not be
      -- equal; they are however related by shared subtyping
      exact (h₀.related hD hw h₁).2.2.1
  | mutBorrow he₀ he₁ hle hc hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a_p, a_c, hout₀, ha_p, ha_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ'₀) h₀
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      have hwb := Value.WellFormed.mutBorrow_iff.mp hw
      exact .mutBorrow rfl rfl (hctx.lftLe hle)
        (hc.endLifetimes hD hwb.2.1 ha_p hb_p) (ih hctx hwb.2.2 ha_c hb_c)
  | shrBorrow he₀ he₁ hle hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .shrBorrow rfl rfl (hctx.lftLe hle)
        (ih hctx (Value.WellFormed.shrBorrow_iff.mp hw) ha hb)
  | mutLoan he₀ he₁ hle hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .mutLoan rfl rfl (hctx.lftLe hle)
        (ih hctx (Value.WellFormed.mutLoan_iff.mp hw) ha hb)
  | shrLoan he₀ he₁ hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .shrLoan rfl rfl (ih hctx (Value.WellFormed.shrLoan_iff.mp hw) ha hb)
  | box he₀ he₁ hinner ih =>
      subst he₀
      subst he₁
      cases h₀ with
      | box hsource hout₀ ha =>
        injection hsource
        subst_vars
        cases h₁ with
        | box hsource hout₁ hb =>
          injection hsource
          subst_vars
          exact .box rfl rfl (ih hctx (Value.WellFormed.box_iff.mp hw) ha hb)
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | tuple he₀ he₁ hlen hsubs ih =>
      rename_i τs τs'
      subst he₀
      subst he₁
      cases h₀ with
      | tuple hsource hout₀ hlenA ha =>
        injection hsource
        subst_vars
        cases h₁ with
        | tuple hsource hout₁ hlenB hb =>
          injection hsource
          subst_vars
          exact .tuple rfl rfl
            (hlenA.symm.trans (hlen.trans hlenB))
            (fun i hi =>
              ih i (by grind) hctx
                (Value.WellFormed.tuple_iff.mp hw _ (List.getElem_mem (by grind)))
                (ha i (by grind))
                (hb i (by grind)))
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | bot he₀ he₁ hc =>
      subst he₀
      subst he₁
      cases h₁ with
      | bot hsource hout hcb =>
        injection hsource with hsource
        subst hsource
        subst hout
        exact .bot rfl rfl
          (Compat.trans ((h₀.wellFormed_compat hD (Δ := Δ)).2 hw).symm
            (hc.trans hcb))
      | _ => simp only [reduceCtorEq] at *
  | mutBorrowDeadRight he₁ hdead hc =>
      subst he₁
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ'₁) h₁
      rw [hout₁]
      exact .mutBorrowDeadRight rfl
        (hctx.lftDead hdead)
        (hc.endLifetimes hD hw h₀ (hout₁ ▸ h₁))
  | shrBorrowDeadRight he₁ hdead hc =>
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ'₁) h₁
      rw [hout₁]
      exact .shrBorrowDeadRight rfl
        (hctx.lftDead hdead)
        (hc.endLifetimes hD hw h₀ (hout₁ ▸ h₁))
  | mutLoanDeadLeft he₀ he₁ hdead hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₀) h₀
      rw [hout₀]
      exact .mutLoanDeadLeft rfl rfl
        (hctx.lftDead hdead) (ih hctx (Value.WellFormed.mutLoan_iff.mp hw) ha h₁)
  | shrLoanLeft he₀ he₁ hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₀) h₀
      rw [hout₀]
      apply SharedSubtype.shrLoanLeft
      · rfl
      · rfl
      · exact ih hctx (Value.WellFormed.shrLoan_iff.mp hw) ha h₁
  | mutLoanRight he₀ he₁ hinner ih =>
      rename_i v₀ v₁ α τ τ'
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
      rw [hout₁]
      apply SharedSubtype.mutLoanRight
      · rfl
      · rfl
      · by_cases hm : LftMem α Alpha
        · have hkill := hctx.kill α
          simp [endLifetime, hm] at hkill
          simpa [endLifetime, hm] using ih hkill hw h₀ hb
        · have hkill := hctx.kill α
          simp [endLifetime, hm] at hkill
          simpa [endLifetime, hm] using ih hkill hw h₀ hb
  | shrLoanRight he₀ he₁ hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₁) h₁
      rw [hout₁]
      exact .shrLoanRight rfl rfl (ih hctx hw h₀ hb)
  | adt he₀ he₁ hlenα hlfts hlenτ hargs ih =>
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Value.EndLifetimes.adt_inv (out := τ'₀) h₀
      obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ :=
        Value.EndLifetimes.adt_inv (out := τ'₁) h₁
      subst hout₀
      subst hout₁
      refine .adt rfl rfl (by simpa [endLftArgs] using hlenα)
        (fun i hi => ?_) (by omega) (fun j hj => ?_)
      · have hlft := hlfts i (by simpa [endLftArgs] using hi)
        simpa only [endLftArgs_eq_map, List.getElem_map] using
          hctx.lftComp hlft
      · exact ih j (by omega) hctx
          ((Value.WellFormed.adt_iff.mp hw).2 _ (List.getElem_mem (by omega)))
          (hend₀ j (by omega)) (hend₁ j (by omega))
  | cons he₀ he₁ hadt hlenυ hfields ihadt ihυ =>
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Value.EndLifetimes.cons_inv (out := τ'₀) h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Value.EndLifetimes.cons_inv (out := τ'₁) h₁
      subst hout₀
      subst hout₁
      have hwc := Value.WellFormed.cons_iff.mp hw
      refine .cons rfl rfl ?_ (by omega) (fun k hk => ?_)
      · exact ihadt hctx hwc.1 (.adt rfl rfl hlenτ₀ hendτ₀)
          (.adt rfl rfl hlenτ₁ hendτ₁)
      · exact ihυ k (by omega) hctx (hwc.2.2 _ (List.getElem_mem (by omega)))
          (hendυ₀ k (by omega)) (hendυ₁ k (by omega))
  | consAdt he₀ he₁ hadt hn hf hlenυ hfields ihadt ihυ =>
      -- The declared field types are instantiated at the *current* arguments,
      -- and `TypeDecl.fieldTypes_endLifetimes` says instantiation commutes
      -- with ending. No bottom-freedom condition is needed: `End-Bottom` may
      -- replace a bottom annotation by any compatible type, and
      -- instantiation preserves the layout.
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Value.EndLifetimes.cons_inv (out := τ'₀) h₀
      obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ :=
        Value.EndLifetimes.adt_inv (out := τ'₁) h₁
      subst hout₀
      subst hout₁
      have hwc := Value.WellFormed.cons_iff.mp hw
      have hwa := Value.WellFormed.adt_iff.mp ((hadt.wellFormed_iff hD).mp hwc.1)
      have hokf : SubstWfOk D (D.lookup _) Δ _ _ :=
        ⟨hD, hwa.1.2.2, hwa.1.2.2.trans hlen₁, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hend₁ j (by omega)).wellFormed_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen₁) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hend₁ j (by simpa using hj)).shape).symm)⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ)
          (DeclCtx.WellFormed.wellFormedCtors hD _) hokf hlen₁ hend₁ hf
      refine .consAdt rfl rfl ?_ hn rfl (by omega) (fun k hk => ?_)
      · exact ihadt hctx hwc.1 (.adt rfl rfl hlenτ₀ hendτ₀)
          (.adt rfl rfl hlen₁ hend₁)
      · exact ihυ k (by omega) hctx (hwc.2.2 _ (List.getElem_mem (by omega)))
          (hendυ₀ k (by omega)) (hendf k (by omega))
  | adtStruct he₀ he₁ hone hadt hf hlenυ hfields ihadt ihυ =>
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Value.EndLifetimes.adt_inv (out := τ'₀) h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Value.EndLifetimes.cons_inv (out := τ'₁) h₁
      subst hout₀
      subst hout₁
      have hwa := Value.WellFormed.adt_iff.mp hw
      have hτfwf := hf ▸ TypeDecl.fieldTypes_wellFormed hD hw
      have hokf : SubstWfOk D (D.lookup _) Δ _ _ :=
        ⟨hD, hwa.1.2.2, hwa.1.2.2.trans hlen₀, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hend₀ j (by omega)).wellFormed_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen₀) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hend₀ j (by simpa using hj)).shape).symm)⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ)
          (DeclCtx.WellFormed.wellFormedCtors hD _) hokf hlen₀ hend₀ hf
      refine .adtStruct rfl rfl hone ?_ rfl (by omega) (fun k hk => ?_)
      · exact ihadt hctx hw (.adt rfl rfl hlen₀ hend₀)
          (.adt rfl rfl hlenτ₁ hendτ₁)
      · exact ihυ k (by omega) hctx (hτfwf k (by omega))
          (hendf k (by omega)) (hendυ₁ k (by omega))
  | covariant _ ih =>
      rename_i hctx' hwv hs₀ hs₁
      exact .covariant (ih hctx' hwv hs₀ hs₁)
  | contravariant hs ih =>
      rename_i hctx' hwv hs₀ hs₁
      exact .contravariant (ih hctx' ((hs.wellFormed_iff hD).mpr hwv) hs₁ hs₀)
  | invariant hs _ ih ih' =>
      rename_i hctx' hwv hs₀ hs₁
      exact .invariant (ih hctx' hwv hs₀ hs₁)
        (ih' hctx' ((hs.wellFormed_iff hD).mp hwv) hs₁ hs₀)
/-- Every value has *some* ending: `Value.EndLifetimes` is total. This is what
    lets `Subtype-Forgettable` pick an ending for the intermediate type it
    quantifies over. -/
theorem Values.exists_endLifetimes {D : DeclCtx} (Alpha : Finset Lifetime) :
    ∀ (τs : List Value), (∀ τ ∈ τs, ∃ τ', Value.EndLifetimes D Alpha τ τ') →
      ∃ τs' : List Value, ∃ _hlen : τs.length = τs'.length,
        ∀ i (hi : i < τs.length), Value.EndLifetimes D Alpha τs[i] τs'[i] := by
  intro τs
  induction τs with
  | nil => intro _; exact ⟨[], rfl, fun i hi => absurd hi (by simp)⟩
  | cons τ τs ihTail =>
      intro hs
      obtain ⟨τ', hτ⟩ := hs τ (by simp)
      obtain ⟨τs', hlen, hends⟩ := ihTail (fun w hw => hs w (by simp [hw]))
      refine ⟨τ' :: τs', by simp [hlen], ?_⟩
      intro i hi
      cases i with
      | zero => exact hτ
      | succ i =>
          simpa only [List.getElem_cons_succ] using hends i (by simpa using hi)

theorem Value.exists_endLifetimes {D : DeclCtx} (Alpha : Finset Lifetime) :
    ∀ τ : Value, ∃ τ', Value.EndLifetimes D Alpha τ τ' := by
  intro τ
  induction τ using Value.induct with
  | lit l => exact ⟨.lit l, .lit rfl rfl⟩
  | var name => exact ⟨.var name, .var rfl rfl⟩
  | tuple τs ihs =>
      obtain ⟨τs', hlen, hends⟩ := Values.exists_endLifetimes Alpha τs ihs
      exact ⟨.tuple τs', .tuple rfl rfl hlen hends⟩
  | mutBorrow α τ_p τ_c ihp ihc =>
      obtain ⟨p', hp⟩ := ihp
      obtain ⟨c', hc⟩ := ihc
      by_cases hm : LftMem α Alpha
      · exact ⟨.mutBorrow none p' c', .mutBorrowDead rfl rfl hm hp hc⟩
      · exact ⟨.mutBorrow α p' c', .mutBorrowLive rfl rfl hm hp hc⟩
  | shrBorrow α τ₀ ih =>
      obtain ⟨τ', h⟩ := ih
      by_cases hm : LftMem α Alpha
      · exact ⟨.shrBorrow none τ', .shrBorrowDead rfl rfl hm h⟩
      · exact ⟨.shrBorrow α τ', .shrBorrowLive rfl rfl hm h⟩
  | mutLoan α τ₀ ih =>
      obtain ⟨τ', h⟩ := ih
      by_cases hm : LftMem α Alpha
      · exact ⟨.mutLoan none τ', .mutLoanDead rfl rfl hm h⟩
      · exact ⟨.mutLoan α τ', .mutLoanLive rfl rfl hm h⟩
  | shrLoan α τ₀ ih =>
      obtain ⟨τ', h⟩ := ih
      by_cases hm : LftMem α Alpha
      · exact ⟨.shrLoan none τ', .shrLoanDead rfl rfl hm h⟩
      · exact ⟨.shrLoan α τ', .shrLoanLive rfl rfl hm h⟩
  | box τ₀ ih => obtain ⟨τ', h⟩ := ih; exact ⟨.box τ', .box rfl rfl h⟩
  | adt T αs τs ihs =>
      obtain ⟨τs', hlen, hends⟩ := Values.exists_endLifetimes Alpha τs ihs
      exact ⟨.adt T (endLftArgs Alpha αs) τs', .adt rfl rfl hlen hends⟩
  | cons T n αs τs υs ihτ ihυ =>
      obtain ⟨τs', hlenτ, hendsτ⟩ := Values.exists_endLifetimes Alpha τs ihτ
      obtain ⟨υs', hlenυ, hendsυ⟩ := Values.exists_endLifetimes Alpha υs ihυ
      exact ⟨.cons T n (endLftArgs Alpha αs) τs' υs',
        .cons rfl rfl hlenτ hendsτ hlenυ hendsυ⟩
  | bot τ₀ _ => exact ⟨.bot τ₀, .bot rfl rfl (.refl rfl)⟩

/-- Transporting subtyping along lifetime ending.

    This is a *structural* mutual induction on the derivation: `Subtype`,
    `SubtypeV` and `Forgettable` are declared in one `mutual` block, so
    `Subtype.rec` supplies an induction hypothesis for each premise.

    It cannot be run on a size measure. The field premise of
    `Subtype-Cons-Adt` and `Subtype-Adt-Struct` compares a field value against
    an *instantiated declared* field type `𝒟[T].fieldTypes n ᾱ'? τ̄'`, whose
    size is unrelated to the sizes of the two values being compared, so no
    measure on those values decreases.

    Two Lean-specific notes on the shape below.

    * The forgettable motive carries a redundant `σ₀ = σ₁` premise so that all
      three motives end in the same number of binders. `induction … using`
      introduces a fixed number of binders per alternative, and with a shorter
      third motive it fails to introduce the `Forgettable-MutableBorrow`
      alternative at all.
    * The alternatives are written as `case` blocks rather than
      `induction … with | …` because the three inductives share constructor
      names (`box`, `tuple`, `mutBorrow`, …) and `with` rejects duplicate
      alternative names. Each block starts with `intros`/`rename_i` since the
      number of binders `induction` introduces varies by alternative. -/
private theorem Subtype.endTransport {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx}
    {Alpha : Finset Lifetime} {Γ : LftCtx} {τ₀ τ₁ : Value}
    (h : Subtype D Δ Γ τ₀ τ₁) :
    ∀ {Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Alpha →
      τ₀.WellFormed D Δ →
      τ₀.EndLifetimes D Alpha σ₀ → τ₁.EndLifetimes D Alpha σ₁ →
      Subtype D Δ Γ' σ₀ σ₁ := by
  refine Subtype.rec (t := h)
    (motive_1 := fun Γ τ₀ τ₁ _ =>
      ∀ {Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Alpha →
        τ₀.WellFormed D Δ →
        τ₀.EndLifetimes D Alpha σ₀ → τ₁.EndLifetimes D Alpha σ₁ →
        Subtype D Δ Γ' σ₀ σ₁)
    (motive_2 := fun Γ p τ τ' _ =>
      ∀ {Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Alpha →
        τ.WellFormed D Δ →
        τ.EndLifetimes D Alpha σ₀ → τ'.EndLifetimes D Alpha σ₁ →
        SubtypeV D Δ Γ' p σ₀ σ₁)
    (motive_3 := fun Γ inside τ _ =>
      ∀ {Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Alpha →
        τ.WellFormed D Δ →
        τ.EndLifetimes D Alpha σ₀ → σ₀ = σ₁ →
        Forgettable D Δ Γ' inside σ₁)
    ?refl ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?box ?tuple ?bot ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct ?covariant ?contravariant ?invariant ?var ?box_1 ?tuple_1 ?lit ?mutBorrow_1 ?shrBorrow_1 ?mutLoan_1 ?shrLoan_1 ?adt_1 ?cons_1 ?struct_1 ?bot_1
  case transRule =>
      /- The middle value of a `Subtype-Trans` step needs an ending of its own:
         `Value.EndLifetimes` is total, so one can simply be picked. -/
      intro _ _ _ _ hs₀ _ ih₀ ih₁ _ _ _ hctx hw h₀ h₂
      obtain ⟨σ₁, h₁⟩ := Value.exists_endLifetimes (D := D) Alpha _
      exact .transRule (ih₀ hctx hw h₀ h₁)
        (ih₁ hctx ((hs₀.wellFormed_iff hD).mp hw) h₁ h₂)
  case refl =>
      intros
      rename_i he₀ _ _ _ _ hw h₀ h₁
      subst he₀
      -- `End-Bottom` is non-deterministic, so the two endings need not be
      -- equal; they are however related by subtyping
      exact (h₀.related hD hw h₁).1
  case mutBorrow =>
      intros
      rename_i he₀ he₁ hle hp hc ihp ihc _ _ _ hctx hw h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a_p, a_c, hout₀, ha_p, ha_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv h₀
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv h₁
      rw [hout₀, hout₁]
      have hw' := ((Subtype.mutBorrow (D := D) (Δ := Δ) rfl rfl hle hp hc).wellFormed_iff
        hD).mp hw
      exact .mutBorrow rfl rfl (hctx.lftLe hle)
        (ihp hctx (Value.WellFormed.mutBorrow_iff.mp hw').2.1 hb_p ha_p)
        (ihc hctx (Value.WellFormed.mutBorrow_iff.mp hw).2.2 ha_c hb_c)
  case shrBorrow =>
      intros
      rename_i he₀ he₁ hle hshared _ _ _ hctx hw h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrBorrow_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrBorrow_inv h₁
      rw [hout₀, hout₁]
      exact .shrBorrow rfl rfl (hctx.lftLe hle)
        (hshared.endLifetimes hD hctx (Value.WellFormed.shrBorrow_iff.mp hw) ha hb)
  case mutLoan =>
      intros
      rename_i he₀ he₁ hle hinner ih _ _ _ hctx hw h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv h₁
      rw [hout₀, hout₁]
      exact .mutLoan rfl rfl (hctx.lftLe hle) (ih hctx (Value.WellFormed.mutLoan_iff.mp hw) ha hb)
  case shrLoan =>
      intros
      rename_i he₀ he₁ hle hinner ih _ _ _ hctx hw h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv h₁
      rw [hout₀, hout₁]
      exact .shrLoan rfl rfl (hctx.lftLe hle) (ih hctx (Value.WellFormed.shrLoan_iff.mp hw) ha hb)
  case box =>
      intros
      rename_i he₀ he₁ hinner ih _ _ _ hctx hw h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.box_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.box_inv h₁
      rw [hout₀, hout₁]
      exact .box rfl rfl (ih hctx (Value.WellFormed.box_iff.mp hw) ha hb)
  case tuple =>
      intros
      rename_i he₀ he₁ hlen hsubs ih _ _ _ hctx hw h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, hlenA, ha⟩ :=
        Value.EndLifetimes.tuple_inv h₀
      obtain ⟨b, hout₁, hlenB, hb⟩ :=
        Value.EndLifetimes.tuple_inv h₁
      subst hout₀
      subst hout₁
      exact .tuple rfl rfl (by omega)
        (fun i hi => ih i (by omega) hctx
          (Value.WellFormed.tuple_iff.mp hw _ (List.getElem_mem (by omega)))
          (ha i (by omega)) (hb i (by omega)))
  case bot =>
      intros
      rename_i he₀ he₁ hforget hc ihforget _ _ _ hctx hw h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hcb⟩ :=
        Value.EndLifetimes.bot_inv h₁
      subst hout₁
      exact .bot rfl rfl (ihforget hctx hw h₀ rfl)
        (Compat.trans hcb.symm
          (Compat.trans hc ((h₀.wellFormed_compat hD (Δ := Δ)).2 hw)))
  case mutBorrowDeadRight =>
      intros
      rename_i he₁ hdead hforget hpc hc ihforget _ _ _ hctx hw h₀ h₁
      subst he₁
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv h₁
      rw [hout₁]
      exact .mutBorrowDeadRight rfl
        (hctx.lftDead hdead)
        (ihforget hctx hw h₀ rfl)
        (hpc.endLifetimes hD
          (Value.WellFormed.mutBorrow_iff.mp ((Compat.wellFormed_iff hD hc).mp hw)).2.1
          hb_p hb_c)
        (hc.endLifetimes hD hw h₀ (hout₁ ▸ h₁))
  case shrBorrowDeadRight =>
      intros
      rename_i he₁ hdead hforget hc ihforget _ _ _ hctx hw h₀ h₁
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrBorrow_inv h₁
      rw [hout₁]
      exact .shrBorrowDeadRight rfl
        (hctx.lftDead hdead)
        (ihforget hctx hw h₀ rfl)
        (hc.endLifetimes hD hw h₀ (hout₁ ▸ h₁))
  case mutLoanDeadLeft =>
      intros
      rename_i he₀ he₁ hdead hinner ih _ _ _ hctx hw h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv h₀
      rw [hout₀]
      exact .mutLoanDeadLeft rfl rfl
        (hctx.lftDead hdead) (ih hctx (Value.WellFormed.mutLoan_iff.mp hw) ha h₁)
  case shrLoanDeadLeft =>
      intros
      rename_i he₀ he₁ hdead hinner ih _ _ _ hctx hw h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv h₀
      rw [hout₀]
      exact .shrLoanDeadLeft rfl rfl
        (hctx.lftDead hdead) (ih hctx (Value.WellFormed.shrLoan_iff.mp hw) ha h₁)
  case mutLoanRight =>
      intros
      rename_i he₀ he₁ hinner hforget ih ihforget _ _ _ hctx hw h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv h₁
      rw [hout₁]
      exact .mutLoanRight rfl rfl
        (ih (hctx.kill _) hw h₀ hb) (ihforget hctx hw h₀ rfl)
  case mutLoanSame =>
      intros
      rename_i he₀ he₁ hinner ih _ _ _ hctx hw h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv h₁
      rw [hout₁]
      exact .mutLoanSame rfl rfl (ih hctx hw h₀ hb)
  case shrLoanRight =>
      intros
      rename_i he₀ he₁ hinner ih _ _ _ hctx hw h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv h₁
      rw [hout₁]
      exact .shrLoanRight rfl rfl (ih hctx hw h₀ hb)
  case adt =>
      intros
      rename_i he₀ he₁ hlenα hlfts hlenτ hargs ih _ _ _ hctx hw h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Value.EndLifetimes.adt_inv h₀
      obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ :=
        Value.EndLifetimes.adt_inv h₁
      subst hout₀
      subst hout₁
      refine .adt rfl rfl (by simpa [endLftArgs] using hlenα)
        (fun i hi => ?_) (by omega) (fun j hj => ?_)
      · have hlft := hlfts i (by simpa [endLftArgs] using hi)
        simpa only [endLftArgs_eq_map, List.getElem_map] using
          hctx.lftComp hlft
      · exact ih j (by omega) hctx
          ((Value.WellFormed.adt_iff.mp hw).2 _ (List.getElem_mem (by omega)))
          (hend₀ j (by omega)) (hend₁ j (by omega))
  case cons =>
      intros
      rename_i he₀ he₁ hadt hlenυ hfields ihadt ihυ _ _ _ hctx hw h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Value.EndLifetimes.cons_inv h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Value.EndLifetimes.cons_inv h₁
      subst hout₀
      subst hout₁
      have hwc := Value.WellFormed.cons_iff.mp hw
      refine .cons rfl rfl ?_ (by omega) (fun k hk => ?_)
      · exact ihadt hctx hwc.1 (.adt rfl rfl hlenτ₀ hendτ₀)
          (.adt rfl rfl hlenτ₁ hendτ₁)
      · exact ihυ k (by omega) hctx (hwc.2.2 _ (List.getElem_mem (by omega)))
          (hendυ₀ k (by omega)) (hendυ₁ k (by omega))
  case consAdt =>
      intros
      rename_i he₀ he₁ hadt hn hf hlenυ hfields ihadt ihυ _ _ _ hctx hw h₀ h₁
      -- `TypeDecl.fieldTypes_endLifetimes` says that instantiating the
      -- declared field types commutes with ending; the field induction
      -- hypothesis then applies at the ended field types.
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Value.EndLifetimes.cons_inv h₀
      obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ :=
        Value.EndLifetimes.adt_inv h₁
      subst hout₀
      subst hout₁
      have hwc := Value.WellFormed.cons_iff.mp hw
      have hwa := Value.WellFormed.adt_iff.mp ((hadt.wellFormed_iff hD).mp hwc.1)
      have hokf : SubstWfOk D (D.lookup _) Δ _ _ :=
        ⟨hD, hwa.1.2.2, hwa.1.2.2.trans hlen₁, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hend₁ j (by omega)).wellFormed_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen₁) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hend₁ j (by simpa using hj)).shape).symm)⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ)
          (DeclCtx.WellFormed.wellFormedCtors hD _) hokf hlen₁ hend₁ hf
      refine .consAdt rfl rfl ?_ hn rfl (by omega) (fun k hk => ?_)
      · exact ihadt hctx hwc.1 (.adt rfl rfl hlenτ₀ hendτ₀)
          (.adt rfl rfl hlen₁ hend₁)
      · exact ihυ k (by omega) hctx (hwc.2.2 _ (List.getElem_mem (by omega)))
          (hendυ₀ k (by omega)) (hendf k (by omega))
  case adtStruct =>
      intros
      rename_i he₀ he₁ hone hadt hf hlenυ hfields ihadt ihυ _ _ _ hctx hw h₀ h₁
      /- Mirror of `Subtype-Cons-Adt` with source and target swapped: the
         source ADT is unfolded at its own arguments, so its declared field
         types are the ones ended (via `TypeDecl.fieldTypes_endLifetimes`),
         and the target constructor application supplies the field endings on
         the other side. -/
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Value.EndLifetimes.adt_inv h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Value.EndLifetimes.cons_inv h₁
      subst hout₀
      subst hout₁
      have hwa := Value.WellFormed.adt_iff.mp hw
      have hτfwf := hf ▸ TypeDecl.fieldTypes_wellFormed hD hw
      have hokf : SubstWfOk D (D.lookup _) Δ _ _ :=
        ⟨hD, hwa.1.2.2, hwa.1.2.2.trans hlen₀, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hend₀ j (by omega)).wellFormed_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen₀) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hend₀ j (by simpa using hj)).shape).symm)⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ)
          (DeclCtx.WellFormed.wellFormedCtors hD _) hokf hlen₀ hend₀ hf
      refine .adtStruct rfl rfl hone ?_ rfl (by omega) (fun k hk => ?_)
      · exact ihadt hctx hw (.adt rfl rfl hlen₀ hend₀)
          (.adt rfl rfl hlenτ₁ hendτ₁)
      · exact ihυ k (by omega) hctx (hτfwf k (by omega))
          (hendf k (by omega)) (hendυ₁ k (by omega))
  case covariant =>
      intros
      rename_i hsub ih _ _ _ hctx hw h₀ h₁
      exact .covariant (ih hctx hw h₀ h₁)
  case contravariant =>
      intros
      rename_i hsub ih _ _ _ hctx hw h₀ h₁
      exact .contravariant (ih hctx ((hsub.wellFormed_iff hD).mpr hw) h₁ h₀)
  case invariant =>
      intros
      rename_i hsub hsub' ih ih' _ _ _ hctx hw h₀ h₁
      exact .invariant (ih hctx hw h₀ h₁)
        (ih' hctx ((hsub.wellFormed_iff hD).mp hw) h₁ h₀)
  case var =>
      intros
      rename_i hv hconstraint hmono _ _ _ hctx hw hend heq
      subst heq
      subst hv
      rw [Value.EndLifetimes.var_inv hend]
      exact .var rfl hconstraint hmono
  case box_1 =>
      intros
      rename_i hv hinner ih _ _ _ hctx hw hend heq
      subst heq
      subst hv
      obtain ⟨a, hout, ha⟩ :=
        Value.EndLifetimes.box_inv hend
      subst hout
      exact .box rfl (ih hctx (Value.WellFormed.box_iff.mp hw) ha rfl)
  case tuple_1 =>
      intros
      rename_i hv hsubs ih _ _ _ hctx hw hend heq
      subst heq
      subst hv
      obtain ⟨a, hout, hlenA, ha⟩ :=
        Value.EndLifetimes.tuple_inv hend
      subst hout
      exact .tuple rfl
        (fun i hi => ih i (by omega) hctx
          (Value.WellFormed.tuple_iff.mp hw _ (List.getElem_mem (by omega))) (ha i (by omega)) rfl)
  case lit =>
      intros
      rename_i hv _ _ _ hctx hw hend heq
      subst heq
      subst hv
      rw [Value.EndLifetimes.lit_inv hend]
      exact .lit rfl
  case mutBorrow_1 =>
      intros
      rename_i hv hsub hcurrent ihsub ihcurrent _ _ _ hctx hw hend heq
      subst heq
      subst hv
      obtain ⟨out_p, out_c, hout, hp, hc⟩ :=
        Value.EndLifetimes.mutBorrow_inv hend
      rw [hout]
      have hwb := Value.WellFormed.mutBorrow_iff.mp hw
      exact .mutBorrow rfl
        (ihsub (hctx.kill _) hwb.2.2 hc hp) (ihcurrent hctx hwb.2.2 hc rfl)
  case shrBorrow_1 =>
      intros
      rename_i hv _ _ _ hctx hw hend heq
      subst heq
      subst hv
      obtain ⟨out, hout, hinner⟩ :=
        Value.EndLifetimes.shrBorrow_inv hend
      rw [hout]
      exact .shrBorrow rfl
  case mutLoan_1 =>
      intros
      rename_i hv hinner hallow ih _ _ _ hctx hw hend heq
      subst heq
      subst hv
      obtain ⟨out, hout, houtInner⟩ :=
        Value.EndLifetimes.mutLoan_inv hend
      rw [hout]
      exact .mutLoan rfl (ih hctx (Value.WellFormed.mutLoan_iff.mp hw) houtInner rfl)
        (hallow.imp_right hctx.lftDead)
  case shrLoan_1 =>
      intros
      rename_i hv hinner hallow ih _ _ _ hctx hw hend heq
      subst heq
      subst hv
      obtain ⟨out, hout, houtInner⟩ :=
        Value.EndLifetimes.shrLoan_inv hend
      rw [hout]
      exact .shrLoan rfl (ih hctx (Value.WellFormed.shrLoan_iff.mp hw) houtInner rfl)
        (hallow.imp_right hctx.lftDead)
  case adt_1 =>
      intros
      rename_i hv hlenα hlenτ hforget hCinside hlft hvars ih _ _ _ hctx hw hend heq
      subst heq
      subst hv
      obtain ⟨τe, hout, hlen, hends⟩ :=
        Value.EndLifetimes.adt_inv hend
      subst hout
      exact .adt rfl (by simpa only [endLftArgs, List.length_map] using hlenα)
        (hlenτ.trans hlen)
        hforget hCinside (AdtLftForgettable.endLifetimes hlft hctx)
        (fun j hj i_j hC =>
          ih j (by omega) i_j hC hctx
            ((Value.WellFormed.adt_iff.mp hw).2 _ (List.getElem_mem (by omega)))
            (hends j (by omega)) rfl)
  case cons_1 =>
      intros
      rename_i hv hlenα hlenτd hn hlenυd hfields ih _ _ _ hctx hw hend heq
      subst heq
      subst hv
      obtain ⟨τe, υe, hout, hlenτ, hlenυ, hendτ, hendυ⟩ :=
        Value.EndLifetimes.cons_inv hend
      subst hout
      exact .cons rfl (by simpa only [endLftArgs, List.length_map] using hlenα)
        (hlenτd.trans hlenτ) hn
        (by rw [← hlenυ]; exact hlenυd) (fun k hk =>
        ih k (by omega) hctx
          ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem (by omega)))
          (hendυ k (by omega)) rfl)
  case struct_1 =>
      intros
      rename_i τf hv hlenα hlenτ hone hτf _ ih _ _ _ hctx hw hend heq
      subst heq
      subst hv
      obtain ⟨τe, hout, hlen, hends⟩ :=
        Value.EndLifetimes.adt_inv hend
      subst hout
      have hwa := Value.WellFormed.adt_iff.mp hw
      have hτfwf := hτf ▸ TypeDecl.fieldTypes_wellFormed hD hw
      have hokf : SubstWfOk D (D.lookup _) Δ _ _ :=
        ⟨hD, hwa.1.2.2, hwa.1.2.2.trans hlen, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hends j (by omega)).wellFormed_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hends j (by simpa using hj)).shape).symm)⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (D := D) (Δ := Δ)
          (DeclCtx.WellFormed.wellFormedCtors hD _) hokf hlen hends hτf
      exact .struct rfl (by simpa only [endLftArgs, List.length_map] using hlenα)
        (hlenτ.trans hlen) hone rfl (fun k hk =>
        ih k (by omega) hctx (hτfwf k (by omega)) (hendf k (by omega)) rfl)
  case bot_1 =>
      intros
      rename_i hv _ _ _ hctx hw hend heq
      subst heq
      subst hv
      obtain ⟨out, hout, hcompat⟩ :=
        Value.EndLifetimes.bot_inv hend
      subst hout
      exact .bot rfl

theorem Subtype.endLifetimesCtx {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Alpha : Finset Lifetime}
    (hctx : EndCtx Γ Γ' Alpha)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Subtype D Δ Γ τ₀ τ₁) (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Alpha τ'₀)
    (h₁ : τ₁.EndLifetimes D Alpha τ'₁) :
    Subtype D Δ Γ' τ'₀ τ'₁ :=
  h.endTransport hD hctx hw h₀ h₁
/-- The forgettable half of the transport. `Subtype.endTransport` above already
    proves it as its third motive, but the recursor only exposes the conclusion
    of the first one, so it is re-derived here.

    The recursion is on the *derivation* rather than on `sizeOf τ`, because
    `Forgettable-Struct`'s premise is about `field_types`, which a recursive
    declaration can make strictly larger than the value it came from. The
    `subtype` premises of `Forgettable-MutableBorrow` and
    `-MutableBorrow-Endable` are discharged by `Subtype.endTransport`, so the
    two `Subtype` motives stay trivial. -/
private theorem endForget {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {inside : Bool} {τ : Value}
    (hforget : Forgettable D Δ Γ inside τ) :
    ∀ {Γ' : LftCtx} {τ' : Value}, EndCtx Γ Γ' Alpha → τ.WellFormed D Δ →
      τ.EndLifetimes D Alpha τ' → Forgettable D Δ Γ' inside τ' := by
  refine Forgettable.rec (t := hforget)
    (motive_1 := fun _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun Γ inside τ _ =>
      ∀ {Γ' : LftCtx} {τ' : Value}, EndCtx Γ Γ' Alpha → τ.WellFormed D Δ →
        τ.EndLifetimes D Alpha τ' → Forgettable D Δ Γ' inside τ')
    ?refl ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fAdt ?fCons ?fStruct ?fBot
  case refl | transRule | mutBorrow | shrBorrow | mutLoan | shrLoan | box
    | tuple | bot
    | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanDeadLeft
    | shrLoanDeadLeft | mutLoanRight | mutLoanSame | shrLoanRight | adt | cons
    | consAdt | adtStruct | covariant | contravariant | invariant =>
      intros; trivial
  case fVar =>
      intros; rename_i hv hconstraint hmono _ _ _ hw hend
      subst hv
      rw [Value.EndLifetimes.var_inv hend]
      exact .var rfl hconstraint hmono
  case fBox =>
      intros; rename_i hv _ ih _ _ hctx hw hend
      subst hv
      obtain ⟨out, hout, hinner⟩ := Value.EndLifetimes.box_inv hend
      subst hout
      exact .box rfl (ih hctx (Value.WellFormed.box_iff.mp hw) hinner)
  case fTuple =>
      intros; rename_i hv _ ih _ _ hctx hw hend
      subst hv
      obtain ⟨outs, hout, hlen, houts⟩ := Value.EndLifetimes.tuple_inv hend
      subst hout
      exact .tuple rfl (fun i hi =>
        ih i (by omega) hctx (Value.WellFormed.tuple_iff.mp hw _ (List.getElem_mem (by omega)))
          (houts i (by omega)))
  case fLit =>
      intros; rename_i hv _ _ _ hw hend
      subst hv
      rw [Value.EndLifetimes.lit_inv hend]
      exact .lit rfl
  case fMutBorrow =>
      intros; rename_i hv hsub _ _ ih _ _ hctx hw hend
      subst hv
      obtain ⟨out_p, out_c, hout, hp, hc⟩ :=
        Value.EndLifetimes.mutBorrow_inv hend
      rw [hout]
      exact .mutBorrow rfl
        (Subtype.endTransport hD hsub (hctx.kill _) (Value.WellFormed.mutBorrow_iff.mp hw).2.2 hc hp)
        (ih hctx (Value.WellFormed.mutBorrow_iff.mp hw).2.2 hc)
  case fShrBorrow =>
      intros; rename_i hv _ _ _ hw hend
      subst hv
      obtain ⟨out, hout, hinner⟩ := Value.EndLifetimes.shrBorrow_inv hend
      rw [hout]
      exact .shrBorrow rfl
  case fMutLoan =>
      intros; rename_i hv _ hallow ih _ _ hctx hw hend
      subst hv
      obtain ⟨out, hout, houtInner⟩ := Value.EndLifetimes.mutLoan_inv hend
      rw [hout]
      exact .mutLoan rfl (ih hctx (Value.WellFormed.mutLoan_iff.mp hw) houtInner)
        (hallow.imp_right hctx.lftDead)
  case fShrLoan =>
      intros; rename_i hv _ hallow ih _ _ hctx hw hend
      subst hv
      obtain ⟨out, hout, houtInner⟩ := Value.EndLifetimes.shrLoan_inv hend
      rw [hout]
      exact .shrLoan rfl (ih hctx (Value.WellFormed.shrLoan_iff.mp hw) houtInner)
        (hallow.imp_right hctx.lftDead)
  case fAdt =>
      intros; rename_i hv hlenα hlenτ hforget hCinside hlft _ ih _ _ hctx hw hend
      subst hv
      obtain ⟨τe, hout, hlen, hends⟩ := Value.EndLifetimes.adt_inv hend
      subst hout
      exact .adt rfl (by simpa only [endLftArgs, List.length_map] using hlenα)
        (hlenτ.trans hlen)
        hforget hCinside (AdtLftForgettable.endLifetimes hlft hctx)
        (fun j hj i_j hC => ih j (by omega) i_j hC hctx
          ((Value.WellFormed.adt_iff.mp hw).2 _ (List.getElem_mem (by omega)))
          (hends j (by omega)))
  case fCons =>
      intros; rename_i hv hlenα hlenτd hn hlenυd _ ih _ _ hctx hw hend
      subst hv
      obtain ⟨τe, υe, hout, hlenτ, hlenυ, hendτ, hendυ⟩ :=
        Value.EndLifetimes.cons_inv hend
      subst hout
      exact .cons rfl (by simpa only [endLftArgs, List.length_map] using hlenα)
        (hlenτd.trans hlenτ) hn
        (by rw [← hlenυ]; exact hlenυd)
        (fun k hk => ih k (by omega) hctx
          ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem (by omega)))
          (hendυ k (by omega)))
  case fStruct =>
      intros; rename_i τf hv hlenα hlenτ hone hτf _ ih _ _ hctx hw hend
      subst hv
      obtain ⟨τe, hout, hlen, hends⟩ := Value.EndLifetimes.adt_inv hend
      subst hout
      have hwa := Value.WellFormed.adt_iff.mp hw
      have hτfwf := hτf ▸ TypeDecl.fieldTypes_wellFormed hD hw
      have hokf : SubstWfOk D (D.lookup _) Δ _ _ :=
        ⟨hD, hwa.1.2.2, hwa.1.2.2.trans hlen, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hends j (by omega)).wellFormed_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hends j (by simpa using hj)).shape).symm)⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (D := D) (Δ := Δ)
          (DeclCtx.WellFormed.wellFormedCtors hD _) hokf hlen hends hτf
      exact .struct rfl (by simpa only [endLftArgs, List.length_map] using hlenα)
        (hlenτ.trans hlen) hone rfl
        (fun k hk => ih k (by omega) hctx (hτfwf k (by omega))
          (hendf k (by omega)))
  case fBot =>
      intros; rename_i hv _ _ _ hw hend
      subst hv
      obtain ⟨out, hout, hcompat⟩ := Value.EndLifetimes.bot_inv hend
      subst hout
      exact .bot rfl

theorem Forgettable.endLifetimesCtx {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Alpha : Finset Lifetime}
    (hctx : EndCtx Γ Γ' Alpha)
    {inside : Bool} {τ τ' : Value}
    (h : Forgettable D Δ Γ inside τ) (hw : τ.WellFormed D Δ)
    (hend : τ.EndLifetimes D Alpha τ') :
    Forgettable D Δ Γ' inside τ' :=
  endForget hD h hctx hw hend
theorem Subtype.endLifetimes {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hgroup : IsEndableLftGroup Γ Alpha)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Subtype D Δ Γ τ₀ τ₁) (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Alpha τ'₀)
    (h₁ : τ₁.EndLifetimes D Alpha τ'₁) :
    Subtype D Δ (Γ.killSet Alpha) τ'₀ τ'₁ :=
  h.endLifetimesCtx hD (EndCtx.of_group hgroup) hw h₀ h₁

theorem SharedSubtype.endLifetimes_killSet {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hgroup : IsEndableLftGroup Γ Alpha)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : SharedSubtype D Δ Γ τ₀ τ₁)
    (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Alpha τ'₀)
    (h₁ : τ₁.EndLifetimes D Alpha τ'₁) :
    SharedSubtype D Δ (Γ.killSet Alpha) τ'₀ τ'₁ :=
  h.endLifetimes hD (EndCtx.of_group hgroup) hw h₀ h₁

theorem Forgettable.endLifetimes {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime}
    (hgroup : IsEndableLftGroup Γ Alpha)
    {inside : Bool} {τ τ' : Value}
    (h : Forgettable D Δ Γ inside τ) (hw : τ.WellFormed D Δ)
    (hend : τ.EndLifetimes D Alpha τ') :
    Forgettable D Δ (Γ.killSet Alpha) inside τ' :=
  h.endLifetimesCtx hD (EndCtx.of_group hgroup) hw hend

theorem Forgettable.endLifetimes_top {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime}
    (hgroup : IsEndableLftGroup Γ Alpha)
    {τ τ' : Value} (h : Forgettable D Δ Γ false τ) (hw : τ.WellFormed D Δ)
    (hend : τ.EndLifetimes D Alpha τ') :
    Forgettable D Δ (Γ.killSet Alpha) false τ' :=
  h.endLifetimes hD hgroup hw hend

private inductive EndingPolarity where
  | positive
  | negative

private def EndingPolarity.flip : EndingPolarity → EndingPolarity
  | .positive => .negative
  | .negative => .positive

private def EndingPolarity.toBool : EndingPolarity → Bool
  | .positive => true
  | .negative => false

private def EndingSubtype (D : DeclCtx) (Δ : TyVarCtx) (polarity : EndingPolarity)
    (Γ : LftCtx) (regular strong : Value) : Prop :=
  match polarity with
  | .positive => Subtype D Δ Γ regular strong
  | .negative => Subtype D Δ Γ strong regular

private def EndingSharedSubtype (D : DeclCtx) (Δ : TyVarCtx) (polarity : EndingPolarity)
    (Γ : LftCtx) (regular strong : Value) : Prop :=
  match polarity with
  | .positive => SharedSubtype D Δ Γ regular strong
  | .negative => SharedSubtype D Δ Γ strong regular

/-- The forgettability side condition of `Value.endLifetimes_strongEnd`.

    `Value.StrongEndLifetimes` replaces a mutable borrow that is being ended by
    a bottom, so the *regular* ending — which keeps the borrow, at the empty
    lifetime — has to be a subtype of that bottom, i.e. forgettable.
    `Forgettable-MutableBorrow` recurses into the current type, and
    `Value.StrongEndable` records only the give-back check: a *live* mutable
    borrow nested inside the current type of a borrow that is being ended is
    never constrained by endability, so its own give-back has to be assumed
    separately. That is what this predicate records; it is checked at every
    mutable borrow that may be pending, in both promise and current position,
    which makes it trivially preserved by every recursive step. -/
def Value.PendingForgettable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Alpha : Finset Lifetime) : Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => ∀ τ ∈ τs, τ.PendingForgettable D Δ Γ Alpha
  | .mutBorrow α τ_p τ_c =>
      ((α = none ∨ LftMem α Alpha) → Forgettable D Δ Γ true τ_c) ∧
      τ_p.PendingForgettable D Δ Γ Alpha ∧
      τ_c.PendingForgettable D Δ Γ Alpha
  | .shrBorrow _ _ => True
  | .mutLoan _ τ => τ.PendingForgettable D Δ Γ Alpha
  | .shrLoan _ τ => τ.PendingForgettable D Δ Γ Alpha
  | .box τ => τ.PendingForgettable D Δ Γ Alpha
  | .adt _ _ τs => ∀ τ ∈ τs, τ.PendingForgettable D Δ Γ Alpha
  | .cons _ _ _ τs υs =>
      (∀ τ ∈ τs, τ.PendingForgettable D Δ Γ Alpha) ∧
      (∀ υ ∈ υs, υ.PendingForgettable D Δ Γ Alpha)
  | .bot _ => True
termination_by τ => sizeOf τ
decreasing_by
  all_goals
    first
      | (have hmem := List.sizeOf_lt_of_mem (by assumption)
         simp only [Value.tuple.sizeOf_spec, Value.adt.sizeOf_spec,
           Value.cons.sizeOf_spec]
         omega)
      | (simp only [Value.mutBorrow.sizeOf_spec, Value.mutLoan.sizeOf_spec,
           Value.shrLoan.sizeOf_spec, Value.box.sizeOf_spec]
         omega)

def Env.PendingForgettable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  Ω.bindings.Forall (fun p => p.2.PendingForgettable D Δ Γ Alpha)

theorem Value.StrongEndLifetimes.shape
    {Alpha : Finset Lifetime} {τ τ' : Value}
    (h : τ.StrongEndLifetimes D Alpha τ') :
    τ'.shape = τ.shape := by
  induction h with
  | lit hτ hτ' =>
      subst_vars
      rfl
  | var hτ hτ' =>
      subst_vars
      rfl
  | tuple hτ hτ' hlen _ ih =>
      subst_vars
      simp only [Value.shape, Shape.tuple.injEq]
      apply List.ext_getElem
      · simpa using hlen.symm
      · intro i hi hi'
        simpa only [List.getElem_map] using
          ih i (by simpa using hi')
  | box hτ hτ' _ ih =>
      subst_vars
      simp only [Value.shape, ih]
  | mutBorrowDead hτ hτ' _ hcompat =>
      subst_vars
      simpa only [Value.shape] using hcompat.toShape
  | mutBorrowLive hτ hτ' _ _ _ _ ihp ihc =>
      subst_vars
      simp only [Value.shape, ihp, ihc]
  | shrBorrowDead hτ hτ' _ hcompat =>
      subst_vars
      simpa only [Value.shape] using hcompat.toShape
  | shrBorrowLive hτ hτ' _ _ _ ih =>
      subst_vars
      simp only [Value.shape, ih]
  | mutLoanDead hτ hτ' _ _ ih =>
      subst_vars
      simpa only [Value.shape] using ih
  | mutLoanLive hτ hτ' _ _ _ ih =>
      subst_vars
      simp only [Value.shape, ih]
  | shrLoanDead hτ hτ' _ _ ih =>
      subst_vars
      simpa only [Value.shape] using ih
  | shrLoanLive hτ hτ' _ _ _ ih =>
      subst_vars
      simp only [Value.shape, ih]
  | bot hτ hτ' hcb =>
      subst_vars
      simpa only [Value.shape] using hcb.toShape.symm
  | adt hτ hτ' hlen hends ih =>
      subst_vars
      simp only [Value.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlen.symm
      · intro j hj hj'
        simpa only [List.getElem_map] using ih j (by simpa using hj')
  | cons hτ hτ' hlenτ hendsτ _ _ ihτ _ =>
      subst_vars
      -- `Value.shape` sends a constructor application to the shape of its ADT
      simp only [Value.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlenτ.symm
      · intro j hj hj'
        simpa only [List.getElem_map] using ihτ j (by simpa using hj')
private theorem LftCtx.kill_killSet_eq
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {α : Option Lifetime}
    (h : α = none ∨ LftMem α Alpha) :
    (Γ.kill α).killSet Alpha = Γ.killSet Alpha := by
  rcases h with rfl | h
  · rfl
  · cases α with
    | none =>
        simp [LftMem] at h
    | some β =>
        simp only [LftMem] at h
        cases Γ with
        | mk live frozen constraints =>
            simp only [LftCtx.kill, LftCtx.killSet]
            have hβ : β ∈ (Alpha : Set Lifetime) := h
            congr 1
            · ext x
              simp only [Set.mem_sdiff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨⟨hx, hne⟩, hnot⟩
                exact ⟨hx, hnot⟩
              · rintro ⟨hx, hnot⟩
                exact ⟨⟨hx, fun heq => hnot (heq ▸ hβ)⟩, hnot⟩
            · ext x
              simp only [Set.mem_sdiff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨⟨hx, hne⟩, hnot⟩
                exact ⟨hx, hnot⟩
              · rintro ⟨hx, hnot⟩
                exact ⟨⟨hx, fun heq => hnot (heq ▸ hβ)⟩, hnot⟩

private theorem Value.endLifetimes_strongEnd_shared {D : DeclCtx}
    (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {τ τ_e τ_s : Value}
    (hend : τ.EndLifetimes D Alpha τ_e)
    (hstrong : τ.StrongEndLifetimes D Alpha τ_s)
    (polarity : EndingPolarity)
    (hvalueWf : τ.WellFormed D Δ) :
    EndingSharedSubtype D Δ polarity (Γ.endLifetimes Alpha) τ_e τ_s := by
  induction hstrong generalizing τ_e polarity with
  | lit hτ hτs =>
      subst hτ
      subst hτs
      cases hend with
      | lit hsource hout =>
        injection hsource
        subst_vars
        cases polarity
        · exact SharedSubtype.refl rfl
        · exact SharedSubtype.refl rfl
      | _ => simp only [reduceCtorEq] at *
  | var hτ hτs =>
      subst hτ
      subst hτs
      cases hend with
      | var hsource hout =>
        injection hsource
        subst_vars
        cases polarity
        · exact SharedSubtype.refl rfl
        · exact SharedSubtype.refl rfl
      | _ => simp only [reduceCtorEq] at *
  | tuple hτ hτs hlenStrong hstrongs ih =>
      rename_i τs ss
      subst hτ
      subst hτs
      simp only [Value.WellFormed.tuple_iff] at hvalueWf
      cases hend with
      | tuple hsource hout hlenEnd hends =>
        injection hsource
        subst_vars
        cases polarity
        · exact .tuple rfl rfl
            (hlenEnd.symm.trans hlenStrong)
            (fun i hi =>
              ih i (by grind) (hends i (by grind)) .positive
                (hvalueWf _ (List.getElem_mem (by grind))))
        · exact .tuple rfl rfl
            (hlenStrong.symm.trans hlenEnd)
            (fun i hi =>
              ih i (by grind) (hends i (by grind)) .negative
                (hvalueWf _ (List.getElem_mem (by grind))))
      | _ => simp only [reduceCtorEq] at *
  | box hτ hτs hstrong ih =>
      subst hτ
      subst hτs
      simp only [Value.WellFormed.box_iff] at hvalueWf
      cases hend with
      | box hsource hout hended =>
        injection hsource
        subst_vars
        cases polarity
        · exact .box rfl rfl (ih hended .positive hvalueWf)
        · exact .box rfl rfl (ih hended .negative hvalueWf)
      | _ => simp only [reduceCtorEq] at *
  | mutBorrowDead hτ hτs hdead hcompat =>
      rename_i τ_p τ_c τ_b α
      subst hτ
      subst hτs
      obtain ⟨τ_ep, τ_ec, hout, hp, hc⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = none := by
        rcases hdead with hnone | hmem
        · subst_vars
          simp [endLifetime, LftMem]
        · simp [endLifetime, hmem]
      have hend' :
          Value.EndLifetimes D Alpha (.mutBorrow α τ_p τ_c)
            (.mutBorrow none τ_ep τ_ec) := by
        simpa [hout, hα] using hend
      rw [hα]
      have hcompat' :
          Compat D τ_b (Value.mutBorrow none τ_ep τ_ec) := by
        exact hcompat.trans ((hend'.wellFormed_compat hD (Δ := Δ)).2 hvalueWf)
      cases polarity
      · exact .bot rfl rfl hcompat'.symm
      · exact .mutBorrowDeadRight rfl LftDead.empty
          (Compat.bot rfl hcompat')
  | mutBorrowLive hτ hτs hnone hmem hstrongp hstrongc ihp ihc =>
      rename_i τ_p τ_c τ'_p τ'_c α
      subst hτ
      subst hτs
      simp only [Value.WellFormed.mutBorrow_iff] at hvalueWf
      obtain ⟨τ_ep, τ_ec, hout, hp, hc⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      have hpcompat : Compat D τ_ep τ'_p :=
        Compat.trans ((hp.wellFormed_compat hD (Δ := Δ)).2 hvalueWf.2.1).symm
          ((hstrongp.wellFormed_compat hD (Δ := Δ)).2 hvalueWf.2.1)
      cases polarity
      · exact .mutBorrow rfl rfl (LftLe.refl rfl)
          hpcompat (ihc hc .positive hvalueWf.2.2)
      · exact .mutBorrow rfl rfl (LftLe.refl rfl)
          hpcompat.symm (ihc hc .negative hvalueWf.2.2)
  | shrBorrowDead hτ hτs hdead hcompat =>
      rename_i τ τ_b α
      subst hτ
      subst hτs
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = none := by
        rcases hdead with hnone | hmem
        · subst_vars
          simp [endLifetime, LftMem]
        · simp [endLifetime, hmem]
      have hend' :
          Value.EndLifetimes D Alpha (.shrBorrow α τ)
            (.shrBorrow none τ_ei) := by
        simpa [hout, hα] using hend
      rw [hα]
      have hcompat' : Compat D τ_b (Value.shrBorrow none τ_ei) :=
        hcompat.trans ((hend'.wellFormed_compat hD (Δ := Δ)).2 hvalueWf)
      cases polarity
      · exact .bot rfl rfl hcompat'.symm
      · exact .shrBorrowDeadRight rfl LftDead.empty
          (Compat.bot rfl hcompat')
  | shrBorrowLive hτ hτs hnone hmem hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed.shrBorrow_iff] at hvalueWf
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .shrBorrow rfl rfl (LftLe.refl rfl)
          (ih hi .positive hvalueWf)
      · exact .shrBorrow rfl rfl (LftLe.refl rfl)
          (ih hi .negative hvalueWf)
  | mutLoanDead hτ hτs hdead hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed.mutLoan_iff] at hvalueWf
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = none := by
        rcases hdead with hnone | hmem
        · subst_vars
          simp [endLifetime, LftMem]
        · simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .mutLoanDeadLeft rfl rfl LftDead.empty
          (ih hi .positive hvalueWf)
      · exact .mutLoanRight rfl rfl
          (by simpa [EndingSharedSubtype, LftCtx.kill] using
            ih hi .negative hvalueWf)
  | mutLoanLive hτ hτs hnone hmem hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed.mutLoan_iff] at hvalueWf
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .mutLoan rfl rfl (LftLe.refl rfl)
          (ih hi .positive hvalueWf)
      · exact .mutLoan rfl rfl (LftLe.refl rfl)
          (ih hi .negative hvalueWf)
  | shrLoanDead hτ hτs hdead hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed.shrLoan_iff] at hvalueWf
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = none := by
        rcases hdead with hnone | hmem
        · subst_vars
          simp [endLifetime, LftMem]
        · simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .shrLoanLeft rfl rfl (ih hi .positive hvalueWf)
      · exact .shrLoanRight rfl rfl (ih hi .negative hvalueWf)
  | shrLoanLive hτ hτs hnone hmem hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed.shrLoan_iff] at hvalueWf
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .shrLoan rfl rfl (ih hi .positive hvalueWf)
      · exact .shrLoan rfl rfl (ih hi .negative hvalueWf)
  | bot hτ hτs hcs =>
      subst hτ
      subst hτs
      cases hend with
      | bot hsource hout hce =>
        injection hsource with hsource
        subst hsource
        subst hout
        cases polarity
        · exact SharedSubtype.bot rfl rfl
            (Compat.bot rfl (hce.symm.trans hcs))
        · exact SharedSubtype.bot rfl rfl
            (Compat.bot rfl (hcs.symm.trans hce))
      | _ => simp only [reduceCtorEq] at *
  | adt hτ hτs hlenStrong hstrongs ih =>
      rename_i T αs τs ss
      subst hτ
      subst hτs
      simp only [Value.WellFormed.adt_iff] at hvalueWf
      obtain ⟨⟨hlookup, hlenαd, hlenτd⟩, hargsWf⟩ := hvalueWf
      obtain ⟨τe, hout, hlenEnd, hends⟩ :=
        Value.EndLifetimes.adt_inv (out := τ_e) hend
      subst hout
      -- both sides carry the same (ended) lifetime arguments, so every
      -- `LftComp` premise holds by reflexivity
      have hlft : ∀ (p : Variance) (i : Nat) (hi : i < (endLftArgs Alpha αs).length),
          LftComp (Γ.endLifetimes Alpha) p
            (endLftArgs Alpha αs)[i] (endLftArgs Alpha αs)[i] := by
        intro p i hi
        cases p with
        | covariant => exact LftLe.refl rfl
        | contravariant => exact LftLe.refl rfl
        | invariant => exact ⟨LftLe.refl rfl, LftLe.refl rfl⟩
      have hargWf : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ :=
        fun j hj => hargsWf _ (List.getElem_mem hj)
      cases polarity
      · refine .adt rfl rfl (by omega) (fun i hi => hlft _ i hi)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
        generalize (D.lookup T).tyVarVariance j = p
        cases p with
        | covariant =>
            exact .covariant (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀))
        | contravariant =>
            exact .contravariant
              (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀))
        | invariant =>
            exact .invariant (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀))
              (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀))
      · refine .adt rfl rfl (by omega) (fun i hi => hlft _ i hi)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
        generalize (D.lookup T).tyVarVariance j = p
        cases p with
        | covariant =>
            exact .covariant (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀))
        | contravariant =>
            exact .contravariant
              (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀))
        | invariant =>
            exact .invariant (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀))
              (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀))
  | cons hτ hτs hlenτStrong hstrongτ hlenυStrong hstrongυ ihτ ihυ =>
      rename_i T n αs τs ss υs υss
      subst hτ
      subst hτs
      simp only [Value.WellFormed.cons_iff, Value.WellFormed.adt_iff] at hvalueWf
      obtain ⟨⟨hlookup, hlenαd, hlenτd⟩, hargsWf⟩ := hvalueWf.1
      have hfieldsWf := hvalueWf.2.2
      obtain ⟨τe, υe, hout, hlenτEnd, hlenυEnd, hendsτ, hendsυ⟩ :=
        Value.EndLifetimes.cons_inv (out := τ_e) hend
      subst hout
      -- as in `(Shared)Subtype-Cons`, the arguments are handled by the ADT
      -- premise; we build it here from the per-argument hypotheses
      have hlft : ∀ (p : Variance) (i : Nat)
          (hi : i < (endLftArgs Alpha αs).length),
          LftComp (Γ.endLifetimes Alpha) p
            (endLftArgs Alpha αs)[i] (endLftArgs Alpha αs)[i] := by
        intro p i hi
        cases p with
        | covariant => exact LftLe.refl rfl
        | contravariant => exact LftLe.refl rfl
        | invariant => exact ⟨LftLe.refl rfl, LftLe.refl rfl⟩
      have hargWf : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ :=
        fun j hj => hargsWf _ (List.getElem_mem hj)
      cases polarity
      · refine .cons rfl rfl ?_ (by omega) (fun k hk =>
          ihυ k (by omega) (hendsυ k (by omega)) .positive
            (hfieldsWf _ (List.getElem_mem (by omega))))
        refine .adt rfl rfl (by omega) (fun i hi => hlft _ i hi)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
        generalize (D.lookup T).tyVarVariance j = p
        cases p with
        | covariant =>
            exact .covariant (ihτ j hj₀ (hendsτ j hj₀) .positive (hargWf j hj₀))
        | contravariant =>
            exact .contravariant
              (ihτ j hj₀ (hendsτ j hj₀) .negative (hargWf j hj₀))
        | invariant =>
            exact .invariant (ihτ j hj₀ (hendsτ j hj₀) .positive (hargWf j hj₀))
              (ihτ j hj₀ (hendsτ j hj₀) .negative (hargWf j hj₀))
      · refine .cons rfl rfl ?_ (by omega) (fun k hk =>
          ihυ k (by omega) (hendsυ k (by omega)) .negative
            (hfieldsWf _ (List.getElem_mem (by omega))))
        refine .adt rfl rfl (by omega) (fun i hi => hlft _ i hi)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
        generalize (D.lookup T).tyVarVariance j = p
        cases p with
        | covariant =>
            exact .covariant (ihτ j hj₀ (hendsτ j hj₀) .negative (hargWf j hj₀))
        | contravariant =>
            exact .contravariant
              (ihτ j hj₀ (hendsτ j hj₀) .positive (hargWf j hj₀))
        | invariant =>
            exact .invariant (ihτ j hj₀ (hendsτ j hj₀) .negative (hargWf j hj₀))
              (ihτ j hj₀ (hendsτ j hj₀) .positive (hargWf j hj₀))
private theorem Value.endLifetimes_strongEnd {D : DeclCtx}
    (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hwf : Γ.WellFormed)
    (hgroup : IsEndableLftGroup Γ Alpha)
    {τ τ_e τ_s : Value}
    (hend : τ.EndLifetimes D Alpha τ_e)
    (hstrong : τ.StrongEndLifetimes D Alpha τ_s)
    (polarity : EndingPolarity)
    (hvalueWf : τ.WellFormed D Δ)
    (hforget : τ.PendingForgettable D Δ Γ Alpha)
    (hendable : τ.StrongEndable D Δ Γ Alpha polarity.toBool) :
    EndingSubtype D Δ polarity (Γ.endLifetimes Alpha) τ_e τ_s := by
  induction hstrong generalizing τ_e polarity with
  | lit hτ hτs =>
      subst hτ
      subst hτs
      cases hend with
      | lit hsource hout =>
        injection hsource
        subst_vars
        cases polarity
        · exact Subtype.refl rfl
        · exact Subtype.refl rfl
      | _ => simp only [reduceCtorEq] at *
  | var hτ hτs =>
      subst hτ
      subst hτs
      cases hend with
      | var hsource hout =>
        injection hsource
        subst_vars
        cases polarity
        · exact Subtype.refl rfl
        · exact Subtype.refl rfl
      | _ => simp only [reduceCtorEq] at *
  | tuple hτ hτs hlenStrong hstrongs ih =>
      rename_i τs ss
      subst hτ
      subst hτs
      simp only [Value.WellFormed.tuple_iff, Value.StrongEndable,
        Value.PendingForgettable] at hvalueWf hendable hforget
      cases hend with
      | tuple hsource hout hlenEnd hends =>
        injection hsource
        subst_vars
        cases polarity
        · exact .tuple rfl rfl
            (hlenEnd.symm.trans hlenStrong)
            (fun i hi =>
              ih i (by grind) (hends i (by grind)) .positive
                (Values.WellFormed.get hvalueWf _ (by omega))
                (hforget _ (List.getElem_mem (by omega)))
                (hendable _ (List.getElem_mem (by omega))))
        · exact .tuple rfl rfl
            (hlenStrong.symm.trans hlenEnd)
            (fun i hi =>
              ih i (by grind) (hends i (by grind)) .negative
                (Values.WellFormed.get hvalueWf _ (by omega))
                (hforget _ (List.getElem_mem (by omega)))
                (hendable _ (List.getElem_mem (by omega))))
      | _ => simp only [reduceCtorEq] at *
  | box hτ hτs hstrong ih =>
      subst hτ
      subst hτs
      simp only [Value.WellFormed.box_iff, Value.StrongEndable,
        Value.PendingForgettable] at hvalueWf hendable hforget
      cases hend with
      | box hsource hout hended =>
        injection hsource
        subst_vars
        cases polarity
        · exact .box rfl rfl
            (ih hended .positive hvalueWf hforget hendable)
        · exact .box rfl rfl
            (ih hended .negative hvalueWf hforget hendable)
      | _ => simp only [reduceCtorEq] at *
  | mutBorrowDead hτ hτs hdead hcompat =>
      rename_i τ_p τ_c τ_b α
      subst hτ
      subst hτs
      simp only [Value.WellFormed.mutBorrow_iff] at hvalueWf
      obtain ⟨τ_ep, τ_ec, hout, hp, hc⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = none := by
        rcases hdead with hnone | hmem
        · subst_vars
          simp [endLifetime, LftMem]
        · simp [endLifetime, hmem]
      have hend' :
          Value.EndLifetimes D Alpha (.mutBorrow α τ_p τ_c)
            (.mutBorrow none τ_ep τ_ec) := by
        simpa [hout, hα] using hend
      rw [hα]
      have hcompat' :
          Compat D τ_b (Value.mutBorrow none τ_ep τ_ec) :=
        hcompat.trans ((hend'.wellFormed_compat hD (Δ := Δ)).2
          (Value.WellFormed.mutBorrow_iff.mpr hvalueWf))
      have hvw := hvalueWf
      simp only [Value.PendingForgettable] at hforget
      cases polarity
      · have hsub := hendable
        simp only [EndingPolarity.toBool, Value.StrongEndable] at hsub
        have hsubKilled :
            Subtype D Δ (Γ.killSet Alpha) τ_c τ_p := by
          have hsub' := (hsub.1 hdead trivial).killSet_mono Alpha
          rw [LftCtx.kill_killSet_eq hdead] at hsub'
          exact hsub'
        have hsubEnded :
            Subtype D Δ (Γ.endLifetimes Alpha) τ_ec τ_ep :=
          hsubKilled.endLifetimesCtx hD
            (EndCtx.of_group_endLifetimes hwf hgroup) hvw.2.2 hc hp
        /- `Forgettable-MutableBorrow` also demands the *current* type to be
           forgettable; endability does not imply it, so it comes from
           `Value.PendingForgettable` and is transported across the ending. -/
        have hforgetCurrent :
            Forgettable D Δ (Γ.endLifetimes Alpha) true τ_ec :=
          ((hforget.1 hdead).killSet_mono Alpha).endLifetimesCtx hD
            (EndCtx.of_group_endLifetimes hwf hgroup) hvw.2.2 hc
        have hforget' :
            Forgettable D Δ (Γ.endLifetimes Alpha) false
              (.mutBorrow none τ_ep τ_ec) :=
          .mutBorrow rfl (hsubEnded.kill_mono none) hforgetCurrent
        apply Subtype.bot rfl rfl
        · exact hforget'
        · exact hcompat'
      · have hpc : Compat D τ_ep τ_ec :=
          hvw.1.endLifetimes hD hvw.2.1 hp hc
        exact .mutBorrowDeadRight rfl LftDead.empty
          (.bot rfl) hpc (Compat.bot rfl hcompat')
  | mutBorrowLive hτ hτs hnone hmem hstrongp hstrongc ihp ihc =>
      rename_i τ_p τ_c τ'_p τ'_c α
      subst hτ
      subst hτs
      simp only [Value.WellFormed.mutBorrow_iff] at hvalueWf
      have hnotPending :
          ¬ (α = none ∨ LftMem α Alpha) :=
        fun h => h.elim hnone hmem
      simp only [Value.StrongEndable, EndingPolarity.toBool] at hendable
      simp only [Value.PendingForgettable] at hforget
      obtain ⟨τ_ep, τ_ec, hout, hp, hc⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .mutBorrow rfl rfl (LftLe.refl rfl)
          (ihp hp .negative hvalueWf.2.1 hforget.2.1 hendable.2.1)
          (ihc hc .positive hvalueWf.2.2 hforget.2.2 hendable.2.2)
      · exact .mutBorrow rfl rfl (LftLe.refl rfl)
          (ihp hp .positive hvalueWf.2.1 hforget.2.1 hendable.2.1)
          (ihc hc .negative hvalueWf.2.2 hforget.2.2 hendable.2.2)
  | shrBorrowDead hτ hτs hdead hcompat =>
      rename_i τ τ_b α
      subst hτ
      subst hτs
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = none := by
        rcases hdead with hnone | hmem
        · subst_vars
          simp [endLifetime, LftMem]
        · simp [endLifetime, hmem]
      have hend' :
          Value.EndLifetimes D Alpha (.shrBorrow α τ)
            (.shrBorrow none τ_ei) := by
        simpa [hout, hα] using hend
      rw [hα]
      have hcompat' : Compat D τ_b (Value.shrBorrow none τ_ei) :=
        hcompat.trans ((hend'.wellFormed_compat hD (Δ := Δ)).2 hvalueWf)
      cases polarity
      · exact .bot rfl rfl (.shrBorrow rfl) hcompat'
      · exact .shrBorrowDeadRight rfl LftDead.empty
          (.bot rfl) (Compat.bot rfl hcompat')
  | shrBorrowLive hτ hτs hnone hmem hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed.shrBorrow_iff] at hvalueWf
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .shrBorrow rfl rfl (LftLe.refl rfl)
          (Value.endLifetimes_strongEnd_shared hD hi hstrong .positive hvalueWf)
      · exact .shrBorrow rfl rfl (LftLe.refl rfl)
          (Value.endLifetimes_strongEnd_shared hD hi hstrong .negative hvalueWf)
  | mutLoanDead hτ hτs hdead hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed.mutLoan_iff, Value.StrongEndable,
        Value.PendingForgettable] at hvalueWf hendable hforget
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = none := by
        rcases hdead with hnone | hmem
        · subst_vars
          simp [endLifetime, LftMem]
        · simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .mutLoanDeadLeft rfl rfl LftDead.empty
          (ih hi .positive hvalueWf hforget hendable)
      · exact .mutLoanSame rfl rfl
          (ih hi .negative hvalueWf hforget hendable)
  | mutLoanLive hτ hτs hnone hmem hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed.mutLoan_iff, Value.StrongEndable,
        Value.PendingForgettable] at hvalueWf hendable hforget
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .mutLoan rfl rfl (LftLe.refl rfl)
          (ih hi .positive hvalueWf hforget hendable)
      · exact .mutLoan rfl rfl (LftLe.refl rfl)
          (ih hi .negative hvalueWf hforget hendable)
  | shrLoanDead hτ hτs hdead hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed.shrLoan_iff, Value.StrongEndable,
        Value.PendingForgettable] at hvalueWf hendable hforget
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = none := by
        rcases hdead with hnone | hmem
        · subst_vars
          simp [endLifetime, LftMem]
        · simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .shrLoanDeadLeft rfl rfl LftDead.empty
          (ih hi .positive hvalueWf hforget hendable)
      · exact .shrLoanRight rfl rfl
          (ih hi .negative hvalueWf hforget hendable)
  | shrLoanLive hτ hτs hnone hmem hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed.shrLoan_iff, Value.StrongEndable,
        Value.PendingForgettable] at hvalueWf hendable hforget
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .shrLoan rfl rfl (LftLe.refl rfl)
          (ih hi .positive hvalueWf hforget hendable)
      · exact .shrLoan rfl rfl (LftLe.refl rfl)
          (ih hi .negative hvalueWf hforget hendable)
  | bot hτ hτs hcs =>
      subst hτ
      subst hτs
      cases hend with
      | bot hsource hout hce =>
        injection hsource with hsource
        subst hsource
        subst hout
        cases polarity
        · exact Subtype.bot rfl rfl (Forgettable.bot rfl)
            (Compat.symm (Compat.bot rfl (hce.symm.trans hcs)))
        · exact Subtype.bot rfl rfl (Forgettable.bot rfl)
            (Compat.symm (Compat.bot rfl (hcs.symm.trans hce)))
      | _ => simp only [reduceCtorEq] at *
  | adt hτ hτs hlenStrong hstrongs ih =>
      rename_i T αs τs ss
      subst hτ
      subst hτs
      simp only [Value.WellFormed.adt_iff, Value.StrongEndable,
        Value.PendingForgettable] at hvalueWf hendable hforget
      obtain ⟨⟨hlookup, hlenαd, hlenτd⟩, hargsWf⟩ := hvalueWf
      obtain ⟨_, hpol⟩ := hendable
      obtain ⟨τe, hout, hlenEnd, hends⟩ :=
        Value.EndLifetimes.adt_inv (out := τ_e) hend
      subst hout
      -- both sides carry the same (ended) lifetime arguments
      have hlft : ∀ (p : Variance) (i : Nat)
          (hi : i < (endLftArgs Alpha αs).length),
          LftComp (Γ.endLifetimes Alpha) p
            (endLftArgs Alpha αs)[i] (endLftArgs Alpha αs)[i] := by
        intro p i hi
        cases p with
        | covariant => exact LftLe.refl rfl
        | contravariant => exact LftLe.refl rfl
        | invariant => exact ⟨LftLe.refl rfl, LftLe.refl rfl⟩
      have hargWf : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ :=
        fun j hj => hargsWf _ (List.getElem_mem hj)
      have hargF : ∀ j (hj : j < τs.length),
          τs[j].PendingForgettable D Δ Γ Alpha :=
        fun j hj => hforget _ (List.getElem_mem hj)
      cases polarity
      · refine .adt rfl rfl (by omega) (fun i hi => hlft _ i hi)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
        have hp := hpol j hj₀
        generalize hv : (D.lookup T).tyVarVariance j = p at hp ⊢
        cases p with
        | covariant =>
            exact .covariant (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀) (hargF j hj₀)
              (hp true (by simp [Variance.PolarityOk, EndingPolarity.toBool])))
        | contravariant =>
            exact .contravariant
              (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀) (hargF j hj₀)
                (hp false (by
                  simp [Variance.PolarityOk, EndingPolarity.toBool])))
        | invariant =>
            exact .invariant
              (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀) (hargF j hj₀)
                (hp true (by simp [Variance.PolarityOk])))
              (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀) (hargF j hj₀)
                (hp false (by simp [Variance.PolarityOk])))
      · refine .adt rfl rfl (by omega) (fun i hi => hlft _ i hi)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
        have hp := hpol j hj₀
        generalize hv : (D.lookup T).tyVarVariance j = p at hp ⊢
        cases p with
        | covariant =>
            exact .covariant (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀) (hargF j hj₀)
              (hp false (by simp [Variance.PolarityOk, EndingPolarity.toBool])))
        | contravariant =>
            exact .contravariant
              (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀) (hargF j hj₀)
                (hp true (by
                  simp [Variance.PolarityOk, EndingPolarity.toBool])))
        | invariant =>
            exact .invariant
              (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀) (hargF j hj₀)
                (hp false (by simp [Variance.PolarityOk])))
              (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀) (hargF j hj₀)
                (hp true (by simp [Variance.PolarityOk])))
  | cons hτ hτs hlenτStrong hstrongτ hlenυStrong hstrongυ ihτ ihυ =>
      rename_i T n αs τs ss υs υss
      subst hτ
      subst hτs
      simp only [Value.WellFormed.cons_iff, Value.WellFormed.adt_iff,
        Value.StrongEndable, Value.PendingForgettable] at hvalueWf hendable hforget
      obtain ⟨⟨hlookup, hlenαd, hlenτd⟩, hargsWf⟩ := hvalueWf.1
      have hfieldsWf := hvalueWf.2.2
      obtain ⟨hadtEndable, hfieldsEndable⟩ := hendable
      obtain ⟨_, hpol⟩ := hadtEndable
      obtain ⟨τe, υe, hout, hlenτEnd, hlenυEnd, hendsτ, hendsυ⟩ :=
        Value.EndLifetimes.cons_inv (out := τ_e) hend
      subst hout
      -- as in `Subtype-Cons`, the arguments are handled by the ADT premise
      have hlft : ∀ (p : Variance) (i : Nat)
          (hi : i < (endLftArgs Alpha αs).length),
          LftComp (Γ.endLifetimes Alpha) p
            (endLftArgs Alpha αs)[i] (endLftArgs Alpha αs)[i] := by
        intro p i hi
        cases p with
        | covariant => exact LftLe.refl rfl
        | contravariant => exact LftLe.refl rfl
        | invariant => exact ⟨LftLe.refl rfl, LftLe.refl rfl⟩
      have hargWf : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ :=
        fun j hj => hargsWf _ (List.getElem_mem hj)
      have hargF : ∀ j (hj : j < τs.length),
          τs[j].PendingForgettable D Δ Γ Alpha :=
        fun j hj => hforget.1 _ (List.getElem_mem hj)
      cases polarity
      · refine .cons rfl rfl ?_ (by omega) (fun k hk =>
          ihυ k (by omega) (hendsυ k (by omega)) .positive
            (hfieldsWf _ (List.getElem_mem (by omega)))
            (hforget.2 _ (List.getElem_mem (by omega)))
            (hfieldsEndable _ (List.getElem_mem (by omega))))
        refine .adt rfl rfl (by omega) (fun i hi => hlft _ i hi)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
        have hp := hpol j hj₀
        generalize hv : (D.lookup T).tyVarVariance j = p at hp ⊢
        cases p with
        | covariant =>
            exact .covariant (ihτ j hj₀ (hendsτ j hj₀) .positive (hargWf j hj₀) (hargF j hj₀)
              (hp true (by simp [Variance.PolarityOk, EndingPolarity.toBool])))
        | contravariant =>
            exact .contravariant
              (ihτ j hj₀ (hendsτ j hj₀) .negative (hargWf j hj₀) (hargF j hj₀)
                (hp false (by
                  simp [Variance.PolarityOk, EndingPolarity.toBool])))
        | invariant =>
            exact .invariant
              (ihτ j hj₀ (hendsτ j hj₀) .positive (hargWf j hj₀) (hargF j hj₀)
                (hp true (by simp [Variance.PolarityOk])))
              (ihτ j hj₀ (hendsτ j hj₀) .negative (hargWf j hj₀) (hargF j hj₀)
                (hp false (by simp [Variance.PolarityOk])))
      · refine .cons rfl rfl ?_ (by omega) (fun k hk =>
          ihυ k (by omega) (hendsυ k (by omega)) .negative
            (hfieldsWf _ (List.getElem_mem (by omega)))
            (hforget.2 _ (List.getElem_mem (by omega)))
            (hfieldsEndable _ (List.getElem_mem (by omega))))
        refine .adt rfl rfl (by omega) (fun i hi => hlft _ i hi)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
        have hp := hpol j hj₀
        generalize hv : (D.lookup T).tyVarVariance j = p at hp ⊢
        cases p with
        | covariant =>
            exact .covariant (ihτ j hj₀ (hendsτ j hj₀) .negative (hargWf j hj₀) (hargF j hj₀)
              (hp false (by simp [Variance.PolarityOk, EndingPolarity.toBool])))
        | contravariant =>
            exact .contravariant
              (ihτ j hj₀ (hendsτ j hj₀) .positive (hargWf j hj₀) (hargF j hj₀)
                (hp true (by
                  simp [Variance.PolarityOk, EndingPolarity.toBool])))
        | invariant =>
            exact .invariant
              (ihτ j hj₀ (hendsτ j hj₀) .negative (hargWf j hj₀) (hargF j hj₀)
                (hp false (by simp [Variance.PolarityOk])))
              (ihτ j hj₀ (hendsτ j hj₀) .positive (hargWf j hj₀) (hargF j hj₀)
                (hp true (by simp [Variance.PolarityOk])))
theorem Env.regularEndingBelowStrongEnding {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω Ω' Ω'' : Env}
    (hwf : Γ.WellFormed)
    (hgroup : IsEndableLftGroup Γ Alpha)
    (hΩwf : Ω.WellFormed D Δ)
    (hendable : Ω.StrongEndable D Δ Γ Alpha)
    (hforget : Ω.PendingForgettable D Δ Γ Alpha)
    (hend : Ω.EndLifetimes D Alpha Ω')
    (hstrong : Ω.StrongEndLifetimes D Alpha Ω'') :
    EnvSubtype D Δ (Γ.endLifetimes Alpha) Ω' Ω'' := by
  rcases Ω with ⟨bindings⟩
  rcases Ω' with ⟨bindings'⟩
  rcases Ω'' with ⟨bindings''⟩
  change List.Forall₂
    (fun p p' => p.1 = p'.1 ∧
      Value.EndLifetimes D Alpha p.2 p'.2)
    bindings bindings' at hend
  change List.Forall₂
    (fun p p' => p.1 = p'.1 ∧
      Value.StrongEndLifetimes D Alpha p.2 p'.2)
    bindings bindings'' at hstrong
  change bindings.Forall
    (fun p => p.2.StrongEndable D Δ Γ Alpha true) at hendable
  change bindings.Forall
    (fun p => p.2.PendingForgettable D Δ Γ Alpha) at hforget
  change bindings.Forall
    (fun p => p.2.WellFormed D Δ) at hΩwf
  change List.Forall₂
    (fun p p' => p.1 = p'.1 ∧
      Subtype D Δ (Γ.endLifetimes Alpha) p.2 p'.2)
    bindings' bindings''
  induction hend generalizing bindings'' with
  | nil =>
      cases hstrong
      exact .nil
  | cons hhead htail ih =>
      cases hstrong with
      | cons hstrongHead hstrongTail =>
          simp only [List.forall_cons] at hΩwf hendable hforget
          exact .cons
            ⟨hhead.1.symm.trans hstrongHead.1,
              Value.endLifetimes_strongEnd hD hwf hgroup
                hhead.2 hstrongHead.2 .positive
                hΩwf.1 hforget.1 hendable.1⟩
            (ih _ hstrongTail hendable.2 hforget.2 hΩwf.2)

end BorrowCheck.BC
