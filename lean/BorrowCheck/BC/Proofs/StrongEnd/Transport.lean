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

theorem Value.EndLifetimes.compat {Alpha : Finset Lifetime}
    {τ τ₀ τ₁ : Value}
    (h₀ : τ.EndLifetimes D Alpha τ₀)
    (h₁ : τ.EndLifetimes D Alpha τ₁) :
    Compat D τ₀ τ₁ :=
  Compat.ofShape (h₀.shape.trans h₁.shape.symm)

/-- Any variance comparison of a lifetime with itself holds. -/
theorem LftComp.refl_self {Γ : LftCtx} {p : Variance} {α : Option Lifetime} :
    LftComp Γ p α α := by
  cases p
  · exact LftLe.refl rfl
  · exact LftLe.refl rfl
  · exact ⟨LftLe.refl rfl, LftLe.refl rfl⟩

/-- A variance-indexed comparison follows from having subtyping both ways. -/
theorem SubtypeV.of_both {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Value}
    (h : Subtype D Δ Γ τ τ') (h' : Subtype D Δ Γ τ' τ) :
    SubtypeV D Δ Γ p τ τ' := by
  cases p
  · exact .covariant h
  · exact .contravariant h'
  · exact .invariant h h'

theorem SharedSubtypeV.of_both {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Value}
    (h : SharedSubtype D Δ Γ τ τ') (h' : SharedSubtype D Δ Γ τ' τ) :
    SharedSubtypeV D Δ Γ p τ τ' := by
  cases p
  · exact .covariant h
  · exact .contravariant h'
  · exact .invariant h h'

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

    No well-formedness hypothesis is needed: `𝒟[T]` is a total lookup, so
    `Subtype-Adt` and `SharedSubtype-Adt` read the declared variances without
    requiring the ADT to be declared. -/
theorem Value.EndLifetimes.related {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {τ τ₀ : Value}
    (h₀ : τ.EndLifetimes D Alpha τ₀) :
    ∀ {τ₁ : Value}, τ.EndLifetimes D Alpha τ₁ →
      Subtype D Δ Γ τ₀ τ₁ ∧ Subtype D Δ Γ τ₁ τ₀ ∧
      SharedSubtype D Δ Γ τ₀ τ₁ ∧ SharedSubtype D Δ Γ τ₁ τ₀ := by
  induction h₀ with
  | lit he₀ he₁ =>
      subst_vars
      intro τ₁ h₁
      cases h₁ with
      | lit hs ho =>
          injection hs with hs
          subst_vars
          exact ⟨.refl rfl, .refl rfl, .refl rfl, .refl rfl⟩
      | _ => simp_all
  | var he₀ he₁ =>
      subst_vars
      intro τ₁ h₁
      cases h₁ with
      | var hs ho =>
          injection hs with hs
          subst_vars
          exact ⟨.refl rfl, .refl rfl, .refl rfl, .refl rfl⟩
      | _ => simp_all
  | bot he₀ he₁ hc =>
      subst_vars
      intro τ₁ h₁
      cases h₁ with
      | bot hs ho hc' =>
          injection hs with hs
          subst_vars
          have hcc := hc.symm.trans hc'
          have hs₀ : Compat D (Value.bot _) _ :=
            Compat.ofShape (by simpa only [Value.shape] using hcc.toShape)
          have hs₁ : Compat D (Value.bot _) _ :=
            Compat.ofShape (by simpa only [Value.shape] using hcc.toShape.symm)
          exact ⟨.bot rfl rfl (.bot rfl) hs₀.symm,
            .bot rfl rfl (.bot rfl) hs₁.symm,
            .bot rfl rfl hs₀, .bot rfl rfl hs₁⟩
      | _ => simp_all
  | box he₀ he₁ _ ih =>
      subst_vars
      intro τ₁ h₁
      cases h₁ with
      | box hs ho hi =>
          injection hs with hs
          subst_vars
          obtain ⟨s₀, s₁, ss₀, ss₁⟩ := ih hi
          exact ⟨.box rfl rfl s₀, .box rfl rfl s₁,
            .box rfl rfl ss₀, .box rfl rfl ss₁⟩
      | _ => simp_all
  | mutBorrowDead he₀ he₁ hm _ _ ihp ihc
  | mutBorrowLive he₀ he₁ hm _ _ ihp ihc =>
      subst_vars
      intro τ₁ h₁
      obtain ⟨p₁, c₁, ho, hp₁, hc₁⟩ := Value.EndLifetimes.mutBorrow_inv h₁
      subst ho
      obtain ⟨sp₀, sp₁, ssp₀, _⟩ := ihp hp₁
      obtain ⟨sc₀, sc₁, ssc₀, ssc₁⟩ := ihc hc₁
      have hcp := ssp₀.toCompat
      exact ⟨.mutBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) sp₁ sc₀,
        .mutBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) sp₀ sc₁,
        .mutBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) hcp ssc₀,
        .mutBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) hcp.symm ssc₁⟩
  | shrBorrowDead he₀ he₁ hm _ ih
  | shrBorrowLive he₀ he₁ hm _ ih =>
      subst_vars
      intro τ₁ h₁
      obtain ⟨b, ho, hb⟩ := Value.EndLifetimes.shrBorrow_inv h₁
      subst ho
      obtain ⟨_, _, ss₀, ss₁⟩ := ih hb
      exact ⟨.shrBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) ss₀,
        .shrBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) ss₁,
        .shrBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) ss₀,
        .shrBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) ss₁⟩
  | mutLoanDead he₀ he₁ hm _ ih
  | mutLoanLive he₀ he₁ hm _ ih =>
      subst_vars
      intro τ₁ h₁
      obtain ⟨b, ho, hb⟩ := Value.EndLifetimes.mutLoan_inv h₁
      subst ho
      obtain ⟨s₀, s₁, ss₀, ss₁⟩ := ih hb
      exact ⟨.mutLoan rfl rfl (LftLe.refl (by simp [endLifetime, hm])) s₀,
        .mutLoan rfl rfl (LftLe.refl (by simp [endLifetime, hm])) s₁,
        .mutLoan rfl rfl (LftLe.refl (by simp [endLifetime, hm])) ss₀,
        .mutLoan rfl rfl (LftLe.refl (by simp [endLifetime, hm])) ss₁⟩
  | shrLoanDead he₀ he₁ hm _ ih
  | shrLoanLive he₀ he₁ hm _ ih =>
      subst_vars
      intro τ₁ h₁
      obtain ⟨b, ho, hb⟩ := Value.EndLifetimes.shrLoan_inv h₁
      subst ho
      obtain ⟨s₀, s₁, ss₀, ss₁⟩ := ih hb
      exact ⟨.shrLoan rfl rfl (LftLe.refl (by simp [endLifetime, hm])) s₀,
        .shrLoan rfl rfl (LftLe.refl (by simp [endLifetime, hm])) s₁,
        .shrLoan rfl rfl ss₀, .shrLoan rfl rfl ss₁⟩
  | tuple he₀ he₁ hlen _ ih =>
      subst_vars
      intro τ₁ h₁
      cases h₁ with
      | tuple hs ho hlen₁ hends₁ =>
          injection hs with hs
          subst_vars
          have key : ∀ i (hi : i < _), _ := fun i hi =>
            ih i hi (hends₁ i hi)
          exact ⟨.tuple rfl rfl (by omega) (fun i hi => (key i (by omega)).1),
            .tuple rfl rfl (by omega) (fun i hi => (key i (by omega)).2.1),
            .tuple rfl rfl (by omega) (fun i hi => (key i (by omega)).2.2.1),
            .tuple rfl rfl (by omega) (fun i hi => (key i (by omega)).2.2.2)⟩
      | _ => simp_all
  | adt he₀ he₁ hlen _ ih =>
      subst_vars
      intro τ₁ h₁
      obtain ⟨τe, ho, hlen₁, hends₁⟩ := Value.EndLifetimes.adt_inv h₁
      subst ho
      have key : ∀ j (hj : j < _), _ := fun j hj => ih j hj (hends₁ j hj)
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
      intro τ₁ h₁
      obtain ⟨τe, υe, ho, hlenτ₁, hlenυ₁, hendsτ₁, hendsυ₁⟩ :=
        Value.EndLifetimes.cons_inv h₁
      subst ho
      have keyτ : ∀ j (hj : j < _), _ := fun j hj => ihτ j hj (hendsτ₁ j hj)
      have keyυ : ∀ k (hk : k < _), _ := fun k hk => ihυ k hk (hendsυ₁ k hk)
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
longer rely on determinism. They do *not* need any well-formedness hypothesis
for that: `𝒟[T]` is a total lookup, so the ADT rules read the declared
variances whether or not the ADT is declared. **Do not use
`BC.Value.WellFormed` outside the strong-ending development.** -/

theorem SharedSubtype.endLifetimes {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Alpha : Finset Lifetime} (hctx : EndCtx Γ Γ' Alpha)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : SharedSubtype D Δ Γ τ₀ τ₁)
    (h₀ : τ₀.EndLifetimes D Alpha τ'₀)
    (h₁ : τ₁.EndLifetimes D Alpha τ'₁) :
    SharedSubtype D Δ Γ' τ'₀ τ'₁ := by
  induction h using SharedSubtype.rec
    (motive_2 := fun Γ p τ τ' _ =>
      ∀ {Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Alpha →
        τ.EndLifetimes D Alpha σ₀ → τ'.EndLifetimes D Alpha σ₁ →
        SharedSubtypeV D Δ Γ' p σ₀ σ₁)
    generalizing Γ' τ'₀ τ'₁ with
  | refl heq =>
      subst heq
      -- `End-Bottom` is non-deterministic, so the two endings need not be
      -- equal; they are however related by shared subtyping
      exact (h₀.related h₁).2.2.1
  | mutBorrow he₀ he₁ hle hc hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a_p, a_c, hout₀, ha_p, ha_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ'₀) h₀
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .mutBorrow rfl rfl (hctx.lftLe hle)
        (hc.endLifetimes ha_p hb_p) (ih hctx ha_c hb_c)
  | shrBorrow he₀ he₁ hle hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .shrBorrow rfl rfl (hctx.lftLe hle) (ih hctx ha hb)
  | mutLoan he₀ he₁ hle hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .mutLoan rfl rfl (hctx.lftLe hle) (ih hctx ha hb)
  | shrLoan he₀ he₁ hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .shrLoan rfl rfl (ih hctx ha hb)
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
          exact .box rfl rfl (ih hctx ha hb)
        | _ => simp_all
      | _ => simp_all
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
                (ha i (by grind))
                (hb i (by grind)))
        | _ => simp_all
      | _ => simp_all
  | bot he₀ he₁ hc =>
      subst he₀
      subst he₁
      cases h₁ with
      | bot hsource hout hcb =>
        injection hsource with hsource
        subst hsource
        subst hout
        exact .bot rfl rfl
          (Compat.ofShape (h₀.shape.trans (hc.toShape.trans hcb.toShape)))
      | _ => simp_all
  | mutBorrowDeadRight he₁ hdead hc =>
      subst he₁
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ'₁) h₁
      rw [hout₁]
      exact .mutBorrowDeadRight rfl
        (hctx.lftDead hdead)
        (hc.endLifetimes h₀ (hout₁ ▸ h₁))
  | shrBorrowDeadRight he₁ hdead hc =>
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ'₁) h₁
      rw [hout₁]
      exact .shrBorrowDeadRight rfl
        (hctx.lftDead hdead)
        (hc.endLifetimes h₀ (hout₁ ▸ h₁))
  | mutLoanDeadLeft he₀ he₁ hdead hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₀) h₀
      rw [hout₀]
      exact .mutLoanDeadLeft rfl rfl
        (hctx.lftDead hdead) (ih hctx ha h₁)
  | shrLoanLeft he₀ he₁ hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₀) h₀
      rw [hout₀]
      apply SharedSubtype.shrLoanLeft
      · rfl
      · rfl
      · exact ih hctx ha h₁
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
          simpa [endLifetime, hm] using ih hkill h₀ hb
        · have hkill := hctx.kill α
          simp [endLifetime, hm] at hkill
          simpa [endLifetime, hm] using ih hkill h₀ hb
  | shrLoanRight he₀ he₁ hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₁) h₁
      rw [hout₁]
      exact .shrLoanRight rfl rfl (ih hctx h₀ hb)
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
      · exact ih j (by omega) hctx (hend₀ j (by omega)) (hend₁ j (by omega))
  | cons he₀ he₁ hadt hlenυ hfields ihadt ihυ =>
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Value.EndLifetimes.cons_inv (out := τ'₀) h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Value.EndLifetimes.cons_inv (out := τ'₁) h₁
      subst hout₀
      subst hout₁
      refine .cons rfl rfl ?_ (by omega) (fun k hk => ?_)
      · exact ihadt hctx (.adt rfl rfl hlenτ₀ hendτ₀) (.adt rfl rfl hlenτ₁ hendτ₁)
      · exact ihυ k (by omega) hctx
          (hendυ₀ k (by omega)) (hendυ₁ k (by omega))
  | consAdt he₀ he₁ hadt hf hlenυ hfields ihadt ihυ =>
      -- The declared field types are instantiated at the *current* arguments,
      -- and `TypeDecl.fieldTypes_endLifetimes` says instantiation commutes
      -- with ending. No bottom-freedom condition is needed: `End-Bottom` may
      -- now replace a bottom annotation by any compatible type, and
      -- instantiation preserves the layout.
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Value.EndLifetimes.cons_inv (out := τ'₀) h₀
      obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ :=
        Value.EndLifetimes.adt_inv (out := τ'₁) h₁
      subst hout₀
      subst hout₁
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes hlen₁ hend₁ hf
      refine .consAdt rfl rfl ?_ rfl (by omega) (fun k hk => ?_)
      · exact ihadt hctx (.adt rfl rfl hlenτ₀ hendτ₀)
          (.adt rfl rfl hlen₁ hend₁)
      · exact ihυ k (by omega) hctx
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
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes hlenτ₁ hendτ₁ hf
      refine .adtStruct rfl rfl hone ?_ rfl (by omega) (fun k hk => ?_)
      · exact ihadt hctx (.adt rfl rfl hlen₀ hend₀)
          (.adt rfl rfl hlenτ₁ hendτ₁)
      · exact ihυ k (by omega) hctx
          (hendf k (by omega)) (hendυ₁ k (by omega))
  | covariant _ ih =>
      rename_i hctx' hs₀ hs₁
      exact .covariant (ih hctx' hs₀ hs₁)
  | contravariant _ ih =>
      rename_i hctx' hs₀ hs₁
      exact .contravariant (ih hctx' hs₁ hs₀)
  | invariant _ _ ih ih' =>
      rename_i hctx' hs₀ hs₁
      exact .invariant (ih hctx' hs₀ hs₁) (ih' hctx' hs₁ hs₀)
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
private theorem Subtype.endTransport {D : DeclCtx} {Δ : TyVarCtx}
    {Alpha : Finset Lifetime} {Γ : LftCtx} {τ₀ τ₁ : Value}
    (h : Subtype D Δ Γ τ₀ τ₁) :
    ∀ {Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Alpha →
      τ₀.EndLifetimes D Alpha σ₀ → τ₁.EndLifetimes D Alpha σ₁ →
      Subtype D Δ Γ' σ₀ σ₁ := by
  induction h using Subtype.rec
    (motive_2 := fun Γ p τ τ' _ =>
      ∀ {Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Alpha →
        τ.EndLifetimes D Alpha σ₀ → τ'.EndLifetimes D Alpha σ₁ →
        SubtypeV D Δ Γ' p σ₀ σ₁)
    (motive_3 := fun Γ inside τ _ =>
      ∀ {Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Alpha →
        τ.EndLifetimes D Alpha σ₀ → σ₀ = σ₁ →
        Forgettable D Δ Γ' inside σ₁)
  case refl =>
      intros
      rename_i heq _ _ _ _ h₀ h₁
      subst heq
      -- `End-Bottom` is non-deterministic, so the two endings need not be
      -- equal; they are however related by subtyping
      exact (h₀.related h₁).1
  case mutBorrow =>
      intros
      rename_i he₀ he₁ hle hp hc ihp ihc _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a_p, a_c, hout₀, ha_p, ha_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv h₀
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv h₁
      rw [hout₀, hout₁]
      exact .mutBorrow rfl rfl (hctx.lftLe hle)
        (ihp hctx hb_p ha_p) (ihc hctx ha_c hb_c)
  case shrBorrow =>
      intros
      rename_i he₀ he₁ hle hshared _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrBorrow_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrBorrow_inv h₁
      rw [hout₀, hout₁]
      exact .shrBorrow rfl rfl (hctx.lftLe hle)
        (hshared.endLifetimes hctx ha hb)
  case mutLoan =>
      intros
      rename_i he₀ he₁ hle hinner ih _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv h₁
      rw [hout₀, hout₁]
      exact .mutLoan rfl rfl (hctx.lftLe hle) (ih hctx ha hb)
  case shrLoan =>
      intros
      rename_i he₀ he₁ hle hinner ih _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv h₁
      rw [hout₀, hout₁]
      exact .shrLoan rfl rfl (hctx.lftLe hle) (ih hctx ha hb)
  case box =>
      intros
      rename_i he₀ he₁ hinner ih _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.box_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.box_inv h₁
      rw [hout₀, hout₁]
      exact .box rfl rfl (ih hctx ha hb)
  case tuple =>
      intros
      rename_i he₀ he₁ hlen hsubs ih _ _ _ hctx h₀ h₁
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
          (ha i (by omega)) (hb i (by omega)))
  case bot =>
      intros
      rename_i he₀ he₁ hforget hc ihforget _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hcb⟩ :=
        Value.EndLifetimes.bot_inv h₁
      subst hout₁
      exact .bot rfl rfl (ihforget hctx h₀ rfl)
        (Compat.ofShape
          (hcb.toShape.symm.trans (hc.toShape.trans h₀.shape.symm)))
  case mutBorrowDeadRight =>
      intros
      rename_i he₁ hdead hforget hpc hc ihforget _ _ _ hctx h₀ h₁
      subst he₁
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv h₁
      rw [hout₁]
      exact .mutBorrowDeadRight rfl
        (hctx.lftDead hdead)
        (ihforget hctx h₀ rfl)
        (hpc.endLifetimes hb_p hb_c)
        (hc.endLifetimes h₀ (hout₁ ▸ h₁))
  case shrBorrowDeadRight =>
      intros
      rename_i he₁ hdead hforget hc ihforget _ _ _ hctx h₀ h₁
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrBorrow_inv h₁
      rw [hout₁]
      exact .shrBorrowDeadRight rfl
        (hctx.lftDead hdead)
        (ihforget hctx h₀ rfl)
        (hc.endLifetimes h₀ (hout₁ ▸ h₁))
  case mutLoanDeadLeft =>
      intros
      rename_i he₀ he₁ hdead hinner ih _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv h₀
      rw [hout₀]
      exact .mutLoanDeadLeft rfl rfl
        (hctx.lftDead hdead) (ih hctx ha h₁)
  case shrLoanDeadLeft =>
      intros
      rename_i he₀ he₁ hdead hinner ih _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv h₀
      rw [hout₀]
      exact .shrLoanDeadLeft rfl rfl
        (hctx.lftDead hdead) (ih hctx ha h₁)
  case mutLoanRight =>
      intros
      rename_i he₀ he₁ hinner hforget ih ihforget _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv h₁
      rw [hout₁]
      exact .mutLoanRight rfl rfl
        (ih (hctx.kill _) h₀ hb) (ihforget hctx h₀ rfl)
  case mutLoanSame =>
      intros
      rename_i he₀ he₁ hinner ih _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv h₁
      rw [hout₁]
      exact .mutLoanSame rfl rfl (ih hctx h₀ hb)
  case shrLoanRight =>
      intros
      rename_i he₀ he₁ hinner ih _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv h₁
      rw [hout₁]
      exact .shrLoanRight rfl rfl (ih hctx h₀ hb)
  case adt =>
      intros
      rename_i he₀ he₁ hlenα hlfts hlenτ hargs ih _ _ _ hctx h₀ h₁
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
          (hend₀ j (by omega)) (hend₁ j (by omega))
  case cons =>
      intros
      rename_i he₀ he₁ hadt hlenυ hfields ihadt ihυ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Value.EndLifetimes.cons_inv h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Value.EndLifetimes.cons_inv h₁
      subst hout₀
      subst hout₁
      refine .cons rfl rfl ?_ (by omega) (fun k hk => ?_)
      · exact ihadt hctx (.adt rfl rfl hlenτ₀ hendτ₀)
          (.adt rfl rfl hlenτ₁ hendτ₁)
      · exact ihυ k (by omega) hctx
          (hendυ₀ k (by omega)) (hendυ₁ k (by omega))
  case consAdt =>
      intros
      rename_i he₀ he₁ hadt hf hlenυ hfields ihadt ihυ _ _ _ hctx h₀ h₁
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
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes hlen₁ hend₁ hf
      refine .consAdt rfl rfl ?_ rfl (by omega) (fun k hk => ?_)
      · exact ihadt hctx (.adt rfl rfl hlenτ₀ hendτ₀)
          (.adt rfl rfl hlen₁ hend₁)
      · exact ihυ k (by omega) hctx
          (hendυ₀ k (by omega)) (hendf k (by omega))
  case adtStruct =>
      intros
      rename_i he₀ he₁ hone hadt hf hlenυ hfields ihadt ihυ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Value.EndLifetimes.adt_inv h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Value.EndLifetimes.cons_inv h₁
      subst hout₀
      subst hout₁
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes hlenτ₁ hendτ₁ hf
      refine .adtStruct rfl rfl hone ?_ rfl (by omega) (fun k hk => ?_)
      · exact ihadt hctx (.adt rfl rfl hlen₀ hend₀)
          (.adt rfl rfl hlenτ₁ hendτ₁)
      · exact ihυ k (by omega) hctx
          (hendf k (by omega)) (hendυ₁ k (by omega))
  case covariant =>
      rename_i hsub ih _ _ _ hctx h₀ h₁
      exact .covariant (ih hctx h₀ h₁)
  case contravariant =>
      rename_i hsub ih _ _ _ hctx h₀ h₁
      exact .contravariant (ih hctx h₁ h₀)
  case invariant =>
      rename_i hsub hsub' ih ih' _ _ _ hctx h₀ h₁
      exact .invariant (ih hctx h₀ h₁) (ih' hctx h₁ h₀)
  case var =>
      rename_i hv hconstraint hmono _ _ _ hctx hend heq
      subst heq
      subst hv
      rw [Value.EndLifetimes.var_inv hend]
      exact .var rfl hconstraint hmono
  case box =>
      intros
      rename_i hv hinner ih _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨a, hout, ha⟩ :=
        Value.EndLifetimes.box_inv hend
      subst hout
      exact .box rfl (ih hctx ha rfl)
  case tuple =>
      intros
      rename_i hv hsubs ih _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨a, hout, hlenA, ha⟩ :=
        Value.EndLifetimes.tuple_inv hend
      subst hout
      exact .tuple rfl
        (fun i hi => ih i (by omega) hctx (ha i (by omega)) rfl)
  case lit =>
      rename_i hv _ _ _ hctx hend heq
      subst heq
      subst hv
      rw [Value.EndLifetimes.lit_inv hend]
      exact .lit rfl
  case mutBorrow =>
      intros
      rename_i hv hsub hcurrent ihsub ihcurrent _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨out_p, out_c, hout, hp, hc⟩ :=
        Value.EndLifetimes.mutBorrow_inv hend
      rw [hout]
      exact .mutBorrow rfl
        (ihsub (hctx.kill _) hc hp) (ihcurrent hctx hc rfl)
  case mutBorrowEndable =>
      rename_i hv hsub ihsub _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨out_p, out_c, hout, hp, hc⟩ :=
        Value.EndLifetimes.mutBorrow_inv hend
      rw [hout]
      exact .mutBorrowEndable rfl (ihsub hctx hc hp)
  case shrBorrow =>
      intros
      rename_i hv _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨out, hout, hinner⟩ :=
        Value.EndLifetimes.shrBorrow_inv hend
      rw [hout]
      exact .shrBorrow rfl
  case mutLoan =>
      intros
      rename_i hv hinner hallow ih _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨out, hout, houtInner⟩ :=
        Value.EndLifetimes.mutLoan_inv hend
      rw [hout]
      exact .mutLoan rfl (ih hctx houtInner rfl)
        (hallow.imp_right hctx.lftDead)
  case shrLoan =>
      intros
      rename_i hv hinner hallow ih _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨out, hout, houtInner⟩ :=
        Value.EndLifetimes.shrLoan_inv hend
      rw [hout]
      exact .shrLoan rfl (ih hctx houtInner rfl)
        (hallow.imp_right hctx.lftDead)
  case adt =>
      intros
      rename_i hv hforget hCinside hvars ih _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨τe, hout, hlen, hends⟩ :=
        Value.EndLifetimes.adt_inv hend
      subst hout
      exact .adt rfl hforget hCinside (fun j hj i_j hC =>
        ih j (by omega) i_j hC hctx (hends j (by omega)) rfl)
  case cons =>
      intros
      rename_i hv hforget hfields ih _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨τe, υe, hout, hlenτ, hlenυ, hendτ, hendυ⟩ :=
        Value.EndLifetimes.cons_inv hend
      subst hout
      exact .cons rfl hforget (fun k hk =>
        ih k (by omega) hctx (hendυ k (by omega)) rfl)
  case bot =>
      intros
      rename_i hv _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨out, hout, hcompat⟩ :=
        Value.EndLifetimes.bot_inv hend
      subst hout
      exact .bot rfl

/-- The forgettable half of the transport. `Subtype.endTransport` above already
    proves it as its third motive, but `induction … using` only exposes the
    conclusion of the first one, so it is re-derived here. It no longer needs a
    mutual induction: every recursive `forgettable` premise is on a strictly
    smaller value, and the `subtype` premises of
    `Forgettable-MutableBorrow` and `Forgettable-MutableBorrow-Endable` are
    discharged by `Subtype.endTransport`. -/
private theorem endForget {D : DeclCtx} {Δ : TyVarCtx} : ∀ n,
    (∀ {Γ Γ' : LftCtx} {Alpha : Finset Lifetime}
      {inside : Bool} {τ τ' : Value},
      EndCtx Γ Γ' Alpha →
      Forgettable D Δ Γ inside τ →
      τ.EndLifetimes D Alpha τ' →
      sizeOf τ < n →
      Forgettable D Δ Γ' inside τ') := by
  intro n
  induction n with
  | zero =>
      exact fun _ _ _ hsize => by omega
  | succ n ih =>
    intro Γ Γ' Alpha inside τ τ' hctx hforget hend hsize
    cases hforget with
    | box hv hinner =>
        subst hv
        cases hend with
        | box hsource hout hended =>
          injection hsource
          subst_vars
          exact .box rfl
            (ih hctx hinner hended (by
              simp only [Value.box.sizeOf_spec] at hsize
              omega))
        | var hsource _ => cases hsource
        | _ => simp_all
    | tuple hv hsubs =>
        rename_i τs
        subst hv
        cases hend with
        | tuple hsource hout hlen houts =>
          injection hsource
          subst_vars
          exact .tuple rfl (fun i hi => by
            have hforget := hsubs i (by omega)
            have hended := houts i (by omega)
            exact ih hctx hforget
              hended
              (tupleComponent_size_lt hsize (by omega)))
        | lit hsource _ => cases hsource
        | var hsource _ => cases hsource
        | mutBorrowDead hsource _ _ _ _ => cases hsource
        | mutBorrowLive hsource _ _ _ _ => cases hsource
        | shrBorrowDead hsource _ _ _ => cases hsource
        | shrBorrowLive hsource _ _ _ => cases hsource
        | mutLoanDead hsource _ _ _ => cases hsource
        | mutLoanLive hsource _ _ _ => cases hsource
        | shrLoanDead hsource _ _ _ => cases hsource
        | shrLoanLive hsource _ _ _ => cases hsource
        | box hsource _ _ => cases hsource
        | bot hsource _ => cases hsource
        | adt hsource _ _ _ => cases hsource
        | cons hsource _ _ _ _ _ => cases hsource
    | lit hv =>
        subst hv
        cases hend with
        | lit hsource hout =>
          injection hsource
          subst_vars
          exact .lit rfl
        | var hsource _ => cases hsource
        | tuple hsource _ _ _ => cases hsource
        | mutBorrowDead hsource _ _ _ _ => cases hsource
        | mutBorrowLive hsource _ _ _ _ => cases hsource
        | shrBorrowDead hsource _ _ _ => cases hsource
        | shrBorrowLive hsource _ _ _ => cases hsource
        | mutLoanDead hsource _ _ _ => cases hsource
        | mutLoanLive hsource _ _ _ => cases hsource
        | shrLoanDead hsource _ _ _ => cases hsource
        | shrLoanLive hsource _ _ _ => cases hsource
        | box hsource _ _ => cases hsource
        | bot hsource _ => cases hsource
        | adt hsource _ _ _ => cases hsource
        | cons hsource _ _ _ _ _ => cases hsource
    | var hv hconstraint hmono =>
        subst hv
        cases hend with
        | var hsource hout =>
          injection hsource
          subst_vars
          exact .var rfl hconstraint hmono
        | lit hsource _ => cases hsource
        | tuple hsource _ _ _ => cases hsource
        | mutBorrowDead hsource _ _ _ _ => cases hsource
        | mutBorrowLive hsource _ _ _ _ => cases hsource
        | shrBorrowDead hsource _ _ _ => cases hsource
        | shrBorrowLive hsource _ _ _ => cases hsource
        | mutLoanDead hsource _ _ _ => cases hsource
        | mutLoanLive hsource _ _ _ => cases hsource
        | shrLoanDead hsource _ _ _ => cases hsource
        | shrLoanLive hsource _ _ _ => cases hsource
        | box hsource _ _ => cases hsource
        | bot hsource _ => cases hsource
        | adt hsource _ _ _ => cases hsource
        | cons hsource _ _ _ _ _ => cases hsource
    | mutBorrow hv hsub hcurrent =>
        subst hv
        obtain ⟨out_p, out_c, hout, hp, hc⟩ :=
          Value.EndLifetimes.mutBorrow_inv (out := τ') hend
        rw [hout]
        exact .mutBorrow rfl
          (Subtype.endTransport hsub (hctx.kill _) hc hp)
          (ih hctx hcurrent hc (by
            simp only [Value.mutBorrow.sizeOf_spec] at hsize
            omega))
    | mutBorrowEndable hv hsub =>
        subst hv
        obtain ⟨out_p, out_c, hout, hp, hc⟩ :=
          Value.EndLifetimes.mutBorrow_inv (out := τ') hend
        rw [hout]
        exact .mutBorrowEndable rfl
          (Subtype.endTransport hsub hctx hc hp)
    | shrBorrow hv =>
        subst hv
        obtain ⟨out, hout, hinner⟩ :=
          Value.EndLifetimes.shrBorrow_inv (out := τ') hend
        rw [hout]
        exact .shrBorrow rfl
    | mutLoan hv hinner hallow =>
        subst hv
        obtain ⟨out, hout, houtInner⟩ :=
          Value.EndLifetimes.mutLoan_inv (out := τ') hend
        rw [hout]
        exact .mutLoan rfl
          (ih hctx hinner houtInner (by
            simp only [Value.mutLoan.sizeOf_spec] at hsize
            omega))
          (hallow.imp_right hctx.lftDead)
    | shrLoan hv hinner hallow =>
        subst hv
        obtain ⟨out, hout, houtInner⟩ :=
          Value.EndLifetimes.shrLoan_inv (out := τ') hend
        rw [hout]
        exact .shrLoan rfl
          (ih hctx hinner houtInner (by
            simp only [Value.shrLoan.sizeOf_spec] at hsize
            omega))
          (hallow.imp_right hctx.lftDead)
    | bot hv =>
        subst hv
        cases hend with
        | bot hsource hout =>
          injection hsource
          subst_vars
          exact .bot rfl
        | lit hsource _ => cases hsource
        | var hsource _ => cases hsource
        | tuple hsource _ _ _ => cases hsource
        | mutBorrowDead hsource _ _ _ _ => cases hsource
        | mutBorrowLive hsource _ _ _ _ => cases hsource
        | shrBorrowDead hsource _ _ _ => cases hsource
        | shrBorrowLive hsource _ _ _ => cases hsource
        | mutLoanDead hsource _ _ _ => cases hsource
        | mutLoanLive hsource _ _ _ => cases hsource
        | shrLoanDead hsource _ _ _ => cases hsource
        | shrLoanLive hsource _ _ _ => cases hsource
        | box hsource _ _ => cases hsource
        | adt hsource _ _ _ => cases hsource
        | cons hsource _ _ _ _ _ => cases hsource
    | adt hv hforget hCinside hvars =>
        rename_i T C αs τs
        subst hv
        obtain ⟨τe, hout, hlen, hends⟩ :=
          Value.EndLifetimes.adt_inv (out := τ') hend
        subst hout
        refine .adt rfl hforget hCinside (fun j hj i_j hC => ?_)
        have hj₀ : j < τs.length := by omega
        refine ih hctx (hvars j hj₀ i_j hC)
          (hends j hj₀) ?_
        have hleft := Values.getElem_sizeOf_lt τs j hj₀
        simp only [Value.adt.sizeOf_spec] at hsize
        omega
    | cons hv hforget hfields =>
        rename_i T nc C αs τs υs
        subst hv
        obtain ⟨τe, υe, hout, hlenτ, hlenυ, hendτ, hendυ⟩ :=
          Value.EndLifetimes.cons_inv (out := τ') hend
        subst hout
        refine .cons rfl hforget (fun k hk => ?_)
        have hk₀ : k < υs.length := by omega
        refine ih hctx (hfields k hk₀)
          (hendυ k hk₀) ?_
        have hleft := Values.getElem_sizeOf_lt υs k hk₀
        simp only [Value.cons.sizeOf_spec] at hsize
        omega
theorem Subtype.endLifetimesCtx {D : DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Alpha : Finset Lifetime}
    (hctx : EndCtx Γ Γ' Alpha)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Subtype D Δ Γ τ₀ τ₁)
    (h₀ : τ₀.EndLifetimes D Alpha τ'₀)
    (h₁ : τ₁.EndLifetimes D Alpha τ'₁) :
    Subtype D Δ Γ' τ'₀ τ'₁ :=
  h.endTransport hctx h₀ h₁
theorem Forgettable.endLifetimesCtx {D : DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Alpha : Finset Lifetime}
    (hctx : EndCtx Γ Γ' Alpha)
    {inside : Bool} {τ τ' : Value}
    (h : Forgettable D Δ Γ inside τ)
    (hend : τ.EndLifetimes D Alpha τ') :
    Forgettable D Δ Γ' inside τ' :=
  endForget (sizeOf τ + 1) hctx h hend (by omega)
theorem Subtype.endLifetimes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hgroup : IsEndableLftGroup Γ Alpha)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Subtype D Δ Γ τ₀ τ₁)
    (h₀ : τ₀.EndLifetimes D Alpha τ'₀)
    (h₁ : τ₁.EndLifetimes D Alpha τ'₁) :
    Subtype D Δ (Γ.killSet Alpha) τ'₀ τ'₁ :=
  h.endLifetimesCtx (EndCtx.of_group hgroup) h₀ h₁

theorem SharedSubtype.endLifetimes_killSet {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hgroup : IsEndableLftGroup Γ Alpha)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : SharedSubtype D Δ Γ τ₀ τ₁)
    (h₀ : τ₀.EndLifetimes D Alpha τ'₀)
    (h₁ : τ₁.EndLifetimes D Alpha τ'₁) :
    SharedSubtype D Δ (Γ.killSet Alpha) τ'₀ τ'₁ :=
  h.endLifetimes (EndCtx.of_group hgroup) h₀ h₁

theorem Forgettable.endLifetimes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime}
    (hgroup : IsEndableLftGroup Γ Alpha)
    {inside : Bool} {τ τ' : Value}
    (h : Forgettable D Δ Γ inside τ)
    (hend : τ.EndLifetimes D Alpha τ') :
    Forgettable D Δ (Γ.killSet Alpha) inside τ' :=
  h.endLifetimesCtx (EndCtx.of_group hgroup) hend

theorem Forgettable.endLifetimes_top {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime}
    (hgroup : IsEndableLftGroup Γ Alpha)
    {τ τ' : Value} (h : Forgettable D Δ Γ false τ)
    (hend : τ.EndLifetimes D Alpha τ') :
    Forgettable D Δ (Γ.killSet Alpha) false τ' :=
  h.endLifetimes hgroup hend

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

private theorem Value.endLifetimes_strongEnd_shared {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {τ τ_e τ_s : Value}
    (hend : τ.EndLifetimes D Alpha τ_e)
    (hstrong : τ.StrongEndLifetimes D Alpha τ_s)
    (polarity : EndingPolarity)
    (hvalueWf : τ.WellFormed D) :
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
      | _ => simp_all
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
      | _ => simp_all
  | tuple hτ hτs hlenStrong hstrongs ih =>
      rename_i τs ss
      subst hτ
      subst hτs
      simp only [Value.WellFormed] at hvalueWf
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
      | _ => simp_all
  | box hτ hτs hstrong ih =>
      subst hτ
      subst hτs
      simp only [Value.WellFormed] at hvalueWf
      cases hend with
      | box hsource hout hended =>
        injection hsource
        subst_vars
        cases polarity
        · exact .box rfl rfl (ih hended .positive hvalueWf)
        · exact .box rfl rfl (ih hended .negative hvalueWf)
      | _ => simp_all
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
        exact Compat.ofShape
          (hcompat.toShape.trans hend'.shape.symm)
      cases polarity
      · exact .bot rfl rfl hcompat'.symm
      · exact .mutBorrowDeadRight rfl LftDead.empty
          (Compat.bot rfl hcompat')
  | mutBorrowLive hτ hτs hnone hmem hstrongp hstrongc ihp ihc =>
      rename_i τ_p τ_c τ'_p τ'_c α
      subst hτ
      subst hτs
      simp only [Value.WellFormed] at hvalueWf
      obtain ⟨τ_ep, τ_ec, hout, hp, hc⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      have hpcompat : Compat D τ_ep τ'_p :=
        Compat.ofShape (hp.shape.trans hstrongp.shape.symm)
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
        Compat.ofShape
          (hcompat.toShape.trans hend'.shape.symm)
      cases polarity
      · exact .bot rfl rfl hcompat'.symm
      · exact .shrBorrowDeadRight rfl LftDead.empty
          (Compat.bot rfl hcompat')
  | shrBorrowLive hτ hτs hnone hmem hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed] at hvalueWf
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
      simp only [Value.WellFormed] at hvalueWf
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
      simp only [Value.WellFormed] at hvalueWf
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
      simp only [Value.WellFormed] at hvalueWf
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
      simp only [Value.WellFormed] at hvalueWf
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
        · refine SharedSubtype.bot rfl rfl (Compat.ofShape ?_)
          simpa only [Value.shape] using hce.toShape.symm.trans hcs.toShape
        · refine SharedSubtype.bot rfl rfl (Compat.ofShape ?_)
          simpa only [Value.shape] using hcs.toShape.symm.trans hce.toShape
      | _ => simp_all
  | adt hτ hτs hlenStrong hstrongs ih =>
      rename_i T αs τs ss
      subst hτ
      subst hτs
      simp only [Value.WellFormed] at hvalueWf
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
      have hargWf : ∀ j (hj : j < τs.length), τs[j].WellFormed D :=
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
      simp only [Value.WellFormed] at hvalueWf
      obtain ⟨⟨hlookup, hlenαd, hlenτd⟩, hargsWf, hfieldsWf⟩ := hvalueWf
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
      have hargWf : ∀ j (hj : j < τs.length), τs[j].WellFormed D :=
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
private theorem Value.endLifetimes_strongEnd {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hwf : Γ.WellFormed)
    (hgroup : IsEndableLftGroup Γ Alpha)
    {τ τ_e τ_s : Value}
    (hend : τ.EndLifetimes D Alpha τ_e)
    (hstrong : τ.StrongEndLifetimes D Alpha τ_s)
    (polarity : EndingPolarity)
    (hvalueWf : τ.WellFormed D)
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
      | _ => simp_all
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
      | _ => simp_all
  | tuple hτ hτs hlenStrong hstrongs ih =>
      rename_i τs ss
      subst hτ
      subst hτs
      simp only [Value.WellFormed, Value.StrongEndable] at hvalueWf hendable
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
                (hendable _ (List.getElem_mem (by omega))))
        · exact .tuple rfl rfl
            (hlenStrong.symm.trans hlenEnd)
            (fun i hi =>
              ih i (by grind) (hends i (by grind)) .negative
                (Values.WellFormed.get hvalueWf _ (by omega))
                (hendable _ (List.getElem_mem (by omega))))
      | _ => simp_all
  | box hτ hτs hstrong ih =>
      subst hτ
      subst hτs
      simp only [Value.WellFormed, Value.StrongEndable] at hvalueWf hendable
      cases hend with
      | box hsource hout hended =>
        injection hsource
        subst_vars
        cases polarity
        · exact .box rfl rfl
            (ih hended .positive hvalueWf hendable)
        · exact .box rfl rfl
            (ih hended .negative hvalueWf hendable)
      | _ => simp_all
  | mutBorrowDead hτ hτs hdead hcompat =>
      rename_i τ_p τ_c τ_b α
      subst hτ
      subst hτs
      simp only [Value.WellFormed] at hvalueWf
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
        Compat.ofShape
          (hcompat.toShape.trans hend'.shape.symm)
      cases polarity
      · have hsub := hendable
        simp only [EndingPolarity.toBool, Value.StrongEndable,
          hdead, ↓reduceIte] at hsub
        have hsubKilled :
            Subtype D Δ (Γ.killSet Alpha) τ_c τ_p := by
          have hsub' := hsub.killSet_mono Alpha
          rw [LftCtx.kill_killSet_eq hdead] at hsub'
          exact hsub'
        have hsubEnded :
            Subtype D Δ (Γ.endLifetimes Alpha) τ_ec τ_ep :=
          hsubKilled.endLifetimesCtx
            (EndCtx.of_group_endLifetimes hwf hgroup) hc hp
        have hforget' :
            Forgettable D Δ (Γ.endLifetimes Alpha) false
              (.mutBorrow none τ_ep τ_ec) :=
          .mutBorrowEndable rfl hsubEnded
        apply Subtype.bot rfl rfl
        · exact hforget'
        · exact hcompat'
      · have hpc : Compat D τ_ep τ_ec :=
          hvalueWf.1.endLifetimes hp hc
        exact .mutBorrowDeadRight rfl LftDead.empty
          (.bot rfl) hpc (Compat.bot rfl hcompat')
  | mutBorrowLive hτ hτs hnone hmem hstrongp hstrongc ihp ihc =>
      rename_i τ_p τ_c τ'_p τ'_c α
      subst hτ
      subst hτs
      simp only [Value.WellFormed] at hvalueWf
      have hnotPending :
          ¬ (α = none ∨ LftMem α Alpha) :=
        fun h => h.elim hnone hmem
      simp only [Value.StrongEndable, hnotPending, ↓reduceIte,
        EndingPolarity.toBool] at hendable
      obtain ⟨τ_ep, τ_ec, hout, hp, hc⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .mutBorrow rfl rfl (LftLe.refl rfl)
          (ihp hp .negative hvalueWf.2.1 hendable.1)
          (ihc hc .positive hvalueWf.2.2 hendable.2)
      · exact .mutBorrow rfl rfl (LftLe.refl rfl)
          (ihp hp .positive hvalueWf.2.1 hendable.1)
          (ihc hc .negative hvalueWf.2.2 hendable.2)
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
        Compat.ofShape
          (hcompat.toShape.trans hend'.shape.symm)
      cases polarity
      · exact .bot rfl rfl (.shrBorrow rfl) hcompat'
      · exact .shrBorrowDeadRight rfl LftDead.empty
          (.bot rfl) (Compat.bot rfl hcompat')
  | shrBorrowLive hτ hτs hnone hmem hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed] at hvalueWf
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .shrBorrow rfl rfl (LftLe.refl rfl)
          (Value.endLifetimes_strongEnd_shared hi hstrong .positive hvalueWf)
      · exact .shrBorrow rfl rfl (LftLe.refl rfl)
          (Value.endLifetimes_strongEnd_shared hi hstrong .negative hvalueWf)
  | mutLoanDead hτ hτs hdead hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed, Value.StrongEndable] at hvalueWf hendable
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
          (ih hi .positive hvalueWf hendable)
      · exact .mutLoanSame rfl rfl
          (ih hi .negative hvalueWf hendable)
  | mutLoanLive hτ hτs hnone hmem hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed, Value.StrongEndable] at hvalueWf hendable
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .mutLoan rfl rfl (LftLe.refl rfl)
          (ih hi .positive hvalueWf hendable)
      · exact .mutLoan rfl rfl (LftLe.refl rfl)
          (ih hi .negative hvalueWf hendable)
  | shrLoanDead hτ hτs hdead hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed, Value.StrongEndable] at hvalueWf hendable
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
          (ih hi .positive hvalueWf hendable)
      · exact .shrLoanRight rfl rfl
          (ih hi .negative hvalueWf hendable)
  | shrLoanLive hτ hτs hnone hmem hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed, Value.StrongEndable] at hvalueWf hendable
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .shrLoan rfl rfl (LftLe.refl rfl)
          (ih hi .positive hvalueWf hendable)
      · exact .shrLoan rfl rfl (LftLe.refl rfl)
          (ih hi .negative hvalueWf hendable)
  | bot hτ hτs hcs =>
      subst hτ
      subst hτs
      cases hend with
      | bot hsource hout hce =>
        injection hsource with hsource
        subst hsource
        subst hout
        cases polarity
        · refine Subtype.bot rfl rfl (Forgettable.bot rfl) (Compat.ofShape ?_)
          simpa only [Value.shape] using hcs.toShape.symm.trans hce.toShape
        · refine Subtype.bot rfl rfl (Forgettable.bot rfl) (Compat.ofShape ?_)
          simpa only [Value.shape] using hce.toShape.symm.trans hcs.toShape
      | _ => simp_all
  | adt hτ hτs hlenStrong hstrongs ih =>
      rename_i T αs τs ss
      subst hτ
      subst hτs
      simp only [Value.WellFormed, Value.StrongEndable] at hvalueWf hendable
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
      have hargWf : ∀ j (hj : j < τs.length), τs[j].WellFormed D :=
        fun j hj => hargsWf _ (List.getElem_mem hj)
      cases polarity
      · refine .adt rfl rfl (by omega) (fun i hi => hlft _ i hi)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
        have hp := hpol j hj₀
        generalize hv : (D.lookup T).tyVarVariance j = p at hp ⊢
        cases p with
        | covariant =>
            exact .covariant (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀)
              (hp true (by simp [Variance.PolarityOk, EndingPolarity.toBool])))
        | contravariant =>
            exact .contravariant
              (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀)
                (hp false (by
                  simp [Variance.PolarityOk, EndingPolarity.toBool])))
        | invariant =>
            exact .invariant
              (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀)
                (hp true (by simp [Variance.PolarityOk])))
              (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀)
                (hp false (by simp [Variance.PolarityOk])))
      · refine .adt rfl rfl (by omega) (fun i hi => hlft _ i hi)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
        have hp := hpol j hj₀
        generalize hv : (D.lookup T).tyVarVariance j = p at hp ⊢
        cases p with
        | covariant =>
            exact .covariant (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀)
              (hp false (by simp [Variance.PolarityOk, EndingPolarity.toBool])))
        | contravariant =>
            exact .contravariant
              (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀)
                (hp true (by
                  simp [Variance.PolarityOk, EndingPolarity.toBool])))
        | invariant =>
            exact .invariant
              (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀)
                (hp false (by simp [Variance.PolarityOk])))
              (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀)
                (hp true (by simp [Variance.PolarityOk])))
  | cons hτ hτs hlenτStrong hstrongτ hlenυStrong hstrongυ ihτ ihυ =>
      rename_i T n αs τs ss υs υss
      subst hτ
      subst hτs
      simp only [Value.WellFormed, Value.StrongEndable] at hvalueWf hendable
      obtain ⟨⟨hlookup, hlenαd, hlenτd⟩, hargsWf, hfieldsWf⟩ := hvalueWf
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
      have hargWf : ∀ j (hj : j < τs.length), τs[j].WellFormed D :=
        fun j hj => hargsWf _ (List.getElem_mem hj)
      cases polarity
      · refine .cons rfl rfl ?_ (by omega) (fun k hk =>
          ihυ k (by omega) (hendsυ k (by omega)) .positive
            (hfieldsWf _ (List.getElem_mem (by omega)))
            (hfieldsEndable _ (List.getElem_mem (by omega))))
        refine .adt rfl rfl (by omega) (fun i hi => hlft _ i hi)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
        have hp := hpol j hj₀
        generalize hv : (D.lookup T).tyVarVariance j = p at hp ⊢
        cases p with
        | covariant =>
            exact .covariant (ihτ j hj₀ (hendsτ j hj₀) .positive (hargWf j hj₀)
              (hp true (by simp [Variance.PolarityOk, EndingPolarity.toBool])))
        | contravariant =>
            exact .contravariant
              (ihτ j hj₀ (hendsτ j hj₀) .negative (hargWf j hj₀)
                (hp false (by
                  simp [Variance.PolarityOk, EndingPolarity.toBool])))
        | invariant =>
            exact .invariant
              (ihτ j hj₀ (hendsτ j hj₀) .positive (hargWf j hj₀)
                (hp true (by simp [Variance.PolarityOk])))
              (ihτ j hj₀ (hendsτ j hj₀) .negative (hargWf j hj₀)
                (hp false (by simp [Variance.PolarityOk])))
      · refine .cons rfl rfl ?_ (by omega) (fun k hk =>
          ihυ k (by omega) (hendsυ k (by omega)) .negative
            (hfieldsWf _ (List.getElem_mem (by omega)))
            (hfieldsEndable _ (List.getElem_mem (by omega))))
        refine .adt rfl rfl (by omega) (fun i hi => hlft _ i hi)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
        have hp := hpol j hj₀
        generalize hv : (D.lookup T).tyVarVariance j = p at hp ⊢
        cases p with
        | covariant =>
            exact .covariant (ihτ j hj₀ (hendsτ j hj₀) .negative (hargWf j hj₀)
              (hp false (by simp [Variance.PolarityOk, EndingPolarity.toBool])))
        | contravariant =>
            exact .contravariant
              (ihτ j hj₀ (hendsτ j hj₀) .positive (hargWf j hj₀)
                (hp true (by
                  simp [Variance.PolarityOk, EndingPolarity.toBool])))
        | invariant =>
            exact .invariant
              (ihτ j hj₀ (hendsτ j hj₀) .negative (hargWf j hj₀)
                (hp false (by simp [Variance.PolarityOk])))
              (ihτ j hj₀ (hendsτ j hj₀) .positive (hargWf j hj₀)
                (hp true (by simp [Variance.PolarityOk])))
theorem Env.regularEndingBelowStrongEnding {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω Ω' Ω'' : Env}
    (hwf : Γ.WellFormed)
    (hgroup : IsEndableLftGroup Γ Alpha)
    (hΩwf : Ω.WellFormed D)
    (hendable : Ω.StrongEndable D Δ Γ Alpha)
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
    (fun p => p.2.WellFormed D) at hΩwf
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
          simp only [List.forall_cons] at hΩwf hendable
          exact .cons
            ⟨hhead.1.symm.trans hstrongHead.1,
              Value.endLifetimes_strongEnd hwf hgroup
                hhead.2 hstrongHead.2 .positive
                hΩwf.1 hendable.1⟩
            (ih _ hstrongTail hendable.2 hΩwf.2)

end BorrowCheck.BC
