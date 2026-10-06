module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.RuntimePreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.AccessPullback

@[expose] public section

namespace BorrowCheck.BC

/-- Heads whose constructor information is observable by immutable access. -/
def Value.ObservationHead : Value → Prop
  | .box _ | .tuple _ | .adt _ _ _ | .cons _ _ _ _
  | .mutBorrow (some _) _ _ | .shrBorrow (some _) _ => True
  | _ => False

theorem SharedSubtype.observed_head
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (ho : target.ObservationHead)
    (hl : target.AllValidLifetimes Γ) (h : SharedSubtype D Δ Γ source target) :
    LLBCA.sharedAdtHead Γ source = true ∨
      ∃ kind α vs, accessFields kind Γ source = some (α, vs) := by
  classical
  let observed (v : Value) : Prop :=
    LLBCA.sharedAdtHead Γ v = true ∨
      ∃ kind α vs, accessFields kind Γ v = some (α, vs)
  have ht : observed target := by
    cases target with
    | adt T αs τs | cons T n τs fields => exact Or.inl rfl
    | box τ => exact Or.inr ⟨0, none, [τ], by simp only [accessFields, ↓reduceIte]⟩
    | tuple τs => exact Or.inr ⟨1, none, τs, by simp only [accessFields, ↓reduceIte]⟩
    | mutBorrow α p τ =>
        cases α with
        | none => cases ho
        | some α =>
            have hd : ¬ LftDead Γ (some α) := fun hd => hd.not_live hl.1
            exact Or.inr ⟨2, some α, [τ], by simp only [accessFields, ↓reduceIte, if_neg hd]⟩
    | shrBorrow α τ =>
        cases α with
        | none => cases ho
        | some α =>
            have hd : ¬ LftDead Γ (some α) := fun hd => hd.not_live hl.1
            exact Or.inr ⟨3, some α, [τ], by simp only [accessFields, ↓reduceIte, if_neg hd]⟩
    | lit | var | mutLoan | shrLoan | bot | resLoan | resBorrow | symbolic | ifThenElse => cases ho
  rcases ht with ht | ⟨kind, β, bs, ht⟩
  · exact Or.inl (LLBCA.sharedAdtHead_back h ht)
  · obtain ⟨α, as, ha, _, _⟩ := h.preserves_accessFields kind β bs ht
    exact Or.inr ⟨kind, α, as, ha⟩

/-- An actual image below a live observable head cannot be a dead borrow or
    bottom. A mutable loan can occur only with a dead lifetime. -/
theorem SharedSubtype.observation_source
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (ho : target.ObservationHead)
    (hl : target.AllValidLifetimes Γ) (h : SharedSubtype D Δ Γ source target) :
    match source with
    | .mutLoan α σ => LftDead Γ α ∧ SharedSubtype D Δ Γ σ target
    | .mutBorrow α _ _ | .shrBorrow α _ => ¬ LftDead Γ α
    | .bot _ => False
    | _ => True := by
  classical
  have hv := h.observed_head ho hl
  cases source with
  | mutLoan α σ =>
      have hd : LftDead Γ α := by
        by_contra hn
        rcases hv with hv | ⟨kind, β, bs, hv⟩
        · simp only [LLBCA.sharedAdtHead, decide_eq_false hn, Bool.false_and,
            Bool.false_eq_true] at hv
        · simp only [accessFields, if_neg hn, reduceCtorEq] at hv
      exact ⟨hd, .transRule (.mutLoanRight rfl rfl (.refl rfl)) h⟩
  | mutBorrow α p τ =>
      intro hd
      rcases hv with hv | ⟨kind, β, bs, hv⟩
      · cases hv
      · simp only [accessFields, if_pos hd, ite_self, reduceCtorEq] at hv
  | shrBorrow α τ =>
      intro hd
      rcases hv with hv | ⟨kind, β, bs, hv⟩
      · cases hv
      · simp only [accessFields, if_pos hd, ite_self, reduceCtorEq] at hv
  | bot τ =>
      rcases hv with hv | ⟨kind, β, bs, hv⟩
      · cases hv
      · cases hv
  | lit | var | box | tuple | adt | cons | shrLoan | resLoan | resBorrow | symbolic | ifThenElse => trivial

/-- Recover structural image components at matching heads. Live target
    lifetimes exclude the dead-right rules for nonempty borrow views. -/
theorem SharedSubtype.structural_components
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (hD : D.WellFormed) (hw : source.WellFormed D Δ)
    (hl : target.AllValidLifetimes Γ)
    (h : SharedSubtype D Δ Γ source target) :
    match source, target with
    | .box σ, .box τ => SharedSubtype D Δ Γ σ τ
    | .mutBorrow α p σ, .mutBorrow (some β) q τ =>
        LftGe Γ α (some β) ∧ Compat D p q ∧ SharedSubtype D Δ Γ σ τ
    | .shrBorrow α σ, .shrBorrow (some β) τ =>
        LftGe Γ α (some β) ∧ SharedSubtype D Δ Γ σ τ
    | .tuple vs, .tuple ws =>
        ∃ hlen : vs.length = ws.length,
          ∀ i (hi : i < vs.length), SharedSubtype D Δ Γ vs[i] ws[i]
    | .cons T n τs vs, .cons U m σs ws =>
        U = T ∧ m = n ∧
          ∃ hlenτ : τs.length = σs.length,
          (∀ j (hj : j < τs.length), Compat D τs[j] σs[j]) ∧
          ∃ hlen : vs.length = ws.length,
            ∀ i (hi : i < vs.length), SharedSubtype D Δ Γ vs[i] ws[i]
    | _, _ => True := by
  classical
  split
  case h_1 σ τ hw hl h =>
      obtain ⟨α, as, ha, _, hs⟩ := h.preserves_accessFields 0 none [τ] rfl
      simp only [accessFields, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ha
      rcases ha with ⟨rfl, rfl⟩
      exact hs.get (i := 0) (by simp) (by simp)
  case h_2 α p σ β q τ hw hl h =>
      have hdβ : ¬ LftDead Γ (some β) := fun hd => hd.not_live hl.1
      have hdα := h.observation_source (by trivial) hl
      obtain ⟨γ, as, ha, hge, hs⟩ := h.preserves_accessFields 2 (some β) [τ]
        (by simp only [accessFields, ↓reduceIte, if_neg hdβ])
      simp only [accessFields, ↓reduceIte, if_neg hdα, Option.some.injEq,
        Prod.mk.injEq] at ha
      rcases ha with ⟨rfl, rfl⟩
      have hw' := (h.wellFormed_iff hD).mp hw
      have hshape := h.toShape
      simp only [Value.shape, Shape.mutBorrow.injEq] at hshape
      exact ⟨hge, Compat.ofShape (Value.WellFormed.mutBorrow_iff.mp hw).2.1
        (Value.WellFormed.mutBorrow_iff.mp hw').2.1 hshape.1,
        hs.get (i := 0) (by simp) (by simp)⟩
  case h_3 α σ β τ hw hl h =>
      have hdβ : ¬ LftDead Γ (some β) := fun hd => hd.not_live hl.1
      have hdα := h.observation_source (by trivial) hl
      obtain ⟨γ, as, ha, hge, hs⟩ := h.preserves_accessFields 3 (some β) [τ]
        (by simp only [accessFields, ↓reduceIte, if_neg hdβ])
      simp only [accessFields, ↓reduceIte, if_neg hdα, Option.some.injEq,
        Prod.mk.injEq] at ha
      rcases ha with ⟨rfl, rfl⟩
      exact ⟨hge, hs.get (i := 0) (by simp) (by simp)⟩
  case h_4 vs ws hw hl h =>
      obtain ⟨α, as, ha, _, hs⟩ := h.preserves_accessFields 1 none ws rfl
      simp only [accessFields, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ha
      rcases ha with ⟨rfl, rfl⟩
      exact ⟨hs.length_eq, fun i hi => hs.get hi (by simpa only [hs.length_eq] using hi)⟩
  case h_5 T n τs vs U m σs ws hw hl h =>
      obtain ⟨hT, hn, hargs, hfields⟩ := h.cons_components hD hw
      exact ⟨hT.symm, hn.symm, hargs.length_eq,
        fun j hj => hargs.get hj (by simpa only [hargs.length_eq] using hj),
        hfields.length_eq,
        fun i hi => hfields.get hi (by simpa only [hfields.length_eq] using hi)⟩
  case h_6 => trivial

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- Opaque ended values and live ordinary loans cannot have an image below
    a live observable head, even if they admit other shared observations. -/
theorem Value.no_opaque_observation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {v : Value} {τ : BC.Value}
    (hw : v.WellFormed D Δ Γ Α allow) (hv : v.AllValidLifetimes Γ)
    (ho : τ.ObservationHead) (hl : τ.AllValidLifetimes Γ)
    (hs : BC.SharedSubtype D Δ.toBC Γ v.toBC τ) :
    match v with
    | .mutLoan .. | .virtualMutLoan .. | .cyclicMutBorrow ..
      | .deadMutBorrow .. | .deadShrBorrow .. | .bot ..
      | .resLoan .. | .resBorrow .. | .cyclicResLoan .. => False
    | _ => True := by
  cases v with
  | ifThenElse => trivial
  | activatedResLoan | activatedResBorrow | cyclicResBorrow => trivial
  | resLoan res ℓ a₀ α p current vis b₀ β f ts =>
      cases res with
      | false =>
          cases vis with
          | false => exact ((hw.2.2.2.2.2.2.2.2.1 rfl).leDead hw.2.1).not_live hv.2.2.1
          | true =>
              simp only [Value.toBC] at hs
              exact ((hs.observation_source ho hl).1.leDead hw.2.1).not_live hv.2.2.1
      | true =>
          simp only [Value.toBC] at hs
          have hh := hs.observed_head ho hl
          have hd : ¬ BC.LftDead Γ β := fun hd => (hd.leDead hw.2.1).not_live hv.2.2.1
          rcases hh with hh | ⟨kind, a, values, hh⟩
          · simp only [sharedAdtHead, decide_eq_false hd, Bool.false_and, Bool.false_eq_true] at hh
          · simp only [BC.accessFields, if_neg hd, reduceCtorEq] at hh
  | resBorrow res_b ℓ a₀ α p ts b₀ β f =>
      cases res_b with
      | false => exact (hw.2.2.2.1 rfl).not_live hv.2.1
      | true =>
          simp only [Value.toBC] at hs
          have hh := SharedReservedRoot.resBorrow
            (current := BC.Value.tuple []) (fun hd => hd.not_live hv.2.1) hs
          cases τ with
          | mutBorrow α p c | shrBorrow α c =>
              cases α with
              | none => cases ho
              | some a => exact hh.not_live hl.1
          | box | tuple | adt | cons => exact hh
          | lit | var | mutLoan | shrLoan | bot | resLoan | resBorrow | symbolic | ifThenElse => cases ho
  | cyclicResLoan vis ℓ Α_c b₀ β f ts current =>
      cases vis with
      | false => exact (hw.2.1 rfl).not_live hv.2.1
      | true =>
          simp only [Value.toBC] at hs
          exact (hs.observation_source ho hl).1.not_live hv.2.1
  | lit l | var x c | tuple cs | box c | mutBorrow ℓ α₀ α p c
  | shrBorrow ℓ α₀ τ₀ α τ | cyclicMutLoan vis ℓ Α_c α τ_f τs
  | fakeMutLoan α c | shrLoan vis ℓ α c | adt T n cons αs τs cs => trivial
  | mutLoan vis ℓ α₀ α τ_f τs =>
      cases vis with
      | false => exact (hw.2.1 rfl).not_live hv.2.1
      | true =>
          simp only [Value.toBC] at hs
          exact (hs.observation_source ho hl).1.not_live hv.2.1
  | virtualMutLoan α₀ α c τ_f τs =>
      simp only [Value.toBC] at hs
      exact (hs.observation_source ho hl).1.not_live hv.2.1
  | cyclicMutBorrow ℓ Α_c α p c inner =>
      simp only [Value.toBC] at hs
      exact (hs.observation_source ho hl) hw.2.1
  | deadMutBorrow α p c inner =>
      cases inner with
      | none =>
          simp only [Value.toBC] at hs
          exact (hs.observation_source ho hl) hw.2.1
      | some child =>
          simp only [Value.toBC] at hs
          exact (hs.observation_source ho hl) hw.2.1
  | deadShrBorrow α τ inner =>
      cases inner with
      | none =>
          simp only [Value.toBC] at hs
          exact (hs.observation_source ho hl) hw.1
      | some child =>
          simp only [Value.toBC] at hs
          exact (hs.observation_source ho hl) hw.1
  | bot inner τ =>
      simp only [Value.toBC] at hs
      exact hs.observation_source ho hl

/-- Under an OLD observable image bound, only shared loans and dead fake
    mutable loans are physical transparent cases. Their snapshot parents can
    be rebuilt from any reflected child observation. -/
theorem Value.preparationChild_image
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : SnapTable}
    {v child : Value} {e : PathElem} {τ : BC.Value}
    (hD : D.WellFormed)
    (hw : v.WellFormed D Δ Γ Α allow) (hv : v.AllValidLifetimes Γ)
    (ho : τ.ObservationHead) (hl : τ.AllValidLifetimes Γ)
    (hr : v.preparationChild = some (e, child))
    (hs : BC.SharedSubtype D Δ.toBC Γ v.toBC τ) :
    BC.SharedSubtype D Δ.toBC Γ child.toBC τ ∧
      (∀ η, BC.SharedSubtype D Δ.toBC Γ
          (child.cyclicSnapshot bases true (Value.alphaAt bases.ctx Α v [e])).toBC η →
        BC.SharedSubtype D Δ.toBC Γ (v.cyclicSnapshot bases true Α).toBC η) := by
  unfold Value.preparationChild at hr
  split at hr
  case h_1 =>
      cases hr
      rename_i vis ℓ α
      have hcw := hw.2
      cases vis with
      | false =>
          refine ⟨?_, ?_⟩
          · simpa only [Value.toBC] using hs
          · intro η hη
            simpa only [Value.cyclicSnapshot, Value.toBC, Value.alphaAt] using hη
      | true =>
          have hi : BC.SharedSubtype D Δ.toBC Γ child.toBC (.shrLoan α child.toBC) :=
            .shrLoanRight rfl rfl (.refl rfl)
          have hc := BC.SharedSubtype.trans hD hcw.toBC hi
            (by simpa only [Value.toBC] using hs)
          refine ⟨hc, ?_⟩
          intro η hη
          simp only [Value.alphaAt, ↓reduceIte] at hη
          simp only [Value.cyclicSnapshot, Value.toBC, ↓reduceIte]
          exact .shrLoanLeft rfl rfl hη
  case h_2 =>
      cases hr
      simp only [Value.toBC] at hs
      obtain ⟨hd, hc⟩ := hs.observation_source ho hl
      refine ⟨hc, ?_⟩
      intro η hη
      simp only [Value.cyclicSnapshot, Value.toBC]
      exact .mutLoanDeadLeft rfl rfl hd hη
  case h_3 =>
      cases hr
      simp only [Value.toBC] at hs
      obtain ⟨hd, hc⟩ := hs.observation_source ho hl
      exact (hd.not_live hv.2.1).elim
  case h_4 =>
      cases hr
      simp only [Value.toBC] at hs
      exact ((hs.observation_source ho hl) hw.2.1).elim
  case h_5 =>
      cases hr
      simp only [Value.toBC] at hs
      exact ((hs.observation_source ho hl) hw.1).elim
  case h_6 =>
      cases hr
      simp only [Value.toBC] at hs
      exact (hs.observation_source ho hl).elim
  case h_7 => cases hr

end BorrowCheck.LLBCA

end
