module

public import BorrowCheck.LLBCA.Proofs.Typing.StrictIslands
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC
public import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward
public import BorrowCheck.Tactics.Termination
public import BorrowCheck.BC.Proofs.Basic
public import BorrowCheck.LLBCA.Proofs.Typing.VariantsTransport

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem forget_image {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside ad₀ ad₁ : Bool} {v w : Value}
    (hD : D.WellFormed) (hw₀ : v.WellFormed D Δ Γ Α ad₀)
    (hw₁ : w.WellFormed D Δ Γ Α ad₁) {Γv : BC.LftCtx} (hval : w.AllValidLifetimes Γv)
    (he : w.toBC = v.toBC) (hf : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ Γ Α inside w :=
  transportForgettableBackward hD hw₁ hval he (hf.toBC hw₀)

/-- `forget_image` at `inside = true`, where the index is inert, so the two
    values may be well formed at arbitrary indices. -/
private theorem forget_image_inside {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α Α₀ Α₁ : BC.LftSet} {ad₀ ad₁ : Bool} {v w : Value}
    (hD : D.WellFormed) (hw₀ : v.WellFormed D Δ Γ Α₀ ad₀)
    (hw₁ : w.WellFormed D Δ Γ Α₁ ad₁) {Γv : BC.LftCtx} (hval : w.AllValidLifetimes Γv)
    (he : w.toBC = v.toBC) (hf : Forgettable D Δ Γ Α true v) :
    Forgettable D Δ Γ Α true w :=
  (transportForgettableBackward hD hw₁ hval he
    (((hf.change_alpha_inside (Α' := Α₀)).toBC hw₀).change_alpha_inside)).change_alpha_inside

mutual
/-- Remove only strict-mode hidden empty shared wrappers. Bodies whose model
    WF is intrinsically permissive, and fixed CRL bodies, remain untouched. -/
noncomputable def Value.strictView : Value → Value
  | .tuple vs => .tuple (Values.strictView vs)
  | .mutBorrow ℓ α₀ α p₀ p v => .mutBorrow ℓ α₀ α p₀ p v.strictView
  | .virtualMutLoan α₀ α v f ts => .virtualMutLoan α₀ α v.strictView f ts
  | .fakeMutLoan α v => .fakeMutLoan α v.strictView
  | .shrLoan false _ none v => v.strictView
  | .shrLoan vis ℓ α v => .shrLoan vis ℓ α v.strictView
  | .resLoan res ℓ α₀ α p v vis β₀ β f ts =>
      .resLoan res ℓ α₀ α p v.strictView vis β₀ β f ts
  | .activatedResLoan α p c β f v => .activatedResLoan α p c β f v.strictView
  | .activatedResBorrow α p β f v => .activatedResBorrow α p β f v.strictView
  | .box v => .box v.strictView
  | .adt T n cons αs ts vs => .adt T n cons αs ts (Values.strictView vs)
  | .variants T n ts vs V => .variants T n ts (Values.strictView vs) V
  | .bot (some v) τ => .bot (some v.strictView) τ
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v) =>
      .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v.strictView)
  | .deadShrBorrow α τ₀ τ (some v) => .deadShrBorrow α τ₀ τ (some v.strictView)
  | .ifThenElse s b v τ_i_0 τ => .ifThenElse s b v.strictView τ_i_0 τ
  | v => v

noncomputable def Values.strictView : List Value → List Value
  | [] => []
  | v :: vs => v.strictView :: Values.strictView vs
end

@[simp] private theorem strictView_list_map (vs : List Value) :
    Values.strictView vs = vs.map Value.strictView := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [Values.strictView, List.map_cons, ih]

@[simp] theorem Value.strictView_toBC (v : Value) : v.strictView.toBC = v.toBC := by
  cases v with
  | ifThenElse s b v τ_i_0 τ =>
      simp only [Value.strictView, Value.toBC, Value.strictView_toBC v]
  | lit | var | mutLoan | cyclicMutLoan | cyclicMutBorrow
  | shrBorrow | resBorrow | cyclicResLoan | cyclicResBorrow | fnPtr =>
      simp only [Value.strictView]
  | deadMutBorrow α p₀ p c₀ c ov =>
      cases ov with
      | none => simp only [Value.strictView]
      | some w => simp only [Value.strictView, Value.toBC]
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none => simp only [Value.strictView]
      | some w => simp only [Value.strictView, Value.toBC]
  | mutBorrow ℓ α₀ α p₀ p c | virtualMutLoan α₀ α c f ts | fakeMutLoan α c
  | activatedResLoan α p cty β f c | activatedResBorrow α p β f c | box c =>
      simp only [Value.strictView, Value.toBC, Value.strictView_toBC c]
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      cases res with
      | false =>
          cases vis with
          | false => simp only [Value.strictView, Value.toBC]
          | true => simp only [Value.strictView, Value.toBC]
      | true => simp only [Value.strictView, Value.toBC, Value.strictView_toBC c]
  | shrLoan vis ℓ α c =>
      cases vis with
      | false =>
          cases α with
          | none => simpa only [Value.strictView, Value.toBC] using Value.strictView_toBC c
          | some a => simpa only [Value.strictView, Value.toBC] using Value.strictView_toBC c
      | true => simp only [Value.strictView, Value.toBC, Value.strictView_toBC c]
  | tuple vs =>
      simp only [Value.strictView, Value.toBC, strictView_list_map, List.map_map]
      apply congrArg BC.Ty.tuple
      apply List.map_congr_left
      intro v hv
      have hs := List.sizeOf_lt_of_mem hv
      exact Value.strictView_toBC v
  | adt T n cons αs ts vs =>
      cases cons with
      | false =>
          cases αs with
          | none => simp only [Value.strictView, Value.toBC]
          | some as => simp only [Value.strictView, Value.toBC]
      | true =>
          simp only [Value.strictView, Value.toBC, strictView_list_map, List.map_map]
          apply congrArg (BC.Ty.cons T n ts)
          apply List.map_congr_left
          intro v hv
          have hs := List.sizeOf_lt_of_mem hv
          exact Value.strictView_toBC v
  | variants T n ts vs V =>
      simp only [Value.strictView, Value.toBC, strictView_list_map, List.map_map]
      have hmap : vs.map (Value.toBC ∘ Value.strictView) = vs.map Value.toBC := by
        apply List.map_congr_left
        intro v hv
        have hs := List.sizeOf_lt_of_mem hv
        exact Value.strictView_toBC v
      rw [hmap]
  | bot ov τ =>
      cases ov with
      | none => simp only [Value.strictView]
      | some c => simp only [Value.strictView, Value.toBC]
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

private theorem Values.allLive_map {Γ : BC.LftCtx} {vs : List Value}
    (h : ∀ v ∈ vs, v.AllValidLifetimes Γ) : Values.AllValidLifetimes Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih => exact ⟨h v (by simp), ih (fun w hw => h w (List.mem_cons_of_mem v hw))⟩

theorem Value.strictView_allLive {Γ : BC.LftCtx} {v : Value}
    (h : v.AllValidLifetimes Γ) : v.strictView.AllValidLifetimes Γ := by
  cases v with
  | ifThenElse s b v τ_i_0 τ => exact ⟨Value.strictView_allLive h.1, h.2⟩
  | lit | var | mutLoan | cyclicMutLoan | cyclicMutBorrow
  | shrBorrow | resBorrow | cyclicResLoan | cyclicResBorrow | fnPtr => exact h
  | deadMutBorrow α p₀ p c₀ c ov =>
      cases ov with
      | none => exact h
      | some w =>
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
            Value.strictView_allLive h.2.2.2.2.2⟩
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none => exact h
      | some w => exact ⟨h.1, h.2.1, h.2.2.1, Value.strictView_allLive h.2.2.2⟩
  | mutBorrow =>
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Value.strictView_allLive h.2.2.2.2⟩
  | virtualMutLoan =>
      exact ⟨h.1, h.2.1, Value.strictView_allLive h.2.2.1, h.2.2.2⟩
  | fakeMutLoan => exact ⟨h.1, Value.strictView_allLive h.2⟩
  | resLoan =>
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        Value.strictView_allLive h.2.2.2.2.1, h.2.2.2.2.2⟩
  | activatedResLoan | activatedResBorrow =>
      exact ⟨h.1, h.2.1, Value.strictView_allLive h.2.2.1, h.2.2.2⟩
  | shrLoan vis ℓ α c =>
      cases vis with
      | true => exact ⟨h.1, Value.strictView_allLive h.2⟩
      | false =>
          cases α with
          | none => exact Value.strictView_allLive (v := c) h.2
          | some a => exact ⟨h.1, Value.strictView_allLive h.2⟩
  | box c => exact Value.strictView_allLive (v := c) h
  | bot ov τ =>
      cases ov with
      | none => trivial
      | some c => exact Value.strictView_allLive (v := c) h
  | tuple vs =>
      simp only [Value.strictView, Value.AllValidLifetimes, strictView_list_map]
      apply Values.allLive_map
      intro v hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      have hs := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      exact Value.strictView_allLive (Values.AllValidLifetimes.get h i hi)
  | adt T n cons αs ts vs =>
      have hi : Values.AllValidLifetimes Γ vs := by
        cases αs with
        | none => exact h
        | some as => exact h.2.2
      have ho : Values.AllValidLifetimes Γ (Values.strictView vs) := by
        rw [strictView_list_map]
        apply Values.allLive_map
        intro v hv
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hw
        have hs := List.sizeOf_lt_of_mem (List.getElem_mem hi')
        exact Value.strictView_allLive (Values.AllValidLifetimes.get hi i hi')
      cases αs with
      | none => exact ho
      | some as => exact ⟨h.1, h.2.1, ho⟩
  | variants T n ts vs V =>
      have ho : Values.AllValidLifetimes Γ (Values.strictView vs) := by
        rw [strictView_list_map]
        apply Values.allLive_map
        intro v hv
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hw
        have hs := List.sizeOf_lt_of_mem (List.getElem_mem hi')
        exact Value.strictView_allLive (Values.AllValidLifetimes.get h.1 i hi')
      exact ⟨ho, h.2⟩
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

private theorem Values.wf_map {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {vs : List Value}
    (h : ∀ v ∈ vs, v.WellFormed D Δ Γ Α ad) : Values.WellFormed D Δ Γ Α vs ad := by
  induction vs with
  | nil => trivial
  | cons v vs ih => exact ⟨h v (by simp), ih (fun w hw => h w (List.mem_cons_of_mem v hw))⟩

/-- Strictification keeps the original BC image and is a real local subtype.
    Its fixed-owner premise is derived from an original strict source, not
    added to a semantic invariant. -/
theorem Value.strictify {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {v : Value} (hD : D.WellFormed)
    (hw : v.WellFormed D Δ Γ Α true) (hl : v.AllValidLifetimes Γ)
    (hi : v.StrictIslands D Δ Γ) :
    v.strictView.WellFormed D Δ Γ Α false ∧
      ∀ Λ, Subtype D Δ Γ Α Λ v v.strictView := by
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v Α with
  | h n ih =>
      cases v with
      | ifThenElse s b v τ_i_0 τ =>
          obtain ⟨hw', hs⟩ := ih (sizeOf v) (by simp at hsize; omega) hw.1 hl.1 hi rfl
          refine ⟨⟨hw', hw.2.1, ?_, hw.2.2.2⟩, fun Λ => .ifThenElse rfl rfl (hs Λ) (.refl)⟩
          simpa only [CompatType, Value.strictView_toBC] using hw.2.2.1
      | lit | var | mutLoan | cyclicMutBorrow
      | shrBorrow | resBorrow =>
          exact ⟨hw, fun Λ => .refl rfl⟩
      | cyclicMutLoan =>
          exact ⟨⟨hw.1, CyclicCover.of_live hw.2.1 hl.2.1, hw.2.2⟩, fun Λ => .refl rfl⟩
      | cyclicResBorrow =>
          exact ⟨⟨hw.1, CyclicCover.of_live hw.2.1 hl.2.2.1, hw.2.2⟩, fun Λ => .refl rfl⟩
      | deadMutBorrow α p₀ p c₀ c ov =>
          cases ov with
          | none => exact ⟨hw, fun Λ => .refl rfl⟩
          | some w =>
              obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hf, hct, hwv⟩ := hw
              obtain ⟨hc, hs⟩ := ih (sizeOf w) (by simp at hsize; omega) (v := w) hwv
                hl.2.2.2.2.2 hi rfl
              have hf' := forget_image hD hwv hc (Value.strictView_allLive hl.2.2.2.2.2)
                w.strictView_toBC hf
              have hct' : CompatType D w.strictView (.mutBorrow α p c) := by
                simpa only [CompatType, Value.strictView_toBC] using hct
              exact ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hf', hct', hc⟩,
                fun Λ => .deadMutBorrowValue rfl rfl (BC.LftLe.refl) (.refl) (.refl)
                  (hs Λ) hf' hct'⟩
      | deadShrBorrow α τ₀ τ ov =>
          cases ov with
          | none => exact ⟨hw, fun Λ => .refl rfl⟩
          | some w =>
              obtain ⟨h₁, h₂, h₃, h₄, hf, hct, hwv⟩ := hw
              obtain ⟨hc, hs⟩ := ih (sizeOf w) (by simp at hsize; omega) (v := w) hwv
                hl.2.2.2 hi rfl
              have hf' := forget_image hD hwv hc (Value.strictView_allLive hl.2.2.2)
                w.strictView_toBC hf
              have hct' : CompatType D w.strictView (.shrBorrow α τ) := by
                simpa only [CompatType, Value.strictView_toBC] using hct
              exact ⟨⟨h₁, h₂, h₃, h₄, hf', hct', hc⟩,
                fun Λ => .deadShrBorrowValue rfl rfl (BC.LftLe.refl) (.refl)
                  (hs Λ) hf' hct'⟩
      | fnPtr f τs τ_fn τ_fn_0 =>
          exact ⟨Value.WellFormed.fnPtr_toStrict hD hw hl, fun Λ => .refl rfl⟩
      | cyclicResLoan =>
          exact ⟨⟨hw.1, hw.2.1, hw.2.2.1, hi, hw.2.2.2.2⟩, fun Λ => .refl rfl⟩
      | mutBorrow ℓ α₀ α p₀ p c =>
          obtain ⟨hc, hs⟩ := ih (sizeOf c) (by simp at hsize; omega) (v := c)
            hw.2.2.2.1 hl.2.2.2.2 hi rfl
          refine ⟨⟨hw.1, ?_, hw.2.2.1, hc, hw.2.2.2.2⟩, ?_⟩
          · simpa only [CompatType, Value.strictView_toBC] using hw.2.1
          · intro Λ
            exact .mutBorrow rfl rfl (.refl) (.refl) (hs _)
      | virtualMutLoan α₀ α c f ts =>
          obtain ⟨hc, hs⟩ := ih (sizeOf c) (by simp at hsize; omega) (v := c)
            hw.1 hl.2.2.1 hi rfl
          have hf : Forgettable D Δ Γ ∅ true c.strictView := (forget_image hD hw.1 hc
            (Value.strictView_allLive hl.2.2.1) c.strictView_toBC
            hw.2.2.2.2.1.of_empty_alpha).change_alpha_inside
          have ht : HasType D Δ (Γ.killOpt (some α₀)) Α c.strictView f := by
            simpa only [HasType, Value.strictView_toBC] using hw.2.2.1
          exact ⟨⟨hc, hw.2.1, ht, hw.2.2.2.1, hf, hw.2.2.2.2.2⟩,
            fun Λ => .virtualMutLoan rfl rfl (.refl) ⟨[], by simp⟩ (hs Λ)
              hw.2.2.2.1 ht hf.of_empty_alpha⟩
      | fakeMutLoan α c =>
          obtain ⟨hc, hs⟩ := ih (sizeOf c) (by simp at hsize; omega) (v := c) hw hl.2 hi rfl
          exact ⟨hc, fun Λ => .fakeMutLoan rfl rfl (.refl) (hs Λ)⟩
      | shrLoan vis ℓ α c =>
          cases vis with
          | false =>
              obtain ⟨hc, hs⟩ := ih (sizeOf c) (by simp at hsize; omega) (v := c) hw.2 hl.2 hi rfl
              cases α with
              | none =>
                  exact ⟨hc, fun Λ => .shrLoanDeadLeft rfl (.emptyDead rfl) (hs _)⟩
              | some a =>
                  have hhidden : ∃ β ∈ Α, BC.LftLe Γ (some a) β ∧ ¬ BC.LftDead Γ β := by
                    rcases hw.1 rfl with hd | hb
                    · exact (hd.2.not_live (BC.LftValid_some.mp hl.1)).elim
                    · exact hb
                  exact ⟨⟨fun _ => Or.inr hhidden, hc⟩,
                    fun Λ => .shrLoan rfl rfl (.refl)
                      (fun _ => Or.inr ⟨hhidden.choose, hhidden.choose_spec.1,
                        hhidden.choose_spec.2.1⟩) (hs _)⟩
          | true =>
              obtain ⟨hc, hs⟩ := ih (sizeOf c) (by simp at hsize; omega) (v := c) hw.2 hl.2 hi rfl
              exact ⟨⟨by simp, hc⟩,
                fun Λ => .shrLoan rfl rfl (.refl) (by simp) (hs _)⟩
      | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
          obtain ⟨hc, hs⟩ := ih (sizeOf c) (by simp at hsize; omega) (v := c)
            hw.2.2.2.1 hl.2.2.2.2.1 hi rfl
          have hhidden : res = false → BC.LftDead Γ α ∧
              HasType D Δ Γ ∅ c.strictView p ∧ Forgettable D Δ Γ ∅ true c.strictView := by
            intro hv
            obtain ⟨hd, ht, hfc⟩ := hw.2.2.2.2.2.2.2.1 hv
            exact ⟨hd, by simpa only [HasType, Value.strictView_toBC] using ht,
              forget_image_inside hD hw.2.2.2.1 hc
                (Value.strictView_allLive hl.2.2.2.2.1) c.strictView_toBC hfc⟩
          refine ⟨⟨hw.1, hw.2.1, hw.2.2.1, hc, ?_, hw.2.2.2.2.2.1,
            hw.2.2.2.2.2.2.1, hhidden, hw.2.2.2.2.2.2.2.2⟩, ?_⟩
          · simpa only [CompatType, Value.strictView_toBC] using hw.2.2.2.2.1
          · intro Λ
            exact .resLoan rfl rfl (.refl) (.refl) (.refl) (hs _)
              ⟨[], by simp⟩ hw.2.2.2.2.2.2.1 (fun hv => (hhidden hv).1)
              (fun hv => (hhidden hv).2.2) (fun hv => (hhidden hv).2.1)
              hw.2.2.2.2.2.2.2.2.1
      | activatedResLoan α p c β f l =>
          obtain ⟨hc, hs⟩ := ih (sizeOf l) (by simp at hsize; omega) (v := l)
            hw.2.2.1 hl.2.2.1 hi rfl
          have ht : HasType D Δ Γ Α l.strictView (.mutLoan β f) := by
            simpa only [HasType, Value.strictView_toBC] using hw.2.2.2
          exact ⟨⟨hw.1, hw.2.1, hc, ht⟩,
            fun Λ => .activatedResLoan rfl rfl (.refl) hw.1 (hs Λ) ht⟩
      | activatedResBorrow α p β f b =>
          obtain ⟨hc, hs⟩ := ih (sizeOf b) (by simp at hsize; omega) (v := b)
            hw.2.1 hl.2.2.1 hi rfl
          have ht : HasType D Δ Γ Α b.strictView (.mutBorrow β f p) := by
            simpa only [HasType, Value.strictView_toBC] using hw.2.2
          exact ⟨⟨hw.1, hc, ht⟩, fun Λ => .activatedResBorrow rfl rfl (.refl) (hs Λ) ht⟩
      | box c =>
          obtain ⟨hc, hs⟩ := ih (sizeOf c) (by simp at hsize; omega) (v := c) hw hl hi rfl
          exact ⟨hc, fun Λ => .box rfl rfl (hs Λ)⟩
      | bot ov τ =>
          cases ov with
          | none => exact ⟨hw, fun Λ => .refl rfl⟩
          | some c =>
              obtain ⟨hc, hs⟩ := ih (sizeOf c) (by simp at hsize; omega) (v := c) hw.2.2.1 hl hi rfl
              have hf := forget_image hD hw.2.2.1 hc (Value.strictView_allLive hl)
                c.strictView_toBC hw.1
              have hcompat : CompatType D c.strictView τ := by
                simpa only [CompatType, Value.strictView_toBC] using hw.2.1
              exact ⟨⟨hf, hcompat, hc, hw.2.2.2⟩,
                fun Λ => .botBotValue rfl rfl (.refl) (hs Λ) hf hcompat⟩
      | tuple vs =>
          have hfields : ∀ i (hi : i < vs.length),
              vs[i].strictView.WellFormed D Δ Γ Α false ∧
                ∀ Λ, Subtype D Δ Γ Α Λ vs[i] vs[i].strictView := by
            intro i hi'
            have hs := Value.getElem_size_lt vs i hi'
            exact ih (sizeOf vs[i]) (by omega) (Values.WellFormed.get hw i hi')
              (Values.AllValidLifetimes.get hl i hi') (Values.StrictIslands.get hi i hi') rfl
          constructor
          · simp only [Value.strictView, Value.WellFormed, strictView_list_map]
            apply Values.wf_map
            intro v hv
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
            obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hw
            exact (hfields i hi').1
          · intro Λ
            simp only [Value.strictView, strictView_list_map]
            exact .tuple rfl rfl (by simp) (fun i hi => by
              simpa only [List.getElem_map] using (hfields i hi).2 _)
      | adt T tag cons αs ts vs =>
          obtain ⟨hdecl, hvs, hargs⟩ := hw
          obtain ⟨Td, hd, hshape, hα, ht, htag, hfield⟩ := hdecl
          have hlf : Values.AllValidLifetimes Γ vs := by
            cases αs with
            | none => exact hl
            | some as => exact hl.2.2
          have hfields : ∀ i (hi : i < vs.length),
              vs[i].strictView.WellFormed D Δ Γ Α false ∧
                ∀ Λ, Subtype D Δ Γ Α Λ vs[i] vs[i].strictView := by
            intro i hi'
            have hs := Values.getElem_sizeOf_lt vs i hi'
            exact ih (sizeOf vs[i]) (by simp at hsize; omega) (Values.WellFormed.get hvs i hi')
              (Values.AllValidLifetimes.get hlf i hi') (Values.StrictIslands.get hi i hi') rfl
          have hnewFields : Values.WellFormed D Δ Γ Α (Values.strictView vs) false := by
            rw [strictView_list_map]
            apply Values.wf_map
            intro v hv
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
            obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hw
            exact (hfields i hi').1
          constructor
          · refine ⟨⟨Td, hd, hshape, hα, ht, htag, ?_⟩, hnewFields, hargs⟩
            dsimp only
            intro fields he
            obtain ⟨hlen, hcompat, htyped⟩ := hfield fields he
            refine ⟨by simpa only [strictView_list_map, List.length_map] using hlen, ?_, ?_⟩
            · intro i hi' hif
              simpa only [strictView_list_map, List.getElem_map, CompatType, Value.strictView_toBC] using
                hcompat i (by simpa only [strictView_list_map, List.length_map] using hi') hif
            · intro hc i hi' hif
              simpa only [strictView_list_map, List.getElem_map, HasType, Value.strictView_toBC] using
                htyped hc i (by simpa only [strictView_list_map, List.length_map] using hi') hif
          · intro Λ
            refine .adt rfl rfl hshape hshape rfl (fun _ _ => .refl)
              (fun as as' h₀ h₁ => by cases h₀; cases h₁; exact .refl)
              (by simp [strictView_list_map]) ?_ ?_
            · intro i hi'
              simpa only [strictView_list_map, List.getElem_map] using (hfields i hi').2 _
            · intro hc
              cases αs with
              | none => simp [hc] at hshape
              | some as =>
                  refine ⟨Td, as, rfl, hd, hα as rfl, htag, ?_⟩
                  intro σ hσ i hi' hif
                  subst hσ
                  simpa only [strictView_list_map, List.getElem_map, HasType, Value.strictView_toBC,
                    BC.TypeDecl.fieldTypes, BC.Constructor.types, Option.getD_some] using
                    (hfield _ rfl).2.2 hc i
                      (by simpa only [strictView_list_map, List.length_map] using hi')
                      (by simpa only [BC.TypeDecl.fieldTypes, BC.Constructor.types, List.length_map]
                        using hif)
      | variants T tag ts vs V =>
          obtain ⟨hnone, ⟨Td, hd, htag, hV, hfield⟩, hvs⟩ := hw
          have hfields : ∀ i (hi : i < vs.length),
              vs[i].strictView.WellFormed D Δ Γ Α false ∧
                ∀ Λ, Subtype D Δ Γ Α Λ vs[i] vs[i].strictView := by
            intro i hi'
            have hs := Values.getElem_sizeOf_lt vs i hi'
            exact ih (sizeOf vs[i]) (by simp at hsize; omega) (Values.WellFormed.get hvs i hi')
              (Values.AllValidLifetimes.get hl.1 i hi') (Values.StrictIslands.get hi i hi') rfl
          have hnewFields : Values.WellFormed D Δ Γ Α (Values.strictView vs) false := by
            rw [strictView_list_map]
            apply Values.wf_map
            intro v hv
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
            obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hw
            exact (hfields i hi').1
          constructor
          · refine ⟨hnone, ⟨Td, hd, htag, hV, fun fields he => ?_⟩, hnewFields⟩
            obtain ⟨hlen, hcompat⟩ := hfield fields he
            refine ⟨by simpa only [strictView_list_map, List.length_map] using hlen, ?_⟩
            intro i hi' hif
            simpa only [strictView_list_map, List.getElem_map, CompatType, Value.strictView_toBC]
                using
              hcompat i (by simpa only [strictView_list_map, List.length_map] using hi') hif
          · intro Λ
            refine Subtype.variants_same hd hV.toL hnone (by simp [strictView_list_map]) ?_
            intro i hi'
            simpa only [strictView_list_map, List.getElem_map] using (hfields i hi').2 _

end BorrowCheck.LLBCA

end
