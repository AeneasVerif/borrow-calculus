module

public import BorrowCheck.LLBCA.Proofs.Typing.StrictIslands
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC
public import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward
public import BorrowCheck.Tactics.Termination

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem forget_image {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {inside ad₀ ad₁ : Bool} {v w : Value}
    (hD : D.WellFormed) (hw₀ : v.WellFormed D Δ Γ Α ad₀)
    (hw₁ : w.WellFormed D Δ Γ Α ad₁) {Γv : LftCtx} (hval : w.AllValidLifetimes Γv)
    (he : w.toBC = v.toBC) (hf : Forgettable₀ D Δ (.ext Γ) Α inside v) :
    Forgettable₀ D Δ (.ext Γ) Α inside w :=
  transportForgettableBackward hD hw₁ hval he (hf.toBC hw₀)

/-- `forget_image` at `inside = true`, where the index is inert, so the two
    values may be well formed at arbitrary indices. -/
private theorem forget_image_inside {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α₀ Α₁ : BC.LftSet} {ad₀ ad₁ : Bool} {v w : Value}
    (hD : D.WellFormed) (hw₀ : v.WellFormed D Δ Γ Α₀ ad₀)
    (hw₁ : w.WellFormed D Δ Γ Α₁ ad₁) {Γv : LftCtx} (hval : w.AllValidLifetimes Γv)
    (he : w.toBC = v.toBC) (hf : Forgettable₀ D Δ (.ext Γ) Α true v) :
    Forgettable₀ D Δ (.ext Γ) Α true w :=
  (transportForgettableBackward hD hw₁ hval he
    (((hf.change_alpha (Α' := Α₀) (fun _ _ => Or.inl rfl)).toBC hw₀).change_alpha
      (fun _ _ => Or.inl rfl))).change_alpha (fun _ _ => Or.inl rfl)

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
  | .adt T n cons αs ts vs ηs => .adt T n cons αs ts (Values.strictView vs) ηs
  | .bot (some v) τ => .bot (some v.strictView) τ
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

mutual
/-- Strictifying a value keeps its hidden lifetimes. -/
theorem Value.strictView_hiddenOf : ∀ v : Value, v.strictView.hiddenOf = v.hiddenOf
  | .lit .. | .var .. | .mutLoan .. | .deadMutBorrow .. | .cyclicMutLoan ..
  | .cyclicMutBorrow .. | .shrBorrow .. | .deadShrBorrow .. | .resBorrow ..
  | .cyclicResLoan .. | .cyclicResBorrow .. | .bot none _ | .fnPtr .. => by
      simp only [Value.strictView]
  | .mutBorrow _ _ _ _ _ v | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v
  | .activatedResBorrow _ _ _ _ v | .resLoan _ _ _ _ _ v _ _ _ _ _
  | .activatedResLoan _ _ _ _ _ v | .box v | .bot (some v) _ | .ifThenElse _ _ v _ _ => by
      simp only [Value.strictView, Value.hiddenOf]
      exact Value.strictView_hiddenOf v
  | .shrLoan false _ none v => by
      simp only [Value.strictView, Value.hiddenOf]
      exact Value.strictView_hiddenOf v
  | .shrLoan false _ (some _) v | .shrLoan true _ _ v => by
      simp only [Value.strictView, Value.hiddenOf]
      exact Value.strictView_hiddenOf v
  | .tuple vs => by
      simp only [Value.strictView, Value.hiddenOf]
      exact Values.strictView_hiddenOf vs ∅
  | .adt _ _ _ _ _ vs _ => by
      simp only [Value.strictView, Value.hiddenOf]
      rw [Values.strictView_hiddenOf vs ∅]

/-- `Value.strictView_hiddenOf`, folded over a list of values. -/
theorem Values.strictView_hiddenOf :
    ∀ (vs : List Value) (acc : Finset Lifetime),
      (Values.strictView vs).foldl (fun acc v => acc ∪ v.hiddenOf) acc =
        vs.foldl (fun acc v => acc ∪ v.hiddenOf) acc
  | [], _ => rfl
  | v :: vs, acc => by
      simp only [Values.strictView, List.foldl_cons]
      rw [Value.strictView_hiddenOf v]
      exact Values.strictView_hiddenOf vs _
end

@[simp] theorem Value.strictView_toBC (v : Value) : v.strictView.toBC = v.toBC := by
  cases v with
  | ifThenElse s b v τ_i_0 τ =>
      simp only [Value.strictView, Value.toBC, Value.strictView_toBC v]
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | shrBorrow | deadShrBorrow | resBorrow | cyclicResLoan | cyclicResBorrow | fnPtr =>
      simp only [Value.strictView]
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
      apply congrArg BC.Value.tuple
      apply List.map_congr_left
      intro v hv
      have hs := List.sizeOf_lt_of_mem hv
      exact Value.strictView_toBC v
  | adt T n cons αs ts vs ηs =>
      cases cons with
      | false =>
          cases αs with
          | none => simp only [Value.strictView, Value.toBC]
          | some as => simp only [Value.strictView, Value.toBC]
      | true =>
          simp only [Value.strictView, Value.toBC, strictView_list_map, List.map_map]
          apply congrArg (BC.Value.cons T n ts)
          apply List.map_congr_left
          intro v hv
          have hs := List.sizeOf_lt_of_mem hv
          exact Value.strictView_toBC v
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

/-- Strictifying a value keeps its typings. -/
theorem HasType.strictView {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {v : Value} {τ : BC.Value} (h : HasType D Δ Γ Α v τ) :
    HasType D Δ Γ Α v.strictView τ := by
  simpa only [HasType, Value.strictView_toBC, Value.strictView_hiddenOf] using h

private theorem Values.allLive_map {Γ : BC.LftCtx} {vs : List Value}
    (h : ∀ v ∈ vs, v.AllValidLifetimes Γ) : Values.AllValidLifetimes Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih => exact ⟨h v (by simp), ih (fun w hw => h w (List.mem_cons_of_mem v hw))⟩

theorem Value.strictView_allLive {Γ : BC.LftCtx} {v : Value}
    (h : v.AllValidLifetimes Γ) : v.strictView.AllValidLifetimes Γ := by
  cases v with
  | ifThenElse s b v τ_i_0 τ => exact ⟨Value.strictView_allLive h.1, h.2⟩
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | shrBorrow | deadShrBorrow | resBorrow | cyclicResLoan | cyclicResBorrow | fnPtr => exact h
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
  | adt T n cons αs ts vs ηs =>
      have hi : Values.AllValidLifetimes Γ vs := by
        cases αs with
        | none => exact h.1
        | some as => exact h.2.2.1
      have ho : Values.AllValidLifetimes Γ (Values.strictView vs) := by
        rw [strictView_list_map]
        apply Values.allLive_map
        intro v hv
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hw
        have hs := List.sizeOf_lt_of_mem (List.getElem_mem hi')
        exact Value.strictView_allLive (Values.AllValidLifetimes.get hi i hi')
      cases αs with
      | none => exact ⟨ho, h.2⟩
      | some as => exact ⟨h.1, h.2.1, ho, h.2.2.2⟩
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

private theorem Values.wf_map {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {ad : Bool} {vs : List Value}
    (h : ∀ v ∈ vs, v.WellFormed D Δ Γ Α ad) : Values.WellFormed D Δ Γ Α vs ad := by
  induction vs with
  | nil => trivial
  | cons v vs ih => exact ⟨h v (by simp), ih (fun w hw => h w (List.mem_cons_of_mem v hw))⟩

/-- Strictification keeps the original BC image and is a real local subtype.
    Its fixed-owner premise is derived from an original strict source, not
    added to a semantic invariant. -/
theorem Value.strictify {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {v : Value} (hD : D.WellFormed)
    (hw : v.WellFormed D Δ Γ Α true) (hl : v.AllValidLifetimes Γ)
    (hi : v.StrictIslands D Δ Γ) :
    v.strictView.WellFormed D Δ Γ Α false ∧
      ∀ Λ, Subtype D Δ (.ext Γ) Α Λ v v.strictView := by
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v Α with
  | h n ih =>
      cases v with
      | ifThenElse s b v τ_i_0 τ =>
          obtain ⟨hw', hs⟩ := ih (sizeOf v) (by simp at hsize; omega) hw.1 hl.1 hi rfl
          refine ⟨⟨hw', hw.2.1, ?_, hw.2.2.2⟩,
            fun Λ => .ifThenElse rfl rfl (hs Λ) (BC.ExtSubtype.refl_ext _)⟩
          simpa only [CompatType, Value.strictView_toBC] using hw.2.2.1
      | lit | var | mutLoan | cyclicMutBorrow
      | shrBorrow | resBorrow =>
          exact ⟨hw, fun Λ => .refl rfl⟩
      | cyclicMutLoan =>
          exact ⟨⟨hw.1, CyclicCover.of_live hw.2.1 hl.2.1, hw.2.2⟩, fun Λ => .refl rfl⟩
      | cyclicResBorrow =>
          exact ⟨⟨hw.1, CyclicCover.of_live hw.2.1 hl.2.2.1, hw.2.2⟩, fun Λ => .refl rfl⟩
      | deadMutBorrow | deadShrBorrow =>
          exact ⟨hw, fun Λ => .refl rfl⟩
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
            exact .mutBorrow rfl rfl (BC.LftLe.refl rfl)
              (by rw [BC.ExtLftCtx.seal_ext]; exact BC.ExtSubtype.refl_ext _) (hs _)
      | virtualMutLoan α₀ α c f ts =>
          obtain ⟨hc, hs⟩ := ih (sizeOf c) (by simp at hsize; omega) (v := c)
            hw.1 hl.2.2.1 hi rfl
          have hf : Forgettable₀ D Δ (.ext Γ) ∅ true c.strictView := (forget_image hD hw.1 hc
            (Value.strictView_allLive hl.2.2.1) c.strictView_toBC
            hw.2.2.2.2.1.of_empty_alpha).change_alpha (fun _ _ => Or.inl rfl)
          have ht : HasType D Δ (Γ.kill (some α₀)) Α c.strictView f :=
            hw.2.2.1.strictView
          exact ⟨⟨hc, hw.2.1, ht, hw.2.2.2.1, hf, hw.2.2.2.2.2⟩,
            fun Λ => .virtualMutLoan rfl rfl (BC.LftLe.refl rfl) ⟨[], by simp⟩ (hs Λ)
              hw.2.2.2.1
              -- TODO(exadt-w3): Subtype-VirtualMutableLoan's base premise lives in
              -- `kill(Γ, α₀)[exists := hidden(v')]`, in which the hidden lifetimes of the
              -- strictified value may be bound, while `Value.WellFormed` keeps the plain
              -- typing `HasType (kill(Γ, α₀))` (with_hidden obligation).
              sorry hf.of_empty_alpha⟩
      | fakeMutLoan α c =>
          obtain ⟨hc, hs⟩ := ih (sizeOf c) (by simp at hsize; omega) (v := c) hw hl.2 hi rfl
          exact ⟨hc, fun Λ => .fakeMutLoan rfl rfl (BC.LftLe.refl rfl) (hs Λ)⟩
      | shrLoan vis ℓ α c =>
          cases vis with
          | false =>
              obtain ⟨hc, hs⟩ := ih (sizeOf c) (by simp at hsize; omega) (v := c) hw.2 hl.2 hi rfl
              cases α with
              | none =>
                  exact ⟨hc, fun Λ => .shrLoanDeadLeft rfl .empty (hs _)⟩
              | some a =>
                  have hhidden : ∃ β ∈ Α, BC.LftLe Γ (some a) β ∧ ¬ BC.LftDead Γ β := by
                    rcases hw.1 rfl with hd | hb
                    · exact (hd.2.not_live hl.1).elim
                    · exact hb
                  exact ⟨⟨fun _ => Or.inr hhidden, hc⟩,
                    fun Λ => .shrLoan rfl rfl (BC.LftLe.refl rfl)
                      (fun _ => Or.inr ⟨hhidden.choose, hhidden.choose_spec.1,
                        hhidden.choose_spec.2.1⟩) (hs _)⟩
          | true =>
              obtain ⟨hc, hs⟩ := ih (sizeOf c) (by simp at hsize; omega) (v := c) hw.2 hl.2 hi rfl
              exact ⟨⟨by simp, hc⟩,
                fun Λ => .shrLoan rfl rfl (BC.LftLe.refl rfl) (by simp) (hs _)⟩
      | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
          obtain ⟨hc, hs⟩ := ih (sizeOf c) (by simp at hsize; omega) (v := c)
            hw.2.2.2.1 hl.2.2.2.2.1 hi rfl
          have hhidden : res = false → BC.LftDead Γ α ∧
              HasType D Δ Γ ∅ c.strictView p ∧
                Forgettable₀ D Δ (.ext Γ) ∅ true c.strictView := by
            intro hv
            obtain ⟨hd, ht, hfc⟩ := hw.2.2.2.2.2.2.2.1 hv
            exact ⟨hd, ht.strictView,
              forget_image_inside hD hw.2.2.2.1 hc
                (Value.strictView_allLive hl.2.2.2.2.1) c.strictView_toBC hfc⟩
          refine ⟨⟨hw.1, hw.2.1, hw.2.2.1, hc, ?_, hw.2.2.2.2.2.1,
            hw.2.2.2.2.2.2.1, hhidden, hw.2.2.2.2.2.2.2.2⟩, ?_⟩
          · simpa only [CompatType, Value.strictView_toBC] using hw.2.2.2.2.1
          · intro Λ
            exact .resLoan rfl rfl (BC.LftLe.refl rfl) (BC.LftLe.refl rfl)
              (by rw [BC.ExtLftCtx.seal_ext]; exact BC.ExtSubtype.refl_ext _) (hs _)
              ⟨[], by simp⟩ hw.2.2.2.2.2.2.1 (fun hv => (hhidden hv).1)
              (fun hv => (hhidden hv).2.2) (fun hv => (hhidden hv).2.1)
              hw.2.2.2.2.2.2.2.2.1
      | activatedResLoan α p c β f l =>
          obtain ⟨hc, hs⟩ := ih (sizeOf l) (by simp at hsize; omega) (v := l)
            hw.2.2.1 hl.2.2.1 hi rfl
          have ht : HasType D Δ Γ Α l.strictView (.mutLoan β f) :=
            hw.2.2.2.strictView
          exact ⟨⟨hw.1, hw.2.1, hc, ht⟩,
            fun Λ => .activatedResLoan rfl rfl (BC.ExtSubtype.refl_ext _) hw.1 (hs Λ) ht⟩
      | activatedResBorrow α p β f b =>
          obtain ⟨hc, hs⟩ := ih (sizeOf b) (by simp at hsize; omega) (v := b)
            hw.2.1 hl.2.2.1 hi rfl
          have ht : HasType D Δ Γ Α b.strictView (.mutBorrow β f p) :=
            hw.2.2.strictView
          exact ⟨⟨hw.1, hc, ht⟩,
            fun Λ => .activatedResBorrow rfl rfl (BC.ExtSubtype.refl_ext _) (hs Λ) ht⟩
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
                fun Λ => .botBotValue rfl rfl (.refl rfl) (hs Λ) hf hcompat⟩
      | tuple vs =>
          have hfields : ∀ i (hi : i < vs.length),
              vs[i].strictView.WellFormed D Δ Γ Α false ∧
                ∀ Λ, Subtype D Δ (.ext Γ) Α Λ vs[i] vs[i].strictView := by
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
      | adt T tag cons αs ts vs ηs =>
          obtain ⟨hdecl, hvs, hargs⟩ := hw
          obtain ⟨Td, hd, hshape, hα, ht, htag, hconsη, hfield⟩ := hdecl
          have hlf : Values.AllValidLifetimes Γ vs := by
            cases αs with
            | none => exact hl.1
            | some as => exact hl.2.2.1
          have hfields : ∀ i (hi : i < vs.length),
              vs[i].strictView.WellFormed D Δ Γ Α false ∧
                ∀ Λ, Subtype D Δ (.ext Γ) Α Λ vs[i] vs[i].strictView := by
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
          · refine ⟨⟨Td, hd, hshape, hα, ht, htag, hconsη, ?_⟩, hnewFields, hargs⟩
            dsimp only
            intro fields he
            obtain ⟨hlen, hcompat, htyped⟩ := hfield fields he
            refine ⟨by simpa only [strictView_list_map, List.length_map] using hlen, ?_, ?_⟩
            · intro i hi' hif
              simpa only [strictView_list_map, List.getElem_map, CompatType, Value.strictView_toBC] using
                hcompat i (by simpa only [strictView_list_map, List.length_map] using hi') hif
            · intro hc
              obtain ⟨hαs', hηs, htyp⟩ := htyped hc
              refine ⟨hαs', hηs, ?_⟩
              intro i hi' hif
              simpa only [strictView_list_map, List.getElem_map, HasType, Value.strictView_toBC,
                Value.strictView_hiddenOf] using
                htyp i (by simpa only [strictView_list_map, List.length_map] using hi') hif
          · intro Λ
            refine .adt rfl rfl hshape hshape rfl (fun _ _ => .refl rfl)
              (fun as as' h₀ h₁ => by cases h₀; cases h₁; exact BC.ExtSubtype.refl_ext _)
              (by simp [strictView_list_map]) ?_ ?_
            · intro i hi'
              simpa only [strictView_list_map, List.getElem_map] using (hfields i hi').2 _
            · intro hc
              cases αs with
              | none => simp [hc] at hshape
              | some as =>
                  obtain ⟨-, hηs, -⟩ := (hfield _ rfl).2.2 hc
                  refine ⟨Td, as, rfl, hd, hα as rfl, htag, hηs, ?_⟩
                  intro fields he i hi' hif
                  simpa only [strictView_list_map, List.getElem_map, HasType, Value.strictView_toBC,
                    Value.strictView_hiddenOf, BC.ExtLftCtx.ext_ctx] using
                    ((hfield fields he).2.2 hc).2.2 i
                      (by simpa only [strictView_list_map, List.length_map] using hi') hif

end BorrowCheck.LLBCA

end
