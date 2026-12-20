module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit

/-!
# Kill-steps outside the current frame across runtime `ReorgEnd` steps

The callee's runtime `ReorgEnd` steps may rewrite the frames of its callers. These lemmas keep
`Env.KillStepsOutside` (= `Call.Env.CallerKillSteps`) of the caller's environment `Ω.outFrames`
across such a step, for the fixed reference context `K = Γ ∪ {X, ∅}` of the caller
(`reports/bc3-r15w2-restore.md` Checkpoint 3): a write at a caller position is a write of
`Ω.outFrames` (`EnvWrite.outFrames_of_ge`), and a lowering write keeps the kill-steps as soon as
its BC view lowers in `K` (`Env.KillStepsOutside.write_lower`). The lifetimes the callee ends are
dead in `K` (`hdead`), so each lowering of the callee's `ReorgEnd` lowers in `K`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Writes at the caller's positions -/

/-- Updating a binding outside the current frame updates the outer frames at the shifted
    position. -/
theorem Env.outFrames_update_of_ge :
    ∀ (Ω : Env) (i : Nat) (v : Value), Ω.curFrame.bindings.length ≤ i →
      (Ω.update i v).outFrames = Ω.outFrames.update (i - Ω.curFrame.bindings.length) v
  | ⟨[], _⟩, _, _, _ => rfl
  | ⟨.frame :: rest, _⟩, i, v, _ => by
      simp [Env.update, Env.updateElems, Env.outFrames, Env.curFrame, Env.bindings]
  | ⟨.binding b w :: rest, _⟩, 0, v, h => by
      simp [Env.curFrame, Env.bindings] at h
  | ⟨.binding b w :: rest, U⟩, i + 1, v, h => by
      have hrest : (Env.mk rest U).curFrame.bindings.length ≤ i := by
        simpa [Env.curFrame, Env.bindings] using h
      have ih := Env.outFrames_update_of_ge ⟨rest, U⟩ i v hrest
      have hlen : (Env.mk (.binding b w :: rest) U).curFrame.bindings.length =
          (Env.mk rest U).curFrame.bindings.length + 1 := by
        simp [Env.curFrame, Env.bindings]
      rw [hlen, Nat.add_sub_add_right]
      exact ih

/-- A lookup outside the current frame is a lookup of the outer frames. -/
theorem Env.lookup_outFrames_of_ge (Ω : Env) {i : Nat} (h : Ω.curFrame.bindings.length ≤ i) :
    Ω.outFrames.lookup (i - Ω.curFrame.bindings.length) = Ω.lookup i := by
  unfold Env.lookup
  rw [Env.outFrames_bindings, Env.bindings_eq_curFrame_append Ω,
    List.getElem?_append_right h]

/-- A write outside the current frame is a write of the outer frames. -/
theorem EnvWrite.outFrames_of_ge {Ω Ω' : Env} {π : Path} {v : Value} (hw : EnvWrite Ω π v Ω')
    (h : Ω.curFrame.bindings.length ≤ π.pos) :
    EnvWrite Ω.outFrames ⟨π.pos - Ω.curFrame.bindings.length, π.projs⟩ v Ω'.outFrames := by
  cases hw with
  | base hl hwr hΩ =>
      subst hΩ
      exact .base (by rw [Env.lookup_outFrames_of_ge Ω h]; exact hl) hwr
        (Env.outFrames_update_of_ge Ω _ _ h)

/-- A read outside the current frame is a read of the outer frames. -/
theorem EnvRead.outFrames_of_ge {Ω : Env} {π : Path} {v : Value} (hr : EnvRead Ω π v)
    (h : Ω.curFrame.bindings.length ≤ π.pos) :
    EnvRead Ω.outFrames ⟨π.pos - Ω.curFrame.bindings.length, π.projs⟩ v := by
  cases hr with
  | base hl hrd => exact .base (by rw [Env.lookup_outFrames_of_ge Ω h]; exact hl) hrd

/-! ### Lowering writes -/

private theorem Path.ne_append_cons' (π : Path) (e : PathElem) (S : PathElems) :
    π ≠ π ++ (e :: S) := by
  intro h
  have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs h
  simp at h'

/-- **The kill-steps outside the current frame across a lowering write**, for the fixed
    reference context `K = Γ ∪ {X, ∅}`: the node at `π` is replaced by one of the same shape whose
    BC view is below the old one in `K`. Above `π` the contents of the mutable borrows lower
    (`Write.subtype_back_le`), below it nothing changes; at `π` the clauses are given (`hat`). -/
theorem Env.KillStepsOutside.write_lower {Δ : TyVarCtx} {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {Ω Ω' : Env} (h : Env.KillStepsOutside D Δ Γ F X Ω) {π : Path}
    {old new : Value} (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hs : old.SameShape new)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Γ.extend X []) Α new.toBC old.toBC)
    (hvw : Env.VariantsWf D Δ Ω)
    (hat : ∀ ℓ α₀ α τ_p_0 τ_p w, new = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      ¬ Ω'.VisiblePath π → Ω.OutsideCurFrame π → α₀ ∈ F → α₀ ∉ Γ.frozen →
      (α = none ∨ ¬ Ω'.InsideFoldedHiding π α₀) →
      ((α = none ∨ Ω'.InsideFoldedNotHiding π α₀) → HasType D Δ (Γ.extend X []) ∅ w τ_p) ∧
      (α ≠ none → HasType D Δ ((Γ.extend X []).killOpt (some α₀)) ∅ w τ_p)) :
    Env.KillStepsOutside D Δ Γ F X Ω' := by
  have hout : ∀ ρ : Path, Ω'.OutsideCurFrame ρ ↔ Ω.OutsideCurFrame ρ := by
    intro ρ
    cases hw with
    | base _ _ hΩ =>
        subst hΩ
        unfold Env.OutsideCurFrame
        rw [Env.curFrame_bindings_length_update]
  have hty : ∀ {K : BC.LftCtx} {u u₀ : Value} {p : BC.Ty},
      (∀ Α, BC.Subtype D Δ.toBC K Α u.toBC u₀.toBC) →
      HasType D Δ K ∅ u₀ p → HasType D Δ K ∅ u p := by
    intro K u u₀ p hle h
    unfold HasType at h ⊢
    exact (hle ∅).trans h
  intro π_b ℓ a₀ a p₀ p w hx hnv hout' hF hfr hfold
  have hout₀ : Ω.OutsideCurFrame π_b := (hout _).mp hout'
  by_cases hbelow : ∃ S : PathElems, π_b = π ++ S
  · obtain ⟨S, rfl⟩ := hbelow
    cases S with
    | nil =>
        have hπ : π ++ ([] : PathElems) = π := by
          obtain ⟨πp, πP⟩ := π
          change (⟨πp, πP ++ []⟩ : Path) = ⟨πp, πP⟩
          rw [List.append_nil]
        rw [hπ] at hx hnv hout₀ hfold ⊢
        exact hat ℓ a₀ a p₀ p w (EnvRead.det hw.read_written hx) hnv hout₀ hF hfr hfold
    | cons e S =>
        obtain ⟨v₁, hv₁, hrx⟩ := EnvRead.split (π₀ := π.projs) (pos := π.pos) hx
        obtain rfl := EnvRead.det hv₁ hw.read_written
        have hx₀ : EnvRead Ω (π ++ (e :: S)) (.mutBorrow ℓ a₀ a p₀ p w) :=
          EnvRead.append hr (hs.read.mp hrx)
        have hnv₀ : ¬ Ω.VisiblePath (π ++ (e :: S)) :=
          fun hv => hnv ((hw.visiblePath_below hr hs e S).mpr hv)
        obtain ⟨h₁, h₂⟩ := h _ ℓ a₀ a p₀ p w hx₀ hnv₀ hout₀ hF hfr
          (hfold.imp_right fun hn hi => hn ((hw.insideFoldedHiding_below hr hs e S).mpr hi))
        exact ⟨fun ha => h₁ (ha.imp_right (hw.insideFoldedNotHiding_below hr hs e S)), h₂⟩
  · have hρ : ∀ (e : PathElem) (S : PathElems), π_b ≠ π ++ (e :: S) :=
      fun e S hh => hbelow ⟨e :: S, hh⟩
    have hnv₀ : ¬ Ω.VisiblePath π_b := fun hv => hnv ((hw.visiblePath_iff _ hρ).mpr hv)
    have hfold₀ : a = none ∨ ¬ Ω.InsideFoldedHiding π_b a₀ :=
      hfold.imp_right fun hn hi => hn ((hw.insideFoldedHiding_iff _ hρ).mpr hi)
    have hnh : (a = none ∨ Ω'.InsideFoldedNotHiding π_b a₀) →
        a = none ∨ Ω.InsideFoldedNotHiding π_b a₀ :=
      fun hh => hh.imp_right (hw.insideFoldedNotHiding_iff _ hρ).mp
    rcases EnvWrite.read_cases hw hx with ⟨-, hx₀⟩ | ⟨S, hS, -⟩ | ⟨S, hS, hSne, y, hy, hwy⟩
    · exact (h π_b ℓ a₀ a p₀ p w hx₀ hnv₀ hout₀ hF hfr hfold₀).imp (fun hh hα => hh (hnh hα)) id
    · exact absurd ⟨S, hS⟩ hbelow
    · cases S with
      | nil => exact absurd rfl hSne
      | cons e S =>
          obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
          have hread₀ : Read w₀ S old := by
            obtain ⟨πp, πP⟩ := π
            obtain ⟨bp, bP⟩ := π_b
            have hpos : πp = bp := congrArg Path.pos hS
            have hprojs : πP = bP ++ PathElem.deref :: S := congrArg Path.projs hS
            subst hpos hprojs
            obtain ⟨m, hm, hmr⟩ := EnvRead.split hr
            obtain rfl := EnvRead.det hm hy
            obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hmr
            simp only [Value.childAt, Option.some.injEq] at hce
            subst hce
            exact hcs
          have hle : ∀ Α, BC.Subtype D Δ.toBC (Γ.extend X []) Α w.toBC w₀.toBC :=
            hw₀.subtype_back_le (D := D) hread₀ hsub ((hvw _ _ hy).child (e := .deref) rfl)
          obtain ⟨hn₀, hs₀⟩ := h π_b ℓ a₀ a p₀ p w₀ hy hnv₀ hout₀ hF hfr hfold₀
          exact ⟨fun ha => hty hle (hn₀ (hnh ha)), fun ha => hty
            (fun Α => (hle Α).mono (BC.Ctx.Le.kill_self _ _)) (hs₀ ha)⟩

/-! ### The lowering steps of `ReorgEnd` in a fixed reference context -/

section Lowering

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {F : Finset Lifetime} {X : List Lifetime}
  {Ω Ω' : Env} {π : Path}

private theorem sameShape_leaf' {old new : Value} (hc : ∀ e, new.childAt e = old.childAt e)
    (hv : ∀ e, new.visibleChildAt e = old.visibleChildAt e)
    (hf : ∀ e, new.upToFoldedChildAt e = old.upToFoldedChildAt e)
    (hn : ∀ T n αs τs υs ηs ζ φ, new ≠ .adt T n false αs τs υs ηs ζ φ)
    (ho : ∀ T n αs τs υs ηs ζ φ, old ≠ .adt T n false αs τs υs ηs ζ φ) : old.SameShape new :=
  ⟨hc, hv, hf, fun T n αs τs υs ηs ζ φ => ⟨hn T n αs τs υs ηs ζ φ, ho T n αs τs υs ηs ζ φ⟩⟩

local macro "leaf_shape" : term =>
  `(sameShape_leaf'
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))

/-- ReorgEnd-DeadMutableBorrow, with the dropped lifetime dead in `K`. -/
theorem Env.KillStepsOutside.deadMutBorrow (h : Env.KillStepsOutside D Δ Γ F X Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v? : Option Value}
    (hr : EnvRead Ω π (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v?))
    (hd : BC.LftDead (Γ.extend X []) α)
    (hw : EnvWrite Ω π (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c v?) Ω') :
    Env.KillStepsOutside D Δ Γ F X Ω' := by
  cases v? with
  | none =>
      refine h.write_lower hr hw leaf_shape (fun _ => ?_) hvw (by intros; simp_all)
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
  | some _ =>
      refine h.write_lower hr hw leaf_shape (fun _ => ?_) hvw (by intros; simp_all)
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)

/-- ReorgEnd-DeadSharedBorrow, with the dropped lifetime dead in `K`. -/
theorem Env.KillStepsOutside.deadShrBorrow (h : Env.KillStepsOutside D Δ Γ F X Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {α : Option Lifetime} {τ₀ τ : BC.Ty} {v? : Option Value}
    (hr : EnvRead Ω π (.deadShrBorrow α τ₀ τ v?)) (hd : BC.LftDead (Γ.extend X []) α)
    (hw : EnvWrite Ω π (.deadShrBorrow none τ₀ τ v?) Ω') :
    Env.KillStepsOutside D Δ Γ F X Ω' := by
  cases v? with
  | none =>
      refine h.write_lower hr hw leaf_shape (fun _ => ?_) hvw (by intros; simp_all)
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl)
  | some _ =>
      refine h.write_lower hr hw leaf_shape (fun _ => ?_) hvw (by intros; simp_all)
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl)

theorem Env.KillStepsOutside.shrBorrowKeep (h : Env.KillStepsOutside D Δ Γ F X Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Ty} {α : Option Lifetime} {τ : BC.Ty}
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ)) (hd : BC.LftDead (Γ.extend X []) α)
    (hw : EnvWrite Ω π (.shrBorrow ℓ α₀ τ₀ none τ) Ω') :
    Env.KillStepsOutside D Δ Γ F X Ω' := by
  refine h.write_lower hr hw leaf_shape (fun _ => ?_) hvw (by intros; simp_all)
  simp only [Value.toBC]
  exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl)

/-- ReorgEnd-SharedBorrow-Kill, with the current lifetime dead in `K` (it is below the dead
    initial lifetime). -/
theorem Env.KillStepsOutside.shrBorrowKill (h : Env.KillStepsOutside D Δ Γ F X Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Ty} {α : Option Lifetime} {τ : BC.Ty}
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ)) (hd : BC.LftDead (Γ.extend X []) α)
    (hw : EnvWrite Ω π (.deadShrBorrow none τ₀ τ none) Ω') :
    Env.KillStepsOutside D Δ Γ F X Ω' := by
  refine h.write_lower hr hw leaf_shape (fun _ => ?_) hvw (by intros; simp_all)
  simp only [Value.toBC]
  exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl)

theorem Env.KillStepsOutside.shrLoan (h : Env.KillStepsOutside D Δ Γ F X Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v : Value}
    (hr : EnvRead Ω π (.shrLoan vis ℓ α v)) (hw : EnvWrite Ω π (.shrLoan vis ℓ none v) Ω') :
    Env.KillStepsOutside D Δ Γ F X Ω' := by
  refine h.write_lower hr hw leaf_shape (fun _ => ?_) hvw (by intros; simp_all)
  cases vis with
  | false => exact .reflOld (by simp only [Value.toBC])
  | true =>
      simp only [Value.toBC]
      exact .shrLoanOld rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)

theorem Env.KillStepsOutside.fakeMutLoan (h : Env.KillStepsOutside D Δ Γ F X Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {α : Option Lifetime} {v : Value}
    (hr : EnvRead Ω π (.fakeMutLoan α v)) (hw : EnvWrite Ω π (.fakeMutLoan none v) Ω') :
    Env.KillStepsOutside D Δ Γ F X Ω' := by
  refine h.write_lower hr hw leaf_shape (fun _ => ?_) hvw (by intros; simp_all)
  simp only [Value.toBC]
  exact .mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)

/-- ReorgEnd-CyclicMutableBorrow-Keep, with the dropped lifetime dead in `K`. -/
theorem Env.KillStepsOutside.cyclicMutBorrowKeep (h : Env.KillStepsOutside D Δ Γ F X Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value}
    (hr : EnvRead Ω π (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hd : BC.LftDead (Γ.extend X []) α)
    (hw : EnvWrite Ω π (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v_c) Ω') :
    Env.KillStepsOutside D Δ Γ F X Ω' := by
  refine h.write_lower hr hw leaf_shape (fun _ => ?_) hvw (by intros; simp_all)
  simp only [Value.toBC]
  exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)

/-- ReorgEnd-PinnedMutableBorrow-Reset, with the dropped current lifetime dead in `K`. -/
theorem Env.KillStepsOutside.pinnedMutBorrowReset (h : Env.KillStepsOutside D Δ Γ F X Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c : BC.Ty} {v_c : Value}
    (hr : EnvRead Ω π (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c))
    (hd : BC.LftDead (Γ.extend X []) β)
    (hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p τ_c v_c) Ω') :
    Env.KillStepsOutside D Δ Γ F X Ω' := by
  refine h.write_lower hr hw leaf_shape (fun _ => ?_) hvw (by intros; simp_all)
  simp only [Value.toBC]
  exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)

theorem Env.KillStepsOutside.cyclicMutLoan (h : Env.KillStepsOutside D Δ Γ F X Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hr : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs))
    (hw : EnvWrite Ω π (.cyclicMutLoan vis ℓ Α_c none τ_f τs) Ω') :
    Env.KillStepsOutside D Δ Γ F X Ω' := by
  refine h.write_lower hr hw leaf_shape (fun _ => ?_) hvw (by intros; simp_all)
  cases vis with
  | false => exact .reflOld (by simp only [Value.toBC])
  | true =>
      simp only [Value.toBC]
      exact .mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)

theorem Env.KillStepsOutside.resBorrowKeep (h : Env.KillStepsOutside D Δ Γ F X Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β : Option Lifetime}
    {τ_p τ_f_0 τ_f : BC.Ty} {τs : List BC.Ty}
    (hr : EnvRead Ω π (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f))
    (hd : BC.LftDead (Γ.extend X []) β)
    (hw : EnvWrite Ω π (.resBorrow res ℓ α₀ α τ_p τs β₀ none τ_f_0 τ_f) Ω') :
    Env.KillStepsOutside D Δ Γ F X Ω' := by
  refine h.write_lower hr hw leaf_shape (fun _ => ?_) hvw (by intros; simp_all)
  cases res with
  | false =>
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
  | true =>
      simp only [Value.toBC]
      exact .resBorrow (α := some α) (α' := some α) rfl rfl (.reflOld rfl) (.deadLe hd) (.reflOld rfl)
        (.reflOld rfl)

theorem Env.KillStepsOutside.cyclicResBorrowKeep (h : Env.KillStepsOutside D Δ Γ F X Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
    {τ_f_0 τ_f τ_p : BC.Ty} {τs : List BC.Ty}
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs))
    (hd : BC.LftDead (Γ.extend X []) β)
    (hw : EnvWrite Ω π (.cyclicResBorrow ℓ Α_c β₀ none τ_f_0 τ_f τ_p τs) Ω') :
    Env.KillStepsOutside D Δ Γ F X Ω' := by
  refine h.write_lower hr hw leaf_shape (fun _ => ?_) hvw (by intros; simp_all)
  simp only [Value.toBC]
  exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)

theorem Env.KillStepsOutside.resLoanKeep (h : Env.KillStepsOutside D Δ Γ F X Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value}
    (hr : EnvRead Ω π (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs))
    (hd : BC.LftDead (Γ.extend X []) α)
    (hw : EnvWrite Ω π (.resLoan res ℓ α₀ none τ_p v_c vis β₀ β τ_f τs) Ω') :
    Env.KillStepsOutside D Δ Γ F X Ω' := by
  refine h.write_lower hr hw
    (sameShape_leaf' (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => cases res with | false | true => rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => cases res with | false | true => rfl) (fun _ _ _ _ _ _ _ _ => nofun)
      (fun _ _ _ _ _ _ _ _ => nofun))
    (fun _ => ?_) hvw (by intros; simp_all)
  cases res with
  | false =>
      cases vis with | false | true => exact .reflOld (by simp only [Value.toBC])
  | true =>
      simp only [Value.toBC]
      exact .resLoan rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl) (.reflOld rfl) (.reflOld rfl)

/-- `end_Ξ(α)` is equal to `α` in `K` when every lifetime dead in `Ξ` is dead in `K`. -/
theorem BC.LftEq.endLft_of_dead {Ξ K : BC.LftCtx}
    (hdead : ∀ a, BC.LftDead Ξ (some a) → BC.LftDead K (some a)) (α : Option Lifetime) :
    BC.LftEq K α (Ξ.endLft α) := by
  by_cases hd : BC.LftDead Ξ α
  · rw [BC.LftCtx.endLft, if_pos hd]
    cases α with
    | none => exact ⟨.reflOld rfl, .reflOld rfl⟩
    | some a => exact ⟨.deadLe (hdead a hd), .deadLe (.emptyDead rfl)⟩
  · rw [BC.LftCtx.endLft, if_neg hd]
    exact ⟨.reflOld rfl, .reflOld rfl⟩

theorem Env.KillStepsOutside.activatedResBorrow (h : Env.KillStepsOutside D Δ Γ F X Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {Ξ : BC.LftCtx} (hdead : ∀ a, BC.LftDead Ξ (some a) → BC.LftDead (Γ.extend X []) (some a))
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v_b : Value}
    (hr : EnvRead Ω π (.activatedResBorrow α τ_p β τ_f v_b))
    (hw : EnvWrite Ω π (.activatedResBorrow (Ξ.endLft α) τ_p (Ξ.endLft β) τ_f v_b) Ω') :
    Env.KillStepsOutside D Δ Γ F X Ω' := by
  refine h.write_lower hr hw leaf_shape (fun _ => ?_) hvw (by intros; simp_all)
  simp only [Value.toBC]
  exact .resBorrow rfl rfl (BC.LftEq.endLft_of_dead hdead α).2
    (BC.LftEq.endLft_of_dead hdead β).1 (.reflOld rfl) (.reflOld rfl)

theorem Env.KillStepsOutside.activatedResLoan (h : Env.KillStepsOutside D Δ Γ F X Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {Ξ : BC.LftCtx} (hdead : ∀ a, BC.LftDead Ξ (some a) → BC.LftDead (Γ.extend X []) (some a))
    {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} {v_l : Value}
    (hr : EnvRead Ω π (.activatedResLoan α τ_p τ_c β τ_f v_l))
    (hw : EnvWrite Ω π (.activatedResLoan (Ξ.endLft α) τ_p τ_c (Ξ.endLft β) τ_f v_l) Ω') :
    Env.KillStepsOutside D Δ Γ F X Ω' := by
  refine h.write_lower hr hw leaf_shape (fun _ => ?_) hvw (by intros; simp_all)
  simp only [Value.toBC]
  exact .resLoan rfl rfl (BC.LftEq.endLft_of_dead hdead α).1
    (BC.LftEq.endLft_of_dead hdead β).2 (.reflOld rfl) (.reflOld rfl) (.reflOld rfl)

/-- ReorgEnd-MutableBorrow-Keep: the borrow written needs its live form (`hkeep`) when it is
    tracked (initial lifetime in `F`, not frozen in `Γ`). -/
theorem Env.KillStepsOutside.mutBorrowKeep (h : Env.KillStepsOutside D Δ Γ F X Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)) (hd : BC.LftDead (Γ.extend X []) α)
    (hkeep : ¬ Ω.VisiblePath π → Ω.OutsideCurFrame π → α₀ ∈ F → α₀ ∉ Γ.frozen →
      HasType D Δ (Γ.extend X []) ∅ v_c τ_p)
    (hw : EnvWrite Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) Ω') :
    Env.KillStepsOutside D Δ Γ F X Ω' := by
  refine h.write_lower hr hw leaf_shape
    (fun _ => by
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)) hvw ?_
  intro ℓ' a₀ a p₀ p w hnew hnv hout hF hfr _
  simp only [Value.mutBorrow.injEq] at hnew
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hnew
  have hnv₀ : ¬ Ω.VisiblePath π :=
    fun hv => hnv ((hw.visiblePath_iff π (Path.ne_append_cons' π)).mpr hv)
  exact ⟨fun _ => hkeep hnv₀ hout hF hfr, fun hh => absurd rfl hh⟩

end Lowering

/-! ### Enlarging the cyclic sets -/

/-- The kill-steps outside the current frame only see the cyclic sets through their BC views,
    which do not store them. -/
theorem Env.KillStepsOutside.of_cyclicSetsEq {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {X : List Lifetime} {Ω Ω' : Env}
    (h : Env.KillStepsOutside D Δ Γ F X Ω) (heq : Env.CyclicSetsEq Ω Ω') :
    Env.KillStepsOutside D Δ Γ F X Ω' := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  obtain ⟨v, hv, he⟩ := EnvRead.cyclicSetsEq hr heq.symm
  simp only [Value.eraseCyclicSets] at he
  obtain ⟨u, rfl, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he.symm
  have hfold₀ : α = none ∨ ¬ Ω.InsideFoldedHiding π_b α₀ := by
    refine hfold.imp_right fun hn hi => hn (Env.InsideFoldedHiding.of_prefixReads'
      (fun Q e S T n αs τs υs ηs ζ φ hP hrQ => ?_) hi)
    obtain ⟨x, hx, hex⟩ := EnvRead.cyclicSetsEq hrQ heq
    cases x with
    | adt T' n' c' αs' τs' υs' ηs' ζ' φ' =>
        simp only [Value.eraseCyclicSets, Value.adt.injEq] at hex
        obtain ⟨rfl, rfl, rfl, rfl, rfl, -, rfl, rfl, rfl⟩ := hex
        exact ⟨Q, e, S, τs, υs', hP, hx⟩
    | bot o τ =>
        cases o with
        | none => simp [Value.eraseCyclicSets] at hex
        | some u₀ => simp [Value.eraseCyclicSets] at hex
    | deadMutBorrow _ _ _ _ _ o =>
        cases o with
        | none => simp [Value.eraseCyclicSets] at hex
        | some u₀ => simp [Value.eraseCyclicSets] at hex
    | deadShrBorrow _ _ _ o =>
        cases o with
        | none => simp [Value.eraseCyclicSets] at hex
        | some u₀ => simp [Value.eraseCyclicSets] at hex
    | _ => simp [Value.eraseCyclicSets] at hex
  obtain ⟨hn, hs⟩ := h π_b ℓ α₀ α τ_p_0 τ_p u hv
    (fun hvis => hnv ((heq.visiblePath_iff π_b).mp hvis))
    ((heq.outsideCurFrame_iff π_b).mpr hout) hF hfr hfold₀
  have hnh : Ω'.InsideFoldedNotHiding π_b α₀ → Ω.InsideFoldedNotHiding π_b α₀ := by
    rintro ⟨ρ, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hvf, hrQ, hη, hυ, hvυ⟩
    obtain ⟨x, hx, hex⟩ := EnvRead.cyclicSetsEq hrQ heq.symm
    cases x with
    | adt T' n' c' αs' τs' υs' ηs' ζ' φ' =>
        simp only [Value.eraseCyclicSets, Value.adt.injEq] at hex
        obtain ⟨rfl, rfl, rfl, rfl, rfl, hυs, rfl, rfl, rfl⟩ := hex
        rw [Values.eraseCyclicSets_eq_map, Values.eraseCyclicSets_eq_map] at hυs
        have hk := congrArg (fun l => l[k]?) hυs
        simp only [List.getElem?_map, hυ, Option.map_some] at hk
        obtain ⟨υ', hυ', he'⟩ := Option.map_eq_some_iff.mp hk.symm
        refine ⟨ρ, k, S, T, n, αs, τs, υs', ηs, ζ, φ, υ', hpos, hQ,
          (heq.visiblePathUpToFolded_iff ρ).mpr hvf, hx, hη, hυ', ?_⟩
        rw [← Value.visibleAlong_eraseCyclicSets, he', Value.visibleAlong_eraseCyclicSets]
        exact hvυ
    | bot o τ =>
        cases o with
        | none => simp [Value.eraseCyclicSets] at hex
        | some u₀ => simp [Value.eraseCyclicSets] at hex
    | deadMutBorrow _ _ _ _ _ o =>
        cases o with
        | none => simp [Value.eraseCyclicSets] at hex
        | some u₀ => simp [Value.eraseCyclicSets] at hex
    | deadShrBorrow _ _ _ o =>
        cases o with
        | none => simp [Value.eraseCyclicSets] at hex
        | some u₀ => simp [Value.eraseCyclicSets] at hex
    | _ => simp [Value.eraseCyclicSets] at hex
  exact ⟨fun hα => (hn (hα.imp_right hnh)).of_eraseCyclicSets hu.symm,
    fun hα => (hs hα).of_eraseCyclicSets hu.symm⟩

theorem Env.CyclicSetsEq.outFrames {Ω Ω' : Env} (h : Env.CyclicSetsEq Ω Ω') :
    Env.CyclicSetsEq Ω.outFrames Ω'.outFrames := by
  unfold Env.CyclicSetsEq at h ⊢
  rw [← Env.eraseCyclicSets_outFrames, ← Env.eraseCyclicSets_outFrames, h]

/-- ReorgEnd-EnlargeCyclicSets on the caller's frames. -/
theorem Env.KillStepsOutside.enlargeCyclicSets_outFrames {Δ : TyVarCtx} {Γ Ξ : BC.LftCtx}
    {F : Finset Lifetime} {X : List Lifetime} {Ω Ω' : Env}
    (h : Env.KillStepsOutside D Δ Γ F X Ω.outFrames) (he : EnlargeCyclicSets Ξ Ω Ω') :
    Env.KillStepsOutside D Δ Γ F X Ω'.outFrames :=
  h.of_cyclicSetsEq (EnlargeCyclicSets.cyclicSetsEq he).outFrames

/-! ### Single writes on the caller's frames -/

/-- Updating a binding of the current frame leaves the outer frames alone. -/
theorem Env.outFrames_update_of_lt :
    ∀ (Ω : Env) (i : Nat) (v : Value), i < Ω.curFrame.bindings.length →
      (Ω.update i v).outFrames = Ω.outFrames
  | ⟨[], _⟩, _, _, h => by simp [Env.curFrame, Env.bindings] at h
  | ⟨.frame :: _, _⟩, _, _, h => by simp [Env.curFrame, Env.bindings] at h
  | ⟨.binding b w :: rest, _⟩, 0, v, _ => rfl
  | ⟨.binding b w :: rest, U⟩, i + 1, v, h => by
      have hrest : i < (Env.mk rest U).curFrame.bindings.length := by
        simpa [Env.curFrame, Env.bindings] using h
      exact Env.outFrames_update_of_lt ⟨rest, U⟩ i v hrest

/-- **A single write of the callee on the caller's frames**: a write in the current frame keeps
    them; a write outside it is the same write on `Ω.outFrames` (at the shifted position), where
    the per-rule lemmas of this file apply (`hstep`). -/
theorem Env.KillStepsOutside.outFrames_of_write {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {X : List Lifetime} {Ω Ω' : Env} {π : Path} {old new : Value}
    (h : Env.KillStepsOutside D Δ Γ F X Ω.outFrames) (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π new Ω')
    (hstep : ∀ π' : Path, EnvRead Ω.outFrames π' old → EnvWrite Ω.outFrames π' new Ω'.outFrames →
      Env.KillStepsOutside D Δ Γ F X Ω'.outFrames) :
    Env.KillStepsOutside D Δ Γ F X Ω'.outFrames := by
  by_cases hc : π.pos < Ω.curFrame.bindings.length
  · cases hw with
    | base _ _ hΩ =>
        subst hΩ
        rw [Env.outFrames_update_of_lt Ω _ _ hc]
        exact h
  · have hle : Ω.curFrame.bindings.length ≤ π.pos := by omega
    exact hstep _ (hr.outFrames_of_ge hle) (hw.outFrames_of_ge hle)

/-! ### From the state of the caller's frames -/

/-- **The kill-steps outside the current frame from the state** (G-frame in the caller's
    context, `reports/bc3-gframe.md` §1.3): when the bindings of `E` are well formed in the
    reference context `K = Γ ∪ {X, ∅}`, with valid lifetimes, live hidden lifetimes and droppable
    anonymous bindings, every tracked borrow has its kill-step at its current lifetime
    (`Env.killStep_or_typedContainer`), hence both forms; what remains is the borrows below an
    anchored value or a typed container visible up to folded values (`hres`). Every step that
    keeps these facts (the moving rules writing into the caller's frames, MB-Keep included) keeps
    `Env.KillStepsOutside`. -/
theorem Env.KillStepsOutside.of_state {Δ : TyVarCtx} {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {E : Env} {ad : Bool} (hD : D.WellFormed)
    (hwfb : ∀ p ∈ E.bindings, p.2.WellFormed D Δ (Γ.extend X []) ∅ ad)
    (hlive : ∀ η ∈ E.hidden, η ∈ (Γ.extend X []).live)
    (hanon : Env.AnonDroppable D Δ (Γ.extend X []) E)
    (hres : ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value) (π_y : Path) (y : Value) (e : PathElem) (c : Value)
      (R : PathElems),
      EnvRead E π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ E.VisiblePath π_b →
      E.OutsideCurFrame π_b → α₀ ∈ F → α₀ ∉ Γ.frozen →
      EnvRead E π_y y → y.IsTypedContainer → (y.IsAnchored ∨ E.VisiblePathUpToFolded π_y) →
      y.childAt e = some c → Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → π_y.pos = π_b.pos →
      π_b.projs = π_y.projs ++ e :: R →
      ((α = none ∨ E.InsideFoldedNotHiding π_b α₀) → HasType D Δ (Γ.extend X []) ∅ w τ_p) ∧
      (α ≠ none → HasType D Δ ((Γ.extend X []).killOpt (some α₀)) ∅ w τ_p)) :
    Env.KillStepsOutside D Δ Γ F X E := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr _
  set K := Γ.extend X []
  have hfrK : α₀ ∉ K.frozen := by
    rw [BC.LftCtx.extend_nil_frozen]
    exact hfr
  have hres' := fun π_y y e c R h₁ h₂ h₀ h₃ h₄ h₅ h₆ =>
    hres π_b ℓ α₀ α τ_p_0 τ_p w π_y y e c R hr hnv hout hF hfr h₁ h₂ h₀ h₃ h₄ h₅ h₆
  rcases Env.killStep_or_typedContainer hD hwfb hlive hanon hr hnv (.inl hfrK) with hk |
    ⟨π_y, y, e, c, R, h₁, h₂, h₀, h₃, h₄, h₅, h₆⟩
  · obtain ⟨Α, hv⟩ : ∃ Α, (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).WellFormed D Δ K Α true := by
      cases hr with
      | base hl hrd =>
          obtain ⟨⟨b, root⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
          change root = _ at hroot
          subst hroot
          exact (hwfb _ (List.mem_of_getElem? hget)).read hrd hD
    refine ⟨fun ha => ?_, fun _ => HasType.kill_le hk hv.1⟩
    rcases ha with rfl | hi
    · exact hk
    · obtain ⟨⟨fp, Q⟩, k, S₀, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hvf, hrf, -, hυ, -⟩ := id hi
      have hr' : EnvRead E ⟨fp, Q ++ PathElem.field k :: S₀⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
        obtain ⟨bp, bP⟩ := π_b
        change fp = bp at hpos
        subst hpos
        change bP = Q ++ PathElem.field k :: S₀ at hQ
        rwa [hQ] at hr
      obtain ⟨m, hm, hmr⟩ := EnvRead.split hr'
      obtain rfl := EnvRead.det hm hrf
      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hmr
      exact (hres' ⟨fp, Q⟩ _ (PathElem.field k) d S₀ hrf (.inl rfl) (.inr hvf) hd hdr hpos
        hQ).1 (.inr hi)
  · exact hres' π_y y e c R h₁ h₂ h₀ h₃ h₄ h₅ h₆

/-- **MB-Keep on a tracked caller borrow, from the state**: the live form `hkeep` of
    `Env.KillStepsOutside.mutBorrowKeep` follows from the kill-step at the current lifetime,
    dead in `K`, under the state facts of `Env.KillStepsOutside.of_state` (up to its residual). -/
theorem Env.KillStepsOutside.keep_of_state {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {X : List Lifetime} {E : Env} {ad : Bool} (hD : D.WellFormed)
    (hwfb : ∀ p ∈ E.bindings, p.2.WellFormed D Δ (Γ.extend X []) ∅ ad)
    (hlive : ∀ η ∈ E.hidden, η ∈ (Γ.extend X []).live)
    (hanon : Env.AnonDroppable D Δ (Γ.extend X []) E) {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hr : EnvRead E π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)) (hd : BC.LftDead (Γ.extend X []) α)
    (hnv : ¬ E.VisiblePath π) (hfr : α₀ ∉ Γ.frozen)
    (hres : ∀ (π_y : Path) (y : Value) (e : PathElem) (c : Value) (R : PathElems),
      EnvRead E π_y y → y.IsTypedContainer → (y.IsAnchored ∨ E.VisiblePathUpToFolded π_y) →
      y.childAt e = some c → Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) → π_y.pos = π.pos →
      π.projs = π_y.projs ++ e :: R → HasType D Δ (Γ.extend X []) ∅ v_c τ_p) :
    HasType D Δ (Γ.extend X []) ∅ v_c τ_p := by
  have hfrK : α₀ ∉ (Γ.extend X []).frozen := by
    rw [BC.LftCtx.extend_nil_frozen]
    exact hfr
  rcases Env.killStep_or_typedContainer hD hwfb hlive hanon hr hnv (.inl hfrK) with hk |
    ⟨π_y, y, e, c, R, h₁, h₂, h₀, h₃, h₄, h₅, h₆⟩
  · unfold HasType at hk ⊢
    exact hk.mono (BC.Ctx.Le.kill_dead hd)
  · exact hres π_y y e c R h₁ h₂ h₀ h₃ h₄ h₅ h₆

/-- **`Env.KillStepsOutside.of_state` for the caller's frames of a callee state**: the liveness
    of the hidden lifetimes comes from the callee's own state (`X = hidden(Ω)`); the
    well-formedness and droppability of the caller's bindings in `K = Γ ∪ {X, ∅}` are the
    remaining premises. -/
theorem Env.KillStepsOutside.outFrames_of_state {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {Ω : Env} {ad : Bool} (hD : D.WellFormed)
    (hwfb : ∀ p ∈ Ω.outFrames.bindings, p.2.WellFormed D Δ (Γ.extend Ω.hidden []) ∅ ad)
    (hanon : Env.AnonDroppable D Δ (Γ.extend Ω.hidden []) Ω.outFrames)
    (hres : ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value) (π_y : Path) (y : Value) (e : PathElem) (c : Value)
      (R : PathElems),
      EnvRead Ω.outFrames π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.outFrames.VisiblePath π_b →
      Ω.outFrames.OutsideCurFrame π_b → α₀ ∈ F → α₀ ∉ Γ.frozen →
      EnvRead Ω.outFrames π_y y → y.IsTypedContainer →
      (y.IsAnchored ∨ Ω.outFrames.VisiblePathUpToFolded π_y) →
      y.childAt e = some c → Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → π_y.pos = π_b.pos →
      π_b.projs = π_y.projs ++ e :: R →
      ((α = none ∨ Ω.outFrames.InsideFoldedNotHiding π_b α₀) →
        HasType D Δ (Γ.extend Ω.hidden []) ∅ w τ_p) ∧
      (α ≠ none → HasType D Δ ((Γ.extend Ω.hidden []).killOpt (some α₀)) ∅ w τ_p)) :
    Env.KillStepsOutside D Δ Γ F Ω.hidden Ω.outFrames :=
  Env.KillStepsOutside.of_state hD hwfb
    (fun η hη => by
      obtain ⟨p, hp, hη'⟩ := List.mem_flatMap.mp hη
      exact (BC.LftCtx.extend_nil_live _ _ η).2
        (Or.inr (List.mem_flatMap.mpr ⟨p, Env.mem_bindings_of_mem_outFrames hp, hη'⟩)))
    hanon hres

end BorrowCheck.LLBCA

end
