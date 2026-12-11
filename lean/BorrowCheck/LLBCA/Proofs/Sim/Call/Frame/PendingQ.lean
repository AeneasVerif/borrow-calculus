module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.LandingSource

/-!
# The pending run carry for F-a1 (round m33)

`reports/bc3-inv-mbkeep.md` §2.2 (F-a1, approved) and `reports/bc3-w2-m32.md` §2.2: during the
End run of a callee, a mutable borrow landed by a give-back inside a folded value not hiding its
initial lifetime (IFNH), with a live view, may lack the live form of the outer kill-steps until
the post-phase walk's landing wrap (crate `AtkF15GB`). The run carries the kill-steps with that
live form possibly **pending** at a set of positions `Pd`: `Env.KillStepsOutsideQ` is
`Env.KillStepsOutside` whose live-form clause, for a live-viewed subject, may instead have its
position in `Pd` (dead-viewed subjects are never pending). The twins of the lowering lemmas of
`Reorg/EndLifetimes/Core/KillStepsOuter.lean` keep a fixed `Pd` (positions are stable along
lowering writes). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (m33): **the outer kill-steps with pending live forms**: `Env.KillStepsOutside`
    whose live-form clause, for a subject with a view, may instead have its position in `Pd`. -/
def Env.KillStepsOutsideQ (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (F : Finset Lifetime)
    (X : List Lifetime) (Pd : Path → Prop) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    Ω.OutsideCurFrame π_b → α₀ ∈ F → α₀ ∉ Γ.frozen →
    (α = none ∨ ¬ Ω.InsideFoldedHiding π_b α₀) →
    ((α = none ∨ Ω.InsideFoldedNotHiding π_b α₀) →
      HasType D Δ (Γ.extend X []) ∅ w τ_p ∨ (α ≠ none ∧ Pd π_b)) ∧
    (α ≠ none → HasType D Δ ((Γ.extend X []).killOpt (some α₀)) ∅ w τ_p)

namespace Env.KillStepsOutsideQ

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {F : Finset Lifetime} {X : List Lifetime} {Ω : Env}

theorem of_plain {Pd : Path → Prop} (h : Env.KillStepsOutside D Δ Γ F X Ω) :
    Env.KillStepsOutsideQ D Δ Γ F X Pd Ω :=
  fun π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold =>
    have h' := h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
    ⟨fun hc => .inl (h'.1 hc), h'.2⟩

theorem plain (h : Env.KillStepsOutsideQ D Δ Γ F X (fun _ => False) Ω) :
    Env.KillStepsOutside D Δ Γ F X Ω :=
  fun π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold =>
    have h' := h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
    ⟨fun hc => (h'.1 hc).resolve_right fun hh => hh.2, h'.2⟩

theorem mono_pd {Pd Pd' : Path → Prop} (h : Env.KillStepsOutsideQ D Δ Γ F X Pd Ω)
    (hPd : ∀ ρ, Pd ρ → Pd' ρ) : Env.KillStepsOutsideQ D Δ Γ F X Pd' Ω :=
  fun π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold =>
    have h' := h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
    ⟨fun hc => (h'.1 hc).imp_right fun hh => ⟨hh.1, hPd _ hh.2⟩, h'.2⟩

end Env.KillStepsOutsideQ

private theorem Path.ne_append_cons_q (π : Path) (e : PathElem) (S : PathElems) :
    π ≠ π ++ (e :: S) := by
  intro h
  have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs h
  simp at h'

/-- **`Env.KillStepsOutside.write_lower` with pending live forms** (the pending positions fixed). -/
theorem Env.KillStepsOutsideQ.write_lower {Δ : TyVarCtx} {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {Ω Ω' : Env} {Pd : Path → Prop} (h : Env.KillStepsOutsideQ D Δ Γ F X Pd Ω) {π : Path}
    {old new : Value} (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hs : old.SameShape new)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Γ.extend X []) Α new.toBC old.toBC)
    (hvw : Env.VariantsWf D Δ Ω)
    (hat : ∀ ℓ α₀ α τ_p_0 τ_p w, new = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      ¬ Ω'.VisiblePath π → Ω.OutsideCurFrame π → α₀ ∈ F → α₀ ∉ Γ.frozen →
      (α = none ∨ ¬ Ω'.InsideFoldedHiding π α₀) →
      ((α = none ∨ Ω'.InsideFoldedNotHiding π α₀) →
        HasType D Δ (Γ.extend X []) ∅ w τ_p ∨ (α ≠ none ∧ Pd π)) ∧
      (α ≠ none → HasType D Δ ((Γ.extend X []).killOpt (some α₀)) ∅ w τ_p)) :
    Env.KillStepsOutsideQ D Δ Γ F X Pd Ω' := by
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
          exact ⟨fun ha => (hn₀ (hnh ha)).imp (hty hle) id, fun ha => hty
            (fun Α => (hle Α).mono (BC.Ctx.Le.kill_self _ _)) (hs₀ ha)⟩


section Lowering

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {F : Finset Lifetime} {X : List Lifetime}
  {Ω Ω' : Env} {π : Path} {Pd : Path → Prop}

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
theorem Env.KillStepsOutsideQ.deadMutBorrow (h : Env.KillStepsOutsideQ D Δ Γ F X Pd Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v? : Option Value}
    (hr : EnvRead Ω π (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v?))
    (hd : BC.LftDead (Γ.extend X []) α)
    (hw : EnvWrite Ω π (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c v?) Ω') :
    Env.KillStepsOutsideQ D Δ Γ F X Pd Ω' := by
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
theorem Env.KillStepsOutsideQ.deadShrBorrow (h : Env.KillStepsOutsideQ D Δ Γ F X Pd Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {α : Option Lifetime} {τ₀ τ : BC.Ty} {v? : Option Value}
    (hr : EnvRead Ω π (.deadShrBorrow α τ₀ τ v?)) (hd : BC.LftDead (Γ.extend X []) α)
    (hw : EnvWrite Ω π (.deadShrBorrow none τ₀ τ v?) Ω') :
    Env.KillStepsOutsideQ D Δ Γ F X Pd Ω' := by
  cases v? with
  | none =>
      refine h.write_lower hr hw leaf_shape (fun _ => ?_) hvw (by intros; simp_all)
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl)
  | some _ =>
      refine h.write_lower hr hw leaf_shape (fun _ => ?_) hvw (by intros; simp_all)
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl)

theorem Env.KillStepsOutsideQ.shrBorrowKeep (h : Env.KillStepsOutsideQ D Δ Γ F X Pd Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Ty} {α : Option Lifetime} {τ : BC.Ty}
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ)) (hd : BC.LftDead (Γ.extend X []) α)
    (hw : EnvWrite Ω π (.shrBorrow ℓ α₀ τ₀ none τ) Ω') :
    Env.KillStepsOutsideQ D Δ Γ F X Pd Ω' := by
  refine h.write_lower hr hw leaf_shape (fun _ => ?_) hvw (by intros; simp_all)
  simp only [Value.toBC]
  exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl)

/-- ReorgEnd-SharedBorrow-Kill, with the current lifetime dead in `K` (it is below the dead
    initial lifetime). -/
theorem Env.KillStepsOutsideQ.shrBorrowKill (h : Env.KillStepsOutsideQ D Δ Γ F X Pd Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Ty} {α : Option Lifetime} {τ : BC.Ty}
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ)) (hd : BC.LftDead (Γ.extend X []) α)
    (hw : EnvWrite Ω π (.deadShrBorrow none τ₀ τ none) Ω') :
    Env.KillStepsOutsideQ D Δ Γ F X Pd Ω' := by
  refine h.write_lower hr hw leaf_shape (fun _ => ?_) hvw (by intros; simp_all)
  simp only [Value.toBC]
  exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl)

theorem Env.KillStepsOutsideQ.shrLoan (h : Env.KillStepsOutsideQ D Δ Γ F X Pd Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v : Value}
    (hr : EnvRead Ω π (.shrLoan vis ℓ α v)) (hw : EnvWrite Ω π (.shrLoan vis ℓ none v) Ω') :
    Env.KillStepsOutsideQ D Δ Γ F X Pd Ω' := by
  refine h.write_lower hr hw leaf_shape (fun _ => ?_) hvw (by intros; simp_all)
  cases vis with
  | false => exact .reflOld (by simp only [Value.toBC])
  | true =>
      simp only [Value.toBC]
      exact .shrLoanOld rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)

theorem Env.KillStepsOutsideQ.fakeMutLoan (h : Env.KillStepsOutsideQ D Δ Γ F X Pd Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {α : Option Lifetime} {v : Value}
    (hr : EnvRead Ω π (.fakeMutLoan α v)) (hw : EnvWrite Ω π (.fakeMutLoan none v) Ω') :
    Env.KillStepsOutsideQ D Δ Γ F X Pd Ω' := by
  refine h.write_lower hr hw leaf_shape (fun _ => ?_) hvw (by intros; simp_all)
  simp only [Value.toBC]
  exact .mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)

/-- ReorgEnd-CyclicMutableBorrow-Keep, with the dropped lifetime dead in `K`. -/
theorem Env.KillStepsOutsideQ.cyclicMutBorrowKeep (h : Env.KillStepsOutsideQ D Δ Γ F X Pd Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value}
    (hr : EnvRead Ω π (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hd : BC.LftDead (Γ.extend X []) α)
    (hw : EnvWrite Ω π (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v_c) Ω') :
    Env.KillStepsOutsideQ D Δ Γ F X Pd Ω' := by
  refine h.write_lower hr hw leaf_shape (fun _ => ?_) hvw (by intros; simp_all)
  simp only [Value.toBC]
  exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)

/-- ReorgEnd-PinnedMutableBorrow-Reset, with the dropped current lifetime dead in `K`. -/
theorem Env.KillStepsOutsideQ.pinnedMutBorrowReset (h : Env.KillStepsOutsideQ D Δ Γ F X Pd Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c : BC.Ty} {v_c : Value}
    (hr : EnvRead Ω π (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c))
    (hd : BC.LftDead (Γ.extend X []) β)
    (hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p τ_c v_c) Ω') :
    Env.KillStepsOutsideQ D Δ Γ F X Pd Ω' := by
  refine h.write_lower hr hw leaf_shape (fun _ => ?_) hvw (by intros; simp_all)
  simp only [Value.toBC]
  exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)

theorem Env.KillStepsOutsideQ.cyclicMutLoan (h : Env.KillStepsOutsideQ D Δ Γ F X Pd Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hr : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs))
    (hw : EnvWrite Ω π (.cyclicMutLoan vis ℓ Α_c none τ_f τs) Ω') :
    Env.KillStepsOutsideQ D Δ Γ F X Pd Ω' := by
  refine h.write_lower hr hw leaf_shape (fun _ => ?_) hvw (by intros; simp_all)
  cases vis with
  | false => exact .reflOld (by simp only [Value.toBC])
  | true =>
      simp only [Value.toBC]
      exact .mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)

theorem Env.KillStepsOutsideQ.resBorrowKeep (h : Env.KillStepsOutsideQ D Δ Γ F X Pd Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β : Option Lifetime}
    {τ_p τ_f_0 τ_f : BC.Ty} {τs : List BC.Ty}
    (hr : EnvRead Ω π (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f))
    (hd : BC.LftDead (Γ.extend X []) β)
    (hw : EnvWrite Ω π (.resBorrow res ℓ α₀ α τ_p τs β₀ none τ_f_0 τ_f) Ω') :
    Env.KillStepsOutsideQ D Δ Γ F X Pd Ω' := by
  refine h.write_lower hr hw leaf_shape (fun _ => ?_) hvw (by intros; simp_all)
  cases res with
  | false =>
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
  | true =>
      simp only [Value.toBC]
      exact .resBorrow (α := some α) (α' := some α) rfl rfl (.reflOld rfl) (.deadLe hd) (.reflOld rfl)
        (.reflOld rfl)

theorem Env.KillStepsOutsideQ.cyclicResBorrowKeep (h : Env.KillStepsOutsideQ D Δ Γ F X Pd Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
    {τ_f_0 τ_f τ_p : BC.Ty} {τs : List BC.Ty}
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs))
    (hd : BC.LftDead (Γ.extend X []) β)
    (hw : EnvWrite Ω π (.cyclicResBorrow ℓ Α_c β₀ none τ_f_0 τ_f τ_p τs) Ω') :
    Env.KillStepsOutsideQ D Δ Γ F X Pd Ω' := by
  refine h.write_lower hr hw leaf_shape (fun _ => ?_) hvw (by intros; simp_all)
  simp only [Value.toBC]
  exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)

theorem Env.KillStepsOutsideQ.resLoanKeep (h : Env.KillStepsOutsideQ D Δ Γ F X Pd Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value}
    (hr : EnvRead Ω π (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs))
    (hd : BC.LftDead (Γ.extend X []) α)
    (hw : EnvWrite Ω π (.resLoan res ℓ α₀ none τ_p v_c vis β₀ β τ_f τs) Ω') :
    Env.KillStepsOutsideQ D Δ Γ F X Pd Ω' := by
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
theorem BC.LftEq.endLft_of_dead_q {Ξ K : BC.LftCtx}
    (hdead : ∀ a, BC.LftDead Ξ (some a) → BC.LftDead K (some a)) (α : Option Lifetime) :
    BC.LftEq K α (Ξ.endLft α) := by
  by_cases hd : BC.LftDead Ξ α
  · rw [BC.LftCtx.endLft, if_pos hd]
    cases α with
    | none => exact ⟨.reflOld rfl, .reflOld rfl⟩
    | some a => exact ⟨.deadLe (hdead a hd), .deadLe (.emptyDead rfl)⟩
  · rw [BC.LftCtx.endLft, if_neg hd]
    exact ⟨.reflOld rfl, .reflOld rfl⟩

theorem Env.KillStepsOutsideQ.activatedResBorrow (h : Env.KillStepsOutsideQ D Δ Γ F X Pd Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {Ξ : BC.LftCtx} (hdead : ∀ a, BC.LftDead Ξ (some a) → BC.LftDead (Γ.extend X []) (some a))
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v_b : Value}
    (hr : EnvRead Ω π (.activatedResBorrow α τ_p β τ_f v_b))
    (hw : EnvWrite Ω π (.activatedResBorrow (Ξ.endLft α) τ_p (Ξ.endLft β) τ_f v_b) Ω') :
    Env.KillStepsOutsideQ D Δ Γ F X Pd Ω' := by
  refine h.write_lower hr hw leaf_shape (fun _ => ?_) hvw (by intros; simp_all)
  simp only [Value.toBC]
  exact .resBorrow rfl rfl (BC.LftEq.endLft_of_dead_q hdead α).2
    (BC.LftEq.endLft_of_dead_q hdead β).1 (.reflOld rfl) (.reflOld rfl)

theorem Env.KillStepsOutsideQ.activatedResLoan (h : Env.KillStepsOutsideQ D Δ Γ F X Pd Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {Ξ : BC.LftCtx} (hdead : ∀ a, BC.LftDead Ξ (some a) → BC.LftDead (Γ.extend X []) (some a))
    {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} {v_l : Value}
    (hr : EnvRead Ω π (.activatedResLoan α τ_p τ_c β τ_f v_l))
    (hw : EnvWrite Ω π (.activatedResLoan (Ξ.endLft α) τ_p τ_c (Ξ.endLft β) τ_f v_l) Ω') :
    Env.KillStepsOutsideQ D Δ Γ F X Pd Ω' := by
  refine h.write_lower hr hw leaf_shape (fun _ => ?_) hvw (by intros; simp_all)
  simp only [Value.toBC]
  exact .resLoan rfl rfl (BC.LftEq.endLft_of_dead_q hdead α).1
    (BC.LftEq.endLft_of_dead_q hdead β).2 (.reflOld rfl) (.reflOld rfl) (.reflOld rfl)

/-- ReorgEnd-MutableBorrow-Keep: the borrow written needs its live form (`hkeep`) when it is
    tracked (initial lifetime in `F`, not frozen in `Γ`). -/
theorem Env.KillStepsOutsideQ.mutBorrowKeep (h : Env.KillStepsOutsideQ D Δ Γ F X Pd Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)) (hd : BC.LftDead (Γ.extend X []) α)
    (hkeep : ¬ Ω.VisiblePath π → Ω.OutsideCurFrame π → α₀ ∈ F → α₀ ∉ Γ.frozen →
      HasType D Δ (Γ.extend X []) ∅ v_c τ_p)
    (hw : EnvWrite Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) Ω') :
    Env.KillStepsOutsideQ D Δ Γ F X Pd Ω' := by
  refine h.write_lower hr hw leaf_shape
    (fun _ => by
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)) hvw ?_
  intro ℓ' a₀ a p₀ p w hnew hnv hout hF hfr _
  simp only [Value.mutBorrow.injEq] at hnew
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hnew
  have hnv₀ : ¬ Ω.VisiblePath π :=
    fun hv => hnv ((hw.visiblePath_iff π (Path.ne_append_cons_q π)).mpr hv)
  exact ⟨fun _ => .inl (hkeep hnv₀ hout hF hfr), fun hh => absurd rfl hh⟩

end Lowering

/-- The pending kill-steps up to the cyclic sets. -/
theorem Env.KillStepsOutsideQ.of_cyclicSetsEq {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {X : List Lifetime} {Ω Ω' : Env}
    {Pd : Path → Prop} (h : Env.KillStepsOutsideQ D Δ Γ F X Pd Ω) (heq : Env.CyclicSetsEq Ω Ω') :
    Env.KillStepsOutsideQ D Δ Γ F X Pd Ω' := by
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
  exact ⟨fun hα => (hn (hα.imp_right hnh)).imp (fun h' => h'.of_eraseCyclicSets hu.symm) id,
    fun hα => (hs hα).of_eraseCyclicSets hu.symm⟩


end BorrowCheck.LLBCA


namespace BorrowCheck.LLBCA.Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- Proof-only (m33): **`Env.CallerKillSteps` with pending live forms** (as
    `Env.KillStepsOutsideQ`, in a given typing context `Θ`). -/
def Env.CallerKillStepsQ (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (F : Finset Lifetime)
    (Θ : BC.LftCtx) (Pd : Path → Prop) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    Ω.OutsideCurFrame π_b → α₀ ∈ F → α₀ ∉ Γ.frozen →
    (α = none ∨ ¬ Ω.InsideFoldedHiding π_b α₀) →
    ((α = none ∨ Ω.InsideFoldedNotHiding π_b α₀) →
      HasType D Δ Θ ∅ w τ_p ∨ (α ≠ none ∧ Pd π_b)) ∧
    (α ≠ none → HasType D Δ (Θ.killOpt (some α₀)) ∅ w τ_p)

/-- Proof-only (m33): `Env.CallerKillStepsBelow` with pending live forms. -/
def Env.CallerKillStepsBelowQ (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (F : Finset Lifetime) (X : List Lifetime) (Pd : Path → Prop) (Ω : Env) (π : Path) : Prop :=
  ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    EnvRead Ω (π ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath (π ++ S) →
    Ω.OutsideCurFrame (π ++ S) → α₀ ∈ F → α₀ ∉ Γ.frozen →
    (α = none ∨ ¬ Ω.InsideFoldedHiding (π ++ S) α₀) →
    ((α = none ∨ Ω.InsideFoldedNotHiding (π ++ S) α₀) →
      HasType D Δ (Γ.extend X []) ∅ w τ_p ∨ (α ≠ none ∧ Pd (π ++ S))) ∧
    (α ≠ none → HasType D Δ ((Γ.extend X []).killOpt (some α₀)) ∅ w τ_p)

namespace Env.CallerKillStepsQ

variable {Γ : BC.LftCtx} {F : Finset Lifetime} {Θ : BC.LftCtx} {Ω : Env}

theorem of_plain {Pd : Path → Prop} (h : Env.CallerKillSteps D Δ Γ F Θ Ω) :
    Env.CallerKillStepsQ D Δ Γ F Θ Pd Ω :=
  fun π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold =>
    have h' := h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
    ⟨fun hc => .inl (h'.1 hc), h'.2⟩

theorem plain (h : Env.CallerKillStepsQ D Δ Γ F Θ (fun _ => False) Ω) :
    Env.CallerKillSteps D Δ Γ F Θ Ω :=
  fun π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold =>
    have h' := h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
    ⟨fun hc => (h'.1 hc).resolve_right fun hh => hh.2, h'.2⟩

theorem mono_pd {Pd Pd' : Path → Prop} (h : Env.CallerKillStepsQ D Δ Γ F Θ Pd Ω)
    (hPd : ∀ ρ, Pd ρ → Pd' ρ) : Env.CallerKillStepsQ D Δ Γ F Θ Pd' Ω :=
  fun π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold =>
    have h' := h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
    ⟨fun hc => (h'.1 hc).imp_right fun hh => ⟨hh.1, hPd _ hh.2⟩, h'.2⟩

theorem mono_ctx {Γ' : BC.LftCtx} {F' : Finset Lifetime} {Θ' : BC.LftCtx} {Pd : Path → Prop}
    (hle : BC.Ctx.Le Θ Θ') (hF : ∀ a ∈ F', a ∉ Γ'.frozen → a ∈ F ∧ a ∉ Γ.frozen)
    (h : Env.CallerKillStepsQ D Δ Γ F Θ Pd Ω) : Env.CallerKillStepsQ D Δ Γ' F' Θ' Pd Ω := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF' hfr hfold
  obtain ⟨hF₀, hfr₀⟩ := hF α₀ hF' hfr
  obtain ⟨h₁, h₂⟩ := h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF₀ hfr₀ hfold
  exact ⟨fun hc => (h₁ hc).imp (HasType.mono hle) id,
    fun hα => HasType.mono (hle.kill (some α₀)) (h₂ hα)⟩

/-- The carried pending kill-steps in the run form. -/
theorem toRun {Ξ : BC.LftCtx} {Ω E : Env} {Pd : Path → Prop}
    (h : Env.CallerKillStepsQ D Δ Ξ.thaw F (Env.hctx Ξ.thaw Ω) Pd E) :
    Env.KillStepsOutsideQ D Δ (Env.hctx Ξ Ω).thaw F Ω.hidden Pd E :=
  h.mono_ctx (Env.hctx_thaw_le_run Ξ Ω) fun _ ha _ => ⟨ha, Finset.notMem_empty _⟩

end Env.CallerKillStepsQ

/-- The pending run form back to the carried pending kill-steps. -/
theorem Env.KillStepsOutsideQ.ofRun {Ξ : BC.LftCtx} {F : Finset Lifetime} {Ω Ω' E : Env}
    {Pd : Path → Prop} (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω')
    (h : Env.KillStepsOutsideQ D Δ (Env.hctx Ξ Ω).thaw F Ω.hidden Pd E) :
    Env.CallerKillStepsQ D Δ Ξ.thaw F (Env.hctx Ξ.thaw Ω') Pd E :=
  Env.CallerKillStepsQ.mono_ctx (Γ := (Env.hctx Ξ Ω).thaw)
    (Θ := (Env.hctx Ξ Ω).thaw.extend Ω.hidden []) (Env.hctx_run_le_thaw hK)
    (fun _ ha _ => ⟨ha, Finset.notMem_empty _⟩) h

/-- **`Env.CallerKillSteps.write_le_below` with pending live forms.** -/
theorem Env.CallerKillStepsQ.write_le_below {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {Ω Ω' : Env} {Pd : Path → Prop}
    (h : Env.CallerKillStepsQ D Δ Γ F (Γ.extend X []) Pd Ω) {π : Path}
    {old new : Value} (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Γ.extend X []) Α new.toBC old.toBC)
    (hvw : Env.VariantsWf D Δ Ω ∨ new.toBC = old.toBC)
    (hin : Env.CallerKillStepsBelowQ D Δ Γ F X Pd Ω' π) :
    Env.CallerKillStepsQ D Δ Γ F (Γ.extend X []) Pd Ω' := by
  have hout : ∀ ρ : Path, Ω'.OutsideCurFrame ρ ↔ Ω.OutsideCurFrame ρ := by
    intro ρ
    cases hw with
    | base _ _ hΩ =>
        subst hΩ
        unfold Env.OutsideCurFrame
        rw [Env.curFrame_bindings_length_update]
  intro π_b ℓ a₀ a p₀ p w hx hnv hout' hF hfr hfold
  by_cases hbelow : ∃ S : PathElems, π_b = π ++ S
  · obtain ⟨S, rfl⟩ := hbelow
    exact hin S ℓ a₀ a p₀ p w hx hnv hout' hF hfr hfold
  have hout₀ : Ω.OutsideCurFrame π_b := (hout _).mp hout'
  have hρ : ∀ (e : PathElem) (S : PathElems), π_b ≠ π ++ (e :: S) :=
    fun e S hh => hbelow ⟨e :: S, hh⟩
  have hnv₀ : ¬ Ω.VisiblePath π_b := fun hv => hnv ((hw.visiblePath_iff _ hρ).mpr hv)
  have hfold₀ : a = none ∨ ¬ Ω.InsideFoldedHiding π_b a₀ :=
    hfold.imp_right fun hn hi => hn ((hw.insideFoldedHiding_iff _ hρ).mpr hi)
  have hnh : (a = none ∨ Ω'.InsideFoldedNotHiding π_b a₀) →
      a = none ∨ Ω.InsideFoldedNotHiding π_b a₀ :=
    fun hh => hh.imp_right (hw.insideFoldedNotHiding_iff _ hρ).mp
  have hty : ∀ {K : BC.LftCtx} {u u₀ : Value},
      (∀ Α, BC.Subtype D Δ.toBC K Α u.toBC u₀.toBC) →
      HasType D Δ K ∅ u₀ p → HasType D Δ K ∅ u p := by
    intro K u u₀ hle hh
    unfold HasType at hh ⊢
    exact (hle ∅).trans hh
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
          by
            rcases hvw with hvw | heq
            · exact hw₀.subtype_back_le hread₀ hsub ((hvw _ _ hy).child (e := .deref) rfl)
            · exact fun _ => .reflOld (Write.toBC_congr hw₀ hread₀ heq)
        obtain ⟨hn₀, hs₀⟩ := h π_b ℓ a₀ a p₀ p w₀ hy hnv₀ hout₀ hF hfr hfold₀
        exact ⟨fun ha => (hn₀ (hnh ha)).imp (hty hle) id, fun ha => hty
          (fun Α => (hle Α).mono (BC.Ctx.Le.kill_self _ _)) (hs₀ ha)⟩

/-- The pending clauses below a path whose written value has no mutable borrow hold. -/
theorem Env.CallerKillStepsBelowQ.of_noMutBorrow {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {Ω Ω' : Env} {π : Path} {new : Value} {Pd : Path → Prop}
    (hw : EnvWrite Ω π new Ω') (hno : new.NoMutBorrow) :
    Env.CallerKillStepsBelowQ D Δ Γ F X Pd Ω' π := by
  intro S ℓ α₀ α τ_p_0 τ_p w hx
  obtain ⟨v₁, hv₁, hrx⟩ := EnvRead.split (π₀ := π.projs) (pos := π.pos) hx
  obtain rfl := EnvRead.det hv₁ hw.read_written
  exact absurd hrx (hno S ℓ α₀ α τ_p_0 τ_p w)

/-- The plain clauses below a path are pending ones. -/
theorem Env.CallerKillStepsBelowQ.of_plain {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {Ω : Env} {π : Path} {Pd : Path → Prop}
    (h : Env.CallerKillStepsBelow D Δ Γ F X Ω π) : Env.CallerKillStepsBelowQ D Δ Γ F X Pd Ω π :=
  fun S ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold =>
    have h' := h S ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
    ⟨fun hc => .inl (h'.1 hc), h'.2⟩

/-- **`Env.CallerKillSteps.iterate_write` with pending live forms.** -/
theorem Env.CallerKillStepsQ.iterate_write {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {Ω Ω' : Env} {π : Path} {old new : Value} (k : Nat) {Pd : Path → Prop}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Γ.extend X []) Α new.toBC old.toBC)
    (hvw : Env.VariantsWf D Δ Ω ∨ new.toBC = old.toBC)
    (hin : ∀ π', π'.pos + Env.outOffset k Ω = π.pos → π'.projs = π.projs →
      EnvWrite (Env.outFrames^[k] Ω) π' new (Env.outFrames^[k] Ω') →
      Env.CallerKillStepsBelowQ D Δ Γ F X Pd (Env.outFrames^[k] Ω') π')
    (h : Env.CallerKillStepsQ D Δ Γ F (Γ.extend X []) Pd (Env.outFrames^[k] Ω)) :
    Env.CallerKillStepsQ D Δ Γ F (Γ.extend X []) Pd (Env.outFrames^[k] Ω') := by
  rcases EnvWrite.iterate_outFrames_offset hr hw k with heq | ⟨π', hp, hq, hr', hw'⟩
  · rw [heq]
    exact h
  · exact h.write_le_below hr' hw' hsub (hvw.imp_left fun h => Env.VariantsWf.iterate_outFrames h k) (hin π' hp hq hw')


/-- Proof-only (m33): **the pending carry**: `Env.KillStepsCarry` with the pending positions `Pd k`
    at the source and `Pd' k` at the target, at every depth `k`. -/
def Env.KillStepsCarryQ (D : BC.DeclCtx) (Δ : TyVarCtx) (L Φ : Nat → Finset Lifetime)
    (Ξ : BC.LftCtx) (Ω : Env) (Ξ' : BC.LftCtx) (Ω' : Env) (Pd Pd' : Nat → Path → Prop) : Prop :=
  ∀ (k : Nat) (F : Finset Lifetime), F ⊆ L k \ Φ k →
    Env.CallerKillStepsQ D Δ Ξ.thaw F (Env.hctx Ξ.thaw Ω) (Pd k) (Env.outFrames^[k] Ω) →
    Env.CallerKillStepsQ D Δ Ξ'.thaw F (Env.hctx Ξ'.thaw Ω') (Pd' k) (Env.outFrames^[k] Ω')

namespace Env.KillStepsCarryQ

variable {L Φ : Nat → Finset Lifetime} {Ξ Ξ' Ξ'' : BC.LftCtx} {Ω Ω' Ω'' : Env}

theorem trans {Pd Pd' Pd'' : Nat → Path → Prop}
    (h : Env.KillStepsCarryQ D Δ L Φ Ξ Ω Ξ' Ω' Pd Pd')
    (h' : Env.KillStepsCarryQ D Δ L Φ Ξ' Ω' Ξ'' Ω'' Pd' Pd'') :
    Env.KillStepsCarryQ D Δ L Φ Ξ Ω Ξ'' Ω'' Pd Pd'' :=
  fun k F hF hk => h' k F hF (h k F hF hk)

theorem of_plain {Pd : Nat → Path → Prop} (h : Env.KillStepsCarry D Δ L Φ Ξ Ω Ξ' Ω') :
    Env.KillStepsCarryQ D Δ L Φ Ξ Ω Ξ' Ω' (fun _ _ => False) Pd :=
  fun k F hF hk => Env.CallerKillStepsQ.of_plain (h k F hF hk.plain)

theorem mono {Pd₀ Pd Pd' Pd₁ : Nat → Path → Prop}
    (h : Env.KillStepsCarryQ D Δ L Φ Ξ Ω Ξ' Ω' Pd Pd')
    (h₀ : ∀ k ρ, Pd₀ k ρ → Pd k ρ) (h₁ : ∀ k ρ, Pd' k ρ → Pd₁ k ρ) :
    Env.KillStepsCarryQ D Δ L Φ Ξ Ω Ξ' Ω' Pd₀ Pd₁ :=
  fun k F hF hk => (h k F hF (hk.mono_pd (h₀ k))).mono_pd (h₁ k)

end Env.KillStepsCarryQ

/-- Proof-only (m33): `Env.KillCarryBelow` with pending live forms, `Pd` at the source and `Pd'`
    below the written path at the target. -/
def Env.KillCarryBelowQ (D : BC.DeclCtx) (Δ : TyVarCtx) (L Φ : Nat → Finset Lifetime)
    (Ξ : BC.LftCtx) (Ω Ω' : Env) (π : Path) (Pd Pd' : Nat → Path → Prop) : Prop :=
  ∀ (k : Nat) (F : Finset Lifetime), F ⊆ L k \ Φ k →
    Env.CallerKillStepsQ D Δ Ξ.thaw F (Env.hctx Ξ.thaw Ω) (Pd k) (Env.outFrames^[k] Ω) →
    ∀ π' : Path, π'.pos + Env.outOffset k Ω = π.pos → π'.projs = π.projs →
      Env.CallerKillStepsBelowQ D Δ (Env.hctx Ξ Ω).thaw F Ω.hidden (Pd' k)
        (Env.outFrames^[k] Ω') π'

/-- **The pending carry across a step made of one lowering write.** -/
theorem Env.KillStepsCarryQ.one_write {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {old new : Value} {Pd Pd' : Nat → Path → Prop} (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α new.toBC old.toBC)
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω') (hPd : ∀ k ρ, Pd k ρ → Pd' k ρ)
    (hin : Env.KillCarryBelowQ D Δ L Φ Ξ Ω Ω' π Pd Pd') (hvw : Env.VariantsWf D Δ Ω ∨ new.toBC = old.toBC) :
    Env.KillStepsCarryQ D Δ L Φ Ξ Ω Ξ Ω' Pd Pd' := fun k F hF hk => by
  have hin' := hin k F hF hk
  exact Env.KillStepsOutsideQ.ofRun hK
    (Env.CallerKillStepsQ.iterate_write k hr hw
      (fun Α => (hsub Α).mono (Env.hctx_thaw_le_run Ξ Ω)) hvw
      (fun π' hp hq _ => hin' π' hp hq) (hk.toRun.mono_pd (hPd k)))

/-- **The pending carry across a step made of two lowering writes**, the first one writing no
    mutable borrow. -/
theorem Env.KillStepsCarryQ.two_writes {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω₁ Ω' : Env} {π₀ π₁ : Path} {old₀ new₀ old₁ new₁ : Value} {Pd Pd' : Nat → Path → Prop}
    (hr₀ : EnvRead Ω π₀ old₀) (hw₀ : EnvWrite Ω π₀ new₀ Ω₁)
    (hsub₀ : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α new₀.toBC old₀.toBC)
    (hno₀ : new₀.NoMutBorrow) (hr₁ : EnvRead Ω₁ π₁ old₁) (hw₁ : EnvWrite Ω₁ π₁ new₁ Ω')
    (hsub₁ : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α new₁.toBC old₁.toBC)
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω') (hPd : ∀ k ρ, Pd k ρ → Pd' k ρ)
    (hin : Env.KillCarryBelowQ D Δ L Φ Ξ Ω Ω' π₁ Pd Pd')
    (hvw : Env.VariantsWf D Δ Ω) (hvn₀ : new₀.VariantsWf D Δ.toBC) :
    Env.KillStepsCarryQ D Δ L Φ Ξ Ω Ξ Ω' Pd Pd' := fun k F hF hk => by
  have hin' := hin k F hF hk
  have h₁ := Env.CallerKillStepsQ.iterate_write k hr₀ hw₀
    (fun Α => (hsub₀ Α).mono (Env.hctx_thaw_le_run Ξ Ω)) (.inl hvw)
    (fun _ _ _ hw' => .of_noMutBorrow hw' hno₀) (hk.toRun.mono_pd (hPd k))
  refine Env.KillStepsOutsideQ.ofRun hK (Env.CallerKillStepsQ.iterate_write k hr₁ hw₁
    (fun Α => (hsub₁ Α).mono (Env.hctx_thaw_le_run Ξ Ω)) (.inl (hw₀.variantsWf hvw hvn₀))
    (fun π' hp hq _ => ?_) h₁)
  exact hin' π' (by rw [← EnvWrite.outOffset_eq hw₀ k]; exact hp) hq

/-- **The pending carry across a write keeping the hidden lifetimes**, the pending positions
    fixed, given the step on the outer frames at the depth of the write. -/
theorem Env.KillStepsCarryQ.of_write {L Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} {Ξ : BC.LftCtx} {π : Path} {old new : Value} {Pd Pd' : Nat → Path → Prop}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω') (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω')
    (hPd : ∀ k ρ, Pd k ρ → Pd' k ρ) (hvw : Env.VariantsWf D Δ Ω)
    (hstep : ∀ (F : Finset Lifetime) (E E' : Env) (π' : Path) (P : Path → Prop),
      EnvRead E π' old → EnvWrite E π' new E' → Env.VariantsWf D Δ E →
      Env.KillStepsOutsideQ D Δ (Env.hctx Ξ Ω).thaw F Ω.hidden P E →
      Env.KillStepsOutsideQ D Δ (Env.hctx Ξ Ω).thaw F Ω.hidden P E') :
    Env.KillStepsCarryQ D Δ L Φ Ξ Ω Ξ Ω' Pd Pd' := by
  intro k F _ hk
  rcases EnvWrite.iterate_outFrames hr hw k with heq | ⟨π', hr', hw'⟩
  · rw [heq]
    exact Env.KillStepsOutsideQ.ofRun hK (hk.toRun.mono_pd (hPd k))
  · exact Env.KillStepsOutsideQ.ofRun hK (hstep F _ _ π' (Pd' k) hr' hw'
      (Env.VariantsWf.iterate_outFrames hvw k) (hk.toRun.mono_pd (hPd k)))


/-- Proof-only (m33): **the positions of a step's landed pending subjects**, at depth `k`: below
    the place `π_w` of the last write of a give-back of the step (`Env.GiveBackLast_oft`), a
    mutable borrow with a view inside a folded value not hiding its initial lifetime (IFNH), in
    the state the step reaches — F-a1's pending class, live-viewed half
    (`reports/bc3-inv-mbkeep.md` §2.2). -/
def Env.LandedAtM33 (D : BC.DeclCtx) (Δ : TyVarCtx) (K : BC.LftCtx) (Ω Ω' : Env) (k : Nat)
    (q : Path) : Prop :=
  ∃ (Ω₁ : Env) (π_w : Path) (new : Value) (π' : Path) (S : PathElems),
    Env.GiveBackLast_oft D Δ K Ω Ω' Ω₁ π_w new ∧ π'.pos + Env.outOffset k Ω = π_w.pos ∧
    π'.projs = π_w.projs ∧ q = π' ++ S ∧
    ∃ (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead (Env.outFrames^[k] Ω') q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧
      (Env.outFrames^[k] Ω').InsideFoldedNotHiding q α₀

/-- Proof-only (m33): the pending positions after a step: the source's and the step's landed
    ones. -/
abbrev Env.PdStepM33 (D : BC.DeclCtx) (Δ : TyVarCtx) (K : BC.LftCtx) (Ω Ω' : Env)
    (Pd : Nat → Path → Prop) : Nat → Path → Prop :=
  fun k q => Pd k q ∨ Env.LandedAtM33 D Δ K Ω Ω' k q

/-- Proof-only (m33): **the landed pending positions of a run** from `s` to `t` in the context
    `K`: those of one of its steps (`Env.LandedAtM33`). Round m48 (w3): the run up to the landing
    step is well-formed at each source (the checked run's, `ReorgEnd.Checked`), so that the
    identifiers are unique there (the run-level arrival invariant, `Cleanup/RunArrival.lean`). -/
def Env.RunLandedM33 (D : BC.DeclCtx) (Δ : TyVarCtx) (K : BC.LftCtx) (s t : Env) (k : Nat)
    (q : Path) : Prop :=
  ∃ u u' : Env,
    Relation.ReflTransGen (fun a b => Env.WellFormed D Δ K a true ∧ DirectReorgEnd D Δ K a b) s u ∧
    Env.WellFormed D Δ K u true ∧ DirectReorgEnd D Δ K u u' ∧ ReorgEnd D Δ K u' t ∧
    Env.LandedAtM33 D Δ K u u' k q

/-- Proof-only (m33): **`Env.KillCarry` with pending live forms** (its `steps` component is the
    pending `Env.KillStepsCarryQ`; the other components are `Env.KillCarry`'s). -/
structure Env.KillCarryQ (D : BC.DeclCtx) (Δ : TyVarCtx) (L Φ : Nat → Finset Lifetime)
    (Ξ : BC.LftCtx) (Ω : Env) (Ξ' : BC.LftCtx) (Ω' : Env) (Pd Pd' : Nat → Path → Prop) :
    Prop where
  steps : Env.KillStepsCarryQ D Δ L Φ Ξ Ω Ξ' Ω' Pd Pd'
  reveal : Env.RevealCarry D Δ (fun k => L k \ Φ k) Ξ Ω Ξ' Ω'
  frz : Env.FrzCarry L Ω Ω'
  stepsV : Env.KillStepsCarryVW D Δ L Φ Ξ Ω Ξ' Ω'
  outer : Env.OuterFormsCarry D Δ L Ξ Ω Ξ' Ω'
  anch : Env.AnchCarryP_m155I L Ω Ω'

/-- Proof-only (m33): `Env.KillCarryOld` with the pending `steps` component. -/
structure Env.KillCarryOldQ (D : BC.DeclCtx) (Δ : TyVarCtx) (L Φ : Nat → Finset Lifetime)
    (Ξ : BC.LftCtx) (Ω : Env) (Ξ' : BC.LftCtx) (Ω' : Env) (Pd Pd' : Nat → Path → Prop) :
    Prop where
  steps : Env.KillStepsCarryQ D Δ L Φ Ξ Ω Ξ' Ω' Pd Pd'
  reveal : Env.RevealCarry D Δ (fun k => L k \ Φ k) Ξ Ω Ξ' Ω'
  frz : Env.FrzCarry L Ω Ω'
  stepsV : Env.KillStepsCarryVW D Δ L Φ Ξ Ω Ξ' Ω'

namespace Env.KillCarryQ

variable {L Φ : Nat → Finset Lifetime} {Ξ Ξ' Ξ'' : BC.LftCtx} {Ω Ω' Ω'' : Env}

theorem ofCarry {Pd : Nat → Path → Prop} (h : Env.KillCarry D Δ L Φ Ξ Ω Ξ' Ω') :
    Env.KillCarryQ D Δ L Φ Ξ Ω Ξ' Ω' (fun _ _ => False) Pd :=
  ⟨Env.KillStepsCarryQ.of_plain h.steps, h.reveal, h.frz, h.stepsV, h.outer, h.anch⟩

theorem trans {Pd Pd' Pd'' : Nat → Path → Prop}
    (h : Env.KillCarryQ D Δ L Φ Ξ Ω Ξ' Ω' Pd Pd') (h' : Env.KillCarryQ D Δ L Φ Ξ' Ω' Ξ'' Ω'' Pd' Pd'') :
    Env.KillCarryQ D Δ L Φ Ξ Ω Ξ'' Ω'' Pd Pd'' :=
  ⟨h.steps.trans h'.steps, h.reveal.trans h'.reveal, h.frz.trans h'.frz,
    Env.KillStepsCarryV.trans h.stepsV h'.stepsV, h.outer.trans h'.outer, h.anch.trans h'.anch⟩

theorem mono {Pd₀ Pd Pd' Pd₁ : Nat → Path → Prop}
    (h : Env.KillCarryQ D Δ L Φ Ξ Ω Ξ' Ω' Pd Pd')
    (h₀ : ∀ k ρ, Pd₀ k ρ → Pd k ρ) (h₁ : ∀ k ρ, Pd' k ρ → Pd₁ k ρ) :
    Env.KillCarryQ D Δ L Φ Ξ Ω Ξ' Ω' Pd₀ Pd₁ :=
  ⟨h.steps.mono h₀ h₁, h.reveal, h.frz, h.stepsV, h.outer, h.anch⟩

theorem refl (Ξ : BC.LftCtx) (Ω : Env) (Pd : Nat → Path → Prop) :
    Env.KillCarryQ D Δ L Φ Ξ Ω Ξ Ω Pd Pd :=
  have h := Env.KillCarry.refl (D := D) (Δ := Δ) (L := L) (Φ := Φ) Ξ Ω
  ⟨fun _ _ _ hk => hk, h.reveal, h.frz, h.stepsV, h.outer, h.anch⟩

end Env.KillCarryQ

end BorrowCheck.LLBCA.Call

end
