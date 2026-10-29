/-
  BorrowCheck.BC.Proofs.ExtCollapse — extended subtyping in `fnptr` mode is preserved by the
  collapse morphisms `LftMorph` (the extended counterpart of `SubtypeM.collapse`), in contexts
  which bind no lifetime but may consume some.

  The consumed lifetimes are tracked: the morphism must send no lifetime outside the consumed
  set of the source context into the consumed set of the target context. The
  function-pointer step re-chooses its fresh lifetimes outside the consumed lifetimes
  (`LftMorph.fnPtr_inst_step` with an avoided set). Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.ExtModeChange

@[expose] public section

namespace BorrowCheck.BC

/-! ### Lifetimes of a renamed value -/

/-- The lifetimes of a renamed list of values (`Value.lifetimes`). -/
theorem Values.foldl_lifetimes_substLifetimes (f : Lifetime → Lifetime) (τs : List Value)
    (ih : ∀ τ ∈ τs, (τ.substLifetimes f).lifetimes = τ.lifetimes.image f) :
    (τs.map (Value.substLifetimes f)).foldl
        (fun (acc : Finset Lifetime) (τ : Value) => acc ∪ τ.lifetimes) ∅ =
      (τs.foldl (fun (acc : Finset Lifetime) (τ : Value) => acc ∪ τ.lifetimes) ∅).image f := by
  have gen : ∀ (τs : List Value) (acc : Finset Lifetime),
      (∀ τ ∈ τs, (τ.substLifetimes f).lifetimes = τ.lifetimes.image f) →
      (τs.map (Value.substLifetimes f)).foldl
          (fun (acc : Finset Lifetime) (τ : Value) => acc ∪ τ.lifetimes) (acc.image f) =
        (τs.foldl (fun (acc : Finset Lifetime) (τ : Value) => acc ∪ τ.lifetimes) acc).image f := by
    intro τs
    induction τs with
    | nil => intro acc _; rfl
    | cons τ τs ihs =>
        intro acc h
        simp only [List.map_cons, List.foldl_cons]
        rw [h τ (List.mem_cons_self ..), ← Finset.image_union]
        exact ihs _ (fun τ' hτ' => h τ' (List.mem_cons_of_mem _ hτ'))
  simpa using gen τs ∅ ih

/-- The lifetimes (`lifetimes_nl`) of a renamed value. -/
theorem Value.lifetimes_substLifetimes (f : Lifetime → Lifetime) (τ : Value) :
    (τ.substLifetimes f).lifetimes = τ.lifetimes.image f := by
  induction τ using Value.induct_open with
  | lit => simp [Value.substLifetimes, Value.lifetimes]
  | var => simp [Value.substLifetimes, Value.lifetimes]
  | symbolic => simp [Value.substLifetimes, Value.lifetimes]
  | tuple τs ih =>
      simp only [Value.substLifetimes, Value.lifetimes]
      exact Values.foldl_lifetimes_substLifetimes f τs ih
  | mutBorrow α p c ihp ihc =>
      simp only [Value.substLifetimes, Value.lifetimes, ihp, ihc,
        LftVar.freeLifetimes_map_rename, Finset.image_union]
  | shrBorrow α τ ih =>
      simp only [Value.substLifetimes, Value.lifetimes, ih, LftVar.freeLifetimes_map_rename,
        Finset.image_union]
  | mutLoan α τ ih =>
      simp only [Value.substLifetimes, Value.lifetimes, ih, LftVar.freeLifetimes_map_rename,
        Finset.image_union]
  | shrLoan α τ ih =>
      simp only [Value.substLifetimes, Value.lifetimes, ih, LftVar.freeLifetimes_map_rename,
        Finset.image_union]
  | resLoan α p c β fr ihp ihc ihf =>
      simp only [Value.substLifetimes, Value.lifetimes, ihp, ihc, ihf,
        LftVar.freeLifetimes_map_rename, Finset.image_union]
  | resBorrow α p β fr ihp ihf =>
      simp only [Value.substLifetimes, Value.lifetimes, ihp, ihf,
        LftVar.freeLifetimes_map_rename, Finset.image_union]
  | box τ ih => simp only [Value.substLifetimes, Value.lifetimes, ih]
  | bot τ _ => simp [Value.substLifetimes, Value.lifetimes]
  | adt T αs τs ih =>
      simp only [Value.substLifetimes, Value.lifetimes, Finset.image_union,
        Values.foldl_lifetimes_substLifetimes f τs ih]
      congr 1
      ext x
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨α, hα, rfl⟩, hx⟩
        rcases α with _ | ⟨a⟩ | b
        · simp [LftVar.toFree?] at hx
        · simp only [Option.map_some, LftVar.rename, LftVar.toFree?, Option.toList_some,
            List.mem_singleton] at hx
          subst hx
          exact ⟨a, ⟨some (.free a), hα, by simp [LftVar.toFree?]⟩, rfl⟩
        · simp [LftVar.rename, LftVar.toFree?] at hx
      · rintro ⟨y, ⟨α, hα, hy⟩, rfl⟩
        rcases α with _ | ⟨a⟩ | b
        · simp [LftVar.toFree?] at hy
        · simp only [LftVar.toFree?, Option.toList_some, List.mem_singleton] at hy
          subst hy
          exact ⟨_, ⟨some (.free y), hα, rfl⟩, by simp [LftVar.rename, LftVar.toFree?]⟩
        · simp [LftVar.toFree?] at hy
  | cons T n τs υs _ ihυ =>
      simp only [Value.substLifetimes, Value.lifetimes,
        Values.foldl_lifetimes_substLifetimes f υs ihυ]
  | fnPtr n C τs τ ihs ih _ =>
      rw [Value.substLifetimes_fnPtr]
      simp only [Value.lifetimes, Finset.image_union, ih,
        Values.foldl_lifetimes_substLifetimes f τs ihs,
        LftVarConstraint.lifetimes_substLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.substLifetimes, Value.lifetimes, ih₀, ih₁, Finset.image_union]

/-! ### Redirecting a lifetime foreign to the context -/

/-- **Redirecting a lifetime absent from a context.** Along a weakening `Ξ ≤ Ξ'`, the map
    sending a lifetime `γ` of no constraint of `Ξ` (dead in `Ξ`) to a lifetime `γ₁` absent
    from `Ξ'` (dead in `Ξ'`), and fixing every other lifetime, is a collapse morphism. -/
theorem LftMorph.redirect {Ξ Ξ' : LftCtx} (h : Ctx.Le Ξ Ξ') {γ γ₁ : Lifetime}
    (hγ : γ ∉ Ξ.lifetimes) (hγ₁ : γ₁ ∉ Ξ'.lifetimes) :
    LftMorph (Option.map (fun x => if x = γ then γ₁ else x)) Ξ Ξ' := by
  have hfix : ∀ x ∈ Ξ.lifetimes, (if x = γ then γ₁ else x) = x := fun x hx =>
    if_neg (fun (he : x = γ) => hγ (he ▸ hx))
  refine ⟨fun k hk => ?_, fun x hx => ?_, rfl, ⟨{γ, γ₁}, fun x hx => ?_⟩⟩
  · have h₁ : k.shorter ∈ Ξ.lifetimes := by
      simp only [LftCtx.lifetimes, LftConstraint.lifetimes, Finset.mem_union, Finset.mem_image]
      exact Or.inr (Or.inl ⟨k, hk, rfl⟩)
    have h₂ : k.longer ∈ Ξ.lifetimes := by
      simp only [LftCtx.lifetimes, LftConstraint.lifetimes, Finset.mem_union, Finset.mem_image]
      exact Or.inr (Or.inr ⟨k, hk, rfl⟩)
    simp only [Option.map_some, hfix _ h₁, hfix _ h₂]
    exact h.1 k hk
  · by_cases hx' : x = γ
    · subst hx'
      simp only [Option.map_some]
      refine .mem (fun hl => hγ₁ ?_)
      simp only [LftCtx.lifetimes, Finset.mem_union]
      exact Or.inl (Or.inl hl)
    · simp only [Option.map_some, if_neg hx']
      exact h.2 x hx
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    refine ⟨by simp only [Option.map_some, if_neg hx.1], fun a ha => ?_⟩
    rcases a with _ | y
    · cases ha
    · simp only [Option.map_some, Option.some.injEq] at ha ⊢
      by_cases hy : y = γ
      · rw [if_pos hy] at ha
        exact absurd ha.symm hx.2
      · rw [if_neg hy] at ha
        exact ha

/-! ### Collapse data between contexts binding no lifetime -/

/-- A collapse `σ` from `Γ` to `Γ'`: a morphism of the lifetime contexts, `Γ'` binds no
    lifetime and consumes at most what `Γ` consumes, and `σ` sends no lifetime outside the
    consumed lifetimes of `Γ` to a consumed lifetime of `Γ'`. Proof-only. -/
def ExtLftCtx.CollapseOk (σ : Lifetime → Lifetime) (Γ Γ' : ExtLftCtx) : Prop :=
  LftMorph (Option.map σ) Γ.ctx Γ'.ctx ∧ Γ'.exists = ∅ ∧ Γ'.consumed ⊆ Γ.consumed ∧
    ∀ x, x ∉ Γ.consumed → σ x ∉ Γ'.consumed

namespace ExtLftCtx.CollapseOk

variable {σ : Lifetime → Lifetime} {Γ Γ' : ExtLftCtx}

theorem of_eq (h : CollapseOk σ Γ Γ') {Γ₁ Γ₁' : ExtLftCtx} (hctx : Γ₁.ctx = Γ.ctx)
    (hY : Γ₁.consumed = Γ.consumed) (hctx' : Γ₁'.ctx = Γ'.ctx) (hX' : Γ₁'.exists = ∅)
    (hY' : Γ₁'.consumed = Γ'.consumed) : CollapseOk σ Γ₁ Γ₁' := by
  refine ⟨?_, hX', ?_, ?_⟩
  · rw [hctx, hctx']
    exact h.1
  · rw [hY, hY']
    exact h.2.2.1
  · rw [hY, hY']
    exact h.2.2.2

theorem forbidden_eq {Γ₀ : ExtLftCtx} (hX : Γ₀.exists = ∅) : Γ₀.forbidden = Γ₀.consumed := by
  simp [ExtLftCtx.forbidden, hX]

theorem sealed (h : CollapseOk σ Γ Γ') (hX : Γ.exists = ∅) : CollapseOk σ Γ.seal Γ'.seal :=
  h.of_eq rfl (forbidden_eq hX) rfl rfl (forbidden_eq h.2.1)

theorem restrict (h : CollapseOk σ Γ Γ') (hX : Γ.exists = ∅) (α α' : Option Lifetime) :
    CollapseOk σ (Γ.restrict α) (Γ'.restrict α') :=
  h.of_eq rfl (by simp [ExtLftCtx.restrict, hX]) rfl (by simp [ExtLftCtx.restrict, h.2.1])
    (by simp [ExtLftCtx.restrict, h.2.1])

theorem restrict_exists (hX : Γ.exists = ∅) (α : Option Lifetime) : (Γ.restrict α).exists = ∅ := by
  simp [ExtLftCtx.restrict, hX]

theorem split (h : CollapseOk σ Γ Γ') (hX : Γ.exists = ∅) {Γs : List ExtLftCtx}
    (hs : Γ.Split Γs) (k : Nat) (hk : k < Γs.length) :
    Γs[k].exists = ∅ ∧ CollapseOk σ Γs[k] Γ' := by
  have hsub : Γs[k].exists = ∅ := by
    apply Finset.subset_empty.mp
    intro y hy
    rw [← hX]
    exact hs.2.1 (Finset.mem_biUnion.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, hy⟩)
  refine ⟨hsub, h.of_eq (hs.ctx_eq k hk) ?_ rfl h.2.1 rfl⟩
  have hc := hs.2.2.2 ⟨k, hk⟩
  simp only [Fin.getElem_fin] at hc
  rw [hc, hX]
  simp

theorem notForbidden (h : CollapseOk σ Γ Γ') (hX : Γ.exists = ∅) {α : Option Lifetime}
    (hα : Γ.NotForbidden α) : Γ'.NotForbidden (α.map σ) := by
  intro a ha hm
  rcases α with _ | x
  · cases ha
  · simp only [Option.map_some, Option.some.injEq] at ha
    subst ha
    rw [forbidden_eq h.2.1] at hm
    have hx : x ∉ Γ.consumed := by
      rw [← forbidden_eq hX]
      exact hα x rfl
    exact h.2.2.2 x hx hm

theorem noForbidden (h : CollapseOk σ Γ Γ') (hX : Γ.exists = ∅) {τ : Value}
    (hτ : Γ.NoForbidden τ) : Γ'.NoForbidden (τ.substLifetimes σ) := by
  unfold ExtLftCtx.NoForbidden at hτ ⊢
  rw [forbidden_eq hX] at hτ
  rw [forbidden_eq h.2.1, Value.lifetimes_substLifetimes]
  apply Finset.eq_empty_of_forall_notMem
  intro y hy
  obtain ⟨hy₁, hy₂⟩ := Finset.mem_inter.mp hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy₁
  have hxY : x ∉ Γ.consumed := fun hm =>
    Finset.notMem_empty x (hτ ▸ Finset.mem_inter.mpr ⟨hx, hm⟩)
  exact h.2.2.2 x hxY hy₂

end ExtLftCtx.CollapseOk

theorem ExtSubtypeMode.extAdtMode_fnptr (T_d : TypeDecl) (j : Nat) :
    T_d.extAdtMode j ExtSubtypeMode.fnptr.strict = .fnptr := by
  unfold TypeDecl.extAdtMode
  split_ifs
  · rfl
  · rfl

private theorem ExtSubtypeMode.not_isShared_fnptr : ¬ ExtSubtypeMode.fnptr.IsShared := by
  rintro (h | ⟨_, h⟩)
  · cases h
  · cases h

/-! ### The collapse -/

/-- **Collapse of extended subtyping in `fnptr` mode**, in contexts which bind no lifetime:
    a derivation at `Γ` maps along `σ` to a derivation at `Γ'` (at any enclosing shared-loan
    set: no `fnptr`-mode rule reads it) when `ExtLftCtx.CollapseOk σ Γ Γ'`. As for
    `SubtypeM.collapse`, the function-pointer cases choose fresh lifetimes at `Γ'`
    (`LftMorph.fnPtr_inst_step`), here outside the consumed lifetimes. -/
theorem ExtSubtype.collapse_fnptr {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {τ τ' : Value} (h : ExtSubtype D Δ Γ Α m τ τ') (hX : Γ.exists = ∅)
    (hm : m = .fnptr) {σ : Lifetime → Lifetime} {Γ' : ExtLftCtx}
    (hok : ExtLftCtx.CollapseOk σ Γ Γ') (Α' : LftSet) :
    ExtSubtype D Δ Γ' Α' .fnptr (τ.substLifetimes σ) (τ'.substLifetimes σ) := by
  revert hX hm σ Γ' hok Α'
  apply ExtSubtype.recAll
    (motive_1 := fun Γ _ m τ τ' _ => Γ.exists = ∅ → m = .fnptr →
      ∀ {σ : Lifetime → Lifetime} {Γ' : ExtLftCtx}, ExtLftCtx.CollapseOk σ Γ Γ' →
      ∀ (Α' : LftSet), ExtSubtype D Δ Γ' Α' .fnptr (τ.substLifetimes σ) (τ'.substLifetimes σ))
    (motive_2 := fun Γ m p τ τ' _ => Γ.exists = ∅ → m = .fnptr →
      ∀ {σ : Lifetime → Lifetime} {Γ' : ExtLftCtx}, ExtLftCtx.CollapseOk σ Γ Γ' →
      ExtSubtypeV D Δ Γ' .fnptr p (τ.substLifetimes σ) (τ'.substLifetimes σ))
    (motive_3 := fun _ _ _ _ _ _ => True) (t := h)
  case refl =>
    intro _ _ _ _ _ _ he₀ he₁ hnf hX _ σ Γ' hok Α'
    subst he₀ he₁
    exact .refl rfl rfl (hok.noForbidden hX hnf)
  case literalValue =>
    intro _ _ _ _ _ _ he₀ he₁ _ _ σ Γ' _ Α'
    subst he₀ he₁
    simpa [Value.substLifetimes, Literal.Val.toType] using
      (ExtSubtype.literalValue (D := D) (Δ := Δ) (Γ := Γ') (Α := Α') (m := .fnptr) rfl rfl)
  case transRule =>
    intro _ _ _ _ _ _ _ _ ih₀ ih₁ hX hm σ Γ' hok Α'
    exact .transRule (ih₀ rfl hm (hok.sealed hX) Α') (ih₁ rfl hm (hok.sealed hX) Α')
  case mutBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hge hnf _ _ ihp ihc hX hm σ Γ' hok Α'
    subst he₀ he₁ hm
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutBorrow rfl rfl (hok.1.lftLe hge) ⟨hok.notForbidden hX hnf.1, hok.notForbidden hX hnf.2⟩
      (ihp rfl rfl (hok.sealed hX) ∅) (ihc hX rfl hok _)
  case shrBorrow =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hge hnf _ ih hX hm σ Γ' hok Α'
    subst he₀ he₁ hm
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .shrBorrow rfl rfl (hok.1.lftLe hge) ⟨hok.notForbidden hX hnf.1, hok.notForbidden hX hnf.2⟩
      (ih rfl rfl (hok.sealed hX) ∅)
  case mutLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hle hnf _ ih hX hm σ Γ' hok Α'
    subst he₀ he₁ hm
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutLoan rfl rfl (hok.1.lftLe hle) ⟨hok.notForbidden hX hnf.1, hok.notForbidden hX hnf.2⟩
      (ih rfl rfl (hok.sealed hX) Α')
  case resBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hle hge hnf _ _ ihp ihf hX hm σ Γ' hok Α'
    subst he₀ he₁ hm
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .resBorrow rfl rfl (hok.1.lftLe hle) (hok.1.lftLe hge)
      ⟨hok.notForbidden hX hnf.1, hok.notForbidden hX hnf.2.1, hok.notForbidden hX hnf.2.2.1,
        hok.notForbidden hX hnf.2.2.2⟩
      (ihp rfl rfl (hok.sealed hX) _) (ihf rfl rfl (hok.sealed hX) ∅)
  case resBorrowActivate =>
    intro _ _ _ _ _ _ _ _ _ _ _ hne _ _ _ hm
    exact absurd hm hne
  case resBorrowRight =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hnf hX _ σ Γ' hok Α'
    subst he₀ he₁
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .resBorrowRight rfl rfl ⟨hok.notForbidden hX hnf.1, hok.notForbidden hX hnf.2⟩
  case resLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hge hle hnf _ _ _ ihp ihc ihf hX hm σ Γ' hok Α'
    subst he₀ he₁ hm
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .resLoan rfl rfl (hok.1.lftLe hge) (hok.1.lftLe hle)
      ⟨hok.notForbidden hX hnf.1, hok.notForbidden hX hnf.2.1, hok.notForbidden hX hnf.2.2.1,
        hok.notForbidden hX hnf.2.2.2⟩
      (ihp rfl rfl (hok.sealed hX) ∅) (ihc hX rfl hok _) (ihf rfl rfl (hok.sealed hX) Α')
  case resLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hne _ _ _ _ _ _ _ _ _ hm
    exact absurd hm hne
  case resLoanDeadRight =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hne _ _ _ _ _ _ _ hm
    exact absurd hm hne
  case shrLoan =>
    intro _ _ _ _ _ α _ _ _ he₀ he₁ hle hnf _ ih hX hm σ Γ' hok Α'
    subst he₀ he₁
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .shrLoan rfl rfl (hok.1.lftLe hle) ⟨hok.notForbidden hX hnf.1, hok.notForbidden hX hnf.2⟩
      (ih (ExtLftCtx.CollapseOk.restrict_exists hX α) hm (hok.restrict hX α _) _)
  case shrLoanSubsumed =>
    intro _ _ _ _ _ _ _ _ _ _ _ hne _ _ _ _ _ _ hm
    exact absurd hm hne
  case box =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ ih hX hm σ Γ' hok Α'
    subst he₀ he₁
    simp only [Value.substLifetimes]
    exact .box rfl rfl (ih hX hm hok Α')
  case bot =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ hc hfn _ _ hm σ Γ' _ Α'
    subst he₀ he₁
    obtain ⟨τ'', rfl⟩ := hfn hm
    simp only [Value.substLifetimes]
    have hc' := Compat.substLifetimes σ hc
    simp only [Value.substLifetimes] at hc'
    exact .bot rfl rfl (.bot rfl) hc' (fun _ => ⟨τ''.substLifetimes σ, rfl⟩)
  case mutLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ _ _ hne _ _ _ _ hm
    exact absurd hm hne
  case shrLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ _ _ hne _ _ _ _ hm
    exact absurd hm hne
  case mutLoanRight =>
    intro _ _ _ _ _ _ _ _ _ _ hne _ _ _ _ _ _ hm
    exact absurd hm hne
  case mutLoanSame =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hnf _ ih hX hm σ Γ' hok Α'
    subst he₀ he₁ hm
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutLoanSame rfl rfl (hok.notForbidden hX hnf) (ih rfl rfl (hok.sealed hX) Α')
  case shrLoanRight =>
    intro _ _ _ _ _ α _ _ he₀ he₁ hnf _ ih hX hm σ Γ' hok Α'
    subst he₀ he₁
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .shrLoanRight rfl rfl (hok.notForbidden hX hnf)
      (ih (ExtLftCtx.CollapseOk.restrict_exists hX α) hm (hok.restrict hX α _) _)
  case tuple =>
    intro _ _ _ _ _ τs _ Γs he₀ he₁ hlen hsplit hlenΓ _ ih hX hm σ Γ' hok Α'
    subst he₀ he₁
    simp only [Value.substLifetimes]
    refine .tuple rfl rfl (by simpa using hlen) (ExtLftCtx.split_replicate hok.2.1 τs.length)
      (by simp) (fun i hi => ?_)
    have hi₀ : i < τs.length := by simpa using hi
    obtain ⟨hXk, hokk⟩ := hok.split hX hsplit i (by omega)
    have h := ih i hi₀ hXk hm hokk Α'
    simpa only [List.getElem_map, List.getElem_replicate] using h
  case adt =>
    intro _ _ _ _ _ _ T_d αs _ τs _ he₀ he₁ hd hlenα hlenτ hcomp hnfα hnfτ _ ih hX hm σ Γ' hok Α'
    subst he₀ he₁ hm
    simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
    refine .adt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ) (fun i hi => ?_)
      (fun i hi => ?_) (fun j hj => ?_) (fun j hj => ?_)
    · have hi₀ : i < αs.length := by simpa using hi
      simpa only [List.getElem_map] using hok.1.lftComp (hcomp i hi₀)
    · have hi₀ : i < αs.length := by simpa using hi
      simpa only [List.getElem_map] using
        (⟨hok.notForbidden hX (hnfα i hi₀).1, hok.notForbidden hX (hnfα i hi₀).2⟩ :
          Γ'.NotForbidden _ ∧ Γ'.NotForbidden _)
    · have hj₀ : j < τs.length := by simpa using hj
      simpa only [List.getElem_map] using
        (⟨hok.noForbidden hX (hnfτ j hj₀).1, hok.noForbidden hX (hnfτ j hj₀).2⟩ :
          Γ'.NoForbidden _ ∧ Γ'.NoForbidden _)
    · have hj₀ : j < τs.length := by simpa using hj
      have h := ih j hj₀ rfl (ExtSubtypeMode.extAdtMode_fnptr T_d j) (hok.sealed hX)
      rw [ExtSubtypeMode.extAdtMode_fnptr T_d j]
      simpa only [List.getElem_map] using h
  case cons =>
    intro _ _ _ _ _ _ _ _ _ υs _ Γs he₀ he₁ hlenτ hc hlenυ hsplit hlenΓ _ ih hX hm σ Γ' hok Α'
    subst he₀ he₁
    simp only [Value.substLifetimes]
    refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_) (by simpa using hlenυ)
      (ExtLftCtx.split_replicate hok.2.1 υs.length) (by simp) (fun k hk => ?_)
    · simpa only [List.getElem_map] using
        Compat.substLifetimes σ (hc j (by simpa using hj))
    · have hk₀ : k < υs.length := by simpa using hk
      obtain ⟨hXk, hokk⟩ := hok.split hX hsplit k (by omega)
      have h := ih k hk₀ hXk hm hokk Α'
      simpa only [List.getElem_map, List.getElem_replicate] using h
  case consAdt =>
    intro Γ _ _ _ _ _ T_d n _ _ _ υs τf γs Γs he₀ he₁ hd hlenα hlenτ hc hn hlenγ hsub _ hnfα hnfτ hf
      hlenυ hsplit hlenΓ _ ih hX hm σ Γ' hok Α'
    have hγs : γs = [] := by
      rw [hX] at hsub
      exact List.eq_nil_iff_forall_not_mem.mpr fun x hx =>
        Finset.notMem_empty x (hsub (List.mem_toFinset.mpr hx))
    subst hγs he₀ he₁
    have hX₁ : (Γ.withExists (Γ.exists \ ([] : List Lifetime).toFinset)).exists = ∅ := by
      simp [ExtLftCtx.withExists, hX]
    have hok₁ : ExtLftCtx.CollapseOk σ (Γ.withExists (Γ.exists \ ([] : List Lifetime).toFinset))
        (Γ'.withExists (Γ'.exists \ ([] : List Lifetime).toFinset)) :=
      hok.of_eq rfl rfl rfl (by simp [ExtLftCtx.withExists, hok.2.1]) rfl
    simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
    refine .consAdt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ) (fun j hj => ?_) hn
      (γs := []) hlenγ (by simp) List.nodup_nil (fun i hi => ?_) (fun j hj => ?_)
      (by simpa using TypeDecl.fieldTypes_substLifetimes (σ := σ) hf) (by simpa using hlenυ)
      (ExtLftCtx.split_replicate hok₁.2.1 υs.length) (by simp) (fun k hk hk' => ?_)
    · simpa only [List.getElem_map] using
        Compat.substLifetimes σ (hc j (by simpa using hj))
    · simpa only [List.getElem_map] using hok.notForbidden hX (hnfα i (by simpa using hi))
    · simpa only [List.getElem_map] using hok.noForbidden hX (hnfτ j (by simpa using hj))
    · have hk₀ : k < υs.length := by simpa using hk
      have hk₁ : k < τf.length := by simpa using hk'
      obtain ⟨hXk, hokk⟩ := hok₁.split hX₁ hsplit k (by omega)
      have h := ih k hk₀ hk₁ hXk hm hokk Α'
      simpa only [List.getElem_map, List.getElem_replicate] using h
  case adtStruct =>
    intro Γ _ _ _ _ _ T_d _ _ _ υs τf γs Γs he₀ he₁ hd hlenα hone hlenτ hc hlenγ hsub _ hnfα
      hnfτ hf hlenυ hsplit hlenΓ _ ih hX hm σ Γ' hok Α'
    have hγs : γs = [] := by
      rw [hX] at hsub
      exact List.eq_nil_iff_forall_not_mem.mpr fun x hx =>
        Finset.notMem_empty x (hsub (List.mem_toFinset.mpr hx))
    subst hγs he₀ he₁
    have hX₁ : (Γ.withExists (Γ.exists \ ([] : List Lifetime).toFinset)).exists = ∅ := by
      simp [ExtLftCtx.withExists, hX]
    have hok₁ : ExtLftCtx.CollapseOk σ (Γ.withExists (Γ.exists \ ([] : List Lifetime).toFinset))
        (Γ'.withExists (Γ'.exists \ ([] : List Lifetime).toFinset)) :=
      hok.of_eq rfl rfl rfl (by simp [ExtLftCtx.withExists, hok.2.1]) rfl
    simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
    refine .adtStruct rfl rfl hd (by simpa using hlenα) hone (by simpa using hlenτ)
      (fun j hj => ?_) (γs := []) hlenγ (by simp) List.nodup_nil (fun i hi => ?_) (fun j hj => ?_)
      (by simpa using TypeDecl.fieldTypes_substLifetimes (σ := σ) hf) (by simpa using hlenυ)
      (ExtLftCtx.split_replicate hok₁.2.1 υs.length) (by simp) (fun k hk hk' => ?_)
    · simpa only [List.getElem_map] using
        Compat.substLifetimes σ (hc j (by simpa using hj))
    · simpa only [List.getElem_map] using hok.notForbidden hX (hnfα i (by simpa using hi))
    · simpa only [List.getElem_map] using hok.noForbidden hX (hnfτ j (by simpa using hj))
    · have hk₀ : k < υs.length := by simpa using hk
      have hk₁ : k < τf.length := by simpa using hk'
      obtain ⟨hXk, hokk⟩ := hok₁.split hX₁ hsplit k (by omega)
      have h := ih k hk₀ hk₁ hXk hm hokk Α'
      simpa only [List.getElem_map, List.getElem_replicate] using h
  case fnPtr =>
    intro Γ _ _ _ _ _ τ_fn τ'_fn γ δ n n' _ C' τs τs' _ _ βs ιs hnf₀ hnf₁ hγ hΓ₁ hv₀ hv₁ hlen
      hfr hC' hΓ₂ hδ hΓ₃ hιlen hιlive hC hsat _ _ ihargs ihret hX hm σ Γ' hok Α'
    subst hm hΓ₁ hΓ₂ hΓ₃
    unfold Value.replaceDead at hv₀ hv₁
    have hF : Γ.forbidden = Γ.consumed := ExtLftCtx.CollapseOk.forbidden_eq hX
    have hF' : Γ'.forbidden = Γ'.consumed := ExtLftCtx.CollapseOk.forbidden_eq hok.2.1
    have hsub₃ : ∀ {A A' : Finset Lifetime} (B C : Finset Lifetime), A ⊆ A' →
        A ∪ B ∪ C ⊆ A' ∪ B ∪ C := fun B C hA =>
      Finset.union_subset_union (Finset.union_subset_union hA subset_rfl) subset_rfl
    have hγ₀ : γ ∉ Γ.ctx.lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes := fun h =>
      hγ (hsub₃ _ _ (Finset.subset_union_left (s₂ := Γ.consumed)) h)
    have hγZ : γ ∉ Γ.consumed := fun h => hγ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right Γ.ctx.lifetimes h)))
    have hY₁ : Γ.consumed ⊆ Γ.forbidden := Finset.subset_union_right
    have hfr₀ : Fresh n' βs ((Γ.ctx.freshBelow γ).lifetimes ∪ τ_fn.allLifetimes ∪
        τ'_fn.allLifetimes) := Fresh.of_forall hfr.1 hfr.2.1 fun β hβ hmem =>
      hfr.not_mem hβ (hsub₃ _ _ (Finset.subset_union_left (s₂ := Γ.forbidden)) hmem)
    have hβZ : ∀ β ∈ βs, β ∉ Γ.consumed := fun β hβ hmem => hfr.not_mem hβ
      (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right ((Γ.ctx.freshBelow γ).lifetimes) (hY₁ hmem))))
    have hδ₀ : δ ∉ ((Γ.ctx.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).lifetimes ∪ τ_fn.allLifetimes ∪
        τ'_fn.allLifetimes := fun hmem =>
      hδ (hsub₃ _ _ (Finset.subset_union_left (s₂ := Γ.forbidden)) hmem)
    have hδZ : δ ∉ Γ.consumed := fun hmem => hδ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right (((Γ.ctx.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).lifetimes) (hY₁ hmem))))
    obtain ⟨γ', δ', βs', σ₂, C₂, C₂', τs₂, τs₂', τ₂, τ₂', hγ', hw₀, hw₁, hfr', hcl', hδ', hm₂,
      hlive', hclι, hsat', hlen₀, hlen₁, hτs', hτs, hτ', hτ, hγ'Z₀, hδ'Z₀, hβ'Z₀, hσ₂Z⟩ :=
      hok.1.fnPtr_inst_step hγ₀ hv₀ hv₁ hfr₀ hC' hδ₀ hιlive hsat hγZ hβZ hδZ ∅
    have hγ'Z : γ' ∉ Γ.consumed := fun h => hγ'Z₀ (Finset.mem_union_left _ h)
    have hδ'Z : δ' ∉ Γ.consumed := fun h => hδ'Z₀ (Finset.mem_union_left _ h)
    have hβ'Z : ∀ β ∈ βs', β ∉ Γ.consumed := fun β hβ h => hβ'Z₀ β hβ (Finset.mem_union_left _ h)
    have hsplit₃ : ∀ {x : Lifetime} {A Y B C : Finset Lifetime}, x ∈ A ∪ Y ∪ B ∪ C →
        x ∈ A ∪ B ∪ C ∨ x ∈ Y := fun hmem => by
      rcases Finset.mem_union.mp hmem with h | h
      · rcases Finset.mem_union.mp h with h | h
        · rcases Finset.mem_union.mp h with h | h
          · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ h))
          · exact Or.inr h
        · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      · exact Or.inl (Finset.mem_union_right _ h)
    have hY₁' : Γ'.forbidden ⊆ Γ'.consumed := hF'.le
    have hγ'' : γ' ∉ Γ'.lifetimes ∪ (τ_fn.substLifetimes σ).allLifetimes ∪
        (τ'_fn.substLifetimes σ).allLifetimes := fun hmem => by
      rcases hsplit₃ (A := Γ'.ctx.lifetimes) (Y := Γ'.consumed) hmem with h | h
      · exact hγ' h
      · exact hγ'Z (hok.2.2.1 h)
    have hfr'' : Fresh n' βs' ((Γ'.seal.freshBelow γ').lifetimes ∪
        (τ_fn.substLifetimes σ).allLifetimes ∪ (τ'_fn.substLifetimes σ).allLifetimes) :=
      Fresh.of_forall hfr'.1 hfr'.2.1 fun β hβ hmem => by
        rcases hsplit₃ (A := (Γ'.ctx.freshBelow γ').lifetimes) (Y := Γ'.forbidden) hmem with h | h
        · exact hfr'.not_mem hβ h
        · exact hβ'Z β hβ (hok.2.2.1 (hY₁' h))
    have hδ'' : δ' ∉ ((Γ'.seal.freshBelow γ').extend βs'
        (LftVarConstraint.openFree (βs'.map some) C₂')).lifetimes ∪
        (τ_fn.substLifetimes σ).allLifetimes ∪ (τ'_fn.substLifetimes σ).allLifetimes :=
      fun hmem => by
        rcases hsplit₃ (A := ((Γ'.ctx.freshBelow γ').extend βs'
          (LftVarConstraint.openFree (βs'.map some) C₂')).lifetimes) (Y := Γ'.forbidden) hmem
          with h | h
        · exact hδ' h
        · exact hδ'Z (hok.2.2.1 (hY₁' h))
    have hX₃ : (((Γ.seal.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ).exists = ∅ := by
      simp [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal]
    have hok₃ : ExtLftCtx.CollapseOk σ₂ (((Γ.seal.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ)
        (((Γ'.seal.freshBelow γ').extend βs'
          (LftVarConstraint.openFree (βs'.map some) C₂')).freshBelow δ') := by
      refine ⟨hm₂, by simp [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal], ?_, ?_⟩
      · simp only [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal, hF, hF']
        exact hok.2.2.1
      · simp only [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal, hF, hF']
        intro x hx
        rcases hσ₂Z x hx with h | ⟨y, hy, h⟩
        · rw [h]
          exact fun hmem => hγ'Z (hok.2.2.1 hmem)
        · rw [h]
          exact hok.2.2.2 y hy
    refine .fnPtr (ιs := ιs.map σ₂) (hok.noForbidden hX hnf₀) (hok.noForbidden hX hnf₁) hγ''
      rfl hw₀ hw₁ (by omega) hfr'' hcl' rfl hδ'' rfl (by simp only [List.length_map, hιlen])
      hlive' (hclι hC) hsat' ?_ ?_
    · intro k hk
      have hk₀ : k < τs.length := by omega
      have hk₁ : k < τs'.length := by omega
      have ih := ihargs k hk₀ hX₃ rfl hok₃ ∅
      rw [hτs' k hk₁ (by omega), hτs k hk₀ hk] at ih
      exact ih
    · have ih := ihret hX₃ rfl hok₃ ∅
      rw [hτ, hτ'] at ih
      exact ih
  case symbolicElim =>
    intro _ _ _ _ _ _ _ _ _ hne _ hm
    exact absurd hm hne
  case symbolicSubtype =>
    intro _ _ _ _ _ _ _ _ _ _ hne _ _ _ hm
    exact absurd hm hne
  case ifThenElse =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih₀ ih₁ hX hm σ Γ' hok Α'
    subst he₀ he₁
    simp only [Value.substLifetimes]
    exact .ifThenElse rfl rfl (ih₀ hX hm hok Α') (ih₁ hX hm hok Α')
  case sharedShrLoanLeft =>
    intro _ _ _ _ _ _ _ _ _ _ hsh _ _ _ hm
    subst hm
    exact absurd hsh ExtSubtypeMode.not_isShared_fnptr
  case sharedBot =>
    intro _ _ _ _ _ _ _ _ _ hsh _ _ hm
    subst hm
    exact absurd hsh ExtSubtypeMode.not_isShared_fnptr
  case sharedMutLoanRight =>
    intro _ _ _ _ _ _ _ _ _ _ hsh _ _ _ _ hm
    subst hm
    exact absurd hsh ExtSubtypeMode.not_isShared_fnptr
  case sharedResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsh _ _ _ _ _ _ _ _ _ hm
    subst hm
    exact absurd hsh ExtSubtypeMode.not_isShared_fnptr
  case sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hsh _ _ _ _ _ hm
    subst hm
    exact absurd hsh ExtSubtypeMode.not_isShared_fnptr
  case mutBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ _ hm
    rw [hm] at hmρ
    cases hmρ
  case sharedMutLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ hm
    rw [hm] at hmρ
    cases hmρ
  case sharedResLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ _ _ _ _ hm
    rw [hm] at hmρ
    cases hmρ
  case sharedResBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ _ hm
    rw [hm] at hmρ
    cases hmρ
  case sharedAdtStructView =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ _ _ _ _ _ hm
    rw [hm] at hmρ
    cases hmρ
  case sharedConsAdtView =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm
    rw [hm] at hmρ
    cases hmρ
  case covariant =>
    intro _ _ _ _ _ ih hX hm σ Γ' hok
    exact .covariant (ih hX hm hok ∅)
  case contravariant =>
    intro _ _ _ _ _ ih hX hm σ Γ' hok
    exact .contravariant (ih hX hm hok ∅)
  case invariant =>
    intro _ _ _ _ _ _ ih₁ ih₂ hX hm σ Γ' hok
    exact .invariant (ih₁ hX hm hok ∅) (ih₂ hX hm hok ∅)
  case fVar => intros; trivial
  case fBox => intros; trivial
  case fLit => intros; trivial
  case fShrBorrow => intros; trivial
  case fBot => intros; trivial
  case fFnPtr => intros; trivial
  case fTuple => intros; trivial
  case fMutLoan => intros; trivial
  case fShrLoan => intros; trivial
  case fMutBorrow => intros; trivial
  case fResBorrow => intros; trivial
  case fResLoan => intros; trivial
  case fAdt => intros; trivial
  case fCons => intros; trivial
  case fConsExists => intros; trivial
  case fStruct => intros; trivial
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial

end BorrowCheck.BC

end
