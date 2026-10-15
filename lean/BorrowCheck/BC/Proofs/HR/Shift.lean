/-
  BorrowCheck.BC.Proofs.HR.Shift — shifting the bound lifetimes of a subtyping
  derivation.

  `Value.shiftLft c` renumbers the bound lifetimes `⟨d, i⟩` with `d ≥ c` to
  `⟨d + 1, i⟩`: it is what instantiating a declaration applies to its arguments
  under a function-pointer binder (`Value.substDecl`). It does not touch free
  lifetimes, so the lifetime context is unchanged, and a bound lifetime is only
  related to itself and to dead lifetimes (`LftLe.bound_left`), so the whole
  subtyping block is stable under it (`subtypeBlock_shiftLft`). Under a binder,
  shifting at `c + 1` commutes with opening at `0`. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.HR.Open

@[expose] public section

namespace BorrowCheck.BC

/-! ### Lifetimes -/

theorem LftDead.shift {Γ : LftCtx} {α : Option LftVar} (h : LftDead Γ α) (c : Nat) :
    LftDead Γ (α.map (LftVar.shift c)) := by
  cases h with
  | mem hn => exact .mem hn
  | empty => exact .empty

theorem LftLe.shift {Γ : LftCtx} {α β : Option LftVar} (h : LftLe Γ α β) (c : Nat) :
    LftLe Γ (α.map (LftVar.shift c)) (β.map (LftVar.shift c)) := by
  induction h with
  | refl heq => exact .refl (by rw [heq])
  | assum hc => exact .assum hc
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe (hd.shift c)

theorem LftComp.shift {Γ : LftCtx} {var : Variance} {α β : Option LftVar}
    (h : LftComp Γ var α β) (c : Nat) :
    LftComp Γ var (α.map (LftVar.shift c)) (β.map (LftVar.shift c)) := by
  cases var with
  | covariant => exact LftLe.shift h c
  | contravariant => exact LftLe.shift h c
  | invariant => exact ⟨LftLe.shift h.1 c, LftLe.shift h.2 c⟩

/-- Killing only reads the free part of a lifetime. -/
theorem LftCtx.kill_map_shift (Γ : LftCtx) (α : Option LftVar) (c : Nat) :
    Γ.kill (α.map (LftVar.shift c)) = Γ.kill α := by
  rcases α with _ | ⟨γ⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · simp only [Option.map_some, LftVar.shift]
    split
    · rfl
    · rfl

/-- The shared-loan index of a current value, along the shift. -/
theorem LftSet.filterLe_shift {Γ : LftCtx} (c : Nat) {μ : Option LftVar} {Α : LftSet} :
    ∀ β ∈ (LftSet.filterLe Γ μ Α).image (Option.map (LftVar.shift c)),
      β ∈ LftSet.filterLe Γ (μ.map (LftVar.shift c)) (Α.image (Option.map (LftVar.shift c))) ∨
        LftDead Γ β :=
  LftSet.filterLe_image (fun h => h.shift c) (fun γ b => by simp [LftVar.shift])

/-- The lifetime condition of `Forgettable-Adt` along the shift. -/
theorem AdtLftForgettable.shift {D : DeclCtx} {Γ : LftCtx} {T : String}
    {αs : List (Option LftVar)} (h : AdtLftForgettable D Γ T αs) (c : Nat) :
    AdtLftForgettable D Γ T (αs.map (Option.map (LftVar.shift c))) := by
  obtain ⟨T_d, hd, αs₀, hlen, hcomp, hcons⟩ := h
  refine ⟨T_d, hd, αs₀.map (Option.map (LftVar.shift c)), by simpa only [List.length_map],
    fun i hi => ?_, fun k hk => ?_⟩
  · simp only [List.length_map] at hi
    simpa only [List.getElem_map] using (hcomp i hi).shift c
  · simpa only [TypeDecl.lftArg_map (f := Option.map (LftVar.shift c)) rfl] using
      (hcons k hk).shift c

/-! ### Shifting under a binder commutes with opening it -/

theorem LftVar.openLft_shift_succ {c k : Nat} (hk : k ≤ c) (a : List (Option Lifetime))
    (x : Option LftVar) :
    (x.map (LftVar.shift (c + 1))).bind (LftVar.openLft k a) =
      (x.bind (LftVar.openLft k a)).map (LftVar.shift (c + 1)) := by
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · by_cases hcd : c + 1 ≤ d
    · have hd : d ≠ k := by omega
      have hd1 : d + 1 ≠ k := by omega
      simp [LftVar.shift, LftVar.openLft, hcd, hd, hd1]
    · by_cases hd : d = k
      · subst hd
        rcases ha : a[i]? with _ | e
        · simp [LftVar.shift, LftVar.openLft, ha, hcd]
        · rcases e with _ | e
          · simp [LftVar.shift, LftVar.openLft, ha, hcd, LftVar.ofOpt]
          · simp [LftVar.shift, LftVar.openLft, ha, hcd, LftVar.ofOpt]
      · simp [LftVar.shift, LftVar.openLft, hcd, hd]

theorem LftVarConstraint.openLft_shift_succ {c k : Nat} (hk : k ≤ c)
    (a : List (Option Lifetime)) (C : List LftVarConstraint) :
    LftVarConstraint.openLft k a (LftVarConstraint.shift (c + 1) C) =
      LftVarConstraint.shift (c + 1) (LftVarConstraint.openLft k a C) := by
  simp only [LftVarConstraint.openLft, LftVarConstraint.shift, List.map_map, Function.comp_def,
    LftVar.openLft_shift_succ hk]

theorem Value.openLft_shiftLft_succ (a : List (Option Lifetime)) (τ : Value) :
    ∀ {c k : Nat}, k ≤ c →
      (τ.shiftLft (c + 1)).openLft k a = (τ.openLft k a).shiftLft (c + 1) := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ {c k : Nat}, k ≤ c →
      (τ.shiftLft (c + 1)).openLft k a = (τ.openLft k a).shiftLft (c + 1)) →
      ∀ {c k : Nat}, k ≤ c → (τs.map (Value.shiftLft (c + 1))).map (Value.openLft k a) =
        (τs.map (Value.openLft k a)).map (Value.shiftLft (c + 1)) := by
    intro τs ih c k hk
    simp only [List.map_map]
    exact List.map_congr_left (fun τ hτ => ih τ hτ hk)
  induction τ using Value.induct with
  | lit | var | symbolic => intro c k _; simp only [Value.shiftLft, Value.openLft]
  | tuple τs ih => intro c k hk; simp only [Value.shiftLft, Value.openLft, hlist τs ih hk]
  | mutBorrow α p q ihp ihq =>
      intro c k hk
      simp only [Value.shiftLft, Value.openLft, LftVar.openLft_shift_succ hk, ihp hk, ihq hk]
  | shrBorrow α τ ih =>
      intro c k hk; simp only [Value.shiftLft, Value.openLft, LftVar.openLft_shift_succ hk, ih hk]
  | mutLoan α τ ih =>
      intro c k hk; simp only [Value.shiftLft, Value.openLft, LftVar.openLft_shift_succ hk, ih hk]
  | shrLoan α τ ih =>
      intro c k hk; simp only [Value.shiftLft, Value.openLft, LftVar.openLft_shift_succ hk, ih hk]
  | resLoan α p q β f ihp ihq ihf =>
      intro c k hk
      simp only [Value.shiftLft, Value.openLft, LftVar.openLft_shift_succ hk, ihp hk, ihq hk,
        ihf hk]
  | resBorrow α p β f ihp ihf =>
      intro c k hk
      simp only [Value.shiftLft, Value.openLft, LftVar.openLft_shift_succ hk, ihp hk, ihf hk]
  | box τ ih => intro c k hk; simp only [Value.shiftLft, Value.openLft, ih hk]
  | adt T αs τs ih =>
      intro c k hk
      simp only [Value.shiftLft, Value.openLft, hlist τs ih hk, List.map_map,
        Function.comp_def, LftVar.openLft_shift_succ hk]
  | cons T n τs υs ihτ ihυ =>
      intro c k hk
      simp only [Value.shiftLft, Value.openLft, hlist τs ihτ hk, hlist υs ihυ hk]
  | bot τ ih => intro c k hk; simp only [Value.shiftLft, Value.openLft, ih hk]
  | fnPtr n C τs τ ihs ih =>
      intro c k hk
      have hk1 : k + 1 ≤ c + 1 := by omega
      simp only [Value.shiftLft, Value.openLft, hlist τs ihs hk1, ih hk1,
        LftVarConstraint.openLft_shift_succ hk1]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro c k hk; simp only [Value.shiftLft, Value.openLft, ih₀ hk, ih₁ hk]

/-- Extending a context with shifted constraints only adds constraints and kills:
    the extension reads only free and dead endpoints, which the shift fixes. -/
theorem Ctx.Le.extend_shift (Γ : LftCtx) (γs : List Lifetime) (c : Nat)
    (C : List LftVarConstraint) :
    Ctx.Le (Γ.extend γs C) (Γ.extend γs (LftVarConstraint.shift c C)) := by
  have hlive : (Γ.extendPre γs C).live =
      (Γ.extendPre γs (LftVarConstraint.shift c C)).live := by
    ext x
    rw [LftCtx.mem_extendPre_live, LftCtx.mem_extendPre_live]
  have hfree : ∀ (x : Option LftVar) (u : Lifetime), x = some (.free u) →
      x.map (LftVar.shift c) = some (.free u) := by
    intro x u hx
    subst hx
    rfl
  have hc : (Γ.extendPre γs C).constraints ⊆
      (Γ.extendPre γs (LftVarConstraint.shift c C)).constraints := by
    intro e he
    rcases e with ⟨u, v⟩
    rcases LftCtx.mem_extendPre_constraints he with h | ⟨⟨c₀, hc₀, hs, hl⟩, hu, hv⟩
    · exact Finset.mem_union_left _ h
    · exact LftCtx.mem_extendPre_constraints_of
        (c := ⟨c₀.shorter.map (LftVar.shift c), c₀.longer.map (LftVar.shift c)⟩)
        (List.mem_map.mpr ⟨c₀, hc₀, rfl⟩) (hfree _ _ hs) (hfree _ _ hl)
        (hlive ▸ hu) (hlive ▸ hv)
  rw [LftCtx.extend_eq_killSet, LftCtx.extend_eq_killSet]
  refine Ctx.Le.killSet_of_sub hlive hc (fun x hx => ?_)
  obtain ⟨hl, e, heC, hs, hd⟩ := LftCtx.mem_extendKilled.mp hx
  refine LftCtx.mem_extendKilled.mpr ⟨hlive ▸ hl,
    ⟨e.shorter.map (LftVar.shift c), e.longer.map (LftVar.shift c)⟩,
    List.mem_map.mpr ⟨e, heC, rfl⟩, hfree _ _ hs, ?_⟩
  rcases hl' : e.longer with _ | ⟨y⟩ | b
  · exact .empty
  · rw [hl'] at hd
    cases hd with
    | mem hn => exact .mem (by rw [← hlive]; exact hn)
  · rw [hl'] at hd
    cases hd

/-! ### Shifting preserves subtyping -/

/-- Opening a shifted body is shifting the opened body. -/
private theorem Value.openBody_shiftLft (βs : List (Option Lifetime)) (τ : Value) (c : Nat) :
    (τ.shiftLft (c + 1)).openBody βs = (τ.openBody βs).shiftLft (c + 1) :=
  Value.openLft_shiftLft_succ βs τ (Nat.zero_le c)

/-- Opening shifted constraints is shifting the opened constraints. -/
private theorem LftVarConstraint.openBody_shift (βs : List (Option Lifetime))
    (C : List LftVarConstraint) (c : Nat) :
    LftVarConstraint.openBody βs (LftVarConstraint.shift (c + 1) C) =
      LftVarConstraint.shift (c + 1) (LftVarConstraint.openBody βs C) :=
  LftVarConstraint.openLft_shift_succ (Nat.zero_le c) βs C

set_option hygiene false in
/-- The case analysis shared by the three components of `subtypeBlock_shiftLft`. -/
local macro "shiftCases" : tactic => `(tactic| (
      case literalValue =>
          intros; rename_i he₀ he₁ c
          subst he₀; subst he₁
          simp only [Value.shiftLft, Literal.Val.toType]
          exact .literalValue rfl rfl
      case symbolicElim =>
          intros; subst_vars
          simp only [Value.shiftLft]
          exact .symbolicElim rfl rfl
      case symbolicSubtype =>
          intros; rename_i he₀ he₁ hs ih c
          subst he₀; subst he₁
          simp only [Value.shiftLft]
          exact .symbolicSubtype rfl rfl (by simpa only [Value.shiftLft] using ih c)
      case ifThenElse =>
          intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ c
          subst he₀; subst he₁
          simp only [Value.shiftLft]
          exact .ifThenElse rfl rfl (ih₀ c) (ih₁ c)
      case fSymbolic =>
          intros; subst_vars
          simp only [Value.shiftLft]
          exact .symbolic rfl
      case fIfThenElse =>
          intros; rename_i he hs₀ hs₁ ih₀ ih₁ c
          subst he
          simp only [Value.shiftLft]
          exact .ifThenElse rfl (ih₀ c) (ih₁ c)
      case resLoan =>
          intros; rename_i he₀ he₁ hα hβ _ _ _ ihp ihc ihf c
          subst he₀; subst he₁
          simp only [Value.shiftLft]
          have hp := ihp c
          rw [Finset.image_empty] at hp
          exact .resLoan rfl rfl (hα.shift c) (hβ.shift c) hp
            ((ihc c).change_alpha (LftSet.filterLe_shift c)) (ihf c)
      case resBorrow =>
          intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf c
          subst he₀; subst he₁
          simp only [Value.shiftLft]
          have hf := ihf c
          rw [Finset.image_empty] at hf
          exact .resBorrow rfl rfl (hα.shift c) (hβ.shift c)
            ((ihp c).change_alpha (LftSet.filterLe_shift c)) hf
      case resLoanActivate =>
          intros; rename_i he₀ he₁ hd hcf _ ih c
          subst he₀; subst he₁
          simp only [Value.shiftLft]
          apply Subtype.resLoanActivate rfl rfl (hd.shift c) (Compat.shiftLft hD hcf c)
          simpa only [Value.shiftLft, Finset.image_empty] using ih c
      case resBorrowActivate =>
          intros; rename_i he₀ he₁ hd c
          subst he₀; subst he₁
          simp only [Value.shiftLft]
          exact .resBorrowActivate rfl rfl (hd.shift c)
      case resLoanDeadRight =>
          intros; rename_i he₀ he₁ hd hpc hcf c
          subst he₀; subst he₁
          simp only [Value.shiftLft]
          exact .resLoanDeadRight rfl rfl (hd.shift c) (Compat.shiftLft hD hpc c)
            (Compat.shiftLft hD hcf c)
      case resBorrowRight =>
          intros; rename_i he₀ he₁ c
          subst he₀; subst he₁
          simp only [Value.shiftLft]
          exact .resBorrowRight rfl rfl
      case fResLoan =>
          intros; rename_i hv _ _ ihc ihf c
          subst hv
          simp only [Value.shiftLft]
          apply Forgettable.resLoan rfl
          · simpa only [Value.shiftLft] using ihc c
          · simpa only [Value.shiftLft] using ihf c
      case fResBorrow =>
          intros; rename_i hv _ ih c
          subst hv
          simp only [Value.shiftLft]
          apply Forgettable.resBorrow rfl
          simpa only [Value.shiftLft] using ih c
      case refl =>
          intros; rename_i he₀ c
          exact .refl (by rw [he₀])
      case transRule =>
          intros; rename_i _ _ ih₀ ih₁ c
          exact .transRule (ih₀ c) (ih₁ c)
      case mutBorrow =>
          intros; rename_i hv₀ hv₁ hge _ _ ihp ihc c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          have hsp := ihp c
          rw [Finset.image_empty] at hsp
          exact .mutBorrow rfl rfl (hge.shift c) hsp
            ((ihc c).change_alpha (LftSet.filterLe_shift c))
      case shrBorrow =>
          intros; rename_i hv₀ hv₁ hge _ ihs c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          exact .shrBorrow rfl rfl (hge.shift c) (ihs c)
      case mutLoan =>
          intros; rename_i hv₀ hv₁ hle _ ih c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          exact .mutLoan rfl rfl (hle.shift c) (ih c)
      case shrLoan =>
          intros; rename_i hv₀ hv₁ hle _ ih c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          have hin := ih c
          rw [Finset.image_insert] at hin
          exact .shrLoan rfl rfl (hle.shift c) hin
      case shrLoanSubsumed =>
          intros; rename_i hv₀ hv₁ hmem hle _ ih c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          exact .shrLoanSubsumed rfl rfl (Finset.mem_image_of_mem _ hmem) (hle.shift c) (ih c)
      case box =>
          intros; rename_i hv₀ hv₁ _ ih c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          exact .box rfl rfl (ih c)
      case tuple =>
          intros; rename_i hv₀ hv₁ hlen _ ih c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          refine .tuple rfl rfl (by simpa using hlen) (fun i hi => ?_)
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          exact ih i hi c
      case bot =>
          intros; rename_i hv₀ hv₁ _ hcp ihf c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          exact .bot rfl rfl (ihf c) (Compat.shiftLft hD hcp c)
      case mutLoanDeadLeft =>
          intros; rename_i hv₀ hv₁ hdead _ ih c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          exact .mutLoanDeadLeft rfl rfl (hdead.shift c) (ih c)
      case shrLoanDeadLeft =>
          intros; rename_i hv₀ hv₁ hdead _ ih c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          exact .shrLoanDeadLeft rfl rfl (hdead.shift c) (ih c)
      case mutLoanRight =>
          intros; rename_i hv₀ hv₁ _ _ ihsub ihf c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          refine .mutLoanRight rfl rfl ?_ (ihf c)
          rw [LftCtx.kill_map_shift]
          exact ihsub c
      case mutLoanSame =>
          intros; rename_i hv₀ hv₁ _ ih c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          exact .mutLoanSame rfl rfl (ih c)
      case shrLoanRight =>
          intros; rename_i hv₀ hv₁ _ ih c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          have hin := ih c
          rw [Finset.image_insert] at hin
          exact .shrLoanRight rfl rfl hin
      case adt =>
          intros; rename_i hv₀ hv₁ hd hlenα hcomp hlenτ _ ih c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          refine .adt rfl rfl hd (by simpa using hlenα) (fun i hi => ?_)
            (by simpa using hlenτ) (fun j hj => ?_)
          · simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact (hcomp i hi).shift c
          · simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact ih j hj c
      case cons =>
          intros; rename_i hv₀ hv₁ hlenτ hcompat hlenυ _ ih c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          refine .cons rfl rfl (by simpa using hlenτ) ?_
            (by simpa using hlenυ) (fun k hk => ?_)
          · intro j hj
            simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact Compat.shiftLft hD (hcompat j hj) c
          · simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact ih k hk c
      case consAdt =>
          intros; rename_i τf hv₀ hv₁ hd hlenα hlenτ hcompat hn hτf hlenυ _ ih c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          refine .consAdt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ)
            ?_ hn rfl ?_ ?_
          · intro j hj
            simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact Compat.shiftLft hD (hcompat j hj) c
          · rw [← TypeDecl.fieldTypes_shiftLft hD hd, hτf]
            simpa using hlenυ
          · intro k hk
            simp only [List.length_map] at hk
            simp only [← TypeDecl.fieldTypes_shiftLft hD hd, hτf, List.getElem_map]
            exact ih k hk c
      case adtStruct =>
          intros; rename_i τf hv₀ hv₁ hd hlenα hone hlenτ hcompat hτf hlenυ _ ih c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          refine .adtStruct rfl rfl hd (by simpa using hlenα) hone
            (by simpa using hlenτ) ?_ rfl ?_ ?_
          · intro j hj
            simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact Compat.shiftLft hD (hcompat j hj) c
          · rw [← TypeDecl.fieldTypes_shiftLft hD hd, hτf]
            simpa using hlenυ
          · intro k hk
            simp only [← TypeDecl.fieldTypes_shiftLft hD hd, hτf, List.length_map] at hk
            simp only [← TypeDecl.fieldTypes_shiftLft hD hd, hτf, List.getElem_map]
            exact ih k hk c
      case covariant =>
          intros; rename_i _ ih c
          have hs := ih c
          rw [Finset.image_empty] at hs
          exact .covariant hs
      case contravariant =>
          intros; rename_i _ ih c
          have hs := ih c
          rw [Finset.image_empty] at hs
          exact .contravariant hs
      case invariant =>
          intros; rename_i _ _ ih₀ ih₁ c
          have hs₀ := ih₀ c
          have hs₁ := ih₁ c
          rw [Finset.image_empty] at hs₀ hs₁
          exact .invariant hs₀ hs₁
      case fVar =>
          intros; rename_i hv htv c
          subst hv
          simp only [Value.shiftLft]
          exact .var rfl htv
      case fBox =>
          intros; rename_i hv _ ih c
          subst hv
          simp only [Value.shiftLft]
          exact .box rfl (ih c)
      case fTuple =>
          intros; rename_i hv _ ih c
          subst hv
          simp only [Value.shiftLft]
          refine .tuple rfl (fun i hi => ?_)
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          exact ih i hi c
      case fLit =>
          intros; rename_i hv c
          subst hv
          simp only [Value.shiftLft]
          exact .lit rfl
      case fMutBorrow =>
          intros; rename_i hv _ _ ihsub ihf c
          subst hv
          simp only [Value.shiftLft]
          have hsub := ihsub c
          have hfc := ihf c
          rw [Finset.image_empty] at hsub hfc
          exact .mutBorrow rfl (by rw [LftCtx.kill_map_shift]; exact hsub) hfc
      case fShrBorrow =>
          intros; rename_i hv c
          subst hv
          simp only [Value.shiftLft]
          exact .shrBorrow rfl
      case fMutLoan =>
          intros; rename_i hv _ hcond ih c
          subst hv
          simp only [Value.shiftLft]
          exact .mutLoan rfl (ih c) (hcond.imp id (fun hd => hd.shift c))
      case fShrLoan =>
          intros; rename_i hv _ hcond ih c
          subst hv
          simp only [Value.shiftLft]
          exact .shrLoan rfl (ih c) (hcond.imp id (fun hc => hc.imp
            (fun hd => hd.shift c)
            (fun ⟨γ, hγ, hle⟩ => ⟨_, Finset.mem_image_of_mem _ hγ, hle.shift c⟩)))
      case fAdt =>
          intros; rename_i hv hd hlenα hlenτ hlftE _ ih c
          subst hv
          simp only [Value.shiftLft]
          refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
            (by simpa only [List.length_map] using hlenτ) (hlftE.shift c)
            (fun j hj hcj => ?_)
          simp only [List.length_map] at hj
          simp only [List.getElem_map]
          have hfj := ih j hj hcj c
          rw [Finset.image_empty] at hfj
          exact hfj
      case fCons =>
          intros; rename_i hv hd hlenτ hn hlenυ _ ih c
          subst hv
          simp only [Value.shiftLft]
          refine .cons rfl hd (by simpa only [List.length_map] using hlenτ) hn
            (by simpa only [List.length_map] using hlenυ) (fun k hk => ?_)
          simp only [List.length_map] at hk
          simp only [List.getElem_map]
          exact ih k hk c
      case fStruct =>
          intros; rename_i τf hv hd hlenα hlenτ hone hτf _ ih c
          subst hv; subst hτf
          simp only [Value.shiftLft]
          refine .struct rfl hd (by simpa only [List.length_map] using hlenα)
            (by simpa only [List.length_map] using hlenτ) hone
            (TypeDecl.fieldTypes_shiftLft hD hd _ _ _ _).symm
            (fun k hk => ?_)
          simp only [List.length_map] at hk
          simp only [List.getElem_map]
          exact ih k hk c
      case fBot =>
          intros; rename_i hv c
          subst hv
          simp only [Value.shiftLft]
          exact .bot rfl
      case fnPtr =>
          intro Γ Α w₀ w₁ n C C' τs τs' τ τ' hv₀ hv₁ hlen L hC hargs hret
            ihargs ihret c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          refine .fnPtr rfl rfl (by simpa only [List.length_map] using hlen) L ?_ ?_ ?_
          · intro γs hn hnd hγL
            have hle := Ctx.Le.extend_shift Γ γs (c + 1)
              (LftVarConstraint.openBody (γs.map some) C')
            rw [← LftVarConstraint.openBody_shift] at hle
            intro e he
            rw [LftVarConstraint.openBody_shift] at he
            simp only [LftVarConstraint.shift] at he
            obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
            exact hle.lftLe ((hC γs hn hnd hγL e₀ he₀).shift (c + 1))
          · intro γs hn hnd hγL k hk
            have hk' : k < τs.length := by simpa only [List.length_map] using hk
            have hle := Ctx.Le.extend_shift Γ γs (c + 1)
              (LftVarConstraint.openBody (γs.map some) C')
            rw [← LftVarConstraint.openBody_shift] at hle
            simp only [List.getElem_map]
            rw [Value.openBody_shiftLft, Value.openBody_shiftLft]
            have hs := ihargs γs hn hnd hγL k hk' (c + 1)
            rw [Finset.image_empty] at hs
            exact Subtype.mono hle hs
          · intro γs hn hnd hγL
            have hle := Ctx.Le.extend_shift Γ γs (c + 1)
              (LftVarConstraint.openBody (γs.map some) C')
            rw [← LftVarConstraint.openBody_shift] at hle
            rw [Value.openBody_shiftLft, Value.openBody_shiftLft]
            have hs := ihret γs hn hnd hγL (c + 1)
            rw [Finset.image_empty] at hs
            exact Subtype.mono hle hs
      case fFnPtr =>
          intros; rename_i hv c
          subst hv
          simp only [Value.shiftLft]
          exact .fnPtr rfl
      case sLiteralValue =>
          intros; rename_i he₀ he₁ c
          subst he₀; subst he₁
          simp only [Value.shiftLft, Literal.Val.toType]
          exact .literalValue rfl rfl
      case sSymbolicElim =>
          intros; subst_vars
          simp only [Value.shiftLft]
          exact .symbolicElim rfl rfl
      case sSymbolicSubtype =>
          intros; rename_i he₀ he₁ hs ih c
          subst he₀; subst he₁
          simp only [Value.shiftLft]
          exact .symbolicSubtype rfl rfl (by simpa only [Value.shiftLft] using ih c)
      case sIfThenElse =>
          intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ c
          subst he₀; subst he₁
          simp only [Value.shiftLft]
          exact .ifThenElse rfl rfl (ih₀ c) (ih₁ c)
      case sResLoan =>
          intros; rename_i he₀ he₁ hα hβ hp _ _ ihc ihf c
          subst he₀; subst he₁
          simp only [Value.shiftLft]
          exact .resLoan rfl rfl (hα.shift c) (hβ.shift c) (Compat.shiftLft hD hp c)
            (ihc c) (ihf c)
      case sResBorrow =>
          intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf c
          subst he₀; subst he₁
          simp only [Value.shiftLft]
          exact .resBorrow rfl rfl (hα.shift c) (hβ.shift c) (ihp c) (ihf c)
      case sResLoanActivate =>
          intros; rename_i he₀ he₁ hd hpc hcf c
          subst he₀; subst he₁
          simp only [Value.shiftLft]
          exact .resLoanActivate rfl rfl (hd.shift c)
            (Compat.shiftLft hD hpc c) (Compat.shiftLft hD hcf c)
      case sResBorrowActivate =>
          intros; rename_i he₀ he₁ hd c
          subst he₀; subst he₁
          simp only [Value.shiftLft]
          exact .resBorrowActivate rfl rfl (hd.shift c)
      case sResLoanDeadRight =>
          intros; rename_i he₀ he₁ hd hpc hcf c
          subst he₀; subst he₁
          simp only [Value.shiftLft]
          exact .resLoanDeadRight rfl rfl (hd.shift c)
            (Compat.shiftLft hD hpc c) (Compat.shiftLft hD hcf c)
      case sResBorrowRight =>
          intros; rename_i he₀ he₁ c
          subst he₀; subst he₁
          simp only [Value.shiftLft]
          exact .resBorrowRight rfl rfl
      case sRefl =>
          intros; rename_i heq c
          exact .refl (by rw [heq])
      case sTransRule =>
          intros; rename_i _ _ ih₀ ih₁ c
          exact .transRule (ih₀ c) (ih₁ c)
      case sMutBorrow =>
          intros; rename_i hv₀ hv₁ hge _ _ ihp ih c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          exact .mutBorrow rfl rfl (hge.shift c) (ihp c) (ih c)
      case sShrBorrow =>
          intros; rename_i hv₀ hv₁ hge _ ih c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          exact .shrBorrow rfl rfl (hge.shift c) (ih c)
      case sMutLoan =>
          intros; rename_i hv₀ hv₁ hle _ ih c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          exact .mutLoan rfl rfl (hle.shift c) (ih c)
      case sShrLoan =>
          intros; rename_i hv₀ hv₁ _ ih c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          exact .shrLoan rfl rfl (ih c)
      case sBox =>
          intros; rename_i hv₀ hv₁ _ ih c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          exact .box rfl rfl (ih c)
      case sTuple =>
          intros; rename_i hv₀ hv₁ hlen _ ih c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          refine .tuple rfl rfl (by simpa using hlen) (fun i hi => ?_)
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          exact ih i hi c
      case sBot =>
          intros; rename_i hv₀ hv₁ hcp c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          exact .bot rfl rfl (Compat.shiftLft hD hcp c)
      case sMutLoanDeadLeft =>
          intros; rename_i hv₀ hv₁ hdead _ ih c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          exact .mutLoanDeadLeft rfl rfl (hdead.shift c) (ih c)
      case sShrLoanLeft =>
          intros; rename_i hv₀ hv₁ _ ih c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          exact .shrLoanLeft rfl rfl (ih c)
      case sMutLoanRight =>
          intros; rename_i hv₀ hv₁ _ ih c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          refine .mutLoanRight rfl rfl ?_
          rw [LftCtx.kill_map_shift]
          exact ih c
      case sShrLoanRight =>
          intros; rename_i hv₀ hv₁ _ ih c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          exact .shrLoanRight rfl rfl (ih c)
      case sAdt =>
          intros; rename_i hv₀ hv₁ hd hlenα hcomp hlenτ _ ih c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          refine .adt rfl rfl hd (by simpa using hlenα) (fun i hi => ?_)
            (by simpa using hlenτ) (fun j hj => ?_)
          · simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact (hcomp i hi).shift c
          · simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact ih j hj c
      case sCons =>
          intros; rename_i hv₀ hv₁ hlenτ hcompat hlenυ _ ih c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          refine .cons rfl rfl (by simpa using hlenτ) ?_
            (by simpa using hlenυ) (fun k hk => ?_)
          · intro j hj
            simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact Compat.shiftLft hD (hcompat j hj) c
          · simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact ih k hk c
      case sConsAdt =>
          intros; rename_i τf hv₀ hv₁ hd hlenα hlenτ hcompat hn hτf hlenυ _ ih c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          refine .consAdt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ)
            ?_ hn rfl ?_ ?_
          · intro j hj
            simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact Compat.shiftLft hD (hcompat j hj) c
          · rw [← TypeDecl.fieldTypes_shiftLft hD hd, hτf]
            simpa using hlenυ
          · intro k hk
            simp only [List.length_map] at hk
            simp only [← TypeDecl.fieldTypes_shiftLft hD hd, hτf, List.getElem_map]
            exact ih k hk c
      case sAdtStruct =>
          intros; rename_i τf hv₀ hv₁ hd hlenα hone hlenτ hcompat hτf hlenυ _ ih c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          refine .adtStruct rfl rfl hd (by simpa using hlenα) hone
            (by simpa using hlenτ) ?_ rfl ?_ ?_
          · intro j hj
            simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact Compat.shiftLft hD (hcompat j hj) c
          · rw [← TypeDecl.fieldTypes_shiftLft hD hd, hτf]
            simpa using hlenυ
          · intro k hk
            simp only [← TypeDecl.fieldTypes_shiftLft hD hd, hτf, List.length_map] at hk
            simp only [← TypeDecl.fieldTypes_shiftLft hD hd, hτf, List.getElem_map]
            exact ih k hk c
      case sCovariant =>
          intros; rename_i _ ih c
          exact .covariant (ih c)
      case sContravariant =>
          intros; rename_i _ ih c
          exact .contravariant (ih c)
      case sInvariant =>
          intros; rename_i _ _ ih₀ ih₁ c
          exact .invariant (ih₀ c) (ih₁ c)
      case sFnPtr =>
          intro Γ w₀ w₁ n C C' τs τs' τ τ' hv₀ hv₁ hlen L hC hargs hret
            ihargs ihret c
          subst hv₀; subst hv₁
          simp only [Value.shiftLft]
          refine .fnPtr rfl rfl (by simpa only [List.length_map] using hlen) L ?_ ?_ ?_
          · intro γs hn hnd hγL
            have hle := Ctx.Le.extend_shift Γ γs (c + 1)
              (LftVarConstraint.openBody (γs.map some) C')
            rw [← LftVarConstraint.openBody_shift] at hle
            intro e he
            rw [LftVarConstraint.openBody_shift] at he
            simp only [LftVarConstraint.shift] at he
            obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
            exact hle.lftLe ((hC γs hn hnd hγL e₀ he₀).shift (c + 1))
          · intro γs hn hnd hγL k hk
            have hk' : k < τs.length := by simpa only [List.length_map] using hk
            have hle := Ctx.Le.extend_shift Γ γs (c + 1)
              (LftVarConstraint.openBody (γs.map some) C')
            rw [← LftVarConstraint.openBody_shift] at hle
            simp only [List.getElem_map]
            rw [Value.openBody_shiftLft, Value.openBody_shiftLft]
            exact SharedSubtype.mono hle (ihargs γs hn hnd hγL k hk' (c + 1))
          · intro γs hn hnd hγL
            have hle := Ctx.Le.extend_shift Γ γs (c + 1)
              (LftVarConstraint.openBody (γs.map some) C')
            rw [← LftVarConstraint.openBody_shift] at hle
            rw [Value.openBody_shiftLft, Value.openBody_shiftLft]
            exact SharedSubtype.mono hle (ihret γs hn hnd hγL (c + 1))))

/-- **Shifting the bound lifetimes preserves subtyping**, in the same context. -/
theorem subtypeBlock_shiftLft {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    (∀ {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁),
      (fun Γ v₀ v₁ _ => ∀ c, SharedSubtype D Δ Γ (v₀.shiftLft c) (v₁.shiftLft c))
        Γ v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : Subtype D Δ Γ Α v₀ v₁),
      (fun Γ Α v₀ v₁ _ => ∀ c, Subtype D Δ Γ (Α.image (Option.map (LftVar.shift c)))
        (v₀.shiftLft c) (v₁.shiftLft c)) Γ Α v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value}
      (h : Forgettable D Δ Γ Α inside v),
      (fun Γ Α inside v _ => ∀ c, Forgettable D Δ Γ (Α.image (Option.map (LftVar.shift c)))
        inside (v.shiftLft c)) Γ Α inside v h) := by
  refine ⟨@SharedSubtype.rec D Δ
      (fun Γ v₀ v₁ _ => ∀ c, SharedSubtype D Δ Γ (v₀.shiftLft c) (v₁.shiftLft c))
      (fun Γ p τ τ' _ => ∀ c, SharedSubtypeV D Δ Γ p (τ.shiftLft c) (τ'.shiftLft c))
      (fun Γ Α v₀ v₁ _ => ∀ c, Subtype D Δ Γ (Α.image (Option.map (LftVar.shift c)))
        (v₀.shiftLft c) (v₁.shiftLft c))
      (fun Γ p τ τ' _ => ∀ c, SubtypeV D Δ Γ p (τ.shiftLft c) (τ'.shiftLft c))
      (fun Γ Α inside v _ => ∀ c, Forgettable D Δ Γ (Α.image (Option.map (LftVar.shift c)))
        inside (v.shiftLft c))
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse,
    @Subtype.rec D Δ
      (fun Γ v₀ v₁ _ => ∀ c, SharedSubtype D Δ Γ (v₀.shiftLft c) (v₁.shiftLft c))
      (fun Γ p τ τ' _ => ∀ c, SharedSubtypeV D Δ Γ p (τ.shiftLft c) (τ'.shiftLft c))
      (fun Γ Α v₀ v₁ _ => ∀ c, Subtype D Δ Γ (Α.image (Option.map (LftVar.shift c)))
        (v₀.shiftLft c) (v₁.shiftLft c))
      (fun Γ p τ τ' _ => ∀ c, SubtypeV D Δ Γ p (τ.shiftLft c) (τ'.shiftLft c))
      (fun Γ Α inside v _ => ∀ c, Forgettable D Δ Γ (Α.image (Option.map (LftVar.shift c)))
        inside (v.shiftLft c))
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse,
    @Forgettable.rec D Δ
      (fun Γ v₀ v₁ _ => ∀ c, SharedSubtype D Δ Γ (v₀.shiftLft c) (v₁.shiftLft c))
      (fun Γ p τ τ' _ => ∀ c, SharedSubtypeV D Δ Γ p (τ.shiftLft c) (τ'.shiftLft c))
      (fun Γ Α v₀ v₁ _ => ∀ c, Subtype D Δ Γ (Α.image (Option.map (LftVar.shift c)))
        (v₀.shiftLft c) (v₁.shiftLft c))
      (fun Γ p τ τ' _ => ∀ c, SubtypeV D Δ Γ p (τ.shiftLft c) (τ'.shiftLft c))
      (fun Γ Α inside v _ => ∀ c, Forgettable D Δ Γ (Α.image (Option.map (LftVar.shift c)))
        inside (v.shiftLft c))
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse⟩
  shiftCases

end BorrowCheck.BC

end
