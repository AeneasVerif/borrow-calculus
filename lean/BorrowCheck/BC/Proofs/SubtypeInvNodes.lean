module

public import BorrowCheck.BC.Proofs.StructPathInv
public import BorrowCheck.BC.Proofs.EndableInv

@[expose] public section

/-! # Inverting a subtyping at a non-structural node of the source (proof lemma)

`reports/bc3-w2-r24.md` Part 2 and `reports/bc3-w2-r25.md` (R-IMG-PATH). Let `σ ≤ U` (trans-free)
with `U` well formed and endable in `Γ₂`. When `σ` is headed by a mutable or shared loan, a reserved
loan or borrow, a conditional or a folded ADT type, `NodeInv` says what the subtyping ties the child
of that head to:
* a well-formed type `V`, endable in `Γ₂`, naming only lifetimes of `U` (`TiedBelow`): through the
  congruences, the `…-Dead-Left` / `…-Left` / `…-Subsumed` rules, Subtype-Refl, and the `…-Right`
  rules, which are peeled by recursion on the loan nesting of `U` (`loanDepth`);
* or `σ` is forgettable (`Killed`: Subtype-Bot, or Subtype-MutableLoan-RightForget after the
  peeling), `U` being then a `⊥` or loan-headed;
* for a reserved loan's content, Subtype-ReservedLoan-Left relaxes the content to a type that is
  forgotten under `&∅ mut`;
* for an ADT, the tie is reflexive (the ADT type is endable), or Subtype-Adt / -AdtStruct /
  -AdtStructAdt relate it to another ADT or constructor type (`AdtTie`).

No BC rule is changed. -/

namespace BorrowCheck.BC.SubtypeInvNodes

/-- Proof-only measure: the nesting of loan and reserved-borrow heads that the `…-Right` rules
    peel. -/
def loanDepth : Ty → Nat
  | .mutLoan _ t => loanDepth t + 1
  | .shrLoan _ t => loanDepth t + 1
  | .resLoan _ _ _ _ f => loanDepth f + 2
  | .resBorrow _ _ _ _ => 1
  | _ => 0

/-- `U` is a `⊥` or headed by a loan or a reserved borrow (the targets of Subtype-Bot and of the
    `…-Right` rules). -/
def BotOrLoan (U : Ty) : Prop :=
  (∃ τ_b, U = .bot τ_b) ∨ (∃ a t, U = .mutLoan a t) ∨ (∃ a t, U = .shrLoan a t) ∨
    (∃ a p c b f, U = .resLoan a p c b f) ∨ ∃ a p b f, U = .resBorrow a p b f

/-- `x` is tied below `U`: `x ≤ V` (trans-free, at some index) with `V` well formed, endable in
    `Γ₂`, and naming only lifetimes of `U`. -/
def TiedBelow (D : DeclCtx) (Δ : TyVarCtx) (Γ₁ Γ₂ : LftCtx) (U x : Ty) : Prop :=
  ∃ Α' V, SubtypeTF D Δ Γ₁ Α' x V ∧ V.WellFormed D Δ ∧ V.Endable D Δ Γ₂ ∧
    V.lifetimes ⊆ U.lifetimes

/-- `σ` is forgettable in `Γ₁` (Subtype-Bot or Subtype-MutableLoan-RightForget), `U` being a `⊥` or
    loan-headed; or Subtype-MutableBorrow-Dead-Right / Subtype-SharedBorrow-Dead-Right, `U` being
    a (dead) borrow type. -/
def Killed (D : DeclCtx) (Δ : TyVarCtx) (Γ₁ : LftCtx) (U σ : Ty) : Prop :=
  (∃ Α inside, Forgettable D Δ Γ₁ Α inside σ) ∧
    (BotOrLoan U ∨ (∃ a p c, U = .mutBorrow a p c) ∨ ∃ a t, U = .shrBorrow a t)

/-- The ADT type `σ = adt T …` is related (`σ ≤ V`, by Subtype-Adt, -AdtStruct or -AdtStructAdt)
    to an ADT or constructor type `V` of `T`, well formed, endable in `Γ₂` and naming only
    lifetimes of `U`. -/
def AdtTie (D : DeclCtx) (Δ : TyVarCtx) (Γ₁ Γ₂ : LftCtx) (U σ : Ty) (T : String) : Prop :=
  ∃ (V : Ty) (Α' : LftSet), SubtypeTF D Δ Γ₁ Α' σ V ∧ V.WellFormed D Δ ∧
    V.Endable D Δ Γ₂ ∧ V.lifetimes ⊆ U.lifetimes ∧
    ((∃ αs' τs', V = .adt T αs' τs') ∨ (∃ n τs' υs, V = .cons T n τs' υs) ∨
      ∃ τs' V', V = .variants T τs' V')

/-- **What `σ ≤ U` ties the children of `σ`'s head to**, by head. -/
def NodeInv (D : DeclCtx) (Δ : TyVarCtx) (Γ₁ Γ₂ : LftCtx) (σ U : Ty) : Prop :=
  (∀ γ σc, σ = .mutLoan γ σc → TiedBelow D Δ Γ₁ Γ₂ U σc ∨ Killed D Δ Γ₁ U σ) ∧
  (∀ γ σc, σ = .shrLoan γ σc → TiedBelow D Δ Γ₁ Γ₂ U σc ∨ Killed D Δ Γ₁ U σ) ∧
  (∀ s σ₀ σ₁, σ = .ifThenElse s σ₀ σ₁ →
    (TiedBelow D Δ Γ₁ Γ₂ U σ₀ ∧ TiedBelow D Δ Γ₁ Γ₂ U σ₁) ∨ Killed D Δ Γ₁ U σ) ∧
  (∀ a p σc b f, σ = .resLoan a p σc b f →
    ((TiedBelow D Δ Γ₁ Γ₂ U σc ∨
        ∃ Α' e, Subtype D Δ Γ₁ Α' σc e ∧ Forgettable D Δ Γ₁ ∅ false (.mutBorrow none p e)) ∧
      TiedBelow D Δ Γ₁ Γ₂ U (.mutLoan b f)) ∨ Killed D Δ Γ₁ U σ) ∧
  (∀ a p b f, σ = .resBorrow a p b f →
    TiedBelow D Δ Γ₁ Γ₂ U (.mutBorrow b f p) ∨ Killed D Δ Γ₁ U σ) ∧
  (∀ T αs τs, σ = .adt T αs τs →
    (σ.Endable D Δ Γ₂ ∧ σ.lifetimes ⊆ U.lifetimes) ∨ Killed D Δ Γ₁ U σ ∨
      AdtTie D Δ Γ₁ Γ₂ U σ T)

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ₁ Γ₂ : LftCtx}

theorem TiedBelow.mono {U U' x : Ty} (h : TiedBelow D Δ Γ₁ Γ₂ U x)
    (hs : U.lifetimes ⊆ U'.lifetimes) : TiedBelow D Δ Γ₁ Γ₂ U' x := by
  obtain ⟨Α', V, h1, h2, h3, h4⟩ := h
  exact ⟨Α', V, h1, h2, h3, h4.trans hs⟩

theorem TiedBelow.here {U x : Ty} {Α : LftSet} (h : SubtypeTF D Δ Γ₁ Α x U)
    (hw : U.WellFormed D Δ) (he : U.Endable D Δ Γ₂) : TiedBelow D Δ Γ₁ Γ₂ U x :=
  ⟨Α, U, h, hw, he, subset_rfl⟩

theorem AdtTie.mono {U U' σ : Ty} {T : String} (h : AdtTie D Δ Γ₁ Γ₂ U σ T)
    (hs : U.lifetimes ⊆ U'.lifetimes) : AdtTie D Δ Γ₁ Γ₂ U' σ T := by
  obtain ⟨V, Α', h0, hw, h1, h2, h3⟩ := h
  exact ⟨V, Α', h0, hw, h1, h2.trans hs, h3⟩

/-! ### Building `NodeInv` -/

theorem NodeInv.lift {σ U U' : Ty} (h : NodeInv D Δ Γ₁ Γ₂ σ U)
    (hs : U.lifetimes ⊆ U'.lifetimes) (hU : BotOrLoan U') : NodeInv D Δ Γ₁ Γ₂ σ U' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun γ σc hσ => ?_, fun γ σc hσ => ?_, fun s σ₀ σ₁ hσ => ?_, fun a p σc b f hσ => ?_,
    fun a p b f hσ => ?_, fun T αs τs hσ => ?_⟩
  · rcases h1 γ σc hσ with h | ⟨hk, -⟩
    · exact .inl (h.mono hs)
    · exact .inr ⟨hk, .inl hU⟩
  · rcases h2 γ σc hσ with h | ⟨hk, -⟩
    · exact .inl (h.mono hs)
    · exact .inr ⟨hk, .inl hU⟩
  · rcases h3 s σ₀ σ₁ hσ with ⟨h, h'⟩ | ⟨hk, -⟩
    · exact .inl ⟨h.mono hs, h'.mono hs⟩
    · exact .inr ⟨hk, .inl hU⟩
  · rcases h4 a p σc b f hσ with ⟨hc | hc, hf⟩ | ⟨hk, -⟩
    · exact .inl ⟨.inl (hc.mono hs), hf.mono hs⟩
    · exact .inl ⟨.inr hc, hf.mono hs⟩
    · exact .inr ⟨hk, .inl hU⟩
  · rcases h5 a p b f hσ with h | ⟨hk, -⟩
    · exact .inl (h.mono hs)
    · exact .inr ⟨hk, .inl hU⟩
  · rcases h6 T αs τs hσ with ⟨he, hl⟩ | ⟨hk, -⟩ | h
    · exact .inl ⟨he, hl.trans hs⟩
    · exact .inr (.inl ⟨hk, .inl hU⟩)
    · exact .inr (.inr (h.mono hs))

theorem NodeInv.killed {σ U : Ty} (hk : Killed D Δ Γ₁ U σ) : NodeInv D Δ Γ₁ Γ₂ σ U :=
  ⟨fun _ _ _ => .inr hk, fun _ _ _ => .inr hk, fun _ _ _ _ => .inr hk,
    fun _ _ _ _ _ _ => .inr hk, fun _ _ _ _ _ => .inr hk, fun _ _ _ _ => .inr (.inl hk)⟩

theorem NodeInv.of_mutLoan {γ : Option LftVar} {σc U : Ty}
    (h : TiedBelow D Δ Γ₁ Γ₂ U σc ∨ Killed D Δ Γ₁ U (.mutLoan γ σc)) :
    NodeInv D Δ Γ₁ Γ₂ (.mutLoan γ σc) U := by
  refine ⟨fun γ' σc' hσ => ?_, nofun, nofun, nofun, nofun, nofun⟩
  obtain ⟨rfl, rfl⟩ := Ty.mutLoan.inj hσ
  exact h

theorem NodeInv.of_shrLoan {γ : Option LftVar} {σc U : Ty}
    (h : TiedBelow D Δ Γ₁ Γ₂ U σc ∨ Killed D Δ Γ₁ U (.shrLoan γ σc)) :
    NodeInv D Δ Γ₁ Γ₂ (.shrLoan γ σc) U := by
  refine ⟨nofun, fun γ' σc' hσ => ?_, nofun, nofun, nofun, nofun⟩
  obtain ⟨rfl, rfl⟩ := Ty.shrLoan.inj hσ
  exact h

theorem NodeInv.of_ifThenElse {s : SymbolicId} {σ₀ σ₁ U : Ty}
    (h : (TiedBelow D Δ Γ₁ Γ₂ U σ₀ ∧ TiedBelow D Δ Γ₁ Γ₂ U σ₁) ∨
      Killed D Δ Γ₁ U (.ifThenElse s σ₀ σ₁)) :
    NodeInv D Δ Γ₁ Γ₂ (.ifThenElse s σ₀ σ₁) U := by
  refine ⟨nofun, nofun, fun s' σ₀' σ₁' hσ => ?_, nofun, nofun, nofun⟩
  obtain ⟨rfl, rfl, rfl⟩ := Ty.ifThenElse.inj hσ
  exact h

theorem NodeInv.of_resLoan {a b : Option LftVar} {p σc f U : Ty}
    (h : ((TiedBelow D Δ Γ₁ Γ₂ U σc ∨
        ∃ Α' e, Subtype D Δ Γ₁ Α' σc e ∧ Forgettable D Δ Γ₁ ∅ false (.mutBorrow none p e)) ∧
      TiedBelow D Δ Γ₁ Γ₂ U (.mutLoan b f)) ∨ Killed D Δ Γ₁ U (.resLoan a p σc b f)) :
    NodeInv D Δ Γ₁ Γ₂ (.resLoan a p σc b f) U := by
  refine ⟨nofun, nofun, nofun, fun a' p' σc' b' f' hσ => ?_, nofun, nofun⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Ty.resLoan.inj hσ
  exact h

theorem NodeInv.of_resBorrow {a b : Option LftVar} {p f U : Ty}
    (h : TiedBelow D Δ Γ₁ Γ₂ U (.mutBorrow b f p) ∨ Killed D Δ Γ₁ U (.resBorrow a p b f)) :
    NodeInv D Δ Γ₁ Γ₂ (.resBorrow a p b f) U := by
  refine ⟨nofun, nofun, nofun, nofun, fun a' p' b' f' hσ => ?_, nofun⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := Ty.resBorrow.inj hσ
  exact h

theorem NodeInv.of_adt {T : String} {αs : List (Option LftVar)} {τs : List Ty} {U : Ty}
    (h : AdtTie D Δ Γ₁ Γ₂ U (.adt T αs τs) T) : NodeInv D Δ Γ₁ Γ₂ (.adt T αs τs) U := by
  refine ⟨nofun, nofun, nofun, nofun, nofun, fun T' αs' τs' hσ => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := Ty.adt.inj hσ
  exact .inr (.inr h)

/-! ### Inner types of an endable, well-formed type -/

theorem lifetimes_mutLoan_inner {a : Option LftVar} {t : Ty} :
    t.lifetimes ⊆ (Ty.mutLoan a t).lifetimes := by
  simp only [Ty.lifetimes]
  exact Finset.subset_union_right

theorem lifetimes_shrLoan_inner {a : Option LftVar} {t : Ty} :
    t.lifetimes ⊆ (Ty.shrLoan a t).lifetimes := by
  simp only [Ty.lifetimes]
  exact Finset.subset_union_right

theorem lifetimes_resLoan_content {a b : Option LftVar} {p c f : Ty} :
    c.lifetimes ⊆ (Ty.resLoan a p c b f).lifetimes := by
  intro y hy
  simp only [Ty.lifetimes, Finset.mem_union]
  exact .inl (.inl (.inr hy))

theorem lifetimes_resLoan_future {a b : Option LftVar} {p c f : Ty} :
    (Ty.mutLoan b f).lifetimes ⊆ (Ty.resLoan a p c b f).lifetimes := by
  intro y hy
  simp only [Ty.lifetimes, Finset.mem_union] at hy ⊢
  rcases hy with hy | hy
  · exact .inl (.inr hy)
  · exact .inr hy

theorem lifetimes_resBorrow_mutBorrow {a b : Option LftVar} {p f : Ty} :
    (Ty.mutBorrow b f p).lifetimes ⊆ (Ty.resBorrow a p b f).lifetimes := by
  intro y hy
  simp only [Ty.lifetimes, Finset.mem_union] at hy ⊢
  rcases hy with (hy | hy) | hy
  · exact .inl (.inr hy)
  · exact .inr hy
  · exact .inl (.inl (.inr hy))

theorem lifetimes_ifThenElse_left {s : SymbolicId} {t₀ t₁ : Ty} :
    t₀.lifetimes ⊆ (Ty.ifThenElse s t₀ t₁).lifetimes := by
  simp only [Ty.lifetimes]
  exact Finset.subset_union_left

theorem lifetimes_ifThenElse_right {s : SymbolicId} {t₀ t₁ : Ty} :
    t₁.lifetimes ⊆ (Ty.ifThenElse s t₀ t₁).lifetimes := by
  simp only [Ty.lifetimes]
  exact Finset.subset_union_right

theorem endable_mutLoan_inner {a : Option LftVar} {t : Ty}
    (he : (Ty.mutLoan a t).Endable D Δ Γ₂) : t.Endable D Δ Γ₂ := by
  cases he with
  | mutLoan heq h =>
      obtain ⟨-, rfl⟩ := Ty.mutLoan.inj heq
      exact h
  | _ => cases ‹_ = _›

theorem endable_shrLoan_inner {a : Option LftVar} {t : Ty}
    (he : (Ty.shrLoan a t).Endable D Δ Γ₂) : t.Endable D Δ Γ₂ := by
  cases he with
  | shrLoan heq h =>
      obtain ⟨-, rfl⟩ := Ty.shrLoan.inj heq
      exact h
  | _ => cases ‹_ = _›

theorem endable_resLoan_inner {a b : Option LftVar} {p c f : Ty}
    (he : (Ty.resLoan a p c b f).Endable D Δ Γ₂) :
    c.Endable D Δ Γ₂ ∧ (Ty.mutLoan b f).Endable D Δ Γ₂ := by
  cases he with
  | resLoan heq hc hf _ =>
      obtain ⟨-, rfl, rfl, rfl, rfl⟩ := Ty.resLoan.inj heq
      exact ⟨hc, .mutLoan rfl hf⟩
  | _ => cases ‹_ = _›

theorem endable_resBorrow_inner {a b : Option LftVar} {p f : Ty}
    (he : (Ty.resBorrow a p b f).Endable D Δ Γ₂) :
    (Ty.mutBorrow b f p).Endable D Δ Γ₂ := by
  cases he with
  | resBorrow heq hp hd =>
      obtain ⟨-, rfl, rfl, rfl⟩ := Ty.resBorrow.inj heq
      exact .mutBorrow rfl hd hp
  | _ => cases ‹_ = _›

theorem endable_ifThenElse_inner {s : SymbolicId} {t₀ t₁ : Ty}
    (he : (Ty.ifThenElse s t₀ t₁).Endable D Δ Γ₂) :
    t₀.Endable D Δ Γ₂ ∧ t₁.Endable D Δ Γ₂ := by
  cases he with
  | ifThenElse heq h₀ h₁ =>
      obtain ⟨rfl, rfl, rfl⟩ := Ty.ifThenElse.inj heq
      exact ⟨h₀, h₁⟩
  | _ => cases ‹_ = _›

theorem wf_resLoan_future {a b : Option LftVar} {p c f : Ty}
    (hw : (Ty.resLoan a p c b f).WellFormed D Δ) : (Ty.mutLoan b f).WellFormed D Δ := by
  obtain ⟨-, -, -, -, hf, -, hb⟩ := Ty.WellFormed.resLoan_iff.mp hw
  exact Ty.WellFormed.mutLoan_iff.mpr ⟨hf, hb⟩

theorem wf_resBorrow_mutBorrow {a b : Option LftVar} {p f : Ty}
    (hw : (Ty.resBorrow a p b f).WellFormed D Δ) : (Ty.mutBorrow b f p).WellFormed D Δ := by
  obtain ⟨hc, hp, hf, -, hb⟩ := Ty.WellFormed.resBorrow_iff.mp hw
  exact Ty.WellFormed.mutBorrow_iff.mpr ⟨hc.symm, hf, hp, hb⟩

/-- Subtype-Refl: every head ties its children to the corresponding parts of `U` itself. -/
theorem NodeInv.refl {U : Ty} (hw : U.WellFormed D Δ) (he : U.Endable D Δ Γ₂) :
    NodeInv D Δ Γ₁ Γ₂ U U := by
  refine ⟨fun γ σc hσ => ?_, fun γ σc hσ => ?_, fun s σ₀ σ₁ hσ => ?_, fun a p σc b f hσ => ?_,
    fun a p b f hσ => ?_, fun T αs τs hσ => ?_⟩
  · subst hσ
    exact .inl ⟨∅, σc, .refl rfl, (Ty.WellFormed.mutLoan_iff.mp hw).1,
      endable_mutLoan_inner he, lifetimes_mutLoan_inner⟩
  · subst hσ
    exact .inl ⟨∅, σc, .refl rfl, (Ty.WellFormed.shrLoan_iff.mp hw).1,
      endable_shrLoan_inner he, lifetimes_shrLoan_inner⟩
  · subst hσ
    obtain ⟨-, hw₀, hw₁⟩ := Ty.WellFormed.ifThenElse_iff.mp hw
    obtain ⟨he₀, he₁⟩ := endable_ifThenElse_inner he
    exact .inl ⟨⟨∅, σ₀, .refl rfl, hw₀, he₀, lifetimes_ifThenElse_left⟩,
      ⟨∅, σ₁, .refl rfl, hw₁, he₁, lifetimes_ifThenElse_right⟩⟩
  · subst hσ
    obtain ⟨-, -, -, hwc, -, -, -⟩ := Ty.WellFormed.resLoan_iff.mp hw
    obtain ⟨hec, hef⟩ := endable_resLoan_inner he
    exact .inl ⟨.inl ⟨∅, σc, .refl rfl, hwc, hec, lifetimes_resLoan_content⟩,
      ⟨∅, _, .refl rfl, wf_resLoan_future hw, hef, lifetimes_resLoan_future⟩⟩
  · subst hσ
    exact .inl ⟨∅, _, .refl rfl, wf_resBorrow_mutBorrow hw, endable_resBorrow_inner he,
      lifetimes_resBorrow_mutBorrow⟩
  · subst hσ
    exact .inl ⟨he, subset_rfl⟩

/-- **The node inversion.** `σ ≤ U` (trans-free), `U` well formed and endable in `Γ₂`, ties the
    children of `σ`'s head as `NodeInv` says. The `…-Right` rules are peeled by recursion on the
    loan nesting of `U`. -/
theorem nodeInv {σ : Ty} :
    ∀ (U : Ty) {Α : LftSet}, SubtypeTF D Δ Γ₁ Α σ U → U.WellFormed D Δ →
      U.Endable D Δ Γ₂ → NodeInv D Δ Γ₁ Γ₂ σ U
  | U, Α, h, hw, he => by
    have hh := h
    cases h with
    | refl h0 =>
        subst h0
        exact NodeInv.refl hw he
    | mutLoan h0 h1 _ hsub =>
        subst h0 h1
        exact NodeInv.of_mutLoan (.inl ⟨_, _, hsub, (Ty.WellFormed.mutLoan_iff.mp hw).1,
          endable_mutLoan_inner he, lifetimes_mutLoan_inner⟩)
    | mutLoanDeadLeft h0 h1 _ hsub =>
        subst h0 h1
        exact NodeInv.of_mutLoan (.inl (.here hsub hw he))
    | shrLoan h0 h1 _ hsub =>
        subst h0 h1
        exact NodeInv.of_shrLoan (.inl ⟨_, _, hsub, (Ty.WellFormed.shrLoan_iff.mp hw).1,
          endable_shrLoan_inner he, lifetimes_shrLoan_inner⟩)
    | shrLoanSubsumed h0 h1 _ _ hsub =>
        subst h0 h1
        exact NodeInv.of_shrLoan (.inl (.here hsub hw he))
    | shrLoanDeadLeft h0 h1 _ hsub =>
        subst h0 h1
        exact NodeInv.of_shrLoan (.inl (.here hsub hw he))
    | ifThenElse h0 h1 hsub₀ hsub₁ =>
        subst h0 h1
        obtain ⟨-, hw₀, hw₁⟩ := Ty.WellFormed.ifThenElse_iff.mp hw
        obtain ⟨he₀, he₁⟩ := endable_ifThenElse_inner he
        exact NodeInv.of_ifThenElse (.inl ⟨⟨_, _, hsub₀, hw₀, he₀, lifetimes_ifThenElse_left⟩,
          ⟨_, _, hsub₁, hw₁, he₁, lifetimes_ifThenElse_right⟩⟩)
    | resLoan h0 h1 _ hββ _ hsubc hsubf _ =>
        subst h0 h1
        obtain ⟨-, -, -, hwc, -, -, -⟩ := Ty.WellFormed.resLoan_iff.mp hw
        obtain ⟨hec, hef⟩ := endable_resLoan_inner he
        exact NodeInv.of_resLoan (.inl ⟨.inl ⟨_, _, hsubc, hwc, hec, lifetimes_resLoan_content⟩,
          ⟨_, _, .mutLoan rfl rfl hββ hsubf, wf_resLoan_future hw, hef,
            lifetimes_resLoan_future⟩⟩)
    | resLoanLeft h0 _ _ hsubc _ hfg hsubf _ =>
        subst h0
        exact NodeInv.of_resLoan (.inl ⟨.inr ⟨_, _, hsubc, hfg⟩, .here hsubf hw he⟩)
    | resBorrow h0 h1 _ hββ hsubp hsubf hwf =>
        subst h0 h1
        exact NodeInv.of_resBorrow (.inl ⟨_, _, .mutBorrow rfl rfl hββ hsubf hsubp hwf,
          wf_resBorrow_mutBorrow hw, endable_resBorrow_inner he, lifetimes_resBorrow_mutBorrow⟩)
    | resBorrowLeft h0 _ hsub =>
        subst h0
        exact NodeInv.of_resBorrow (.inl (.here hsub hw he))
    | adt h0 h1 =>
        subst h0 h1
        exact NodeInv.of_adt ⟨_, _, hh, hw, he, subset_rfl, .inl ⟨_, _, rfl⟩⟩
    | adtStructAdt _ h0 h1 =>
        subst h0 h1
        exact NodeInv.of_adt ⟨_, _, hh, hw, he, subset_rfl, .inl ⟨_, _, rfl⟩⟩
    | adtStruct _ h0 h1 =>
        subst h0 h1
        exact NodeInv.of_adt ⟨_, _, hh, hw, he, subset_rfl, .inr (.inl ⟨_, _, _, rfl⟩)⟩
    | adtVariants h0 h1 =>
        subst h0 h1
        exact NodeInv.of_adt ⟨_, _, hh, hw, he, subset_rfl, .inr (.inr ⟨_, _, rfl⟩)⟩
    | bot h0 h1 hf _ _ =>
        subst h0 h1
        exact NodeInv.killed ⟨⟨_, _, hf⟩, .inl (.inl ⟨_, rfl⟩)⟩
    | mutLoanRightForget h0 h1 _ hf =>
        subst h0 h1
        exact NodeInv.killed ⟨⟨_, _, hf⟩, .inl (.inr (.inl ⟨_, _, rfl⟩))⟩
    | mutBorrowDeadRight h1 _ hf _ _ =>
        subst h1
        exact NodeInv.killed ⟨⟨_, _, hf⟩, .inr (.inl ⟨_, _, _, rfl⟩)⟩
    | shrBorrowDeadRight h1 _ hf _ =>
        subst h1
        exact NodeInv.killed ⟨⟨_, _, hf⟩, .inr (.inr ⟨_, _, rfl⟩)⟩
    | mutLoanRight h0 h1 hsub =>
        subst h0 h1
        exact (nodeInv _ hsub (Ty.WellFormed.mutLoan_iff.mp hw).1
          (endable_mutLoan_inner he)).lift lifetimes_mutLoan_inner (.inr (.inl ⟨_, _, rfl⟩))
    | shrLoanRight h0 h1 hsub =>
        subst h0 h1
        exact (nodeInv _ hsub (Ty.WellFormed.shrLoan_iff.mp hw).1
          (endable_shrLoan_inner he)).lift lifetimes_shrLoan_inner
          (.inr (.inr (.inl ⟨_, _, rfl⟩)))
    | resLoanRight h1 _ _ _ hsub _ _ =>
        subst h1
        exact (nodeInv _ hsub (wf_resLoan_future hw) (endable_resLoan_inner he).2).lift
          lifetimes_resLoan_future (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl⟩))))
    | resBorrowRight h1 hsub _ =>
        subst h1
        exact (nodeInv _ hsub (wf_resBorrow_mutBorrow hw) (endable_resBorrow_inner he)).lift
          lifetimes_resBorrow_mutBorrow (.inr (.inr (.inr (.inr ⟨_, _, _, _, rfl⟩))))
    | literalValue h0 _ | symbolicElim h0 _ | symbolicSubtype h0 _ _ | symbolicLeft h0 _
    | mutBorrow h0 _ _ _ _ _ | shrBorrow h0 _ _ _ | box h0 _ _ | tuple h0 _ _ _
    | cons h0 _ _ _ _ _ _ | consAdt _ h0 _ _ _ _ _ _ _ _ _ _ _ | fnPtr h0 _ _
    | variants h0 _ | consVariants h0 _ | variantsAdt h0 _ | variantsStruct h0 _
    | variantsCons h0 _ =>
        subst h0
        exact ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
termination_by U => loanDepth U
decreasing_by
  · subst_vars
    simp only [loanDepth]
    omega
  · subst_vars
    simp only [loanDepth]
    omega
  · subst_vars
    simp only [loanDepth]
    omega
  · subst_vars
    simp only [loanDepth]
    omega

/-! ### A structurally headed source (R-IMG-HDR, round 27) -/

/-- **What `σ ≤ U` gives at a structurally headed `σ`** (box, tuple, constructor value, mutable
    borrow): `σ` is forgettable (Subtype-Bot, or Subtype-MutableLoan-RightForget after the
    peeling), or `σ ≤ V` (trans-free, at some index) with `V` well formed, endable in `Γ₂`, naming
    only lifetimes of `U`, and structurally headed or an ADT type (Subtype-Cons-Adt). -/
def HeadInv (D : DeclCtx) (Δ : TyVarCtx) (Γ₁ Γ₂ : LftCtx) (σ U : Ty) : Prop :=
  (∃ Α inside, Forgettable D Δ Γ₁ Α inside σ) ∨
    ∃ Α' V, SubtypeTF D Δ Γ₁ Α' σ V ∧ V.WellFormed D Δ ∧ V.Endable D Δ Γ₂ ∧
      V.lifetimes ⊆ U.lifetimes ∧
      (V.StructHead ∨ (∃ T αs τs, V = .adt T αs τs) ∨ ∃ T τs W, V = .variants T τs W)

theorem HeadInv.mono {σ U U' : Ty} (h : HeadInv D Δ Γ₁ Γ₂ σ U)
    (hs : U.lifetimes ⊆ U'.lifetimes) : HeadInv D Δ Γ₁ Γ₂ σ U' := by
  rcases h with hk | ⟨Α', V, h0, hw, he, hl, hh⟩
  · exact .inl hk
  · exact .inr ⟨Α', V, h0, hw, he, hl.trans hs, hh⟩

/-- **The head inversion.** `σ ≤ U` (trans-free) at a structurally headed `σ`, `U` well formed and
    endable in `Γ₂`: `HeadInv`. A structural head of `U` is the congruence or Subtype-Refl; an ADT
    `U` is Subtype-Cons-Adt; a `⊥` or a loan-headed `U` is Subtype-Bot, -RightForget, or a `…-Right`
    rule, peeled by recursion on `loanDepth U` (Subtype-ReservedBorrow-Right ends at a
    mutable-borrow type). -/
theorem headInv {σ : Ty} (hσ : σ.StructHead) :
    ∀ (U : Ty) {Α : LftSet}, SubtypeTF D Δ Γ₁ Α σ U → U.WellFormed D Δ →
      U.Endable D Δ Γ₂ → HeadInv D Δ Γ₁ Γ₂ σ U
  | U, Α, h, hw, he => by
    have hh := h
    cases h with
    | refl h0 =>
        subst h0
        exact .inr ⟨Α, σ, hh, hw, he, subset_rfl, .inl hσ⟩
    | mutBorrow h0 h1 =>
        subst h0 h1
        exact .inr ⟨Α, _, hh, hw, he, subset_rfl, .inl trivial⟩
    | box h0 h1 =>
        subst h0 h1
        exact .inr ⟨Α, _, hh, hw, he, subset_rfl, .inl trivial⟩
    | tuple h0 h1 =>
        subst h0 h1
        exact .inr ⟨Α, _, hh, hw, he, subset_rfl, .inl trivial⟩
    | cons h0 h1 =>
        subst h0 h1
        exact .inr ⟨Α, _, hh, hw, he, subset_rfl, .inl trivial⟩
    | consAdt _ h0 h1 =>
        subst h0 h1
        exact .inr ⟨Α, _, hh, hw, he, subset_rfl, .inr (.inl ⟨_, _, _, rfl⟩)⟩
    | consVariants h0 h1 =>
        subst h0 h1
        exact .inr ⟨Α, _, hh, hw, he, subset_rfl, .inr (.inr ⟨_, _, _, rfl⟩)⟩
    | bot h0 h1 hf _ _ =>
        subst h0 h1
        exact .inl ⟨_, _, hf⟩
    | mutLoanRightForget h0 h1 _ hf =>
        subst h0 h1
        exact .inl ⟨_, _, hf⟩
    | mutBorrowDeadRight _ _ hf _ _ =>
        exact .inl ⟨_, _, hf⟩
    | shrBorrowDeadRight _ _ hf _ =>
        exact .inl ⟨_, _, hf⟩
    | mutLoanRight h0 h1 hsub =>
        subst h0 h1
        exact (headInv hσ _ hsub (Ty.WellFormed.mutLoan_iff.mp hw).1
          (endable_mutLoan_inner he)).mono lifetimes_mutLoan_inner
    | shrLoanRight h0 h1 hsub =>
        subst h0 h1
        exact (headInv hσ _ hsub (Ty.WellFormed.shrLoan_iff.mp hw).1
          (endable_shrLoan_inner he)).mono lifetimes_shrLoan_inner
    | resLoanRight h1 _ _ _ hsub _ _ =>
        subst h1
        exact (headInv hσ _ hsub (wf_resLoan_future hw) (endable_resLoan_inner he).2).mono
          lifetimes_resLoan_future
    | resBorrowRight h1 hsub _ =>
        subst h1
        exact (headInv hσ _ hsub (wf_resBorrow_mutBorrow hw) (endable_resBorrow_inner he)).mono
          lifetimes_resBorrow_mutBorrow
    | literalValue h0 _ | symbolicElim h0 _ | symbolicSubtype h0 _ _ | symbolicLeft h0 _
    | ifThenElse h0 _ _ _ | shrBorrow h0 _ _ _ | mutLoan h0 _ _ _ | shrLoan h0 _ _ _
    | resLoan h0 _ _ _ _ _ _ _ | resBorrow h0 _ _ _ _ _ _ | resLoanLeft h0 _ _ _ _ _ _ _
    | resBorrowLeft h0 _ _ | shrLoanSubsumed h0 _ _ _ _ | mutLoanDeadLeft h0 _ _ _
    | shrLoanDeadLeft h0 _ _ _ | adt h0 _ _ _ _ _ _ _ _ _ | adtStruct _ h0 _ _ _ _ _ _ _ _ _ _ _ _
    | adtStructAdt _ h0 _ _ _ _ _ _ _ _ _ _ _ | fnPtr h0 _ _
    | variants h0 _ | variantsAdt h0 _ | adtVariants h0 _ | variantsStruct h0 _
    | variantsCons h0 _ =>
        subst h0
        exact absurd hσ id
termination_by U => loanDepth U
decreasing_by
  · subst_vars
    simp only [loanDepth]
    omega
  · subst_vars
    simp only [loanDepth]
    omega
  · subst_vars
    simp only [loanDepth]
    omega
  · subst_vars
    simp only [loanDepth]
    omega

end BorrowCheck.BC.SubtypeInvNodes

end
