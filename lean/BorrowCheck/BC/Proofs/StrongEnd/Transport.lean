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
module

public import Mathlib.Data.Finset.Image
public import BorrowCheck.BC.Proofs.StrongEnd.SubstDecl
public import BorrowCheck.BC.Proofs.SubtypeToShared
public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.BC.Proofs.HR.DeclExtend
public import BorrowCheck.BC.Proofs.HR.Open
public import BorrowCheck.Tactics.LCv

@[expose] public section

namespace BorrowCheck.BC

private theorem Value.EndLifetimes.symbolic_inv {D : DeclCtx} {Ξ : LftCtx}
    {s : SymbolId} {l : Literal.Ty} {out : Value}
    (h : (Value.symbolic s l).EndLifetimes D Ξ out) : out = .symbolic s l := by
  cases h with
  | symbolic he ho => cases he; exact ho
  | lit he | var he | tuple he | box he | bot he | adt he | cons he
  | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
  | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
  | resLoan he | resBorrow he | ifThenElse he | fnPtr he => cases he

private theorem Value.EndLifetimes.ifThenElse_inv {D : DeclCtx} {Ξ : LftCtx}
    {s : SymbolId} {τ₀ τ₁ out : Value}
    (h : (Value.ifThenElse s τ₀ τ₁).EndLifetimes D Ξ out) :
    ∃ τ'₀ τ'₁, out = .ifThenElse s τ'₀ τ'₁ ∧
      τ₀.EndLifetimes D Ξ τ'₀ ∧ τ₁.EndLifetimes D Ξ τ'₁ := by
  cases h with
  | ifThenElse he ho h₀ h₁ => cases he; exact ⟨_, _, ho, h₀, h₁⟩
  | lit he | var he | tuple he | box he | bot he | adt he | cons he
  | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
  | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
  | resLoan he | resBorrow he | symbolic he | fnPtr he => cases he

attribute [local simp] LftLiveNonempty.not_dead

private theorem Value.EndLifetimes.resLoan_inv {D : DeclCtx} {Ξ : LftCtx}
    {α β : Option LftVar} {τ_p τ_c τ_f out : Value}
    (h : (Value.resLoan α τ_p τ_c β τ_f).EndLifetimes D Ξ out) :
    ∃ p c f, out = .resLoan (endLifetime Ξ α) p c (endLifetime Ξ β) f ∧
      τ_p.EndLifetimes D Ξ p ∧ τ_c.EndLifetimes D Ξ c ∧ τ_f.EndLifetimes D Ξ f := by
  cases h with
  | resLoan hs ho hα hβ hp hc hf =>
      injection hs
      subst_vars
      exact ⟨_, _, _, rfl, hp, hc, hf⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.resBorrow_inv {D : DeclCtx} {Ξ : LftCtx}
    {α β : Option LftVar} {τ_p τ_f out : Value}
    (h : (Value.resBorrow α τ_p β τ_f).EndLifetimes D Ξ out) :
    ∃ p f, out = .resBorrow (endLifetime Ξ α) p (endLifetime Ξ β) f ∧
      τ_p.EndLifetimes D Ξ p ∧ τ_f.EndLifetimes D Ξ f := by
  cases h with
  | resBorrow hs ho hα hβ hp hf =>
      injection hs
      subst_vars
      exact ⟨_, _, rfl, hp, hf⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.mutBorrow_normalize {D : DeclCtx} {Ξ : LftCtx}
    {α : Option LftVar} {p p' c c' : Value}
    (hp : p.EndLifetimes D Ξ p') (hc : c.EndLifetimes D Ξ c') :
    (Value.mutBorrow α p c).EndLifetimes D Ξ (.mutBorrow (endLifetime Ξ α) p' c') := by
  by_cases hd : LftDead Ξ α
  · exact .mutBorrowDead rfl (by simp [endLifetime, hd]) hd hp hc
  · exact .mutBorrowLive rfl (by simp [endLifetime, hd]) hd hp hc

private theorem Value.EndLifetimes.mutLoan_normalize {D : DeclCtx} {Ξ : LftCtx}
    {α : Option LftVar} {τ τ' : Value} (h : τ.EndLifetimes D Ξ τ') :
    (Value.mutLoan α τ).EndLifetimes D Ξ (.mutLoan (endLifetime Ξ α) τ') := by
  by_cases hd : LftDead Ξ α
  · exact .mutLoanDead rfl (by simp [endLifetime, hd]) hd h
  · exact .mutLoanLive rfl (by simp [endLifetime, hd]) hd h

private theorem Value.EndLifetimes.compat (hD : D.WellFormed) {Δ : TyVarCtx}
    {Ξ : LftCtx} {τ τ₀ τ₁ : Value} (hw : τ.WellFormedRec D Δ)
    (h₀ : τ.EndLifetimes D Ξ τ₀)
    (h₁ : τ.EndLifetimes D Ξ τ₁) :
    Compat D τ₀ τ₁ :=
  Compat.trans ((h₀.wellFormedRec_compat hD (Δ := Δ)).2 hw).symm
    ((h₁.wellFormedRec_compat hD (Δ := Δ)).2 hw)

theorem Compat.endLifetimesRec (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx}
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Compat D τ₀ τ₁) (hw : τ₀.WellFormedRec D Δ)
    (h₀ : τ₀.EndLifetimes D Γ τ'₀)
    (h₁ : τ₁.EndLifetimes D Γ τ'₁) :
    Compat D τ'₀ τ'₁ :=
  Compat.trans ((h₀.wellFormedRec_compat hD (Δ := Δ)).2 hw).symm
    (h.trans ((h₁.wellFormedRec_compat hD (Δ := Δ)).2
      ((Compat.wellFormedRec_iff hD h).mp hw)))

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

/-- Opening with lifetimes never yields `∅`. -/
private theorem LftVar.openLft_isSome (k : Nat) (βs : List Lifetime) (v : LftVar) :
    (LftVar.openLft k (βs.map some) v).isSome := by
  cases v with
  | free a => rfl
  | bound b =>
      obtain ⟨d, i⟩ := b
      simp only [LftVar.openLft]
      split
      · split
        · rename_i heq
          simp only [List.getElem?_map, Option.map_eq_some_iff] at heq
          obtain ⟨β, _, rfl⟩ := heq
          rfl
        · rfl
      · rfl

/-- Opening at lifetimes made live preserves deadness of the lifetimes that do
    not mention them. -/
private theorem LftDead.openLft_iff {Ξ Ξ' : LftCtx} {βs : List Lifetime}
    (hlive : ∀ a, a ∈ Ξ'.live ↔ a ∈ Ξ.live ∨ a ∈ βs) (k : Nat) {α : Option LftVar}
    (hα : ∀ β ∈ βs, β ∉ LftVar.freeLifetimes α) :
    LftDead Ξ' (α.bind (LftVar.openLft k (βs.map some))) ↔ LftDead Ξ α := by
  rcases α with _ | ⟨a⟩ | ⟨d, i⟩
  · exact ⟨fun _ => .empty, fun _ => .empty⟩
  · have ha : a ∉ βs := fun h => hα a h (by simp [LftVar.freeLifetimes, LftVar.toFree?])
    simp only [Option.bind_some, LftVar.openLft]
    constructor
    · intro h
      cases h with
      | mem h => exact .mem (fun h' => h ((hlive a).mpr (Or.inl h')))
    · intro h
      cases h with
      | mem h => exact .mem (fun h' => ((hlive a).mp h').elim h ha)
  · simp only [Option.bind_some, LftVar.openLft]
    constructor
    · intro h
      split at h
      · split at h
        · rename_i heq
          simp only [List.getElem?_map, Option.map_eq_some_iff] at heq
          obtain ⟨β, hβ, rfl⟩ := heq
          cases h with
          | mem h => exact (h ((hlive β).mpr (Or.inr (List.mem_of_getElem? hβ)))).elim
        · cases h
      · cases h
    · intro h
      cases h

/-- Ending an optional lifetime commutes with opening at lifetimes made live. -/
private theorem endOpt_openLft {Ξ Ξ' : LftCtx} {βs : List Lifetime}
    (hlive : ∀ a, a ∈ Ξ'.live ↔ a ∈ Ξ.live ∨ a ∈ βs) (k : Nat) {α : Option LftVar}
    (hα : ∀ β ∈ βs, β ∉ LftVar.freeLifetimes α) :
    (if LftDead Ξ α then none else α).bind (LftVar.openLft k (βs.map some)) =
      if LftDead Ξ' (α.bind (LftVar.openLft k (βs.map some))) then none
      else α.bind (LftVar.openLft k (βs.map some)) := by
  by_cases hd : LftDead Ξ α
  · rw [if_pos hd, if_pos ((LftDead.openLft_iff hlive k hα).mpr hd)]
    rfl
  · rw [if_neg hd, if_neg (fun h => hd ((LftDead.openLft_iff hlive k hα).mp h))]

/-- Compatibility of well-formed values is preserved by opening a binder. -/
private theorem Compat.openLft_of_wf {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (βs : List (Option Lifetime)) {a b : Value} (ha : a.WellFormedRec D Δ)
    (h : Compat D a b) (k : Nat) :
    Compat D (a.openLft k βs) (b.openLft k βs) :=
  (Compat.iff_shape ((Value.WellFormedRec.openLft_iff hD βs a k).mpr ha)
    ((Value.WellFormedRec.openLft_iff hD βs b k).mpr
      ((Compat.wellFormedRec_iff hD h).mp ha))).mpr
    (by rw [Value.shape_openLft, Value.shape_openLft]; exact h.toShape)

/-- Freshness for a list member. -/
private theorem fresh_of_mem {βs : List Lifetime} {τs : List Value} {acc : Finset Lifetime}
    (h : ∀ β ∈ βs, β ∉ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) acc)
    {i : Nat} (hi : i < τs.length) : ∀ β ∈ βs, β ∉ τs[i].lifetimes := fun β hβ hm =>
  h β hβ ((mem_foldl_union _ _ _ _).mpr (Or.inr ⟨τs[i], List.getElem_mem hi, hm⟩))

/-- Membership in the lifetimes of constraints. -/
private theorem mem_constraints_foldl {C : List LftVarConstraint} {acc : Finset Lifetime}
    {b : Lifetime} {c : LftVarConstraint} (hc : c ∈ C)
    (hb : b ∈ LftVar.freeLifetimes c.shorter ∨ b ∈ LftVar.freeLifetimes c.longer) :
    b ∈ C.foldl (fun acc c =>
      acc ∪ LftVar.freeLifetimes c.shorter ∪ LftVar.freeLifetimes c.longer) acc := by
  induction C generalizing acc with
  | nil => simp at hc
  | cons c' C ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hc with rfl | hc
      · have hsub : ∀ (C : List LftVarConstraint) (acc : Finset Lifetime), acc ⊆
            C.foldl (fun acc c =>
              acc ∪ LftVar.freeLifetimes c.shorter ∪ LftVar.freeLifetimes c.longer) acc := by
          intro C
          induction C with
          | nil => intro acc; exact Finset.Subset.refl _
          | cons d C ihC =>
              intro acc
              exact (Finset.subset_union_left.trans Finset.subset_union_left).trans (ihC _)
        apply hsub
        rcases hb with hb | hb
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hb)
        · exact Finset.mem_union_right _ hb
      · exact ih hc

/-- Ending constraints commutes with opening at lifetimes made live. -/
private theorem endConstraints_openLft {Ξ Ξ' : LftCtx} {βs : List Lifetime}
    (hlive : ∀ a, a ∈ Ξ'.live ↔ a ∈ Ξ.live ∨ a ∈ βs) (k : Nat) {C : List LftVarConstraint}
    (hC : ∀ β ∈ βs, β ∉ LftVarConstraint.lifetimes C) :
    endConstraints Ξ' (LftVarConstraint.openLft k (βs.map some) C) =
      LftVarConstraint.openLft k (βs.map some) (endConstraints Ξ C) := by
  have hmem : ∀ c ∈ C, (∀ β ∈ βs, β ∉ LftVar.freeLifetimes c.shorter) ∧
      ∀ β ∈ βs, β ∉ LftVar.freeLifetimes c.longer := by
    intro c hc
    refine ⟨fun β hβ hm => hC β hβ ?_, fun β hβ hm => hC β hβ ?_⟩
    · exact mem_constraints_foldl hc (Or.inl hm)
    · exact mem_constraints_foldl hc (Or.inr hm)
  clear hC
  unfold endConstraints LftVarConstraint.openLft
  simp only [List.map_map]
  refine List.map_congr_left (fun c hc => ?_)
  obtain ⟨h1, h2⟩ := hmem c hc
  simp only [Function.comp_apply]
  rw [← endOpt_openLft hlive k h1, ← endOpt_openLft hlive k h2]

/-- Ending ADT lifetime arguments commutes with opening at lifetimes made live. -/
private theorem endLftArgs_openLft {Ξ Ξ' : LftCtx} {βs : List Lifetime}
    (hlive : ∀ a, a ∈ Ξ'.live ↔ a ∈ Ξ.live ∨ a ∈ βs) (k : Nat) {αs : List (Option LftVar)}
    (hαs : ∀ β ∈ βs, β ∉ (αs.flatMap (fun α => (LftVar.toFree? α).toList)).toFinset) :
    endLftArgs Ξ' (αs.map (·.bind (LftVar.openLft k (βs.map some)))) =
      (endLftArgs Ξ αs).map (·.bind (LftVar.openLft k (βs.map some))) := by
  simp only [endLftArgs, List.map_map]
  refine List.map_congr_left (fun α hα => ?_)
  refine (endOpt_openLft hlive k (fun β hβ hm => hαs β hβ ?_)).symm
  simp only [List.mem_toFinset, List.mem_flatMap]
  exact ⟨α, hα, by simpa [LftVar.freeLifetimes] using hm⟩

/-- **Ending commutes with opening** at lifetimes `β⃗` that do not occur in the
    source and are live in the new ending context (which otherwise agrees with
    the old one on liveness). -/
theorem Value.EndLifetimes.openLft {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Ξ Ξ' : LftCtx} {βs : List Lifetime}
    (hlive : ∀ a, a ∈ Ξ'.live ↔ a ∈ Ξ.live ∨ a ∈ βs) {τ τ' : Value}
    (h : τ.EndLifetimes D Ξ τ') :
    τ.WellFormedRec D Δ → (∀ β ∈ βs, β ∉ τ.lifetimes) → ∀ k,
      (τ.openLft k (βs.map some)).EndLifetimes D Ξ' (τ'.openLft k (βs.map some)) := by
  induction h with
  | lit h₁ h₂ =>
      subst h₁ h₂
      intro _ _ k
      simp only [Value.openLft]
      exact .lit rfl rfl
  | var h₁ h₂ =>
      subst h₁ h₂
      intro _ _ k
      simp only [Value.openLft]
      exact .var rfl rfl
  | symbolic h₁ h₂ =>
      subst h₁ h₂
      intro _ _ k
      simp only [Value.openLft]
      exact .symbolic rfl rfl
  | bot h₁ h₂ hc =>
      subst h₁ h₂
      intro hw _ k
      simp only [Value.openLft]
      exact .bot rfl rfl (Compat.openLft_of_wf hD _ (Value.WellFormedRec.bot_iff.mp hw) hc k)
  | @tuple _ _ τs τs' h₁ h₂ hlen _ ih =>
      subst h₁ h₂
      intro hw hfr k
      simp only [Value.openLft]
      simp only [Value.lifetimes] at hfr
      refine .tuple rfl rfl (by simpa using hlen) (fun i hi => ?_)
      have hi' : i < τs.length := by simpa using hi
      simpa only [List.getElem_map] using ih i hi'
        (Value.WellFormedRec.tuple_iff.mp hw _ (List.getElem_mem hi')) (fresh_of_mem hfr hi') k
  | @adt _ _ T αs τs τs' h₁ h₂ hlen _ ih =>
      subst h₁ h₂
      intro hw hfr k
      simp only [Value.openLft]
      simp only [Value.lifetimes] at hfr
      refine .adt (τs' := τs'.map (Value.openLft k (βs.map some))) rfl ?_ (by simpa using hlen)
        (fun i hi => ?_)
      · rw [endLftArgs_openLft hlive k (fun β hβ hm => hfr β hβ (Finset.mem_union_left _ hm))]
      · have hi' : i < τs.length := by simpa using hi
        simpa only [List.getElem_map] using ih i hi'
          ((Value.WellFormedRec.adt_iff.mp hw).2 _ (List.getElem_mem hi'))
          (fresh_of_mem (fun β hβ hm => hfr β hβ (Finset.mem_union_right _ hm)) hi') k
  | @cons _ _ T n τs τs' υs υs' h₁ h₂ hlenτ hc hlenυ _ ih =>
      subst h₁ h₂
      intro hw hfr k
      simp only [Value.openLft]
      simp only [Value.lifetimes] at hfr
      have hw' := Value.WellFormedRec.cons_iff.mp hw
      refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_) (by simpa using hlenυ)
        (fun i hi => ?_)
      · have hj' : j < τs.length := by simpa using hj
        simpa only [List.getElem_map] using
          Compat.openLft_of_wf hD _ (hw'.1 _ (List.getElem_mem hj')) (hc j hj') k
      · have hi' : i < υs.length := by simpa using hi
        simpa only [List.getElem_map] using ih i hi'
          (hw'.2.2 _ (List.getElem_mem hi')) (fresh_of_mem hfr hi') k
  | mutBorrowDead h₁ h₂ hd _ _ ihp ihc =>
      subst h₁ h₂
      intro hw hfr k
      simp only [Value.openLft, Option.bind_none]
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      have hw' := Value.WellFormedRec.mutBorrow_iff.mp hw
      exact .mutBorrowDead rfl rfl
        ((LftDead.openLft_iff hlive k (fun β hβ => (hfr β hβ).1.1)).mpr hd)
        (ihp hw'.2.1 (fun β hβ => (hfr β hβ).1.2) k) (ihc hw'.2.2 (fun β hβ => (hfr β hβ).2) k)
  | mutBorrowLive h₁ h₂ hd _ _ ihp ihc =>
      subst h₁ h₂
      intro hw hfr k
      simp only [Value.openLft]
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      have hw' := Value.WellFormedRec.mutBorrow_iff.mp hw
      exact .mutBorrowLive rfl rfl
        (fun h => hd ((LftDead.openLft_iff hlive k (fun β hβ => (hfr β hβ).1.1)).mp h))
        (ihp hw'.2.1 (fun β hβ => (hfr β hβ).1.2) k) (ihc hw'.2.2 (fun β hβ => (hfr β hβ).2) k)
  | shrBorrowDead h₁ h₂ hd _ ih =>
      subst h₁ h₂
      intro hw hfr k
      simp only [Value.openLft, Option.bind_none]
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      exact .shrBorrowDead rfl rfl
        ((LftDead.openLft_iff hlive k (fun β hβ => (hfr β hβ).1)).mpr hd)
        (ih (Value.WellFormedRec.shrBorrow_iff.mp hw) (fun β hβ => (hfr β hβ).2) k)
  | shrBorrowLive h₁ h₂ hd _ ih =>
      subst h₁ h₂
      intro hw hfr k
      simp only [Value.openLft]
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      exact .shrBorrowLive rfl rfl
        (fun h => hd ((LftDead.openLft_iff hlive k (fun β hβ => (hfr β hβ).1)).mp h))
        (ih (Value.WellFormedRec.shrBorrow_iff.mp hw) (fun β hβ => (hfr β hβ).2) k)
  | mutLoanDead h₁ h₂ hd _ ih =>
      subst h₁ h₂
      intro hw hfr k
      simp only [Value.openLft, Option.bind_none]
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      exact .mutLoanDead rfl rfl
        ((LftDead.openLft_iff hlive k (fun β hβ => (hfr β hβ).1)).mpr hd)
        (ih (Value.WellFormedRec.mutLoan_iff.mp hw) (fun β hβ => (hfr β hβ).2) k)
  | mutLoanLive h₁ h₂ hd _ ih =>
      subst h₁ h₂
      intro hw hfr k
      simp only [Value.openLft]
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      exact .mutLoanLive rfl rfl
        (fun h => hd ((LftDead.openLft_iff hlive k (fun β hβ => (hfr β hβ).1)).mp h))
        (ih (Value.WellFormedRec.mutLoan_iff.mp hw) (fun β hβ => (hfr β hβ).2) k)
  | shrLoanDead h₁ h₂ hd _ ih =>
      subst h₁ h₂
      intro hw hfr k
      simp only [Value.openLft, Option.bind_none]
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      exact .shrLoanDead rfl rfl
        ((LftDead.openLft_iff hlive k (fun β hβ => (hfr β hβ).1)).mpr hd)
        (ih (Value.WellFormedRec.shrLoan_iff.mp hw) (fun β hβ => (hfr β hβ).2) k)
  | shrLoanLive h₁ h₂ hd _ ih =>
      subst h₁ h₂
      intro hw hfr k
      simp only [Value.openLft]
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      exact .shrLoanLive rfl rfl
        (fun h => hd ((LftDead.openLft_iff hlive k (fun β hβ => (hfr β hβ).1)).mp h))
        (ih (Value.WellFormedRec.shrLoan_iff.mp hw) (fun β hβ => (hfr β hβ).2) k)
  | resBorrow h₁ h₂ hα hβ _ _ ihp ihf =>
      subst h₁ h₂ hα hβ
      intro hw hfr k
      simp only [Value.openLft]
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      have hw' := Value.WellFormedRec.resBorrow_iff.mp hw
      exact .resBorrow rfl rfl
        (endOpt_openLft hlive k (fun β hβ => (hfr β hβ).1.1.1))
        (endOpt_openLft hlive k (fun β hβ => (hfr β hβ).1.2))
        (ihp hw'.2.1 (fun β hβ => (hfr β hβ).1.1.2) k) (ihf hw'.2.2 (fun β hβ => (hfr β hβ).2) k)
  | resLoan h₁ h₂ hα hβ _ _ _ ihp ihc ihf =>
      subst h₁ h₂ hα hβ
      intro hw hfr k
      simp only [Value.openLft]
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      have hw' := Value.WellFormedRec.resLoan_iff.mp hw
      exact .resLoan rfl rfl
        (endOpt_openLft hlive k (fun β hβ => (hfr β hβ).1.1.1.1))
        (endOpt_openLft hlive k (fun β hβ => (hfr β hβ).1.2))
        (ihp hw'.2.2.1 (fun β hβ => (hfr β hβ).1.1.1.2) k)
        (ihc hw'.2.2.2.1 (fun β hβ => (hfr β hβ).1.1.2) k)
        (ihf hw'.2.2.2.2 (fun β hβ => (hfr β hβ).2) k)
  | box h₁ h₂ _ ih =>
      subst h₁ h₂
      intro hw hfr k
      simp only [Value.openLft]
      simp only [Value.lifetimes] at hfr
      exact .box rfl rfl (ih (Value.WellFormedRec.box_iff.mp hw) hfr k)
  | ifThenElse h₁ h₂ _ _ ih₀ ih₁ =>
      subst h₁ h₂
      intro hw hfr k
      simp only [Value.openLft]
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      have hw' := Value.WellFormedRec.ifThenElse_iff.mp hw
      exact .ifThenElse rfl rfl (ih₀ hw'.2.1 (fun β hβ => (hfr β hβ).1) k)
        (ih₁ hw'.2.2 (fun β hβ => (hfr β hβ).2) k)
  | @fnPtr _ _ τ₀ τ'₀ n C τs τs' h₁ h₂ hlen _ _ ihs ih =>
      subst h₁ h₂
      intro hw hfr k
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      have hw' := Value.WellFormedRec.fnPtr_iff.mp hw
      simp only [Value.openLft]
      rw [← endConstraints_openLft hlive (k + 1) (fun β hβ => (hfr β hβ).1.1)]
      refine .fnPtr rfl rfl (by simpa using hlen) (fun i hi => ?_)
        (ih hw'.2 (fun β hβ => (hfr β hβ).2) (k + 1))
      have hi' : i < τs.length := by simpa using hi
      simpa only [List.getElem_map] using ihs i hi' (hw'.1 _ (List.getElem_mem hi'))
        (fresh_of_mem (fun β hβ => (hfr β hβ).1.2) hi') (k + 1)

/-- `Ξ ∪ {β⃗, ∅}` only makes `β⃗` live. -/
private theorem LftCtx.extend_nil_live (Ξ : LftCtx) (βs : List Lifetime) :
    ∀ a, a ∈ (Ξ.extend βs []).live ↔ a ∈ Ξ.live ∨ a ∈ βs := by
  intro a
  rw [LftCtx.extend_eq_killSet]
  simp [LftCtx.killSet, LftCtx.extendKilled, LftCtx.mem_extendPre_live]

/-- The induction behind `Value.EndLifetimes.relatedRec`, on the number of
    nodes (the opened children of a function pointer are not subterms).

    `End-Bottom` may replace a bottom's annotation by any compatible type, so
    two endings of the same type need not be syntactically equal. Bottom and
    constructor layout annotations are related by compatibility, which the
    corresponding subtyping rules absorb. Both directions are proved simultaneously
    because the ADT rules compare type arguments at their declared variance.

    The source has to be well formed: `SharedSubtype-MutableBorrow` compares the
    two promise types with `Compat`, which the `Compat` rules only derive for a
    constructor application whose fields match its declaration. -/
private theorem Value.EndLifetimes.relatedAux {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} (N : Nat) :
    ∀ {Γ Ξ : LftCtx} {τ τ₀ : Value}, τ.EndLifetimes D Ξ τ₀ → τ.nodes ≤ N →
      τ.WellFormedRec D Δ → τ.LCv [] → ∀ {τ₁ : Value}, τ.EndLifetimes D Ξ τ₁ →
      Subtype D Δ Γ ∅ τ₀ τ₁ ∧ Subtype D Δ Γ ∅ τ₁ τ₀ ∧
      SharedSubtype D Δ Γ τ₀ τ₁ ∧ SharedSubtype D Δ Γ τ₁ τ₀ := by
  induction N with
  | zero =>
      intro Γ Ξ τ τ₀ _ hn
      cases τ with
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan
      | box | adt | cons | bot | fnPtr | symbolic | ifThenElse =>
          simp only [Value.nodes] at hn
          omega
  | succ N IH =>
    intro Γ Ξ τ τ₀ h₀
    induction h₀ with
    | symbolic he₀ he₁ =>
        subst_vars
        intro hn hw hl τ₁ h₁
        rw [h₁.symbolic_inv]
        exact ⟨.refl rfl, .refl rfl, .refl rfl, .refl rfl⟩
    | ifThenElse he₀ he₁ h₀ h₁ ih₀ ih₁ =>
        subst_vars
        intro hn hw hl out hend
        obtain ⟨τ'₀, τ'₁, ho, he₀, he₁⟩ := hend.ifThenElse_inv
        subst ho
        have hr := Value.WellFormedRec.ifThenElse_iff.mp hw
        obtain ⟨s₀, s₀', ss₀, ss₀'⟩ := ih₀ (by simp only [Value.nodes] at hn; omega) hr.2.1 (by lcv_close) he₀
        obtain ⟨s₁, s₁', ss₁, ss₁'⟩ := ih₁ (by simp only [Value.nodes] at hn; omega) hr.2.2 (by lcv_close) he₁
        exact ⟨.ifThenElse rfl rfl s₀ s₁, .ifThenElse rfl rfl s₀' s₁',
          .ifThenElse rfl rfl ss₀ ss₁, .ifThenElse rfl rfl ss₀' ss₁'⟩
    | resLoan he₀ he₁ hα hβ hp hc hf ihp ihc ihf =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨p₁, c₁, f₁, ho, hp₁, hc₁, hf₁⟩ := h₁.resLoan_inv
        subst ho
        have hr := Value.WellFormedRec.resLoan_iff.mp hw
        obtain ⟨sp₀, sp₁, _, _⟩ := ihp (by simp only [Value.nodes] at hn; omega) hr.2.2.1 (by lcv_close) hp₁
        obtain ⟨sc₀, sc₁, ssc₀, ssc₁⟩ := ihc (by simp only [Value.nodes] at hn; omega) hr.2.2.2.1 (by lcv_close) hc₁
        obtain ⟨sf₀, sf₁, ssf₀, ssf₁⟩ := ihf (by simp only [Value.nodes] at hn; omega) hr.2.2.2.2 (by lcv_close) hf₁
        have hcp := Value.EndLifetimes.compat hD hr.2.2.1 hp hp₁
        exact ⟨.resLoan rfl rfl (.refl rfl) (.refl rfl) sp₁ sc₀.of_empty_alpha sf₀,
          .resLoan rfl rfl (.refl rfl) (.refl rfl) sp₀ sc₁.of_empty_alpha sf₁,
          .resLoan rfl rfl (.refl rfl) (.refl rfl) hcp ssc₀ ssf₀,
          .resLoan rfl rfl (.refl rfl) (.refl rfl) hcp.symm ssc₁ ssf₁⟩
    | resBorrow he₀ he₁ hα hβ hp hf ihp ihf =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨p₁, f₁, ho, hp₁, hf₁⟩ := h₁.resBorrow_inv
        subst ho
        have hr := Value.WellFormedRec.resBorrow_iff.mp hw
        obtain ⟨sp₀, sp₁, ssp₀, ssp₁⟩ := ihp (by simp only [Value.nodes] at hn; omega) hr.2.1 (by lcv_close) hp₁
        obtain ⟨sf₀, sf₁, ssf₀, ssf₁⟩ := ihf (by simp only [Value.nodes] at hn; omega) hr.2.2 (by lcv_close) hf₁
        exact ⟨.resBorrow rfl rfl (.refl rfl) (.refl rfl) sp₀.of_empty_alpha sf₁,
          .resBorrow rfl rfl (.refl rfl) (.refl rfl) sp₁.of_empty_alpha sf₀,
          .resBorrow rfl rfl (.refl rfl) (.refl rfl) ssp₀ ssf₁,
          .resBorrow rfl rfl (.refl rfl) (.refl rfl) ssp₁ ssf₀⟩
    | lit he₀ he₁ =>
        subst_vars
        intro hn hw hl τ₁ h₁
        cases h₁ with
        | lit hs ho =>
            injection hs with hs
            subst_vars
            exact ⟨.refl rfl, .refl rfl, .refl rfl, .refl rfl⟩
        | _ => simp only [reduceCtorEq] at *
    | var he₀ he₁ =>
        subst_vars
        intro hn hw hl τ₁ h₁
        cases h₁ with
        | var hs ho =>
            injection hs with hs
            subst_vars
            exact ⟨.refl rfl, .refl rfl, .refl rfl, .refl rfl⟩
        | _ => simp only [reduceCtorEq] at *
    | bot he₀ he₁ hc =>
        subst_vars
        intro hn hw hl τ₁ h₁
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
        intro hn hw hl τ₁ h₁
        cases h₁ with
        | box hs ho hi =>
            injection hs with hs
            subst_vars
            obtain ⟨s₀, s₁, ss₀, ss₁⟩ := ih (by simp only [Value.nodes] at hn; omega)
                (Value.WellFormedRec.box_iff.mp hw)
                (by lcv_close) hi
            exact ⟨.box rfl rfl s₀, .box rfl rfl s₁,
              .box rfl rfl ss₀, .box rfl rfl ss₁⟩
        | _ => simp only [reduceCtorEq] at *
    | mutBorrowDead he₀ he₁ hm hep _ ihp ihc
    | mutBorrowLive he₀ he₁ hm hep _ ihp ihc =>
        subst_vars
        intro hn hw hl τ₁ h₁
        have hwb := Value.WellFormedRec.mutBorrow_iff.mp hw
        obtain ⟨p₁, c₁, ho, hp₁, hc₁⟩ := Value.EndLifetimes.mutBorrow_inv h₁
        subst ho
        obtain ⟨sp₀, sp₁, ssp₀, ssp₁⟩ := ihp (by simp only [Value.nodes] at hn; omega) hwb.2.1 (by lcv_close) hp₁
        obtain ⟨sc₀, sc₁, ssc₀, ssc₁⟩ := ihc (by simp only [Value.nodes] at hn; omega) hwb.2.2 (by lcv_close) hc₁
        exact ⟨.mutBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) sp₁ sc₀.of_empty_alpha,
          .mutBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) sp₀ sc₁.of_empty_alpha,
          .mutBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) ssp₁ ssc₀,
          .mutBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) ssp₀ ssc₁⟩
    | shrBorrowDead he₀ he₁ hm _ ih
    | shrBorrowLive he₀ he₁ hm _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨b, ho, hb⟩ := Value.EndLifetimes.shrBorrow_inv h₁
        subst ho
        obtain ⟨_, _, ss₀, ss₁⟩ := ih (by simp only [Value.nodes] at hn; omega)
          (Value.WellFormedRec.shrBorrow_iff.mp hw) (by lcv_close) hb
        exact ⟨.shrBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) ss₀,
          .shrBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) ss₁,
          .shrBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) ss₀,
          .shrBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) ss₁⟩
    | mutLoanDead he₀ he₁ hm _ ih
    | mutLoanLive he₀ he₁ hm _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨b, ho, hb⟩ := Value.EndLifetimes.mutLoan_inv h₁
        subst ho
        obtain ⟨s₀, s₁, ss₀, ss₁⟩ := ih (by simp only [Value.nodes] at hn; omega)
          (Value.WellFormedRec.mutLoan_iff.mp hw) (by lcv_close) hb
        exact ⟨.mutLoan rfl rfl (LftLe.refl (by simp [endLifetime, hm])) s₀,
          .mutLoan rfl rfl (LftLe.refl (by simp [endLifetime, hm])) s₁,
          .mutLoan rfl rfl (LftLe.refl (by simp [endLifetime, hm])) ss₀,
          .mutLoan rfl rfl (LftLe.refl (by simp [endLifetime, hm])) ss₁⟩
    | shrLoanDead he₀ he₁ hm _ ih
    | shrLoanLive he₀ he₁ hm _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨b, ho, hb⟩ := Value.EndLifetimes.shrLoan_inv h₁
        subst ho
        obtain ⟨s₀, s₁, ss₀, ss₁⟩ := ih (by simp only [Value.nodes] at hn; omega)
          (Value.WellFormedRec.shrLoan_iff.mp hw) (by lcv_close) hb
        exact ⟨.shrLoan rfl rfl (LftLe.refl (by simp [endLifetime, hm]))
            s₀.of_empty_alpha,
          .shrLoan rfl rfl (LftLe.refl (by simp [endLifetime, hm]))
            s₁.of_empty_alpha,
          .shrLoan rfl rfl ss₀, .shrLoan rfl rfl ss₁⟩
    | tuple he₀ he₁ hlen _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        cases h₁ with
        | tuple hs ho hlen₁ hends₁ =>
            injection hs with hs
            subst_vars
            have key : ∀ i (hi : i < _), _ := fun i hi =>
              ih i hi (by have := Values.nodes_getElem_le _ i hi; simp only [Value.nodes] at hn; omega)
                (Value.WellFormedRec.tuple_iff.mp hw _ (List.getElem_mem hi)) (by lcv_close)
                (hends₁ i hi)
            exact ⟨.tuple rfl rfl (by omega) (fun i hi => (key i (by omega)).1),
              .tuple rfl rfl (by omega) (fun i hi => (key i (by omega)).2.1),
              .tuple rfl rfl (by omega) (fun i hi => (key i (by omega)).2.2.1),
              .tuple rfl rfl (by omega) (fun i hi => (key i (by omega)).2.2.2)⟩
        | _ => simp only [reduceCtorEq] at *
    | adt he₀ he₁ hlen _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨τe, ho, hlen₁, hends₁⟩ := Value.EndLifetimes.adt_inv h₁
        subst ho
        obtain ⟨⟨T_d, hd, _, _⟩, hargs⟩ := Value.WellFormedRec.adt_iff.mp hw
        have key : ∀ j (hj : j < _), _ := fun j hj =>
          ih j hj (by have := Values.nodes_getElem_le _ j hj; simp only [Value.nodes] at hn; omega)
          (hargs _ (List.getElem_mem hj)) (by lcv_close) (hends₁ j hj)
        exact ⟨.adt rfl rfl hd (by omega) (fun i _ => LftComp.refl_self)
            (by omega) (fun j hj => SubtypeV.of_both (key j (by omega)).1 (key j (by omega)).2.1),
          .adt rfl rfl hd (by omega) (fun i _ => LftComp.refl_self)
            (by omega) (fun j hj =>
              SubtypeV.of_both (key j (by omega)).2.1 (key j (by omega)).1),
          .adt rfl rfl hd (by omega) (fun i _ => LftComp.refl_self)
            (by omega)
            (fun j hj =>
              SharedSubtypeV.of_both (key j (by omega)).2.2.1 (key j (by omega)).2.2.2),
          .adt rfl rfl hd (by omega) (fun i _ => LftComp.refl_self)
            (by omega)
            (fun j hj =>
              SharedSubtypeV.of_both (key j (by omega)).2.2.2
                (key j (by omega)).2.2.1)⟩
    | cons he₀ he₁ hlenτ hcompat hlenυ _ ihυ =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨τe, υe, ho, hlenτ₁, hlenυ₁, hendsτ₁, hendsυ₁⟩ :=
          Value.EndLifetimes.cons_inv h₁
        subst ho
        have hwc := Value.WellFormedRec.cons_iff.mp hw
        have keyυ : ∀ k (hk : k < _), _ := fun k hk =>
          ihυ k hk (by have := Values.nodes_getElem_le _ k hk; simp only [Value.nodes] at hn; omega)
          (hwc.2.2 _ (List.getElem_mem hk)) (by lcv_close) (hendsυ₁ k hk)
        exact ⟨.cons rfl rfl (by omega)
            (fun j hj => (hcompat j (by omega)).symm.trans (hendsτ₁ j (by omega)))
            (by omega) (fun k hk => (keyυ k (by omega)).1),
          .cons rfl rfl (by omega)
            (fun j hj => (hendsτ₁ j (by omega)).symm.trans (hcompat j (by omega)))
            (by omega) (fun k hk => (keyυ k (by omega)).2.1),
          .cons rfl rfl (by omega)
            (fun j hj => (hcompat j (by omega)).symm.trans (hendsτ₁ j (by omega)))
            (by omega) (fun k hk => (keyυ k (by omega)).2.2.1),
          .cons rfl rfl (by omega)
            (fun j hj => (hendsτ₁ j (by omega)).symm.trans (hcompat j (by omega)))
            (by omega) (fun k hk => (keyυ k (by omega)).2.2.2)⟩
    | @fnPtr τf τf' τ₀ τ'₀ n C τs τs' he₀ he₁ hlen hends hend _ _ =>
        subst_vars
        intro hn hw hl τ₁ h₁
        cases h₁ with
        | @fnPtr _ _ _ τB _ _ _ τsB hs ho hlen₁ hends₁ hend₁ =>
            injection hs with hn' hC hτs hτ
            subst hn' hC hτs hτ ho
            have hw' := Value.WellFormedRec.fnPtr_iff.mp hw
            simp only [Value.LCv] at hl
            have hCe : ∀ c ∈ endConstraints Ξ C,
                LftVar.LC [n] c.shorter ∧ LftVar.LC [n] c.longer := by
              intro c hc
              simp only [endConstraints, List.mem_map] at hc
              obtain ⟨c₀, hc₀, rfl⟩ := hc
              obtain ⟨h₁, h₂⟩ := hl.1 c₀ hc₀
              refine ⟨?_, ?_⟩
              · dsimp only
                split
                · trivial
                · exact h₁
              · dsimp only
                split
                · trivial
                · exact h₂
            /- The opened endings are endings in `Ξ ∪ {β⃗}` of the opened
               children, which have fewer nodes. -/
            have key : ∀ βs : List Lifetime, βs.length = n →
                (∀ β ∈ βs, β ∉ (Value.fnPtr n C τs τ₀).lifetimes) → ∀ Γ₂ : LftCtx,
                (∀ k (hk : k < τs.length),
                  Subtype D Δ Γ₂ ∅ ((τs'[k]'(by omega)).openBody (βs.map some))
                      ((τsB[k]'(by omega)).openBody (βs.map some)) ∧
                    Subtype D Δ Γ₂ ∅ ((τsB[k]'(by omega)).openBody (βs.map some))
                      ((τs'[k]'(by omega)).openBody (βs.map some)) ∧
                    SharedSubtype D Δ Γ₂ ((τs'[k]'(by omega)).openBody (βs.map some))
                      ((τsB[k]'(by omega)).openBody (βs.map some)) ∧
                    SharedSubtype D Δ Γ₂ ((τsB[k]'(by omega)).openBody (βs.map some))
                      ((τs'[k]'(by omega)).openBody (βs.map some))) ∧
                  (Subtype D Δ Γ₂ ∅ (τ'₀.openBody (βs.map some)) (τB.openBody (βs.map some)) ∧
                    Subtype D Δ Γ₂ ∅ (τB.openBody (βs.map some)) (τ'₀.openBody (βs.map some)) ∧
                    SharedSubtype D Δ Γ₂ (τ'₀.openBody (βs.map some)) (τB.openBody (βs.map some)) ∧
                    SharedSubtype D Δ Γ₂ (τB.openBody (βs.map some))
                      (τ'₀.openBody (βs.map some))) := by
              intro βs hlenβ hfr Γ₂
              simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
              have hlive := LftCtx.extend_nil_live Ξ βs
              have hβ : (βs.map some).length = n := by simp [hlenβ]
              refine ⟨fun k hk => ?_, ?_⟩
              · have hwk := hw'.1 _ (List.getElem_mem hk)
                have hfk := fresh_of_mem (fun β hβ => (hfr β hβ).1.2) hk
                exact IH ((hends k hk).openLft hD hlive hwk hfk 0)
                  (by
                    have := Values.nodes_getElem_le _ k hk
                    simp only [Value.nodes] at hn
                    simp only [Value.nodes_openLft]
                    omega)
                  (Value.WellFormedRec.openBody hD _ hwk)
                  (Value.LCv_openBody hβ (Values.LCv_iff.mp hl.2.1 _ (List.getElem_mem hk)))
                  ((hends₁ k (by omega)).openLft hD hlive hwk hfk 0)
              · exact IH (hend.openLft hD hlive hw'.2 (fun β hβ => (hfr β hβ).2) 0)
                  (by
                    simp only [Value.nodes] at hn
                    simp only [Value.nodes_openLft]
                    omega)
                  (Value.WellFormedRec.openBody hD _ hw'.2) (Value.LCv_openBody hβ hl.2.2)
                  (hend₁.openLft hD hlive hw'.2 (fun β hβ => (hfr β hβ).2) 0)
            have hsat := fun (βs : List Lifetime) (hlenβ : βs.length = n) =>
              LftCtx.extend_satisfiesList_openBody Γ hCe hlenβ
            refine ⟨.fnPtr rfl rfl (by omega) (Value.fnPtr n C τs τ₀).lifetimes
                (fun βs hlenβ _ _ => hsat βs hlenβ)
                (fun βs hlenβ _ hfr k hk => ((key βs hlenβ hfr _).1 k (by omega)).2.1)
                (fun βs hlenβ _ hfr => (key βs hlenβ hfr _).2.1),
              .fnPtr rfl rfl (by omega) (Value.fnPtr n C τs τ₀).lifetimes
                (fun βs hlenβ _ _ => hsat βs hlenβ)
                (fun βs hlenβ _ hfr k hk => ((key βs hlenβ hfr _).1 k (by omega)).1)
                (fun βs hlenβ _ hfr => (key βs hlenβ hfr _).2.2.1),
              .fnPtr rfl rfl (by omega) (Value.fnPtr n C τs τ₀).lifetimes
                (fun βs hlenβ _ _ => hsat βs hlenβ)
                (fun βs hlenβ _ hfr k hk => ((key βs hlenβ hfr _).1 k (by omega)).2.2.2)
                (fun βs hlenβ _ hfr => (key βs hlenβ hfr _).2.2.2.1),
              .fnPtr rfl rfl (by omega) (Value.fnPtr n C τs τ₀).lifetimes
                (fun βs hlenβ _ _ => hsat βs hlenβ)
                (fun βs hlenβ _ hfr k hk => ((key βs hlenβ hfr _).1 k (by omega)).2.2.1)
                (fun βs hlenβ _ hfr => (key βs hlenβ hfr _).2.2.2.2)⟩
        | _ => simp only [reduceCtorEq] at *

/-- **Two endings of the same type are related, in both directions, by
    subtyping and by shared subtyping.** See `Value.EndLifetimes.relatedAux`:
    the type must be closed outside its layout annotations, since
    `Value.WellFormedRec` does not inspect function-pointer constraints
    (counterexample in `LLBCA/Proofs/Tests/RelatedRecFnPtr.lean`). -/
theorem Value.EndLifetimes.relatedRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx}
    {Ξ : LftCtx} {τ τ₀ : Value}
    (h₀ : τ.EndLifetimes D Ξ τ₀) :
    τ.WellFormedRec D Δ → τ.LCv [] → ∀ {τ₁ : Value}, τ.EndLifetimes D Ξ τ₁ →
      Subtype D Δ Γ ∅ τ₀ τ₁ ∧ Subtype D Δ Γ ∅ τ₁ τ₀ ∧
      SharedSubtype D Δ Γ τ₀ τ₁ ∧ SharedSubtype D Δ Γ τ₁ τ₀ :=
  fun hw hl _ h₁ => Value.EndLifetimes.relatedAux hD τ.nodes h₀ (Nat.le_refl _) hw hl h₁

theorem Value.EndLifetimes.related {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx}
    {Ξ : LftCtx} {τ τ₀ : Value}
    (h₀ : τ.EndLifetimes D Ξ τ₀) :
    τ.WellFormed D Δ → ∀ {τ₁ : Value}, τ.EndLifetimes D Ξ τ₁ →
      Subtype D Δ Γ ∅ τ₀ τ₁ ∧ Subtype D Δ Γ ∅ τ₁ τ₀ ∧
      SharedSubtype D Δ Γ τ₀ τ₁ ∧ SharedSubtype D Δ Γ τ₁ τ₀ :=
  fun hw _ h₁ => h₀.relatedRec hD hw.toRec hw.toLC.toLCv h₁

/-- Every value has *some* ending: `Value.EndLifetimes` is total. This is what
    lets `Subtype-Forgettable` pick an ending for the intermediate type it
    quantifies over. -/
private theorem Values.exists_endLifetimes {D : DeclCtx} (Ξ : LftCtx) :
    ∀ (τs : List Value), (∀ τ ∈ τs, ∃ τ', Value.EndLifetimes D Ξ τ τ') →
      ∃ τs' : List Value, ∃ _hlen : τs.length = τs'.length,
        ∀ i (hi : i < τs.length), Value.EndLifetimes D Ξ τs[i] τs'[i] := by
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

theorem Value.exists_endLifetimes {D : DeclCtx} (Ξ : LftCtx) :
    ∀ τ : Value, ∃ τ', Value.EndLifetimes D Ξ τ τ' := by
  intro τ
  induction τ using Value.induct with
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      obtain ⟨p, hp⟩ := ihp
      obtain ⟨c, hc⟩ := ihc
      obtain ⟨f, hf⟩ := ihf
      exact ⟨.resLoan (endLifetime Ξ α) p c (endLifetime Ξ β) f,
        .resLoan rfl rfl rfl rfl hp hc hf⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      obtain ⟨p, hp⟩ := ihp
      obtain ⟨f, hf⟩ := ihf
      exact ⟨.resBorrow (endLifetime Ξ α) p (endLifetime Ξ β) f,
        .resBorrow rfl rfl rfl rfl hp hf⟩
  | lit l => exact ⟨.lit l, .lit rfl rfl⟩
  | symbolic s l => exact ⟨.symbolic s l, .symbolic rfl rfl⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      obtain ⟨τ'₀, h₀⟩ := ih₀
      obtain ⟨τ'₁, h₁⟩ := ih₁
      exact ⟨.ifThenElse s τ'₀ τ'₁, .ifThenElse rfl rfl h₀ h₁⟩
  | var name => exact ⟨.var name, .var rfl rfl⟩
  | tuple τs ihs =>
      obtain ⟨τs', hlen, hends⟩ := Values.exists_endLifetimes Ξ τs ihs
      exact ⟨.tuple τs', .tuple rfl rfl hlen hends⟩
  | mutBorrow α τ_p τ_c ihp ihc =>
      obtain ⟨p', hp⟩ := ihp
      obtain ⟨c', hc⟩ := ihc
      by_cases hm : LftDead Ξ α
      · exact ⟨.mutBorrow none p' c', .mutBorrowDead rfl rfl hm hp hc⟩
      · exact ⟨.mutBorrow α p' c', .mutBorrowLive rfl rfl hm hp hc⟩
  | shrBorrow α τ₀ ih =>
      obtain ⟨τ', h⟩ := ih
      by_cases hm : LftDead Ξ α
      · exact ⟨.shrBorrow none τ', .shrBorrowDead rfl rfl hm h⟩
      · exact ⟨.shrBorrow α τ', .shrBorrowLive rfl rfl hm h⟩
  | mutLoan α τ₀ ih =>
      obtain ⟨τ', h⟩ := ih
      by_cases hm : LftDead Ξ α
      · exact ⟨.mutLoan none τ', .mutLoanDead rfl rfl hm h⟩
      · exact ⟨.mutLoan α τ', .mutLoanLive rfl rfl hm h⟩
  | shrLoan α τ₀ ih =>
      obtain ⟨τ', h⟩ := ih
      by_cases hm : LftDead Ξ α
      · exact ⟨.shrLoan none τ', .shrLoanDead rfl rfl hm h⟩
      · exact ⟨.shrLoan α τ', .shrLoanLive rfl rfl hm h⟩
  | box τ₀ ih => obtain ⟨τ', h⟩ := ih; exact ⟨.box τ', .box rfl rfl h⟩
  | adt T αs τs ihs =>
      obtain ⟨τs', hlen, hends⟩ := Values.exists_endLifetimes Ξ τs ihs
      exact ⟨.adt T (endLftArgs Ξ αs) τs', .adt rfl rfl hlen hends⟩
  | cons T n τs υs ihτ ihυ =>
      obtain ⟨υs', hlenυ, hendsυ⟩ := Values.exists_endLifetimes Ξ υs ihυ
      exact ⟨.cons T n τs υs',
        .cons rfl rfl rfl (fun _ _ => .refl rfl) hlenυ hendsυ⟩
  | bot τ₀ _ => exact ⟨.bot τ₀, .bot rfl rfl (.refl rfl)⟩
  | fnPtr n C τs τ₀ ihs ih =>
      obtain ⟨τs', hlen, hends⟩ := Values.exists_endLifetimes Ξ τs ihs
      obtain ⟨τ', h⟩ := ih
      exact ⟨.fnPtr n (endConstraints Ξ C) τs' τ', .fnPtr rfl rfl hlen hends h⟩

/-! ### Ending inside a function-pointer binder -/

/-- **Ending under a binder.** Opening a function-pointer binder at lifetimes
    `β⃗` fresh for `Γ` and `Ξ` commutes with ending: the ending context becomes
    `Ξ ∪ {β⃗, ∅}`, and the constraints are ended in it. -/
private theorem EndCtx.extend {Γ Γ' Ξ : LftCtx} (hctx : EndCtx Γ Γ' Ξ)
    {βs : List Lifetime} (hΓ : ∀ β ∈ βs, β ∉ Γ.live) (hΞ : ∀ β ∈ βs, β ∉ Ξ.live)
    (C : List LftVarConstraint) :
    EndCtx (Γ.extend βs C) (Γ'.extend βs (endConstraints (Ξ.extend βs []) C))
      (Ξ.extend βs []) := by
  have hlive := LftCtx.extend_nil_live Ξ βs
  have hagree : ∀ a, (∀ β ∈ βs, a ≠ some (.free β)) →
      endLifetime (Ξ.extend βs []) a = endLifetime Ξ a := by
    intro a ha
    have hiff : LftDead (Ξ.extend βs []) a ↔ LftDead Ξ a := by
      rcases a with _ | ⟨x⟩ | b
      · exact ⟨fun _ => .empty, fun _ => .empty⟩
      · have hx : x ∉ βs := fun h => ha x h rfl
        constructor
        · intro h
          cases h with
          | mem h => exact .mem (fun h' => h ((hlive x).mpr (Or.inl h')))
        · intro h
          cases h with
          | mem h => exact .mem (fun h' => ((hlive x).mp h').elim h hx)
      · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
    simp only [endLifetime, hiff]
  have himg : ∀ a, ∀ β ∈ βs, endLifetime Ξ a ≠ some (.free β) := by
    intro a β hβ heq
    unfold endLifetime at heq
    split at heq
    · cases heq
    · rename_i hnd
      subst heq
      exact hnd (.mem (hΞ β hβ))
  have hfree : ∀ x, endLifetime (Ξ.extend βs []) (some (.free x)) = none ∨
      ∃ y, endLifetime (Ξ.extend βs []) (some (.free x)) = some (.free y) := by
    intro x
    unfold endLifetime
    split
    · exact Or.inl rfl
    · exact Or.inr ⟨x, rfl⟩
  obtain ⟨hle, hdead⟩ := LftCtx.extend_map (Γ_d := Γ) (Γ := Γ') (βs := βs) (C := C)
    (endLifetime (Ξ.extend βs [])) (endLifetime Ξ) hctx.lftLe hctx.lftDead himg hagree
    hfree hΓ
  exact ⟨hle, hdead⟩

/-- `EndCtx.extend` at the opened constraints of a function pointer whose
    constraints do not mention the fresh lifetimes. -/
private theorem EndCtx.extend_openBody {Γ Γ' Ξ : LftCtx} (hctx : EndCtx Γ Γ' Ξ)
    {C' : List LftVarConstraint} {βs : List Lifetime}
    (hΓ : ∀ β ∈ βs, β ∉ Γ.live) (hΞ : ∀ β ∈ βs, β ∉ Ξ.live)
    (hC' : ∀ β ∈ βs, β ∉ LftVarConstraint.lifetimes C') :
    EndCtx (Γ.extend βs (LftVarConstraint.openBody (βs.map some) C'))
      (Γ'.extend βs (LftVarConstraint.openBody (βs.map some) (endConstraints Ξ C')))
      (Ξ.extend βs []) := by
  have h := hctx.extend hΓ hΞ (LftVarConstraint.openBody (βs.map some) C')
  rwa [LftVarConstraint.openBody,
    endConstraints_openLft (LftCtx.extend_nil_live Ξ βs) 0 hC'] at h

/-- The constraint premise of `Subtype-FnPtr`/`SharedSubtype-FnPtr` survives
    ending both constraint lists. -/
private theorem satisfiesList_end_openBody {Γ Γ' Ξ : LftCtx} (hctx : EndCtx Γ Γ' Ξ)
    {C C' : List LftVarConstraint} {βs : List Lifetime}
    (hΓ : ∀ β ∈ βs, β ∉ Γ.live) (hΞ : ∀ β ∈ βs, β ∉ Ξ.live)
    (hC : ∀ β ∈ βs, β ∉ LftVarConstraint.lifetimes C)
    (hC' : ∀ β ∈ βs, β ∉ LftVarConstraint.lifetimes C')
    (hsat : (Γ.extend βs (LftVarConstraint.openBody (βs.map some) C')).SatisfiesList
      (LftVarConstraint.openBody (βs.map some) C)) :
    (Γ'.extend βs (LftVarConstraint.openBody (βs.map some) (endConstraints Ξ C'))).SatisfiesList
      (LftVarConstraint.openBody (βs.map some) (endConstraints Ξ C)) := by
  have hE := hctx.extend_openBody hΓ hΞ hC'
  have hgoal : LftVarConstraint.openBody (βs.map some) (endConstraints Ξ C) =
      endConstraints (Ξ.extend βs []) (LftVarConstraint.openBody (βs.map some) C) :=
    (endConstraints_openLft (LftCtx.extend_nil_live Ξ βs) 0 hC).symm
  rw [hgoal]
  intro c hc
  unfold endConstraints at hc
  simp only [List.mem_map] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := hc
  exact hE.lftLe (hsat c₀ hc₀)

/-! ### Endings of sanitized values -/

/-- An ending context composes with a weakening of its source context. -/
private theorem EndCtx.ofCtxLe {Γ Γ₂ Γ' Ξ : LftCtx} (hle : Ctx.Le Γ Γ₂)
    (hctx : EndCtx Γ₂ Γ' Ξ) : EndCtx Γ Γ' Ξ :=
  ⟨fun h => hctx.lftLe (hle.lftLe h), fun h => hctx.lftDead (hle.lftDead h)⟩

private theorem map_sanitize_of_LC {A : List Nat} {αs : List (Option LftVar)}
    (h : ∀ α ∈ αs, LftVar.LC A α) : αs.map (LftVar.sanitize A) = αs := by
  conv_rhs => rw [← List.map_id αs]
  exact List.map_congr_left (fun α hα => LftVar.sanitize_of_LC (h α hα))

/-- **An ending of a value is an ending of its sanitization**, when the value
    is locally closed outside its layout annotations: sanitizing then only
    changes layout annotations, which `End-Bottom` and `End-Cons` compare by
    compatibility. -/
theorem Value.EndLifetimes.sanitize {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Ξ : LftCtx} {v σ : Value} (h : v.EndLifetimes D Ξ σ) :
    ∀ {A : List Nat}, v.LCv A → v.WellFormedRec D Δ →
      (v.sanitize A).EndLifetimes D Ξ σ := by
  induction h with
  | lit hv ho => intro A _ _; subst hv; subst ho; simp only [Value.sanitize]; exact .lit rfl rfl
  | var hv ho => intro A _ _; subst hv; subst ho; simp only [Value.sanitize]; exact .var rfl rfl
  | symbolic hv ho =>
      intro A _ _; subst hv; subst ho; simp only [Value.sanitize]
      exact .symbolic rfl rfl
  | tuple hv ho hlen _ ih =>
      intro A hl hw
      subst hv; subst ho
      simp only [Value.LCv, Values.LCv_iff] at hl
      simp only [Value.WellFormedRec.tuple_iff] at hw
      simp only [Value.sanitize]
      refine .tuple rfl rfl (by simpa using hlen) (fun i hi => ?_)
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact ih i hi (hl _ (List.getElem_mem hi)) (hw _ (List.getElem_mem hi))
  | adt hv ho hlen _ ih =>
      intro A hl hw
      subst hv; subst ho
      simp only [Value.LCv, Values.LCv_iff] at hl
      have hw' := (Value.WellFormedRec.adt_iff.mp hw).2
      simp only [Value.sanitize, map_sanitize_of_LC hl.1]
      refine .adt rfl rfl (by simpa using hlen) (fun j hj => ?_)
      simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact ih j hj (hl.2 _ (List.getElem_mem hj)) (hw' _ (List.getElem_mem hj))
  | cons hv ho hlenτ hcomp hlenυ _ ih =>
      intro A hl hw
      subst hv; subst ho
      simp only [Value.LCv, Values.LCv_iff] at hl
      have hwc := Value.WellFormedRec.cons_iff.mp hw
      simp only [Value.sanitize]
      refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_) (by simpa using hlenυ)
        (fun k hk => ?_)
      · simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact (Value.compat_sanitize hD (hwc.1 _ (List.getElem_mem hj)) A).symm.trans
          (hcomp j hj)
      · simp only [List.length_map] at hk
        simp only [List.getElem_map]
        exact ih k hk (hl _ (List.getElem_mem hk)) (hwc.2.2 _ (List.getElem_mem hk))
  | mutBorrowDead hv ho hd _ _ ihp ihc =>
      intro A hl hw
      subst hv; subst ho
      simp only [Value.LCv] at hl
      simp only [Value.WellFormedRec.mutBorrow_iff] at hw
      simp only [Value.sanitize, LftVar.sanitize_of_LC hl.1]
      exact .mutBorrowDead rfl rfl hd (ihp hl.2.1 hw.2.1) (ihc hl.2.2 hw.2.2)
  | mutBorrowLive hv ho hd _ _ ihp ihc =>
      intro A hl hw
      subst hv; subst ho
      simp only [Value.LCv] at hl
      simp only [Value.WellFormedRec.mutBorrow_iff] at hw
      simp only [Value.sanitize, LftVar.sanitize_of_LC hl.1]
      exact .mutBorrowLive rfl rfl hd (ihp hl.2.1 hw.2.1) (ihc hl.2.2 hw.2.2)
  | shrBorrowDead hv ho hd _ ih =>
      intro A hl hw
      subst hv; subst ho
      simp only [Value.LCv] at hl
      simp only [Value.sanitize, LftVar.sanitize_of_LC hl.1]
      exact .shrBorrowDead rfl rfl hd (ih hl.2 (Value.WellFormedRec.shrBorrow_iff.mp hw))
  | shrBorrowLive hv ho hd _ ih =>
      intro A hl hw
      subst hv; subst ho
      simp only [Value.LCv] at hl
      simp only [Value.sanitize, LftVar.sanitize_of_LC hl.1]
      exact .shrBorrowLive rfl rfl hd (ih hl.2 (Value.WellFormedRec.shrBorrow_iff.mp hw))
  | mutLoanDead hv ho hd _ ih =>
      intro A hl hw
      subst hv; subst ho
      simp only [Value.LCv] at hl
      simp only [Value.sanitize, LftVar.sanitize_of_LC hl.1]
      exact .mutLoanDead rfl rfl hd (ih hl.2 (Value.WellFormedRec.mutLoan_iff.mp hw))
  | mutLoanLive hv ho hd _ ih =>
      intro A hl hw
      subst hv; subst ho
      simp only [Value.LCv] at hl
      simp only [Value.sanitize, LftVar.sanitize_of_LC hl.1]
      exact .mutLoanLive rfl rfl hd (ih hl.2 (Value.WellFormedRec.mutLoan_iff.mp hw))
  | shrLoanDead hv ho hd _ ih =>
      intro A hl hw
      subst hv; subst ho
      simp only [Value.LCv] at hl
      simp only [Value.sanitize, LftVar.sanitize_of_LC hl.1]
      exact .shrLoanDead rfl rfl hd (ih hl.2 (Value.WellFormedRec.shrLoan_iff.mp hw))
  | shrLoanLive hv ho hd _ ih =>
      intro A hl hw
      subst hv; subst ho
      simp only [Value.LCv] at hl
      simp only [Value.sanitize, LftVar.sanitize_of_LC hl.1]
      exact .shrLoanLive rfl rfl hd (ih hl.2 (Value.WellFormedRec.shrLoan_iff.mp hw))
  | resBorrow hv ho hα hβ _ _ ihp ihf =>
      intro A hl hw
      subst hv; subst ho
      simp only [Value.LCv] at hl
      simp only [Value.WellFormedRec.resBorrow_iff] at hw
      simp only [Value.sanitize, LftVar.sanitize_of_LC hl.1, LftVar.sanitize_of_LC hl.2.2.1]
      exact .resBorrow rfl rfl hα hβ (ihp hl.2.1 hw.2.1) (ihf hl.2.2.2 hw.2.2)
  | resLoan hv ho hα hβ _ _ _ ihp ihc ihf =>
      intro A hl hw
      subst hv; subst ho
      simp only [Value.LCv] at hl
      simp only [Value.WellFormedRec.resLoan_iff] at hw
      simp only [Value.sanitize, LftVar.sanitize_of_LC hl.1, LftVar.sanitize_of_LC hl.2.2.2.1]
      exact .resLoan rfl rfl hα hβ (ihp hl.2.1 hw.2.2.1) (ihc hl.2.2.1 hw.2.2.2.1)
        (ihf hl.2.2.2.2 hw.2.2.2.2)
  | box hv ho _ ih =>
      intro A hl hw
      subst hv; subst ho
      simp only [Value.LCv] at hl
      simp only [Value.sanitize]
      exact .box rfl rfl (ih hl (Value.WellFormedRec.box_iff.mp hw))
  | bot hv ho hc =>
      intro A _ hw
      subst hv; subst ho
      simp only [Value.sanitize]
      exact .bot rfl rfl
        ((Value.compat_sanitize hD (Value.WellFormedRec.bot_iff.mp hw) A).symm.trans hc)
  | @fnPtr _ _ _ _ n C τs τs' hv ho hlen _ _ ihs ih =>
      intro A hl hw
      subst hv; subst ho
      simp only [Value.LCv, Values.LCv_iff] at hl
      simp only [Value.WellFormedRec.fnPtr_iff] at hw
      have hCs : LftVarConstraint.sanitize (n :: A) C = C := by
        rw [LftVarConstraint.sanitize_eq_map]
        conv_rhs => rw [← List.map_id C]
        exact List.map_congr_left fun c hc => by
          rw [LftVar.sanitize_of_LC (hl.1 c hc).1, LftVar.sanitize_of_LC (hl.1 c hc).2]
          rfl
      simp only [Value.sanitize, hCs]
      refine .fnPtr rfl rfl (by simpa using hlen) (fun k hk => ?_) (ih hl.2.2 hw.2)
      simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact ihs k hk (hl.2.1 _ (List.getElem_mem hk)) (hw.1 _ (List.getElem_mem hk))
  | ifThenElse hv ho _ _ ih₀ ih₁ =>
      intro A hl hw
      subst hv; subst ho
      simp only [Value.LCv] at hl
      simp only [Value.WellFormedRec.ifThenElse_iff] at hw
      simp only [Value.sanitize]
      exact .ifThenElse rfl rfl (ih₀ hl.1 hw.2.1) (ih₁ hl.2 hw.2.2)

/-! ### Transporting subtyping along lifetime ending

The theorems in this section exist solely to support the strong-ending
development below (`Value.endLifetimes_strongEnd` and
`Env.regularEndingBelowStrongEnding`); they have no other consumers.

`End-Bottom` may replace a bottom's annotation by any compatible type, so two
endings of the same type need not be equal and these transport theorems can no
longer rely on determinism. They need the source to be well formed: the
`Compat` premises of the borrow rules are only derivable for a constructor
application whose fields match its declaration. **Do not use
`BC.Value.WellFormed` outside the strong-ending development.**

    Proven together with `Subtype.endTransport`, as `SharedSubtype` and `Subtype`
    are defined in the same mutual block. -/
/-- The instantiated field types of a well-formed, locally closed ADT are
    locally closed. -/
private theorem fieldTypes_LC_of {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {T_d : TypeDecl} {n : Nat} {αs : List (Option LftVar)}
    {τs τf : List Value} (hd : D.HasTypeDecl T T_d) (hl : (Value.adt T αs τs).LC [])
    (hw : (Value.adt T αs τs).WellFormedRec D Δ) (hf : T_d.fieldTypes n αs τs = τf) :
    ∀ k (hk : k < τf.length), τf[k].LC [] := by
  subst hf
  exact fun k hk => (TypeDecl.fieldTypes_wellFormed hD hd ⟨hl, hw⟩ k hk).toLC

set_option hygiene false in
/-- The well-formedness of the target-side component of a premise, read from
    the well-formedness `hwT` of the target. -/
local macro "wfr_close" : tactic => `(tactic| first
  | assumption
  | (simp only [Value.WellFormedRec.tuple_iff, Value.WellFormedRec.mutBorrow_iff,
      Value.WellFormedRec.shrBorrow_iff, Value.WellFormedRec.mutLoan_iff,
      Value.WellFormedRec.shrLoan_iff, Value.WellFormedRec.box_iff,
      Value.WellFormedRec.resLoan_iff, Value.WellFormedRec.resBorrow_iff,
      Value.WellFormedRec.bot_iff, Value.WellFormedRec.fnPtr_iff,
      Value.WellFormedRec.ifThenElse_iff] at hwT ⊢
     first | assumption | simp_all))

/-- **Transport along lifetime ending, between sanitized endpoints.** The
    induction runs on derivations between well-formed, locally closed values
    (`subtypeBlock_closedRec`): the closedness of the compared values is what
    relates two endings of the same value (`Value.EndLifetimes.relatedRec`).
    The motives are monotone in the context (an ending context composes with a
    weakening, `EndCtx.ofCtxLe`) and in the shared-loan index (ending keeps dead
    lifetimes dead); `Subtype-Trans` picks an ending of the intermediate value
    (`Value.exists_endLifetimes`). -/
private theorem subtypeBlock_endTransportSanitized {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {v w : Value}, SharedSubtype D Δ Γ v w →
      v.WellFormedRec D Δ → w.WellFormedRec D Δ →
      ∀ {Ξ Γ' : LftCtx} {τ'₀ τ'₁ : Value}, EndCtx Γ Γ' Ξ →
        (v.sanitize []).EndLifetimes D Ξ τ'₀ → (w.sanitize []).EndLifetimes D Ξ τ'₁ →
        SharedSubtype D Δ Γ' τ'₀ τ'₁) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v w : Value}, Subtype D Δ Γ Α v w →
      v.WellFormedRec D Δ → w.WellFormedRec D Δ →
      ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
        (v.sanitize []).EndLifetimes D Ξ σ₀ → (w.sanitize []).EndLifetimes D Ξ σ₁ →
        Subtype D Δ Γ' ((Α.image (LftVar.sanitize [])).image (endLifetime Ξ)) σ₀ σ₁) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value},
      Forgettable D Δ Γ Α inside v → v.WellFormedRec D Δ →
      ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
        (v.sanitize []).EndLifetimes D Ξ σ₀ → σ₀ = σ₁ →
        Forgettable D Δ Γ' ((Α.image (LftVar.sanitize [])).image (endLifetime Ξ))
          inside σ₁) := by
  refine subtypeBlock_closedRec (Δ := Δ) hD
      (fun Γ τ₀ τ₁ => ∀ {Ξ Γ' : LftCtx} {τ'₀ τ'₁ : Value}, EndCtx Γ Γ' Ξ →
        τ₀.EndLifetimes D Ξ τ'₀ → τ₁.EndLifetimes D Ξ τ'₁ →
        SharedSubtype D Δ Γ' τ'₀ τ'₁)
      (fun Γ p τ τ' => ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
        τ.EndLifetimes D Ξ σ₀ → τ'.EndLifetimes D Ξ σ₁ →
        SharedSubtypeV D Δ Γ' p σ₀ σ₁)
      (fun Γ Α τ₀ τ₁ => ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
        τ₀.EndLifetimes D Ξ σ₀ → τ₁.EndLifetimes D Ξ σ₁ →
        Subtype D Δ Γ' (Α.image (endLifetime Ξ)) σ₀ σ₁)
      (fun Γ p τ τ' => ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
        τ.EndLifetimes D Ξ σ₀ → τ'.EndLifetimes D Ξ σ₁ →
        SubtypeV D Δ Γ' p σ₀ σ₁)
      (fun Γ Α inside τ => ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
        τ.EndLifetimes D Ξ σ₀ → σ₀ = σ₁ →
        Forgettable D Δ Γ' (Α.image (endLifetime Ξ)) inside σ₁)
      (fun hle h _ _ _ _ hctx h₀ h₁ => h (EndCtx.ofCtxLe hle hctx) h₀ h₁)
      (fun hle h _ _ _ _ hctx h₀ h₁ => h (EndCtx.ofCtxLe hle hctx) h₀ h₁)
      (fun hΑ h Ξ _ _ _ hctx h₀ h₁ => (h hctx h₀ h₁).change_alpha fun β hβ => by
        obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hβ
        rcases hΑ α hα with hα' | hd
        · exact Or.inl (Finset.mem_image_of_mem _ hα')
        · exact Or.inr (hctx.lftDead hd))
      (fun _ _ _ _ _ _ h₀ h₁ Ξ _ _ _ hctx e₀ e₂ => by
        obtain ⟨m, hm⟩ := Value.exists_endLifetimes (D := D) Ξ _
        exact .transRule (h₀ hctx e₀ hm) (h₁ hctx hm e₂))
      (fun _ _ _ _ _ _ h₀ h₁ Ξ _ _ _ hctx e₀ e₂ => by
        obtain ⟨m, hm⟩ := Value.exists_endLifetimes (D := D) Ξ _
        exact .transRule (h₀ hctx e₀ hm) (h₁ hctx hm e₂))
      ?sRefl ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse
  case sLiteralValue =>
      intros; intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      have ho₀ := h₀.lit_inv
      have ho₁ := h₁.lit_inv
      rw [ho₀, ho₁]
      exact .literalValue rfl rfl
  case sSymbolicElim =>
      intros; intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      rw [h₀.symbolic_inv, h₁.lit_inv]
      exact .symbolicElim rfl rfl
  case sSymbolicSubtype =>
      intros; intros; rename_i he₀ he₁ hs ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      rw [h₀.symbolic_inv, h₁.symbolic_inv]
      exact .symbolicSubtype rfl rfl
        (ih (by simp) (by simp) (by simp [Value.LC]) (by simp [Value.LC]) hctx (.lit rfl rfl)
          (.lit rfl rfl))
  case sIfThenElse =>
      intros; intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨a₀, a₁, ho₀, ha₀, ha₁⟩ := h₀.ifThenElse_inv
      obtain ⟨b₀, b₁, ho₁, hb₀, hb₁⟩ := h₁.ifThenElse_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedRec.ifThenElse_iff.mp hw
      exact .ifThenElse rfl rfl (ih₀ hr.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx ha₀ hb₀)
        (ih₁ hr.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx ha₁ hb₁)
  case sResLoan =>
      intros; intros; rename_i he₀ he₁ hα hβ hpc hc hf ihc ihf hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := h₀.resLoan_inv
      obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := h₁.resLoan_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedRec.resLoan_iff.mp hw
      exact .resLoan rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ)
        (hpc.endLifetimesRec hD hr.2.2.1 hep₀ hep₁)
        (ihc hr.2.2.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx hec₀ hec₁)
        (ihf hr.2.2.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx hef₀ hef₁)
  case sResBorrow =>
      intros; intros; rename_i he₀ he₁ hα hβ hp hf ihp ihf hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := h₀.resBorrow_inv
      obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := h₁.resBorrow_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedRec.resBorrow_iff.mp hw
      exact .resBorrow rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ)
        (ihp hr.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx hep₀ hep₁)
        (ihf ((hf.wellFormedRec_iff hD).mpr hr.2.2) (by wfr_close) (by lcv_close) (by lcv_close) hctx hef₁ hef₀)
  case sResLoanActivate =>
      intros; intros; rename_i he₀ he₁ hd hpc hcf hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := h₀.resLoan_inv
      obtain ⟨bf, ho₁, hef₁⟩ := h₁.mutLoan_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedRec.resLoan_iff.mp hw
      exact .transRule (.resLoanActivate rfl rfl (hctx.lftDead hd)
        (hpc.endLifetimesRec hD hr.2.2.1 hep₀ hec₀)
        (hcf.endLifetimesRec hD hr.2.2.2.1 hec₀ hef₀))
        (.mutLoan rfl rfl (.refl rfl) (hef₀.relatedRec hD hr.2.2.2.2 (by lcv_close) hef₁).2.2.1)
  case sResBorrowActivate =>
      intros; intros; rename_i he₀ he₁ hd hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := h₀.resBorrow_inv
      obtain ⟨bf, bp, ho₁, hef₁, hep₁⟩ := h₁.mutBorrow_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedRec.resBorrow_iff.mp hw
      exact .transRule (.resBorrowActivate rfl rfl (hctx.lftDead hd))
        (.mutBorrow rfl rfl (.refl rfl)
          (hef₀.relatedRec hD hr.2.2 (by lcv_close) hef₁).2.2.2
          (hep₀.relatedRec hD hr.2.1 (by lcv_close) hep₁).2.2.1)
  case sResLoanDeadRight =>
      intros; intros; rename_i he₀ he₁ hd hpc hcf hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨af, ho₀, hef₀⟩ := h₀.mutLoan_inv
      obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := h₁.resLoan_inv
      rw [ho₀, ho₁]
      have hwf := Value.WellFormedRec.mutLoan_iff.mp hw
      have hwc := (Compat.wellFormedRec_iff hD hcf).mpr hwf
      have hwp := (Compat.wellFormedRec_iff hD hpc).mpr hwc
      exact .transRule
        (.mutLoan rfl rfl (.refl rfl) (hef₀.relatedRec hD hwf (by lcv_close) hef₁).2.2.1)
        (.resLoanDeadRight rfl rfl (hctx.lftDead hd)
          (hpc.endLifetimesRec hD hwp hep₁ hec₁) (hcf.endLifetimesRec hD hwc hec₁ hef₁))
  case sResBorrowRight =>
      intros; intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨af, ap, ho₀, hef₀, hep₀⟩ := h₀.mutBorrow_inv
      obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := h₁.resBorrow_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedRec.mutBorrow_iff.mp hw
      exact .transRule
        (.mutBorrow rfl rfl (.refl rfl)
          (hef₀.relatedRec hD hr.2.1 (by lcv_close) hef₁).2.2.2
          (hep₀.relatedRec hD hr.2.2 (by lcv_close) hep₁).2.2.1)
        (.resBorrowRight rfl rfl)
  case sRefl =>
      intros; intros; rename_i heq hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst heq
      -- `End-Bottom` is non-deterministic, so the two endings need not be
      -- equal; they are however related by shared subtyping
      exact (h₀.relatedRec hD hw (by lcv_close) h₁).2.2.1
  case sMutBorrow =>
      intros; intros; rename_i he₀ he₁ hle hp hinner ihp ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a_p, a_c, hout₀, ha_p, ha_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ'₀) h₀
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      have hwb := Value.WellFormedRec.mutBorrow_iff.mp hw
      exact .mutBorrow rfl rfl (hctx.lftLe hle)
        (ihp ((hp.wellFormedRec_iff hD).mpr hwb.2.1) (by wfr_close) (by lcv_close) (by lcv_close) hctx hb_p ha_p)
        (ih hwb.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx ha_c hb_c)
  case sShrBorrow =>
      intros; intros; rename_i he₀ he₁ hle hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .shrBorrow rfl rfl (hctx.lftLe hle)
        (ih (Value.WellFormedRec.shrBorrow_iff.mp hw) (by wfr_close) (by lcv_close) (by lcv_close) hctx ha hb)
  case sMutLoan =>
      intros; intros; rename_i he₀ he₁ hle hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .mutLoan rfl rfl (hctx.lftLe hle)
        (ih (Value.WellFormedRec.mutLoan_iff.mp hw) (by wfr_close) (by lcv_close) (by lcv_close) hctx ha hb)
  case sShrLoan =>
      intros; intros; rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .shrLoan rfl rfl (ih (Value.WellFormedRec.shrLoan_iff.mp hw) (by wfr_close)
        (by lcv_close) (by lcv_close) hctx ha hb)
  case sBox =>
      intros; intros; rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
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
          exact .box rfl rfl (ih (Value.WellFormedRec.box_iff.mp hw) (by wfr_close) (by lcv_close)
            (by lcv_close) hctx ha hb)
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  case sTuple =>
      intros; intros; rename_i τs τs' he₀ he₁ hlen hsubs ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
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
              ih i (by grind) (Value.WellFormedRec.tuple_iff.mp hw _ (List.getElem_mem (by grind)))
                (by wfr_close) (by lcv_close) (by lcv_close) hctx
                (ha i (by grind))
                (hb i (by grind)))
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  case sBot =>
      intros; intros; rename_i he₀ he₁ hc hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      cases h₁ with
      | bot hsource hout hcb =>
        injection hsource with hsource
        subst hsource
        subst hout
        exact .bot rfl rfl
          (Compat.trans ((h₀.wellFormedRec_compat hD (Δ := Δ)).2 hw).symm
            (hc.trans hcb))
      | _ => simp only [reduceCtorEq] at *
  case sMutLoanDeadLeft =>
      intros; intros; rename_i he₀ he₁ hdead hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₀) h₀
      rw [hout₀]
      exact .mutLoanDeadLeft rfl rfl
        (hctx.lftDead hdead) (ih (Value.WellFormedRec.mutLoan_iff.mp hw) (by wfr_close)
          (by lcv_close) (by lcv_close) hctx ha h₁)
  case sShrLoanLeft =>
      intros; intros; rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₀) h₀
      rw [hout₀]
      apply SharedSubtype.shrLoanLeft
      · rfl
      · rfl
      · exact ih (Value.WellFormedRec.shrLoan_iff.mp hw) (by wfr_close) (by lcv_close) (by lcv_close) hctx ha h₁
  case sMutLoanRight =>
      intros; intros; rename_i v₀ v₁ α τ τ' he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
      rw [hout₁]
      apply SharedSubtype.mutLoanRight
      · rfl
      · rfl
      · by_cases hm : LftDead Ξ α
        · have hkill := hctx.kill α
          simp [endLifetime, hm] at hkill
          simpa [endLifetime, hm] using ih hw (by wfr_close) (by lcv_close) (by lcv_close) hkill h₀ hb
        · have hkill := hctx.kill α
          simp [endLifetime, hm] at hkill
          simpa [endLifetime, hm] using ih hw (by wfr_close) (by lcv_close) (by lcv_close) hkill h₀ hb
  case sShrLoanRight =>
      intros; intros; rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₁) h₁
      rw [hout₁]
      exact .shrLoanRight rfl rfl (ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx h₀ hb)
  case sAdt =>
      intros; intros
      rename_i he₀ he₁ hd hlenα hlfts hlenτ hargs ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Value.EndLifetimes.adt_inv (out := τ'₀) h₀
      obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ :=
        Value.EndLifetimes.adt_inv (out := τ'₁) h₁
      subst hout₀
      subst hout₁
      refine .adt rfl rfl hd (by simpa [endLftArgs] using hlenα)
        (fun i hi => ?_) (by omega) (fun j hj => ?_)
      · have hlft := hlfts i (by simpa [endLftArgs] using hi)
        simpa only [endLftArgs_eq_map, List.getElem_map] using
          hctx.lftComp hlft
      · exact ih j (by omega) ((Value.WellFormedRec.adt_iff.mp hw).2 _ (List.getElem_mem (by omega)))
          ((Value.WellFormedRec.adt_iff.mp hwT).2 _ (List.getElem_mem (by omega)))
          (by lcv_close) (by lcv_close) hctx
          (hend₀ j (by omega)) (hend₁ j (by omega))
  case sCons =>
      intros; intros; rename_i he₀ he₁ hlenτ hcompat hlenυ hfields ihυ hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Value.EndLifetimes.cons_inv (out := τ'₀) h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Value.EndLifetimes.cons_inv (out := τ'₁) h₁
      subst hout₀
      subst hout₁
      have hwc := Value.WellFormedRec.cons_iff.mp hw
      refine .cons rfl rfl (by omega) ?_ (by omega) (fun k hk => ?_)
      · intro j hj
        exact (hendτ₀ j (by omega)).symm.trans
          ((hcompat j (by omega)).trans (hendτ₁ j (by omega)))
      · exact ihυ k (by omega) (hwc.2.2 _ (List.getElem_mem (by omega)))
          ((Value.WellFormedRec.cons_iff.mp hwT).2.2 _ (List.getElem_mem (by omega)))
          (by lcv_close) (by lcv_close) hctx
          (hendυ₀ k (by omega)) (hendυ₁ k (by omega))
  case sConsAdt =>
      intros; intros; rename_i he₀ he₁ hd hlenα hlenτ hcompat hn hf hlenυ hfields ihυ hw hwT hlS
        hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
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
      have hwc := Value.WellFormedRec.cons_iff.mp hw
      have hwa := Value.WellFormedRec.adt_iff.mp
        ((SharedSubtype.consAdt rfl rfl hd hlenα hlenτ hcompat hn hf hlenυ
          hfields).wellFormedRec_iff hD |>.mp hw)
      obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
      obtain rfl := hda.unique hd
      have hokf : SubstWfOk D T_da Δ _ _ :=
        ⟨hD, hlena, hlena.trans hlen₁, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hend₁ j (by omega)).wellFormedRec_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen₁) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hend₁ j (by simpa using hj)).shape).symm)⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ)
          (hD.wellFormedCtors hd) hokf hlen₁ hend₁ hf
      refine .consAdt rfl rfl hd (by simpa [endLftArgs] using hlenα)
        (by omega) ?_ hn rfl (by omega) (fun k hk => ?_)
      · intro j hj
        exact (hendτ₀ j (by omega)).symm.trans
          ((hcompat j (by omega)).trans
            (((hend₁ j (by omega)).wellFormedRec_compat hD).2
              (hwa.2 _ (List.getElem_mem (by omega)))))
      · exact ihυ k (by omega) (hwc.2.2 _ (List.getElem_mem (by omega)))
          ((hf ▸ TypeDecl.fieldTypes_wellFormedRec hD hd hwT) k (by omega))
          (by lcv_close) (fieldTypes_LC_of hD hd hlT hwT hf k (by omega)) hctx
          (hendυ₀ k (by omega)) (hendf k (by omega))
  case sAdtStruct =>
      intros; intros; rename_i he₀ he₁ hd hlenα hone hlenτ hcompat hf hlenυ hfields ihυ hw hwT hlS
        hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Value.EndLifetimes.adt_inv (out := τ'₀) h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Value.EndLifetimes.cons_inv (out := τ'₁) h₁
      subst hout₀
      subst hout₁
      have hwa := Value.WellFormedRec.adt_iff.mp hw
      obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
      obtain rfl := hda.unique hd
      have hτfwf := hf ▸ TypeDecl.fieldTypes_wellFormedRec hD hd hw
      have hokf : SubstWfOk D T_da Δ _ _ :=
        ⟨hD, hlena, hlena.trans hlen₀, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hend₀ j (by omega)).wellFormedRec_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen₀) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hend₀ j (by simpa using hj)).shape).symm)⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ)
          (hD.wellFormedCtors hd) hokf hlen₀ hend₀ hf
      refine .adtStruct rfl rfl hd (by simpa [endLftArgs] using hlenα)
        hone (by omega) ?_ rfl (by omega) (fun k hk => ?_)
      · intro j hj
        exact (((hend₀ j (by omega)).wellFormedRec_compat hD).2
          (hwa.2 _ (List.getElem_mem (by omega)))).symm.trans
          ((hcompat j (by omega)).trans (hendτ₁ j (by omega)))
      · exact ihυ k (by omega) (hτfwf k (by omega))
          ((Value.WellFormedRec.cons_iff.mp hwT).2.2 _ (List.getElem_mem (by omega)))
          (fieldTypes_LC_of hD hd hlS hw hf k (by omega)) (by lcv_close) hctx
          (hendf k (by omega)) (hendυ₁ k (by omega))
  case sCovariant =>
      intros; intros; rename_i _ ih hwv hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx' hs₀ hs₁
      exact .covariant (ih hwv (by wfr_close) (by lcv_close) (by lcv_close) hctx' hs₀ hs₁)
  case sContravariant =>
      intros; intros; rename_i hs ih hwv hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx' hs₀ hs₁
      exact .contravariant (ih ((hs.wellFormedRec_iff hD).mpr hwv) (by wfr_close) (by lcv_close)
        (by lcv_close) hctx' hs₁ hs₀)
  case sInvariant =>
      intros; intros; rename_i hs _ ih ih' hwv hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx' hs₀ hs₁
      exact .invariant (ih hwv (by wfr_close) (by lcv_close) (by lcv_close) hctx' hs₀ hs₁)
        (ih' ((hs.wellFormedRec_iff hD).mp hwv) (by wfr_close) (by lcv_close) (by lcv_close) hctx' hs₁ hs₀)
  case sFnPtr =>
      intro Γ _ _ n C C' τs τs' τ τ' he₀ he₁ hlen L hC hargs hret ihargs ihret
        hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
      subst he₀; subst he₁
      have hwt := Value.WellFormedRec.fnPtr_iff.mp
        (((SharedSubtype.fnPtr rfl rfl hlen L hC hargs hret).wellFormedRec_iff hD).mp hw)
      have hws := Value.WellFormedRec.fnPtr_iff.mp hw
      obtain ⟨as, a, ho₀, hlen₀, has, ha⟩ := h₀.fnPtr_inv
      obtain ⟨bs, b, ho₁, hlen₁, hbs, hb⟩ := h₁.fnPtr_inv
      subst ho₀; subst ho₁
      refine .fnPtr rfl rfl (by omega)
        (L ∪ Γ.live ∪ Ξ.live ∪ (Value.fnPtr n C τs τ).lifetimes ∪
          (Value.fnPtr n C' τs' τ').lifetimes) ?_ ?_ ?_
      · intro βs hn hnd hβ
        simp only [Finset.mem_union, not_or, Value.lifetimes] at hβ
        exact satisfiesList_end_openBody hctx (fun β h => (hβ β h).1.1.1.2)
          (fun β h => (hβ β h).1.1.2) (fun β h => (hβ β h).1.2.1.1)
          (fun β h => (hβ β h).2.1.1) (hC βs hn hnd (fun β h => (hβ β h).1.1.1.1))
      · intro βs hn hnd hβ k hk
        simp only [Finset.mem_union, not_or, Value.lifetimes] at hβ
        have hlive := LftCtx.extend_nil_live Ξ βs
        have hk₀ : k < τs.length := by omega
        have hk' : k < τs'.length := by omega
        have hE := hctx.extend_openBody (fun β h => (hβ β h).1.1.1.2)
          (fun β h => (hβ β h).1.1.2) (fun β h => (hβ β h).2.1.1)
        have hwk := hwt.1 _ (List.getElem_mem hk')
        exact ihargs βs hn hnd (fun β h => (hβ β h).1.1.1.1) k hk₀
          ((Value.WellFormedRec.openLft_iff hD _ _ 0).mpr hwk)
          ((Value.WellFormedRec.openLft_iff hD _ _ 0).mpr (hws.1 _ (List.getElem_mem hk₀)))
          (Value.LC_openBody (by simpa using hn) (by lcv_close))
          (Value.LC_openBody (by simpa using hn) (by lcv_close)) hE
          ((hbs k hk').openLft hD hlive hwk
            (fresh_of_mem (fun β h => (hβ β h).2.1.2) hk') 0)
          ((has k hk₀).openLft hD hlive (hws.1 _ (List.getElem_mem hk₀))
            (fresh_of_mem (fun β h => (hβ β h).1.2.1.2) hk₀) 0)
      · intro βs hn hnd hβ
        simp only [Finset.mem_union, not_or, Value.lifetimes] at hβ
        have hlive := LftCtx.extend_nil_live Ξ βs
        have hE := hctx.extend_openBody (fun β h => (hβ β h).1.1.1.2)
          (fun β h => (hβ β h).1.1.2) (fun β h => (hβ β h).2.1.1)
        exact ihret βs hn hnd (fun β h => (hβ β h).1.1.1.1)
          ((Value.WellFormedRec.openLft_iff hD _ _ 0).mpr hws.2)
          ((Value.WellFormedRec.openLft_iff hD _ _ 0).mpr hwt.2)
          (Value.LC_openBody (by simpa using hn) (by lcv_close))
          (Value.LC_openBody (by simpa using hn) (by lcv_close)) hE
          (ha.openLft hD hlive hws.2 (fun β h => (hβ β h).1.2.2) 0)
          (hb.openLft hD hlive hwt.2 (fun β h => (hβ β h).2.2) 0)
  case literalValue =>
      intros; intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
      subst he₀; subst he₁
      rw [h₀.lit_inv, h₁.lit_inv]
      exact .literalValue rfl rfl
  case symbolicElim =>
      intros; intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
      subst he₀; subst he₁
      rw [h₀.symbolic_inv, h₁.lit_inv]
      exact .symbolicElim rfl rfl
  case symbolicSubtype =>
      intros; intros; rename_i he₀ he₁ hs ih hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
      subst he₀; subst he₁
      rw [h₀.symbolic_inv, h₁.symbolic_inv]
      exact .symbolicSubtype rfl rfl
        (ih (by simp) (by simp) (by simp [Value.LC]) (by simp [Value.LC]) hctx (.lit rfl rfl)
          (.lit rfl rfl))
  case ifThenElse =>
      intros; intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨a₀, a₁, ho₀, ha₀, ha₁⟩ := h₀.ifThenElse_inv
      obtain ⟨b₀, b₁, ho₁, hb₀, hb₁⟩ := h₁.ifThenElse_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedRec.ifThenElse_iff.mp hw
      exact .ifThenElse rfl rfl (ih₀ hr.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx ha₀ hb₀)
        (ih₁ hr.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx ha₁ hb₁)
  case fSymbolic =>
      intros; intros; rename_i he hw hlS Ξ Γ' σ₀ σ₁ hctx hend heq
      subst he; subst heq
      rw [hend.symbolic_inv]
      exact .symbolic rfl
  case fIfThenElse =>
      intros; intros; rename_i he hs₀ hs₁ ih₀ ih₁ hw hlS Ξ Γ' σ₀ σ₁ hctx hend heq
      subst he; subst heq
      obtain ⟨a₀, a₁, ho, ha₀, ha₁⟩ := hend.ifThenElse_inv
      rw [ho]
      have hr := Value.WellFormedRec.ifThenElse_iff.mp hw
      exact .ifThenElse rfl (ih₀ hr.2.1 (by lcv_close) hctx ha₀ rfl) (ih₁ hr.2.2 (by lcv_close) hctx ha₁ rfl)
  case resLoan =>
      intros; intros; rename_i he₀ he₁ hα hβ hp hc hf ihp ihc ihf hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := h₀.resLoan_inv
      obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := h₁.resLoan_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedRec.resLoan_iff.mp hw
      have hsp := ihp ((hp.wellFormedRec_iff hD).mpr hr.2.2.1) (by wfr_close) (by lcv_close)
        (by lcv_close) hctx hep₁ hep₀
      have hsc := ihc hr.2.2.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx hec₀ hec₁
      rw [Finset.image_empty] at hsp
      exact .resLoan rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ) hsp
        (hsc.change_alpha hctx.filterLe)
        (ihf hr.2.2.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx hef₀ hef₁)
  case resBorrow =>
      intros; intros; rename_i he₀ he₁ hα hβ hp hf ihp ihf hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := h₀.resBorrow_inv
      obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := h₁.resBorrow_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedRec.resBorrow_iff.mp hw
      have hsp := ihp hr.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx hep₀ hep₁
      have hsf := ihf ((hf.wellFormedRec_iff hD).mpr hr.2.2) (by wfr_close) (by lcv_close) (by lcv_close) hctx hef₁ hef₀
      rw [Finset.image_empty] at hsf
      exact .resBorrow rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ)
        (hsp.change_alpha hctx.filterLe) hsf
  case resLoanActivate =>
      intros; intros; rename_i he₀ he₁ hd hcf hguard ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := h₀.resLoan_inv
      obtain ⟨bf, ho₁, hef₁⟩ := h₁.mutLoan_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedRec.resLoan_iff.mp hw
      have hfg := ih (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1, hr.2.2.1, hr.2.2.2.1⟩) (by lcv_close) hctx
        (Value.EndLifetimes.mutBorrow_normalize hep₀ hec₀) rfl
      rw [Finset.image_empty] at hfg
      exact .transRule (.resLoanActivate rfl rfl (hctx.lftDead hd)
        (hcf.endLifetimesRec hD hr.2.2.2.1 hec₀ hef₀) hfg)
        (.mutLoan rfl rfl (.refl rfl) (hef₀.relatedRec hD hr.2.2.2.2 (by lcv_close) hef₁).1.of_empty_alpha)
  case resBorrowActivate =>
      intros; intros; rename_i he₀ he₁ hd hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := h₀.resBorrow_inv
      obtain ⟨bf, bp, ho₁, hef₁, hep₁⟩ := h₁.mutBorrow_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedRec.resBorrow_iff.mp hw
      exact .transRule (.resBorrowActivate rfl rfl (hctx.lftDead hd))
        (.mutBorrow rfl rfl (.refl rfl)
          (hef₀.relatedRec hD hr.2.2 (by lcv_close) hef₁).2.1
          (hep₀.relatedRec hD hr.2.1 (by lcv_close) hep₁).1.of_empty_alpha)
  case resLoanDeadRight =>
      intros; intros; rename_i he₀ he₁ hd hpc hcf hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨af, ho₀, hef₀⟩ := h₀.mutLoan_inv
      obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := h₁.resLoan_inv
      rw [ho₀, ho₁]
      have hwf := Value.WellFormedRec.mutLoan_iff.mp hw
      have hwc := (Compat.wellFormedRec_iff hD hcf).mpr hwf
      have hwp := (Compat.wellFormedRec_iff hD hpc).mpr hwc
      exact .transRule
        (.mutLoan rfl rfl (.refl rfl) (hef₀.relatedRec hD hwf (by lcv_close) hef₁).1.of_empty_alpha)
        (.resLoanDeadRight rfl rfl (hctx.lftDead hd)
          (hpc.endLifetimesRec hD hwp hep₁ hec₁) (hcf.endLifetimesRec hD hwc hec₁ hef₁))
  case resBorrowRight =>
      intros; intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨af, ap, ho₀, hef₀, hep₀⟩ := h₀.mutBorrow_inv
      obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := h₁.resBorrow_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedRec.mutBorrow_iff.mp hw
      exact .transRule
        (.mutBorrow rfl rfl (.refl rfl)
          (hef₀.relatedRec hD hr.2.1 (by lcv_close) hef₁).2.1
          (hep₀.relatedRec hD hr.2.2 (by lcv_close) hep₁).1.of_empty_alpha)
        (.resBorrowRight rfl rfl)
  case fResLoan =>
      intros; intros; rename_i hv _ _ ihc ihf hw hlS Ξ _ _ _ hctx hend heq
      subst heq; subst hv
      obtain ⟨p, c, f, ho, hp, hc, hf⟩ := hend.resLoan_inv
      rw [ho]
      have hr := Value.WellFormedRec.resLoan_iff.mp hw
      exact .resLoan rfl
        (ihc (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1, hr.2.2.1, hr.2.2.2.1⟩) (by lcv_close) hctx
          (Value.EndLifetimes.mutBorrow_normalize hp hc) rfl)
        (ihf (Value.WellFormedRec.mutLoan_iff.mpr hr.2.2.2.2) (by lcv_close) hctx
          (Value.EndLifetimes.mutLoan_normalize hf) rfl)
  case fResBorrow =>
      intros; intros; rename_i hv _ ih hw hlS Ξ _ _ _ hctx hend heq
      subst heq; subst hv
      obtain ⟨p, f, ho, hp, hf⟩ := hend.resBorrow_inv
      rw [ho]
      have hr := Value.WellFormedRec.resBorrow_iff.mp hw
      exact .resBorrow rfl
        (ih (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) (by lcv_close) hctx
          (Value.EndLifetimes.mutBorrow_normalize hf hp) rfl)
  case refl =>
      intros; intros
      rename_i he₀ hw hwT hlS hlT Ξ _ _ _ _ h₀ h₁
      subst he₀
      -- `End-Bottom` is non-deterministic, so the two endings need not be
      -- equal; they are however related by subtyping
      exact (h₀.relatedRec hD hw (by lcv_close) h₁).1.of_empty_alpha
  case mutBorrow =>
      intros; intros
      rename_i he₀ he₁ hle hp hc ihp ihc hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a_p, a_c, hout₀, ha_p, ha_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv h₀
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv h₁
      rw [hout₀, hout₁]
      have hw' := ((Subtype.mutBorrow (D := D) (Δ := Δ)
        rfl rfl hle hp hc).wellFormedRec_iff hD).mp hw
      have hsp : _ := ihp (Value.WellFormedRec.mutBorrow_iff.mp hw').2.1 (by wfr_close)
        (by lcv_close) (by lcv_close) hctx hb_p ha_p
      have hsc : _ := ihc (Value.WellFormedRec.mutBorrow_iff.mp hw).2.2 (by wfr_close)
        (by lcv_close) (by lcv_close) hctx ha_c hb_c
      rw [Finset.image_empty] at hsp
      exact .mutBorrow rfl rfl (hctx.lftLe hle) hsp (hsc.change_alpha hctx.filterLe)
  case shrBorrow =>
      intros; intros
      rename_i he₀ he₁ hle _ ihs hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrBorrow_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrBorrow_inv h₁
      rw [hout₀, hout₁]
      exact .shrBorrow rfl rfl (hctx.lftLe hle)
        (ihs (Value.WellFormedRec.shrBorrow_iff.mp hw) (by wfr_close) (by lcv_close) (by lcv_close) hctx ha hb)
  case mutLoan =>
      intros; intros
      rename_i he₀ he₁ hle hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv h₁
      rw [hout₀, hout₁]
      exact .mutLoan rfl rfl (hctx.lftLe hle) (ih (Value.WellFormedRec.mutLoan_iff.mp hw)
        (by wfr_close) (by lcv_close) (by lcv_close) hctx ha hb)
  case shrLoan =>
      intros; intros
      rename_i he₀ he₁ hle hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv h₁
      rw [hout₀, hout₁]
      have hin : _ := ih (Value.WellFormedRec.shrLoan_iff.mp hw) (by wfr_close) (by lcv_close) (by lcv_close) hctx ha hb
      rw [Finset.image_insert] at hin
      exact .shrLoan rfl rfl (hctx.lftLe hle) hin
  case shrLoanSubsumed =>
      /- The enclosing target-side shared loan is still recorded in the index
         after ending, so the source's shared loan is still subsumed. -/
      intros; intros
      rename_i he₀ he₁ hmem hle hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv h₀
      rw [hout₀]
      exact .shrLoanSubsumed rfl rfl (Finset.mem_image_of_mem _ hmem)
        (hctx.lftLe hle) (ih (Value.WellFormedRec.shrLoan_iff.mp hw) (by wfr_close) (by lcv_close)
          (by lcv_close) hctx ha h₁)
  case box =>
      intros; intros
      rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.box_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.box_inv h₁
      rw [hout₀, hout₁]
      exact .box rfl rfl (ih (Value.WellFormedRec.box_iff.mp hw) (by wfr_close) (by lcv_close)
        (by lcv_close) hctx ha hb)
  case tuple =>
      intros; intros
      rename_i he₀ he₁ hlen hsubs ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, hlenA, ha⟩ :=
        Value.EndLifetimes.tuple_inv h₀
      obtain ⟨b, hout₁, hlenB, hb⟩ :=
        Value.EndLifetimes.tuple_inv h₁
      subst hout₀
      subst hout₁
      exact .tuple rfl rfl (by omega)
        (fun i hi => ih i (by omega) (Value.WellFormedRec.tuple_iff.mp hw _ (List.getElem_mem (by omega)))
          (by wfr_close) (by lcv_close) (by lcv_close) hctx
          (ha i (by omega)) (hb i (by omega)))
  case bot =>
      intros; intros
      rename_i he₀ he₁ hforget hc ihforget hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hcb⟩ :=
        Value.EndLifetimes.bot_inv h₁
      subst hout₁
      exact .bot rfl rfl (ihforget hw (by lcv_close) hctx h₀ rfl)
        (Compat.trans hcb.symm
          (Compat.trans hc ((h₀.wellFormedRec_compat hD (Δ := Δ)).2 hw)))
  case mutLoanDeadLeft =>
      intros; intros
      rename_i he₀ he₁ hdead hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv h₀
      rw [hout₀]
      exact .mutLoanDeadLeft rfl rfl
        (hctx.lftDead hdead) (ih (Value.WellFormedRec.mutLoan_iff.mp hw) (by wfr_close)
          (by lcv_close) (by lcv_close) hctx ha h₁)
  case shrLoanDeadLeft =>
      intros; intros
      rename_i he₀ he₁ hdead hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv h₀
      rw [hout₀]
      exact .shrLoanDeadLeft rfl rfl
        (hctx.lftDead hdead) (ih (Value.WellFormedRec.shrLoan_iff.mp hw) (by wfr_close)
          (by lcv_close) (by lcv_close) hctx ha h₁)
  case mutLoanRight =>
      intros; intros
      rename_i he₀ he₁ hinner hforget ih ihforget hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv h₁
      rw [hout₁]
      exact .mutLoanRight rfl rfl
        (ih hw (by wfr_close) (by lcv_close) (by lcv_close) (hctx.kill _) h₀ hb)
        (ihforget hw (by lcv_close) hctx h₀ rfl)
  case mutLoanSame =>
      intros; intros
      rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv h₁
      rw [hout₁]
      exact .mutLoanSame rfl rfl (ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx h₀ hb)
  case shrLoanRight =>
      intros; intros
      rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv h₁
      rw [hout₁]
      have hin : _ := ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx h₀ hb
      rw [Finset.image_insert] at hin
      exact .shrLoanRight rfl rfl hin
  case adt =>
      intros; intros
      rename_i he₀ he₁ hd hlenα hlfts hlenτ hargs ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Value.EndLifetimes.adt_inv h₀
      obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ :=
        Value.EndLifetimes.adt_inv h₁
      subst hout₀
      subst hout₁
      refine .adt rfl rfl hd (by simpa [endLftArgs] using hlenα)
        (fun i hi => ?_) (by omega) (fun j hj => ?_)
      · have hlft := hlfts i (by simpa [endLftArgs] using hi)
        simpa only [endLftArgs_eq_map, List.getElem_map] using
          hctx.lftComp hlft
      · exact ih j (by omega) ((Value.WellFormedRec.adt_iff.mp hw).2 _ (List.getElem_mem (by omega)))
          ((Value.WellFormedRec.adt_iff.mp hwT).2 _ (List.getElem_mem (by omega)))
          (by lcv_close) (by lcv_close) hctx
          (hend₀ j (by omega)) (hend₁ j (by omega))
  case cons =>
      intros; intros
      rename_i he₀ he₁ hlenτ hcompat hlenυ hfields ihυ hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Value.EndLifetimes.cons_inv h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Value.EndLifetimes.cons_inv h₁
      subst hout₀
      subst hout₁
      have hwc := Value.WellFormedRec.cons_iff.mp hw
      refine .cons rfl rfl (by omega) ?_ (by omega) (fun k hk => ?_)
      · intro j hj
        exact (hendτ₀ j (by omega)).symm.trans
          ((hcompat j (by omega)).trans (hendτ₁ j (by omega)))
      · exact ihυ k (by omega) (hwc.2.2 _ (List.getElem_mem (by omega)))
          ((Value.WellFormedRec.cons_iff.mp hwT).2.2 _ (List.getElem_mem (by omega)))
          (by lcv_close) (by lcv_close) hctx
          (hendυ₀ k (by omega)) (hendυ₁ k (by omega))
  case consAdt =>
      intros; intros
      rename_i he₀ he₁ hd hlenα hlenτ hcompat hn hf hlenυ hfields ihυ hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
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
      have hwc := Value.WellFormedRec.cons_iff.mp hw
      have hwa := Value.WellFormedRec.adt_iff.mp
        ((Subtype.consAdt rfl rfl hd hlenα hlenτ hcompat hn hf hlenυ
          hfields).wellFormedRec_iff hD |>.mp hw)
      obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
      obtain rfl := hda.unique hd
      have hokf : SubstWfOk D T_da Δ _ _ :=
        ⟨hD, hlena, hlena.trans hlen₁, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hend₁ j (by omega)).wellFormedRec_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen₁) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hend₁ j (by simpa using hj)).shape).symm)⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ)
          (hD.wellFormedCtors hd) hokf hlen₁ hend₁ hf
      refine .consAdt rfl rfl hd (by simpa [endLftArgs] using hlenα)
        (by omega) ?_ hn rfl (by omega) (fun k hk => ?_)
      · intro j hj
        exact (hendτ₀ j (by omega)).symm.trans
          ((hcompat j (by omega)).trans
            (((hend₁ j (by omega)).wellFormedRec_compat hD).2
              (hwa.2 _ (List.getElem_mem (by omega)))))
      · exact ihυ k (by omega) (hwc.2.2 _ (List.getElem_mem (by omega)))
          ((hf ▸ TypeDecl.fieldTypes_wellFormedRec hD hd hwT) k (by omega))
          (by lcv_close) (fieldTypes_LC_of hD hd hlT hwT hf k (by omega)) hctx
          (hendυ₀ k (by omega)) (hendf k (by omega))
  case adtStruct =>
      intros; intros
      rename_i he₀ he₁ hd hlenα hone hlenτ hcompat hf hlenυ hfields ihυ hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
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
      have hwa := Value.WellFormedRec.adt_iff.mp hw
      obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
      obtain rfl := hda.unique hd
      have hτfwf := hf ▸ TypeDecl.fieldTypes_wellFormedRec hD hd hw
      have hokf : SubstWfOk D T_da Δ _ _ :=
        ⟨hD, hlena, hlena.trans hlen₀, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hend₀ j (by omega)).wellFormedRec_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen₀) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hend₀ j (by simpa using hj)).shape).symm)⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ)
          (hD.wellFormedCtors hd) hokf hlen₀ hend₀ hf
      refine .adtStruct rfl rfl hd (by simpa [endLftArgs] using hlenα)
        hone (by omega) ?_ rfl (by omega) (fun k hk => ?_)
      · intro j hj
        exact (((hend₀ j (by omega)).wellFormedRec_compat hD).2
          (hwa.2 _ (List.getElem_mem (by omega)))).symm.trans
          ((hcompat j (by omega)).trans (hendτ₁ j (by omega)))
      · exact ihυ k (by omega) (hτfwf k (by omega))
          ((Value.WellFormedRec.cons_iff.mp hwT).2.2 _ (List.getElem_mem (by omega)))
          (fieldTypes_LC_of hD hd hlS hw hf k (by omega)) (by lcv_close) hctx
          (hendf k (by omega)) (hendυ₁ k (by omega))
  case covariant =>
      intros; intros
      rename_i hsub ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      exact .covariant (ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx h₀ h₁)
  case contravariant =>
      intros; intros
      rename_i hsub ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      exact .contravariant (ih ((hsub.wellFormedRec_iff hD).mpr hw) (by wfr_close) (by lcv_close)
        (by lcv_close) hctx h₁ h₀)
  case invariant =>
      intros; intros
      rename_i hsub hsub' ih ih' hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      exact .invariant (ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx h₀ h₁)
        (ih' ((hsub.wellFormedRec_iff hD).mp hw) (by wfr_close) (by lcv_close) (by lcv_close) hctx h₁ h₀)
  case fVar =>
      intros; intros
      rename_i hv hconstraint hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      rw [Value.EndLifetimes.var_inv hend]
      exact .var rfl hconstraint
  case fBox =>
      intros; intros
      rename_i hv hinner ih hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨a, hout, ha⟩ :=
        Value.EndLifetimes.box_inv hend
      subst hout
      exact .box rfl (ih (Value.WellFormedRec.box_iff.mp hw) (by lcv_close) hctx ha rfl)
  case fTuple =>
      intros; intros
      rename_i hv hsubs ih hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨a, hout, hlenA, ha⟩ :=
        Value.EndLifetimes.tuple_inv hend
      subst hout
      exact .tuple rfl
        (fun i hi => ih i (by omega) (Value.WellFormedRec.tuple_iff.mp hw _ (List.getElem_mem (by omega)))
          (by lcv_close) hctx (ha i (by omega)) rfl)
  case fLit =>
      intros; intros
      rename_i hv hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      rw [Value.EndLifetimes.lit_inv hend]
      exact .lit rfl
  case fMutBorrow =>
      intros; intros
      rename_i hv hsub hcurrent ihsub ihcurrent hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨out_p, out_c, hout, hp, hc⟩ :=
        Value.EndLifetimes.mutBorrow_inv hend
      rw [hout]
      have hwb := Value.WellFormedRec.mutBorrow_iff.mp hw
      exact .mutBorrow rfl
        (ihsub hwb.2.2 hwb.2.1 (by lcv_close) (by lcv_close) (hctx.kill _) hc hp)
        (ihcurrent hwb.2.2 (by lcv_close) hctx hc rfl)
  case fShrBorrow =>
      intros; intros
      rename_i hv hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨out, hout, hinner⟩ :=
        Value.EndLifetimes.shrBorrow_inv hend
      rw [hout]
      exact .shrBorrow rfl
  case fMutLoan =>
      intros; intros
      rename_i hv hinner hallow ih hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨out, hout, houtInner⟩ :=
        Value.EndLifetimes.mutLoan_inv hend
      rw [hout]
      exact .mutLoan rfl (ih (Value.WellFormedRec.mutLoan_iff.mp hw) (by lcv_close) hctx houtInner rfl)
        (hallow.imp_right hctx.lftDead)
  case fShrLoan =>
      intros; intros
      rename_i hv hinner hallow ih hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨out, hout, houtInner⟩ :=
        Value.EndLifetimes.shrLoan_inv hend
      rw [hout]
      refine .shrLoan rfl
        (ih (Value.WellFormedRec.shrLoan_iff.mp hw) (by lcv_close) hctx houtInner rfl) ?_
      rcases hallow with hins | hdead | ⟨γ, hγ, hle⟩
      · exact Or.inl hins
      · exact Or.inr (Or.inl (hctx.lftDead hdead))
      · exact Or.inr (Or.inr ⟨endLifetime Ξ γ,
          Finset.mem_image_of_mem _ hγ, hctx.lftLe hle⟩)
  case fAdt =>
      intros; intros
      rename_i hv hd hlenα hlenτ hlft hvars ih hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨τe, hout, hlen, hends⟩ :=
        Value.EndLifetimes.adt_inv hend
      subst hout
      exact .adt rfl hd (by simpa only [endLftArgs, List.length_map] using hlenα)
        (hlenτ.trans hlen)
        (AdtLftForgettable.endLifetimes hlft hctx)
        (fun j hj hC =>
          ih j (by omega) hC ((Value.WellFormedRec.adt_iff.mp hw).2 _ (List.getElem_mem (by omega))) (by lcv_close) hctx
            (hends j (by omega)) rfl)
  case fCons =>
      intros; intros
      rename_i hv hd hlenτd hn hlenυd hfields ih hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨τe, υe, hout, hlenτ, hlenυ, hendτ, hendυ⟩ :=
        Value.EndLifetimes.cons_inv hend
      subst hout
      exact .cons rfl hd (hlenτd.trans hlenτ) hn
        (by rw [← hlenυ]; exact hlenυd) (fun k hk =>
        ih k (by omega) ((Value.WellFormedRec.cons_iff.mp hw).2.2 _ (List.getElem_mem (by omega))) (by lcv_close) hctx
          (hendυ k (by omega)) rfl)
  case fStruct =>
      intros; intros
      rename_i τf hv hd hlenα hlenτ hone hτf _ ih hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨τe, hout, hlen, hends⟩ :=
        Value.EndLifetimes.adt_inv hend
      subst hout
      have hwa := Value.WellFormedRec.adt_iff.mp hw
      obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
      obtain rfl := hda.unique hd
      have hτfwf := hτf ▸ TypeDecl.fieldTypes_wellFormedRec hD hd hw
      have hokf : SubstWfOk D T_da Δ _ _ :=
        ⟨hD, hlena, hlena.trans hlen, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hends j (by omega)).wellFormedRec_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hends j (by simpa using hj)).shape).symm)⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (D := D) (Δ := Δ)
          (hD.wellFormedCtors hd) hokf hlen hends hτf
      exact .struct rfl hd (by simpa only [endLftArgs, List.length_map] using hlenα)
        (hlenτ.trans hlen) hone rfl (fun k hk =>
        ih k (by omega) (hτfwf k (by omega)) (fieldTypes_LC_of hD hd hlS hw hτf k (by omega)) hctx
          (hendf k (by omega)) rfl)
  case fBot =>
      intros; intros
      rename_i hv hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨out, hout, hcompat⟩ :=
        Value.EndLifetimes.bot_inv hend
      subst hout
      exact .bot rfl
  case fnPtr =>
      intro Γ Α _ _ n C C' τs τs' τ τ' he₀ he₁ hlen L hC hargs hret ihargs ihret
        hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
      subst he₀; subst he₁
      have hwt := Value.WellFormedRec.fnPtr_iff.mp
        (((Subtype.fnPtr (Α := Α) rfl rfl hlen L hC hargs hret).wellFormedRec_iff hD).mp hw)
      have hws := Value.WellFormedRec.fnPtr_iff.mp hw
      obtain ⟨as, a, ho₀, hlen₀, has, ha⟩ := h₀.fnPtr_inv
      obtain ⟨bs, b, ho₁, hlen₁, hbs, hb⟩ := h₁.fnPtr_inv
      subst ho₀; subst ho₁
      refine .fnPtr rfl rfl (by omega)
        (L ∪ Γ.live ∪ Ξ.live ∪ (Value.fnPtr n C τs τ).lifetimes ∪
          (Value.fnPtr n C' τs' τ').lifetimes) ?_ ?_ ?_
      · intro βs hn hnd hβ
        simp only [Finset.mem_union, not_or, Value.lifetimes] at hβ
        exact satisfiesList_end_openBody hctx (fun β h => (hβ β h).1.1.1.2)
          (fun β h => (hβ β h).1.1.2) (fun β h => (hβ β h).1.2.1.1)
          (fun β h => (hβ β h).2.1.1) (hC βs hn hnd (fun β h => (hβ β h).1.1.1.1))
      · intro βs hn hnd hβ k hk
        simp only [Finset.mem_union, not_or, Value.lifetimes] at hβ
        have hlive := LftCtx.extend_nil_live Ξ βs
        have hk₀ : k < τs.length := by omega
        have hk' : k < τs'.length := by omega
        have hE := hctx.extend_openBody (fun β h => (hβ β h).1.1.1.2)
          (fun β h => (hβ β h).1.1.2) (fun β h => (hβ β h).2.1.1)
        have hwk := hwt.1 _ (List.getElem_mem hk')
        have h' := ihargs βs hn hnd (fun β h => (hβ β h).1.1.1.1) k hk₀
          ((Value.WellFormedRec.openLft_iff hD _ _ 0).mpr hwk)
          ((Value.WellFormedRec.openLft_iff hD _ _ 0).mpr (hws.1 _ (List.getElem_mem hk₀)))
          (Value.LC_openBody (by simpa using hn) (by lcv_close))
          (Value.LC_openBody (by simpa using hn) (by lcv_close)) hE
          ((hbs k hk').openLft hD hlive hwk
            (fresh_of_mem (fun β h => (hβ β h).2.1.2) hk') 0)
          ((has k hk₀).openLft hD hlive (hws.1 _ (List.getElem_mem hk₀))
            (fresh_of_mem (fun β h => (hβ β h).1.2.1.2) hk₀) 0)
        rwa [Finset.image_empty] at h'
      · intro βs hn hnd hβ
        simp only [Finset.mem_union, not_or, Value.lifetimes] at hβ
        have hlive := LftCtx.extend_nil_live Ξ βs
        have hE := hctx.extend_openBody (fun β h => (hβ β h).1.1.1.2)
          (fun β h => (hβ β h).1.1.2) (fun β h => (hβ β h).2.1.1)
        have h' := ihret βs hn hnd (fun β h => (hβ β h).1.1.1.1)
          ((Value.WellFormedRec.openLft_iff hD _ _ 0).mpr hws.2)
          ((Value.WellFormedRec.openLft_iff hD _ _ 0).mpr hwt.2)
          (Value.LC_openBody (by simpa using hn) (by lcv_close))
          (Value.LC_openBody (by simpa using hn) (by lcv_close)) hE
          (ha.openLft hD hlive hws.2 (fun β h => (hβ β h).1.2.2) 0)
          (hb.openLft hD hlive hwt.2 (fun β h => (hβ β h).2.2) 0)
        rwa [Finset.image_empty] at h'

  case fFnPtr =>
      intros; intros; rename_i he hw hlS Ξ Γ' σ₀ σ₁ hctx h₀ heq
      subst he; subst heq
      obtain ⟨a, a', hout₀, hlen₀, ha, ha'⟩ := h₀.fnPtr_inv
      exact .fnPtr hout₀

/-- Ending maps the sanitized index into the ended index, up to `∅`. -/
private theorem image_sanitize_endLifetime (Γ' Ξ : LftCtx) (Α : LftSet) :
    ∀ β ∈ (Α.image (LftVar.sanitize [])).image (endLifetime Ξ),
      β ∈ Α.image (endLifetime Ξ) ∨ LftDead Γ' β := by
  intro β hβ
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hβ
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
  rcases a with _ | ⟨a⟩ | ⟨d, i⟩
  · exact Or.inl (Finset.mem_image_of_mem _ ha)
  · exact Or.inl (Finset.mem_image_of_mem _ ha)
  · right
    have hn : LftVar.sanitize [] (some (.bound ⟨d, i⟩)) = none := rfl
    rw [hn]
    unfold endLifetime
    split
    · exact .empty
    · exact .empty

/-- **Transport along lifetime ending**, between values locally closed outside
    their layout annotations: `subtypeBlock_endTransportSanitized`, whose
    sanitized endpoints have the original endings (`Value.EndLifetimes.sanitize`). -/
private theorem subtypeBlock_endTransport {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {v₀ v₁ : Value}, SharedSubtype D Δ Γ v₀ v₁ →
      v₀.WellFormedRec D Δ → v₀.LCv [] → v₁.LCv [] →
      ∀ {Ξ Γ' : LftCtx} {τ'₀ τ'₁ : Value}, EndCtx Γ Γ' Ξ →
        v₀.EndLifetimes D Ξ τ'₀ → v₁.EndLifetimes D Ξ τ'₁ →
        SharedSubtype D Δ Γ' τ'₀ τ'₁) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}, Subtype D Δ Γ Α v₀ v₁ →
      v₀.WellFormedRec D Δ → v₀.LCv [] → v₁.LCv [] →
      ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
        v₀.EndLifetimes D Ξ σ₀ → v₁.EndLifetimes D Ξ σ₁ →
        Subtype D Δ Γ' (Α.image (endLifetime Ξ)) σ₀ σ₁) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value},
      Forgettable D Δ Γ Α inside v → v.WellFormedRec D Δ → v.LCv [] →
      ∀ {Ξ Γ' : LftCtx} {σ : Value}, EndCtx Γ Γ' Ξ → v.EndLifetimes D Ξ σ →
        Forgettable D Δ Γ' (Α.image (endLifetime Ξ)) inside σ) := by
  obtain ⟨hS, hT, hF⟩ := subtypeBlock_endTransportSanitized (Δ := Δ) hD
  refine ⟨fun h hw hl₀ hl₁ Ξ Γ' _ _ hctx h₀ h₁ => ?_, fun h hw hl₀ hl₁ Ξ Γ' _ _ hctx h₀ h₁ => ?_,
    fun h hw hl Ξ Γ' _ hctx h₀ => ?_⟩
  · have hw₁ := (h.wellFormedRec_iff hD).mp hw
    exact hS h hw hw₁ hctx (h₀.sanitize hD hl₀ hw) (h₁.sanitize hD hl₁ hw₁)
  · have hw₁ := (h.wellFormedRec_iff hD).mp hw
    exact (hT h hw hw₁ hctx (h₀.sanitize hD hl₀ hw) (h₁.sanitize hD hl₁ hw₁)).change_alpha
      (image_sanitize_endLifetime Γ' Ξ _)
  · exact (hF h hw hctx (h₀.sanitize hD hl hw) rfl).change_alpha fun β hβ =>
      (image_sanitize_endLifetime Γ' Ξ _ β hβ).elim
        (fun h' => Or.inr (Or.inr ⟨β, h', .refl rfl⟩)) (fun hd => Or.inr (Or.inl hd))

theorem SharedSubtype.endLifetimes {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Ξ : LftCtx} (hctx : EndCtx Γ Γ' Ξ)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : SharedSubtype D Δ Γ τ₀ τ₁)
    (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀)
    (h₁ : τ₁.EndLifetimes D Ξ τ'₁) (hl₁ : τ₁.LCv [] := by lcv_close) :
    SharedSubtype D Δ Γ' τ'₀ τ'₁ :=
  (subtypeBlock_endTransport hD).1 h hw.toRec hw.toLC.toLCv hl₁ hctx h₀ h₁

/-- `SharedSubtype.endLifetimes` under structural well-formedness and local
    closedness outside the layout annotations (local closure is not preserved
    by lifetime ending). -/
theorem SharedSubtype.endLifetimesRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Ξ : LftCtx} (hctx : EndCtx Γ Γ' Ξ)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : SharedSubtype D Δ Γ τ₀ τ₁)
    (hw : τ₀.WellFormedRec D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀)
    (h₁ : τ₁.EndLifetimes D Ξ τ'₁) (hl₀ : τ₀.LCv [] := by lcv_close)
    (hl₁ : τ₁.LCv [] := by lcv_close) :
    SharedSubtype D Δ Γ' τ'₀ τ'₁ :=
  (subtypeBlock_endTransport hD).1 h hw hl₀ hl₁ hctx h₀ h₁

/-- `SharedSubtype.endLifetimesRec` between endings of the sanitized endpoints:
    no closedness is needed (`subtypeBlock_endTransportSanitized`). -/
theorem SharedSubtype.endLifetimesSan {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Ξ : LftCtx} (hctx : EndCtx Γ Γ' Ξ)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : SharedSubtype D Δ Γ τ₀ τ₁)
    (hw : τ₀.WellFormedRec D Δ)
    (h₀ : (τ₀.sanitize []).EndLifetimes D Ξ τ'₀)
    (h₁ : (τ₁.sanitize []).EndLifetimes D Ξ τ'₁) :
    SharedSubtype D Δ Γ' τ'₀ τ'₁ :=
  (subtypeBlock_endTransportSanitized hD).1 h hw ((h.wellFormedRec_iff hD).mp hw) hctx h₀ h₁

/-- Transporting subtyping along lifetime ending (`subtypeBlock_endTransport`). -/
private theorem Subtype.endTransport {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx}
    {Ξ : LftCtx} {Γ : LftCtx} {Α : LftSet} {τ₀ τ₁ : Value}
    (h : Subtype D Δ Γ Α τ₀ τ₁) :
    ∀ {Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
      τ₀.WellFormedRec D Δ → τ₀.LCv [] → τ₁.LCv [] →
      τ₀.EndLifetimes D Ξ σ₀ → τ₁.EndLifetimes D Ξ σ₁ →
      Subtype D Δ Γ' (Α.image (endLifetime Ξ)) σ₀ σ₁ :=
  fun hctx hw hl₀ hl₁ h₀ h₁ => (subtypeBlock_endTransport hD).2.1 h hw hl₀ hl₁ hctx h₀ h₁

/-- `Subtype.endLifetimesCtx_image` under structural well-formedness only. -/
theorem Subtype.endLifetimesCtx_imageRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' Ξ : LftCtx} {Α : LftSet}
    (hctx : EndCtx Γ Γ' Ξ) {τ₀ τ₁ σ₀ σ₁ : Value}
    (h : Subtype D Δ Γ Α τ₀ τ₁) (hw : τ₀.WellFormedRec D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ σ₀) (h₁ : τ₁.EndLifetimes D Ξ σ₁)
    (hl₀ : τ₀.LCv [] := by lcv_close) (hl₁ : τ₁.LCv [] := by lcv_close) :
    Subtype D Δ Γ' (Α.image (endLifetime Ξ)) σ₀ σ₁ :=
  h.endTransport hD hctx hw hl₀ hl₁ h₀ h₁

/-- Ordinary ending transports the actual enclosing-loan index by its
    lifetime map. This exposes the already proved joint transport to clients
    whose target context is a semantic lifetime morphism. -/
theorem Subtype.endLifetimesCtx_image {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' Ξ : LftCtx} {Α : LftSet}
    (hctx : EndCtx Γ Γ' Ξ) {τ₀ τ₁ σ₀ σ₁ : Value}
    (h : Subtype D Δ Γ Α τ₀ τ₁) (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ σ₀) (h₁ : τ₁.EndLifetimes D Ξ σ₁)
    (hl₁ : τ₁.LCv [] := by lcv_close) :
    Subtype D Δ Γ' (Α.image (endLifetime Ξ)) σ₀ σ₁ :=
  h.endTransport hD hctx hw.toRec hw.toLC.toLCv hl₁ h₀ h₁

/-- The transport of subtyping across `Value.EndLifetimes`, at an arbitrary
    enclosing shared-loan index.

    `Subtype.endTransport` lands at `Α.image (endLifetime Ξ)`; the premise
    `hΑ` says the ending map is the identity on `Α`, which is exactly the case
    when no lifetime of `Α` is being ended — the situation of the terminal phase
    of `Reorg-EndLifetimes`, where the values involved satisfy
    `Value.noLifetimeFor Ξ`. -/
theorem Subtype.endLifetimesCtx_alpha {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ξ : LftCtx} {Α : LftSet}
    (hctx : EndCtx Γ Γ' Ξ)
    (hΑ : ∀ β ∈ Α, endLifetime Ξ β = β)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Subtype D Δ Γ Α τ₀ τ₁) (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀)
    (h₁ : τ₁.EndLifetimes D Ξ τ'₁) (hl₁ : τ₁.LCv [] := by lcv_close) :
    Subtype D Δ Γ' Α τ'₀ τ'₁ := by
  have h' : _ := h.endTransport hD hctx hw.toRec hw.toLC.toLCv hl₁ h₀ h₁
  rwa [Finset.image_congr (g := id) (fun x hx => hΑ x hx), Finset.image_id] at h'

/-- `Subtype.endLifetimesCtx` under structural well-formedness only. -/
theorem Subtype.endLifetimesCtxRec {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Ξ : LftCtx}
    (hctx : EndCtx Γ Γ' Ξ)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Subtype D Δ Γ ∅ τ₀ τ₁) (hw : τ₀.WellFormedRec D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀)
    (h₁ : τ₁.EndLifetimes D Ξ τ'₁) (hl₀ : τ₀.LCv [] := by lcv_close)
    (hl₁ : τ₁.LCv [] := by lcv_close) :
    Subtype D Δ Γ' ∅ τ'₀ τ'₁ := by
  have h' : _ := h.endTransport hD hctx hw hl₀ hl₁ h₀ h₁
  rwa [Finset.image_empty] at h'

theorem Subtype.endLifetimesCtx {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Ξ : LftCtx}
    (hctx : EndCtx Γ Γ' Ξ)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Subtype D Δ Γ ∅ τ₀ τ₁) (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀)
    (h₁ : τ₁.EndLifetimes D Ξ τ'₁) (hl₁ : τ₁.LCv [] := by lcv_close) :
    Subtype D Δ Γ' ∅ τ'₀ τ'₁ :=
  Subtype.endLifetimesCtx_alpha hD hctx (fun _ hx => absurd hx (by simp)) h hw
    h₀ h₁ hl₁

/-- The forgettable half of the transport (`subtypeBlock_endTransport`). -/
private theorem endForget {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ξ : LftCtx} {Α : LftSet}
    {inside : Bool} {τ : Value}
    (hforget : Forgettable D Δ Γ Α inside τ) :
    ∀ {Γ' : LftCtx} {τ' : Value}, EndCtx Γ Γ' Ξ → τ.WellFormedRec D Δ → τ.LCv [] →
      τ.EndLifetimes D Ξ τ' →
      Forgettable D Δ Γ' (Α.image (endLifetime Ξ)) inside τ' :=
  fun hctx hw hl hend => (subtypeBlock_endTransport hD).2.2 hforget hw hl hctx hend

/-- `Forgettable.endLifetimesCtx_image` under structural well-formedness only. -/
theorem Forgettable.endLifetimesCtx_imageRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' Ξ : LftCtx} {Α : LftSet}
    (hctx : EndCtx Γ Γ' Ξ) {inside : Bool} {τ τ' : Value}
    (h : Forgettable D Δ Γ Α inside τ) (hw : τ.WellFormedRec D Δ)
    (hend : τ.EndLifetimes D Ξ τ') (hl : τ.LCv [] := by lcv_close) :
    Forgettable D Δ Γ' (Α.image (endLifetime Ξ)) inside τ' :=
  endForget hD h hctx hw hl hend

/-- The forgettability projection with the actual normalized ambient index. -/
theorem Forgettable.endLifetimesCtx_image {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' Ξ : LftCtx} {Α : LftSet}
    (hctx : EndCtx Γ Γ' Ξ) {inside : Bool} {τ τ' : Value}
    (h : Forgettable D Δ Γ Α inside τ) (hw : τ.WellFormed D Δ)
    (hend : τ.EndLifetimes D Ξ τ') :
    Forgettable D Δ Γ' (Α.image (endLifetime Ξ)) inside τ' :=
  endForget hD h hctx hw.toRec hw.toLC.toLCv hend

/-- The forgettable half of `Subtype.endLifetimesCtx_alpha`. -/
theorem Forgettable.endLifetimesCtx_alpha {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ξ : LftCtx} {Α : LftSet}
    (hctx : EndCtx Γ Γ' Ξ)
    (hΑ : ∀ β ∈ Α, endLifetime Ξ β = β)
    {inside : Bool} {τ τ' : Value}
    (h : Forgettable D Δ Γ Α inside τ) (hw : τ.WellFormed D Δ)
    (hend : τ.EndLifetimes D Ξ τ') :
    Forgettable D Δ Γ' Α inside τ' := by
  have h' : _ := endForget hD h hctx hw.toRec hw.toLC.toLCv hend
  rwa [Finset.image_congr (g := id) (fun x hx => hΑ x hx), Finset.image_id] at h'

theorem Forgettable.endLifetimesCtx {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ξ : LftCtx}
    (hctx : EndCtx Γ Γ' Ξ)
    {inside : Bool} {τ τ' : Value}
    (h : Forgettable D Δ Γ ∅ inside τ) (hw : τ.WellFormed D Δ)
    (hend : τ.EndLifetimes D Ξ τ') :
    Forgettable D Δ Γ' ∅ inside τ' :=
  Forgettable.endLifetimesCtx_alpha hD hctx (fun _ hx => absurd hx (by simp)) h
    hw hend

private theorem Forgettable.endLifetimesCtxRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ξ : LftCtx}
    (hctx : EndCtx Γ Γ' Ξ)
    {inside : Bool} {τ τ' : Value}
    (h : Forgettable D Δ Γ ∅ inside τ) (hw : τ.WellFormedRec D Δ)
    (hend : τ.EndLifetimes D Ξ τ') (hl : τ.LCv [] := by lcv_close) :
    Forgettable D Δ Γ' ∅ inside τ' := by
  have h' : _ := endForget hD h hctx hw hl hend
  rwa [Finset.image_empty] at h'

theorem Subtype.endLifetimes {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Subtype D Δ Γ ∅ τ₀ τ₁) (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D (Γ.killSet Alpha) τ'₀)
    (h₁ : τ₁.EndLifetimes D (Γ.killSet Alpha) τ'₁) (hl₁ : τ₁.LCv [] := by lcv_close) :
    Subtype D Δ (Γ.killSet Alpha) ∅ τ'₀ τ'₁ :=
  h.endLifetimesCtx hD (EndCtx.of_killSet Γ Alpha) hw h₀ h₁ hl₁

/-- `Subtype.endLifetimes` under structural well-formedness only. -/
theorem Subtype.endLifetimesRec {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Subtype D Δ Γ ∅ τ₀ τ₁) (hw : τ₀.WellFormedRec D Δ)
    (h₀ : τ₀.EndLifetimes D (Γ.killSet Alpha) τ'₀)
    (h₁ : τ₁.EndLifetimes D (Γ.killSet Alpha) τ'₁) (hl₀ : τ₀.LCv [] := by lcv_close)
    (hl₁ : τ₁.LCv [] := by lcv_close) :
    Subtype D Δ (Γ.killSet Alpha) ∅ τ'₀ τ'₁ :=
  h.endLifetimesCtxRec hD (EndCtx.of_killSet Γ Alpha) hw h₀ h₁ hl₀ hl₁

private theorem SharedSubtype.endLifetimes_killSet {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime}
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : SharedSubtype D Δ Γ τ₀ τ₁)
    (hw : τ₀.WellFormedRec D Δ)
    (h₀ : τ₀.EndLifetimes D (Γ.killSet Alpha) τ'₀)
    (h₁ : τ₁.EndLifetimes D (Γ.killSet Alpha) τ'₁) (hl₀ : τ₀.LCv [] := by lcv_close)
    (hl₁ : τ₁.LCv [] := by lcv_close) :
    SharedSubtype D Δ (Γ.killSet Alpha) τ'₀ τ'₁ :=
  (subtypeBlock_endTransport hD).1 h hw hl₀ hl₁ (EndCtx.of_killSet Γ Alpha) h₀ h₁

private theorem Forgettable.endLifetimes {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime}
    {inside : Bool} {τ τ' : Value}
    (h : Forgettable D Δ Γ ∅ inside τ) (hw : τ.WellFormedRec D Δ)
    (hend : τ.EndLifetimes D (Γ.killSet Alpha) τ') (hl : τ.LCv [] := by lcv_close) :
    Forgettable D Δ (Γ.killSet Alpha) ∅ inside τ' := by
  have h' : _ := endForget hD h (EndCtx.of_killSet Γ Alpha) hw hl hend
  rwa [Finset.image_empty] at h'

private theorem Forgettable.endLifetimes_top {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime}
    {τ τ' : Value} (h : Forgettable D Δ Γ ∅ false τ) (hw : τ.WellFormedRec D Δ)
    (hend : τ.EndLifetimes D (Γ.killSet Alpha) τ') (hl : τ.LCv [] := by lcv_close) :
    Forgettable D Δ (Γ.killSet Alpha) ∅ false τ' :=
  h.endLifetimes hD hw hend hl

/-- Polarity of a position, for comparing the two endings: at a positive
    position the regularly ended value is below the strongly ended one, at a
    negative position it is above it. -/
private inductive EndPol where
  | positive
  | negative

private def EndingSubtype (D : DeclCtx) (Δ : TyVarCtx) (polarity : EndPol)
    (Γ : LftCtx) (regular strong : Value) : Prop :=
  match polarity with
  | .positive => Subtype D Δ Γ ∅ regular strong
  | .negative => Subtype D Δ Γ ∅ strong regular

/-- The proof-side invariant of the comparison: at a negative position nothing
    may use a dead lifetime. Every polarity flip happens below a node that strong
    ending does not replace, hence that does not use a dead lifetime. -/
private def NegClean (Γ : LftCtx) (polarity : EndPol) (τ : Value) : Prop :=
  polarity = .negative → ¬ τ.HasDeadBorrow Γ

private theorem NegClean.mono {Γ : LftCtx} {polarity : EndPol} {τ σ : Value}
    (h : NegClean Γ polarity τ) (hl : σ.HasDeadBorrow Γ → τ.HasDeadBorrow Γ) :
    NegClean Γ polarity σ :=
  fun hp hs => h hp (hl hs)

private theorem NegClean.of_clean {Γ : LftCtx} {polarity : EndPol} {σ : Value}
    (h : ¬ σ.HasDeadBorrow Γ) : NegClean Γ polarity σ :=
  fun _ => h

private theorem Value.hasDeadBorrow_mutBorrow {Γ : LftCtx} {α : Option LftVar}
    {τ_p τ_c : Value} :
    (Value.mutBorrow α τ_p τ_c).HasDeadBorrow Γ ↔
      LftDead Γ α ∨ τ_p.HasDeadBorrow Γ ∨ τ_c.HasDeadBorrow Γ := by
  simp only [Value.HasDeadBorrow]

private theorem Value.hasDeadBorrow_shrBorrow {Γ : LftCtx} {α : Option LftVar}
    {τ : Value} :
    (Value.shrBorrow α τ).HasDeadBorrow Γ ↔ LftDead Γ α ∨ τ.HasDeadBorrow Γ := by
  simp only [Value.HasDeadBorrow]

private theorem Value.hasDeadBorrow_mutLoan {Γ : LftCtx} {α : Option LftVar}
    {τ : Value} : (Value.mutLoan α τ).HasDeadBorrow Γ ↔ τ.HasDeadBorrow Γ := by
  simp only [Value.HasDeadBorrow]

private theorem Value.hasDeadBorrow_shrLoan {Γ : LftCtx} {α : Option LftVar}
    {τ : Value} : (Value.shrLoan α τ).HasDeadBorrow Γ ↔ τ.HasDeadBorrow Γ := by
  simp only [Value.HasDeadBorrow]

private theorem Value.hasDeadBorrow_box {Γ : LftCtx} {τ : Value} :
    (Value.box τ).HasDeadBorrow Γ ↔ τ.HasDeadBorrow Γ := by
  simp only [Value.HasDeadBorrow]

private theorem Value.hasDeadBorrow_ifThenElse {Γ : LftCtx} {s : SymbolId}
    {τ₀ τ₁ : Value} :
    (Value.ifThenElse s τ₀ τ₁).HasDeadBorrow Γ ↔
      τ₀.HasDeadBorrow Γ ∨ τ₁.HasDeadBorrow Γ := by
  simp only [Value.HasDeadBorrow]

private theorem Value.hasDeadBorrow_tuple {Γ : LftCtx} {τs : List Value} :
    (Value.tuple τs).HasDeadBorrow Γ ↔
      ∃ i, ∃ _ : i < τs.length, τs[i].HasDeadBorrow Γ := by
  simp only [Value.HasDeadBorrow]

private theorem Value.hasDeadBorrow_cons {Γ : LftCtx} {T : String} {n : Nat}
    {τs υs : List Value} :
    (Value.cons T n τs υs).HasDeadBorrow Γ ↔
      ∃ k, ∃ _ : k < υs.length, υs[k].HasDeadBorrow Γ := by
  simp only [Value.HasDeadBorrow]

private theorem Value.hasDeadBorrow_adt {Γ : LftCtx} {T : String}
    {αs : List (Option LftVar)} {τs : List Value} :
    (Value.adt T αs τs).HasDeadBorrow Γ ↔
      (∃ i, ∃ _ : i < αs.length, LftDead Γ αs[i]) ∨
        ∃ j, ∃ _ : j < τs.length, τs[j].HasDeadBorrow Γ := by
  simp only [Value.HasDeadBorrow]

private theorem Value.hasDeadBorrow_fnPtr {Γ : LftCtx} {n : Nat} {C : List LftVarConstraint}
    {τs : List Value} {τ : Value} :
    (Value.fnPtr n C τs τ).HasDeadBorrow Γ ↔
      (∃ k, ∃ _ : k < τs.length, τs[k].HasDeadBorrow Γ) ∨ τ.HasDeadBorrow Γ ∨
        ∃ c ∈ C, LftDead Γ c.longer := by
  simp only [Value.HasDeadBorrow]

private theorem Value.hasDeadBorrow_resBorrow {Γ : LftCtx} {α β : Option LftVar}
    {τ_p τ_f : Value} :
    (Value.resBorrow α τ_p β τ_f).HasDeadBorrow Γ ↔
      LftDead Γ β ∨ τ_p.HasDeadBorrow Γ ∨ τ_f.HasDeadBorrow Γ := by
  simp only [Value.HasDeadBorrow]

private theorem Value.hasDeadBorrow_resLoan_live {Γ : LftCtx} {α β : Option LftVar}
    {τ_p τ_c τ_f : Value} (hα : ¬ LftDead Γ α) :
    (Value.resLoan α τ_p τ_c β τ_f).HasDeadBorrow Γ ↔
      τ_p.HasDeadBorrow Γ ∨ τ_c.HasDeadBorrow Γ ∨ τ_f.HasDeadBorrow Γ := by
  simp only [Value.HasDeadBorrow, if_neg hα]

private theorem Value.hasDeadBorrow_resLoan_dead {Γ : LftCtx} {α β : Option LftVar}
    {τ_p τ_c τ_f : Value} (hα : LftDead Γ α) :
    (Value.resLoan α τ_p τ_c β τ_f).HasDeadBorrow Γ ↔ τ_f.HasDeadBorrow Γ := by
  simp only [Value.HasDeadBorrow, if_pos hα]

/-- The lifetime arguments of an ADT that uses no dead lifetime survive the
    regular ending. -/
private theorem endLftArgs_of_noDead {Γ : LftCtx} {αs : List (Option LftVar)}
    (h : ∀ i (hi : i < αs.length), ¬ LftDead Γ αs[i]) : endLftArgs Γ αs = αs := by
  unfold endLftArgs
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.getElem_map]
  rw [if_neg (h i h₂)]

private theorem endLftArgs_of_clean {Γ : LftCtx} {T : String}
    {αs : List (Option LftVar)} {τs : List Value}
    (h : ¬ (Value.adt T αs τs).HasDeadBorrow Γ) : endLftArgs Γ αs = αs :=
  endLftArgs_of_noDead fun i hi hd =>
    h (Value.hasDeadBorrow_adt.mpr (.inl ⟨i, hi, hd⟩))

private theorem adtArg_clean {Γ : LftCtx} {T : String}
    {αs : List (Option LftVar)} {τs : List Value}
    (h : ¬ (Value.adt T αs τs).HasDeadBorrow Γ) (j : Nat) (hj : j < τs.length) :
    ¬ τs[j].HasDeadBorrow Γ :=
  fun hd => h (Value.hasDeadBorrow_adt.mpr (.inr ⟨j, hj, hd⟩))

/-- Source WF supplies the current/future layout agreement needed by activation. -/
private theorem Value.StrongEndLifetimes.shape {Δ : TyVarCtx} (hD : D.WellFormed)
    {Ξ : LftCtx} {τ τ' : Value}
    (h : τ.StrongEndLifetimes D Ξ τ') (hw : τ.WellFormedRec D Δ) :
    τ'.shape = τ.shape :=
  ((h.wellFormedRec_compat hD hw).2 hw).toShape.symm

private theorem Value.endLifetimes_below_bot {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Ξ : LftCtx} {τ τ_e τ_b : Value}
    (hforget : Forgettable D Δ Ξ ∅ false τ) (hw : τ.WellFormedRec D Δ)
    (hend : τ.EndLifetimes D Ξ τ_e) (hcompat : Compat D τ_b τ) (hl : τ.LCv []) :
    Subtype D Δ Ξ ∅ τ_e (.bot τ_b) :=
  Subtype.bot rfl rfl (hforget.endLifetimesCtxRec hD (EndCtx.refl Ξ) hw hend hl)
    (hcompat.trans ((hend.wellFormedRec_compat hD (Δ := Δ)).2 hw))

/-! ### Opening the strong-ending judgements

The function-pointer case of `Value.endLifetimes_strongEnd` recurses on the
components opened at fresh lifetimes. The facts below transport its hypotheses
along the opening. -/

/-- Freshness for an ADT lifetime argument. -/
private theorem fresh_of_mem_args {βs : List Lifetime} {αs : List (Option LftVar)}
    (h : ∀ β ∈ βs, β ∉ (αs.flatMap (fun α => (LftVar.toFree? α).toList)).toFinset)
    {i : Nat} (hi : i < αs.length) : ∀ β ∈ βs, β ∉ LftVar.freeLifetimes αs[i] :=
  fun β hβ hm => h β hβ (by
    simp only [List.mem_toFinset, List.mem_flatMap]
    exact ⟨αs[i], List.getElem_mem hi, by simpa [LftVar.freeLifetimes] using hm⟩)

/-- `has_dead_borrow` commutes with opening at lifetimes made live. -/
private theorem Value.hasDeadBorrow_openLft_iff {Ξ Ξ' : LftCtx} {βs : List Lifetime}
    (hlive : ∀ a, a ∈ Ξ'.live ↔ a ∈ Ξ.live ∨ a ∈ βs) (τ : Value) :
    ∀ k, (∀ β ∈ βs, β ∉ τ.lifetimes) →
      ((τ.openLft k (βs.map some)).HasDeadBorrow Ξ' ↔ τ.HasDeadBorrow Ξ) := by
  induction τ using Value.induct with
  | lit l => intro k _; simp only [Value.openLft, Value.HasDeadBorrow]
  | var a => intro k _; simp only [Value.openLft, Value.HasDeadBorrow]
  | symbolic s l => intro k _; simp only [Value.openLft, Value.HasDeadBorrow]
  | bot τ _ => intro k _; simp only [Value.openLft, Value.HasDeadBorrow]
  | tuple τs ih =>
      intro k hfr
      simp only [Value.lifetimes] at hfr
      simp only [Value.openLft, Value.hasDeadBorrow_tuple, List.length_map,
        List.getElem_map]
      constructor
      · rintro ⟨i, hi, h⟩
        exact ⟨i, hi, (ih _ (List.getElem_mem hi) k (fresh_of_mem hfr hi)).mp h⟩
      · rintro ⟨i, hi, h⟩
        exact ⟨i, hi, (ih _ (List.getElem_mem hi) k (fresh_of_mem hfr hi)).mpr h⟩
  | mutBorrow α p c ihp ihc =>
      intro k hfr
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      simp only [Value.openLft, Value.hasDeadBorrow_mutBorrow]
      rw [LftDead.openLft_iff hlive k (fun β hβ => (hfr β hβ).1.1),
        ihp k (fun β hβ => (hfr β hβ).1.2), ihc k (fun β hβ => (hfr β hβ).2)]
  | shrBorrow α τ ih =>
      intro k hfr
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      simp only [Value.openLft, Value.hasDeadBorrow_shrBorrow]
      rw [LftDead.openLft_iff hlive k (fun β hβ => (hfr β hβ).1),
        ih k (fun β hβ => (hfr β hβ).2)]
  | mutLoan α τ ih =>
      intro k hfr
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      simp only [Value.openLft, Value.hasDeadBorrow_mutLoan]
      exact ih k (fun β hβ => (hfr β hβ).2)
  | shrLoan α τ ih =>
      intro k hfr
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      simp only [Value.openLft, Value.hasDeadBorrow_shrLoan]
      exact ih k (fun β hβ => (hfr β hβ).2)
  | resLoan α p c β f ihp ihc ihf =>
      intro k hfr
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      simp only [Value.openLft]
      have hα := LftDead.openLft_iff hlive k (α := α) (fun b hb => (hfr b hb).1.1.1.1)
      by_cases hd : LftDead Ξ α
      · rw [Value.hasDeadBorrow_resLoan_dead (hα.mpr hd), Value.hasDeadBorrow_resLoan_dead hd]
        exact ihf k (fun b hb => (hfr b hb).2)
      · rw [Value.hasDeadBorrow_resLoan_live (fun h => hd (hα.mp h)),
          Value.hasDeadBorrow_resLoan_live hd,
          ihp k (fun b hb => (hfr b hb).1.1.1.2), ihc k (fun b hb => (hfr b hb).1.1.2),
          ihf k (fun b hb => (hfr b hb).2)]
  | resBorrow α p β f ihp ihf =>
      intro k hfr
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      simp only [Value.openLft, Value.hasDeadBorrow_resBorrow]
      rw [LftDead.openLft_iff hlive k (fun b hb => (hfr b hb).1.2),
        ihp k (fun b hb => (hfr b hb).1.1.2), ihf k (fun b hb => (hfr b hb).2)]
  | box τ ih =>
      intro k hfr
      simp only [Value.lifetimes] at hfr
      simp only [Value.openLft, Value.hasDeadBorrow_box]
      exact ih k hfr
  | adt T αs τs ih =>
      intro k hfr
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      simp only [Value.openLft, Value.hasDeadBorrow_adt, List.length_map, List.getElem_map]
      have hfα : ∀ β ∈ βs, β ∉ (αs.flatMap (fun α => (LftVar.toFree? α).toList)).toFinset :=
        fun β hβ => (hfr β hβ).1
      have hfτ : ∀ β ∈ βs, β ∉ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ :=
        fun β hβ => (hfr β hβ).2
      constructor
      · rintro (⟨i, hi, h⟩ | ⟨j, hj, h⟩)
        · exact .inl ⟨i, hi, (LftDead.openLft_iff hlive k (fresh_of_mem_args hfα hi)).mp h⟩
        · exact .inr ⟨j, hj, (ih _ (List.getElem_mem hj) k (fresh_of_mem hfτ hj)).mp h⟩
      · rintro (⟨i, hi, h⟩ | ⟨j, hj, h⟩)
        · exact .inl ⟨i, hi, (LftDead.openLft_iff hlive k (fresh_of_mem_args hfα hi)).mpr h⟩
        · exact .inr ⟨j, hj, (ih _ (List.getElem_mem hj) k (fresh_of_mem hfτ hj)).mpr h⟩
  | cons T n τs υs _ ihυ =>
      intro k hfr
      simp only [Value.lifetimes] at hfr
      simp only [Value.openLft, Value.hasDeadBorrow_cons, List.length_map, List.getElem_map]
      constructor
      · rintro ⟨i, hi, h⟩
        exact ⟨i, hi, (ihυ _ (List.getElem_mem hi) k (fresh_of_mem hfr hi)).mp h⟩
      · rintro ⟨i, hi, h⟩
        exact ⟨i, hi, (ihυ _ (List.getElem_mem hi) k (fresh_of_mem hfr hi)).mpr h⟩
  | fnPtr n C τs τ ihs ih =>
      intro k hfr
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      simp only [Value.openLft, Value.hasDeadBorrow_fnPtr, List.length_map, List.getElem_map]
      have hfC : ∀ c ∈ C, ∀ β ∈ βs, β ∉ LftVar.freeLifetimes c.longer :=
        fun c hc β hβ hm => (hfr β hβ).1.1
          (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inr hm⟩)
      have hfτs : ∀ β ∈ βs, β ∉ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ :=
        fun β hβ => (hfr β hβ).1.2
      have hC : (∃ c ∈ LftVarConstraint.openLft (k + 1) (βs.map some) C, LftDead Ξ' c.longer) ↔
          ∃ c ∈ C, LftDead Ξ c.longer := by
        simp only [LftVarConstraint.openLft, List.mem_map]
        constructor
        · rintro ⟨_, ⟨c, hc, rfl⟩, h⟩
          exact ⟨c, hc, (LftDead.openLft_iff hlive (k + 1) (hfC c hc)).mp h⟩
        · rintro ⟨c, hc, h⟩
          exact ⟨_, ⟨c, hc, rfl⟩, (LftDead.openLft_iff hlive (k + 1) (hfC c hc)).mpr h⟩
      rw [hC, ih (k + 1) (fun β hβ => (hfr β hβ).2)]
      constructor
      · rintro (⟨i, hi, h⟩ | h)
        · exact .inl ⟨i, hi, (ihs _ (List.getElem_mem hi) (k + 1) (fresh_of_mem hfτs hi)).mp h⟩
        · exact .inr h
      · rintro (⟨i, hi, h⟩ | h)
        · exact .inl ⟨i, hi,
            (ihs _ (List.getElem_mem hi) (k + 1) (fresh_of_mem hfτs hi)).mpr h⟩
        · exact .inr h
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k hfr
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      simp only [Value.openLft, Value.hasDeadBorrow_ifThenElse]
      rw [ih₀ k (fun β hβ => (hfr β hβ).1), ih₁ k (fun β hβ => (hfr β hβ).2)]

/-- Opening at lifetimes fresh for `Ξ`, made live, sends the orderings and the
    dead lifetimes of `Ξ` into `Ξ ∪ {β⃗, ∅}` along the free part of `openK`. -/
private theorem KMorph.extend_nil {Ξ : LftCtx} {βs : List Lifetime}
    (hβ : ∀ β ∈ βs, β ∉ Ξ.live) :
    KMorph (LftVar.mapFree (Lifetime.killFree βs)) Ξ (Ξ.extend βs []) := by
  have hlive := LftCtx.extend_nil_live Ξ βs
  have hcons : ∀ c ∈ Ξ.constraints, c ∈ (Ξ.extend βs []).constraints := by
    intro c hc
    rw [LftCtx.extend_eq_killSet]
    simp [LftCtx.killSet, LftCtx.extendKilled, LftCtx.extendPre, hc]
  have hdead : ∀ {a}, LftDead Ξ a →
      LftDead (Ξ.extend βs []) (LftVar.mapFree (Lifetime.killFree βs) a) := by
    intro a hd
    cases hd with
    | empty => exact .empty
    | @mem x hx =>
        rcases LftVar.mapFree_killFree_free βs x with h | h
        · rw [h]
          exact .empty
        · rw [h]
          refine .mem (fun hl => ?_)
          rcases (hlive x).mp hl with h' | h'
          · exact hx h'
          · simp [LftVar.mapFree, Lifetime.killFree, h', LftVar.ofOpt] at h
  refine ⟨fun hle => ?_, hdead⟩
  induction hle with
  | refl heq => exact .refl (by rw [heq])
  | @assum x y hc =>
      have hx : x ∉ βs := fun h => hβ x h (Ξ.liveValid _ hc).1
      have hy : y ∉ βs := fun h => hβ y h (Ξ.liveValid _ hc).2
      simp only [LftVar.mapFree, Lifetime.killFree, if_neg hx, if_neg hy, LftVar.ofOpt]
      exact .assum (hcons _ hc)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe (hdead hd)

/-- **Strong ending commutes with opening** at lifetimes `β⃗` that do not occur in
    the source and are live in the new ending context (`EndLifetimes.openLft`). -/
private theorem Value.StrongEndLifetimes.openLft {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Ξ Ξ' : LftCtx} {βs : List Lifetime}
    (hlive : ∀ a, a ∈ Ξ'.live ↔ a ∈ Ξ.live ∨ a ∈ βs) {τ τ' : Value}
    (h : τ.StrongEndLifetimes D Ξ τ') :
    τ.WellFormedRec D Δ → (∀ β ∈ βs, β ∉ τ.lifetimes) → ∀ k,
      (τ.openLft k (βs.map some)).StrongEndLifetimes D Ξ' (τ'.openLft k (βs.map some)) := by
  induction h with
  | lit h₁ h₂ =>
      subst h₁ h₂
      intro _ _ k
      simp only [Value.openLft]
      exact .lit rfl rfl
  | var h₁ h₂ =>
      subst h₁ h₂
      intro _ _ k
      simp only [Value.openLft]
      exact .var rfl rfl
  | symbolic h₁ h₂ =>
      subst h₁ h₂
      intro _ _ k
      simp only [Value.openLft]
      exact .symbolic rfl rfl
  | bot h₁ h₂ hc =>
      subst h₁ h₂
      intro hw _ k
      simp only [Value.openLft]
      exact .bot rfl rfl (Compat.openLft_of_wf hD _ (Value.WellFormedRec.bot_iff.mp hw) hc k)
  | @tuple _ _ τs τs' h₁ h₂ hlen _ ih =>
      subst h₁ h₂
      intro hw hfr k
      simp only [Value.openLft]
      simp only [Value.lifetimes] at hfr
      refine .tuple rfl rfl (by simpa using hlen) (fun i hi => ?_)
      have hi' : i < τs.length := by simpa using hi
      simpa only [List.getElem_map] using ih i hi'
        (Value.WellFormedRec.tuple_iff.mp hw _ (List.getElem_mem hi')) (fresh_of_mem hfr hi') k
  | box h₁ h₂ _ ih =>
      subst h₁ h₂
      intro hw hfr k
      simp only [Value.openLft]
      simp only [Value.lifetimes] at hfr
      exact .box rfl rfl (ih (Value.WellFormedRec.box_iff.mp hw) hfr k)
  | @adtDead _ _ τ_b T αs τs h₁ h₂ hd hc =>
      subst h₁ h₂
      intro hw hfr k
      have hd' := (Value.hasDeadBorrow_openLft_iff hlive _ k hfr).mpr hd
      have hc' := (Compat.openLft_of_wf hD (βs.map some) hw hc.symm k).symm
      simp only [Value.openLft] at hd' hc' ⊢
      exact .adtDead rfl rfl hd' hc'
  | @adt _ _ T αs τs τs' h₁ h₂ hclean hlen _ ih =>
      subst h₁ h₂
      intro hw hfr k
      have hclean' := fun h => hclean ((Value.hasDeadBorrow_openLft_iff hlive _ k hfr).mp h)
      simp only [Value.openLft] at hclean' ⊢
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      refine .adt rfl rfl hclean' (by simpa using hlen) (fun i hi => ?_)
      have hi' : i < τs.length := by simpa using hi
      simpa only [List.getElem_map] using ih i hi'
        ((Value.WellFormedRec.adt_iff.mp hw).2 _ (List.getElem_mem hi'))
        (fresh_of_mem (fun β hβ => (hfr β hβ).2) hi') k
  | @cons _ _ T n τs τs' υs υs' h₁ h₂ hlenτ hc hlenυ _ ih =>
      subst h₁ h₂
      intro hw hfr k
      simp only [Value.openLft]
      simp only [Value.lifetimes] at hfr
      have hw' := Value.WellFormedRec.cons_iff.mp hw
      refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_) (by simpa using hlenυ)
        (fun i hi => ?_)
      · have hj' : j < τs.length := by simpa using hj
        simpa only [List.getElem_map] using
          Compat.openLft_of_wf hD _ (hw'.1 _ (List.getElem_mem hj')) (hc j hj') k
      · have hi' : i < υs.length := by simpa using hi
        simpa only [List.getElem_map] using ih i hi'
          (hw'.2.2 _ (List.getElem_mem hi')) (fresh_of_mem hfr hi') k
  | mutBorrowDead h₁ h₂ hd hc =>
      subst h₁ h₂
      intro hw hfr k
      have hd' := (Value.hasDeadBorrow_openLft_iff hlive _ k hfr).mpr hd
      have hc' := (Compat.openLft_of_wf hD (βs.map some) hw hc.symm k).symm
      simp only [Value.openLft] at hd' hc' ⊢
      exact .mutBorrowDead rfl rfl hd' hc'
  | mutBorrowLive h₁ h₂ hclean _ _ ihp ihc =>
      subst h₁ h₂
      intro hw hfr k
      have hclean' := fun h => hclean ((Value.hasDeadBorrow_openLft_iff hlive _ k hfr).mp h)
      simp only [Value.openLft] at hclean' ⊢
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      have hw' := Value.WellFormedRec.mutBorrow_iff.mp hw
      exact .mutBorrowLive rfl rfl hclean'
        (ihp hw'.2.1 (fun β hβ => (hfr β hβ).1.2) k) (ihc hw'.2.2 (fun β hβ => (hfr β hβ).2) k)
  | shrBorrowDead h₁ h₂ hd hc =>
      subst h₁ h₂
      intro hw hfr k
      have hd' := (Value.hasDeadBorrow_openLft_iff hlive _ k hfr).mpr hd
      have hc' := (Compat.openLft_of_wf hD (βs.map some) hw hc.symm k).symm
      simp only [Value.openLft] at hd' hc' ⊢
      exact .shrBorrowDead rfl rfl hd' hc'
  | shrBorrowLive h₁ h₂ hclean _ ih =>
      subst h₁ h₂
      intro hw hfr k
      have hclean' := fun h => hclean ((Value.hasDeadBorrow_openLft_iff hlive _ k hfr).mp h)
      simp only [Value.openLft] at hclean' ⊢
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      exact .shrBorrowLive rfl rfl hclean'
        (ih (Value.WellFormedRec.shrBorrow_iff.mp hw) (fun β hβ => (hfr β hβ).2) k)
  | mutLoanDead h₁ h₂ hd _ ih =>
      subst h₁ h₂
      intro hw hfr k
      simp only [Value.openLft]
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      exact .mutLoanDead rfl rfl
        ((LftDead.openLft_iff hlive k (fun β hβ => (hfr β hβ).1)).mpr hd)
        (ih (Value.WellFormedRec.mutLoan_iff.mp hw) (fun β hβ => (hfr β hβ).2) k)
  | mutLoanLive h₁ h₂ hd _ ih =>
      subst h₁ h₂
      intro hw hfr k
      simp only [Value.openLft]
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      exact .mutLoanLive rfl rfl
        (fun h => hd ((LftDead.openLft_iff hlive k (fun β hβ => (hfr β hβ).1)).mp h))
        (ih (Value.WellFormedRec.mutLoan_iff.mp hw) (fun β hβ => (hfr β hβ).2) k)
  | shrLoanDead h₁ h₂ hd _ ih =>
      subst h₁ h₂
      intro hw hfr k
      simp only [Value.openLft]
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      exact .shrLoanDead rfl rfl
        ((LftDead.openLft_iff hlive k (fun β hβ => (hfr β hβ).1)).mpr hd)
        (ih (Value.WellFormedRec.shrLoan_iff.mp hw) (fun β hβ => (hfr β hβ).2) k)
  | shrLoanLive h₁ h₂ hd _ ih =>
      subst h₁ h₂
      intro hw hfr k
      simp only [Value.openLft]
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      exact .shrLoanLive rfl rfl
        (fun h => hd ((LftDead.openLft_iff hlive k (fun β hβ => (hfr β hβ).1)).mp h))
        (ih (Value.WellFormedRec.shrLoan_iff.mp hw) (fun β hβ => (hfr β hβ).2) k)
  | resBorrowActivate h₁ hd _ ih =>
      subst h₁
      intro hw hfr k
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      have hw' := Value.WellFormedRec.resBorrow_iff.mp hw
      have hmb := ih (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hw'.1.symm, hw'.2.2, hw'.2.1⟩)
        (fun β hβ => by
          simp only [Value.lifetimes, Finset.mem_union, not_or]
          exact ⟨⟨(hfr β hβ).1.2, (hfr β hβ).2⟩, (hfr β hβ).1.1.2⟩) k
      simp only [Value.openLft] at hmb ⊢
      exact .resBorrowActivate rfl
        ((LftDead.openLft_iff hlive k (fun β hβ => (hfr β hβ).1.1.1)).mpr hd) hmb
  | resBorrowDead h₁ h₂ hα hd hc =>
      subst h₁ h₂
      intro hw hfr k
      have hd' := (Value.hasDeadBorrow_openLft_iff hlive _ k hfr).mpr hd
      have hc' := (Compat.openLft_of_wf hD (βs.map some) hw hc.symm k).symm
      simp only [Value.openLft] at hd' hc' ⊢
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      exact .resBorrowDead rfl rfl
        (fun h => hα ((LftDead.openLft_iff hlive k (fun β hβ => (hfr β hβ).1.1.1)).mp h))
        hd' hc'
  | resBorrowLive h₁ h₂ hα hclean _ _ ihp ihf =>
      subst h₁ h₂
      intro hw hfr k
      have hclean' := fun h => hclean ((Value.hasDeadBorrow_openLft_iff hlive _ k hfr).mp h)
      simp only [Value.openLft] at hclean' ⊢
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      have hw' := Value.WellFormedRec.resBorrow_iff.mp hw
      exact .resBorrowLive rfl rfl
        (fun h => hα ((LftDead.openLft_iff hlive k (fun β hβ => (hfr β hβ).1.1.1)).mp h))
        hclean'
        (ihp hw'.2.1 (fun β hβ => (hfr β hβ).1.1.2) k) (ihf hw'.2.2 (fun β hβ => (hfr β hβ).2) k)
  | resLoanActivate h₁ hd _ ih =>
      subst h₁
      intro hw hfr k
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      have hw' := Value.WellFormedRec.resLoan_iff.mp hw
      have hml := ih (Value.WellFormedRec.mutLoan_iff.mpr hw'.2.2.2.2)
        (fun β hβ => by
          simp only [Value.lifetimes, Finset.mem_union, not_or]
          exact ⟨(hfr β hβ).1.2, (hfr β hβ).2⟩) k
      simp only [Value.openLft] at hml ⊢
      exact .resLoanActivate rfl
        ((LftDead.openLft_iff hlive k (fun β hβ => (hfr β hβ).1.1.1.1)).mpr hd) hml
  | resLoanLive h₁ h₂ hα _ _ _ ihp ihc ihf =>
      subst h₁ h₂
      intro hw hfr k
      simp only [Value.openLft]
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      have hw' := Value.WellFormedRec.resLoan_iff.mp hw
      exact .resLoanLive rfl rfl
        (fun h => hα ((LftDead.openLft_iff hlive k (fun β hβ => (hfr β hβ).1.1.1.1)).mp h))
        (ihp hw'.2.2.1 (fun β hβ => (hfr β hβ).1.1.1.2) k)
        (ihc hw'.2.2.2.1 (fun β hβ => (hfr β hβ).1.1.2) k)
        (ihf hw'.2.2.2.2 (fun β hβ => (hfr β hβ).2) k)
  | fnPtrDead h₁ h₂ hd hc =>
      subst h₁ h₂
      intro hw hfr k
      have hd' := (Value.hasDeadBorrow_openLft_iff hlive _ k hfr).mpr hd
      have hc' := (Compat.openLft_of_wf hD (βs.map some) hw hc.symm k).symm
      simp only [Value.openLft] at hd' hc' ⊢
      exact .fnPtrDead rfl rfl hd' hc'
  | @fnPtrLive _ _ τ₀ τ'₀ n C τs τs' h₁ h₂ hclean hlen _ _ ihs ih =>
      subst h₁ h₂
      intro hw hfr k
      have hclean' := fun h => hclean ((Value.hasDeadBorrow_openLft_iff hlive _ k hfr).mp h)
      simp only [Value.openLft] at hclean' ⊢
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      have hw' := Value.WellFormedRec.fnPtr_iff.mp hw
      rw [← endConstraints_openLft hlive (k + 1) (fun β hβ => (hfr β hβ).1.1)]
      refine .fnPtrLive rfl rfl hclean' (by simpa using hlen) (fun i hi => ?_)
        (ih hw'.2 (fun β hβ => (hfr β hβ).2) (k + 1))
      have hi' : i < τs.length := by simpa using hi
      simpa only [List.getElem_map] using ihs i hi' (hw'.1 _ (List.getElem_mem hi'))
        (fresh_of_mem (fun β hβ => (hfr β hβ).1.2) hi') (k + 1)
  | ifThenElse h₁ h₂ _ _ ih₀ ih₁ =>
      subst h₁ h₂
      intro hw hfr k
      simp only [Value.openLft]
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      have hw' := Value.WellFormedRec.ifThenElse_iff.mp hw
      exact .ifThenElse rfl rfl (ih₀ hw'.2.1 (fun β hβ => (hfr β hβ).1) k)
        (ih₁ hw'.2.2 (fun β hβ => (hfr β hβ).2) k)

/-- Freshness for a list member. -/
private theorem fresh_of_mem' {βs : List Lifetime} {τs : List Value} {acc : Finset Lifetime}
    (h : ∀ β ∈ βs, β ∉ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) acc)
    {τ : Value} (hτ : τ ∈ τs) : ∀ β ∈ βs, β ∉ τ.lifetimes := fun β hβ hm =>
  h β hβ ((mem_foldl_union _ _ _ _).mpr (Or.inr ⟨τ, hτ, hm⟩))

/-- A list fixed by a map is fixed pointwise. -/
private theorem List.fixed_of_map_eq {α : Type} {f : α → α} :
    ∀ {l : List α}, l.map f = l → ∀ x ∈ l, f x = x
  | [], _, x, hx => by simp at hx
  | a :: l, h, x, hx => by
      simp only [List.map_cons, List.cons.injEq] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · exact List.fixed_of_map_eq h.2 x hx

/-- **Strong endability survives opening** at lifetimes `β⃗` fresh for `Ξ` and for
    the type (including its layout annotations, `hfix`), made live: the
    forgettability premises are opened by `subtypeBlock_openK`. -/
private theorem Value.StrongEndable.openLft {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Ξ : LftCtx} {βs : List Lifetime} (hβ : ∀ β ∈ βs, β ∉ Ξ.live)
    (τ : Value) :
    ∀ k, τ.WellFormedRec D Δ → (∀ β ∈ βs, β ∉ τ.lifetimes) →
      τ.mapOptLifetimes (Lifetime.killFree βs) = τ →
      τ.StrongEndable D Δ Ξ →
      (τ.openLft k (βs.map some)).StrongEndable D Δ (Ξ.extend βs []) := by
  have hlive := LftCtx.extend_nil_live Ξ βs
  have hK := KMorph.extend_nil hβ
  have hforget : ∀ k {x : Value}, x.WellFormedRec D Δ →
      x.mapOptLifetimes (Lifetime.killFree βs) = x →
      Forgettable D Δ Ξ ∅ false x →
      Forgettable D Δ (Ξ.extend βs []) ∅ false (x.openLft k (βs.map some)) := by
    intro k x hwx hfx hF
    have h := (subtypeBlock_openK hD βs).2.2 hF (κ := k) hK hwx
    rwa [Finset.image_empty, Value.openK, hfx] at h
  have hle : ∀ k {α β : Option LftVar},
      LftVar.mapFree (Lifetime.killFree βs) α = α →
      LftVar.mapFree (Lifetime.killFree βs) β = β → LftLe Ξ α β →
      LftLe (Ξ.extend βs []) (α.bind (LftVar.openLft k (βs.map some)))
        (β.bind (LftVar.openLft k (βs.map some))) := by
    intro k α β hα hβ' h
    have h' := (hK.openK k).lftLe h
    rwa [LftVar.openK_eq, LftVar.openK_eq, hα, hβ'] at h'
  induction τ using Value.induct with
  | lit l => intro k _ _ _ _; simp only [Value.openLft, Value.StrongEndable]
  | var a => intro k _ _ _ _; simp only [Value.openLft, Value.StrongEndable]
  | symbolic s l => intro k _ _ _ _; simp only [Value.openLft, Value.StrongEndable]
  | bot τ _ => intro k _ _ _ _; simp only [Value.openLft, Value.StrongEndable]
  | tuple τs ih =>
      intro k hw hfr hfix hse
      simp only [Value.lifetimes] at hfr
      simp only [Value.mapOptLifetimes, Value.tuple.injEq] at hfix
      simp only [Value.WellFormedRec.tuple_iff] at hw
      simp only [Value.StrongEndable] at hse
      simp only [Value.openLft, Value.StrongEndable, List.mem_map]
      rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ k (hw τ hτ) (fresh_of_mem' hfr hτ) (List.fixed_of_map_eq hfix τ hτ)
        (hse τ hτ)
  | mutBorrow α p c ihp ihc =>
      intro k hw hfr hfix hse
      have hiff := Value.hasDeadBorrow_openLft_iff hlive (Value.mutBorrow α p c) k hfr
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      have hfix' := hfix
      simp only [Value.mapOptLifetimes, Value.mutBorrow.injEq] at hfix'
      have hw' := Value.WellFormedRec.mutBorrow_iff.mp hw
      have hF := hforget k hw hfix
      simp only [Value.openLft] at hiff hF ⊢
      simp only [Value.StrongEndable] at hse ⊢
      by_cases hd : (Value.mutBorrow α p c).HasDeadBorrow Ξ
      · rw [if_pos hd] at hse
        rw [if_pos (hiff.mpr hd)]
        exact hF hse
      · rw [if_neg hd] at hse
        rw [if_neg (fun h => hd (hiff.mp h))]
        exact ⟨ihp k hw'.2.1 (fun β hβ => (hfr β hβ).1.2) hfix'.2.1 hse.1,
          ihc k hw'.2.2 (fun β hβ => (hfr β hβ).2) hfix'.2.2 hse.2⟩
  | shrBorrow α τ ih =>
      intro k hw hfr hfix hse
      have hiff := Value.hasDeadBorrow_openLft_iff hlive (Value.shrBorrow α τ) k hfr
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      have hfix' := hfix
      simp only [Value.mapOptLifetimes, Value.shrBorrow.injEq] at hfix'
      have hF := hforget k hw hfix
      simp only [Value.openLft] at hiff hF ⊢
      simp only [Value.StrongEndable] at hse ⊢
      by_cases hd : (Value.shrBorrow α τ).HasDeadBorrow Ξ
      · rw [if_pos hd] at hse
        rw [if_pos (hiff.mpr hd)]
        exact hF hse
      · rw [if_neg hd] at hse
        rw [if_neg (fun h => hd (hiff.mp h))]
        exact ih k (Value.WellFormedRec.shrBorrow_iff.mp hw) (fun β hβ => (hfr β hβ).2)
          hfix'.2 hse
  | mutLoan α τ ih =>
      intro k hw hfr hfix hse
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      simp only [Value.mapOptLifetimes, Value.mutLoan.injEq] at hfix
      simp only [Value.StrongEndable] at hse
      simp only [Value.openLft, Value.StrongEndable]
      exact ih k (Value.WellFormedRec.mutLoan_iff.mp hw) (fun β hβ => (hfr β hβ).2) hfix.2 hse
  | shrLoan α τ ih =>
      intro k hw hfr hfix hse
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      simp only [Value.mapOptLifetimes, Value.shrLoan.injEq] at hfix
      simp only [Value.StrongEndable] at hse
      simp only [Value.openLft, Value.StrongEndable]
      exact ih k (Value.WellFormedRec.shrLoan_iff.mp hw) (fun β hβ => (hfr β hβ).2) hfix.2 hse
  | box τ ih =>
      intro k hw hfr hfix hse
      simp only [Value.lifetimes] at hfr
      simp only [Value.mapOptLifetimes, Value.box.injEq] at hfix
      simp only [Value.StrongEndable] at hse
      simp only [Value.openLft, Value.StrongEndable]
      exact ih k (Value.WellFormedRec.box_iff.mp hw) hfr hfix hse
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k hw hfr hfix hse
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      simp only [Value.mapOptLifetimes, Value.ifThenElse.injEq] at hfix
      have hw' := Value.WellFormedRec.ifThenElse_iff.mp hw
      simp only [Value.StrongEndable] at hse
      simp only [Value.openLft, Value.StrongEndable]
      exact ⟨ih₀ k hw'.2.1 (fun β hβ => (hfr β hβ).1) hfix.2.1 hse.1,
        ih₁ k hw'.2.2 (fun β hβ => (hfr β hβ).2) hfix.2.2 hse.2⟩
  | cons T n τs υs _ ihυ =>
      intro k hw hfr hfix hse
      simp only [Value.lifetimes] at hfr
      simp only [Value.mapOptLifetimes, Value.cons.injEq] at hfix
      have hw' := Value.WellFormedRec.cons_iff.mp hw
      simp only [Value.StrongEndable] at hse
      simp only [Value.openLft, Value.StrongEndable, List.mem_map]
      rintro _ ⟨υ, hυ, rfl⟩
      exact ihυ υ hυ k (hw'.2.2 υ hυ) (fresh_of_mem' hfr hυ)
        (List.fixed_of_map_eq hfix.2.2.2 υ hυ) (hse υ hυ)
  | adt T αs τs ih =>
      intro k hw hfr hfix hse
      have hiff := Value.hasDeadBorrow_openLft_iff hlive (Value.adt T αs τs) k hfr
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      have hfix' := hfix
      simp only [Value.mapOptLifetimes, Value.adt.injEq] at hfix'
      have hF := hforget k hw hfix
      simp only [Value.openLft] at hiff hF ⊢
      simp only [Value.StrongEndable] at hse ⊢
      by_cases hd : (Value.adt T αs τs).HasDeadBorrow Ξ
      · rw [if_pos hd] at hse
        rw [if_pos (hiff.mpr hd)]
        exact hF hse
      · rw [if_neg hd] at hse
        rw [if_neg (fun h => hd (hiff.mp h))]
        intro j hj
        have hj' : j < τs.length := by simpa using hj
        simp only [List.getElem_map]
        exact ih _ (List.getElem_mem hj') k
          ((Value.WellFormedRec.adt_iff.mp hw).2 _ (List.getElem_mem hj'))
          (fresh_of_mem (fun β hβ => (hfr β hβ).2) hj')
          (List.fixed_of_map_eq hfix'.2.2 _ (List.getElem_mem hj')) (hse j hj')
  | fnPtr n C τs τ ihs ih =>
      intro k hw hfr hfix hse
      have hiff := Value.hasDeadBorrow_openLft_iff hlive (Value.fnPtr n C τs τ) k hfr
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      simp only [Value.mapOptLifetimes, Value.fnPtr.injEq] at hfix
      have hw' := Value.WellFormedRec.fnPtr_iff.mp hw
      simp only [Value.openLft] at hiff ⊢
      simp only [Value.StrongEndable] at hse ⊢
      by_cases hd : (Value.fnPtr n C τs τ).HasDeadBorrow Ξ
      · rw [if_pos (hiff.mpr hd)]
        trivial
      · rw [if_neg hd] at hse
        rw [if_neg (fun h => hd (hiff.mp h))]
        refine ⟨?_, ih (k + 1) hw'.2 (fun β hβ => (hfr β hβ).2) hfix.2.2.2 hse.2⟩
        simp only [List.mem_map]
        rintro _ ⟨τ', hτ', rfl⟩
        exact ihs τ' hτ' (k + 1) (hw'.1 τ' hτ') (fresh_of_mem' (fun β hβ => (hfr β hβ).1.2) hτ')
          (List.fixed_of_map_eq hfix.2.2.1 τ' hτ') (hse.1 τ' hτ')
  | resBorrow α p β f ihp ihf =>
      intro k hw hfr hfix hse
      have hiff := Value.hasDeadBorrow_openLft_iff hlive (Value.resBorrow α p β f) k hfr
      have hfrmb : ∀ b ∈ βs, b ∉ (Value.mutBorrow β f p).lifetimes := fun b hb => by
        have h := hfr b hb
        simp only [Value.lifetimes, Finset.mem_union, not_or] at h ⊢
        exact ⟨⟨h.1.2, h.2⟩, h.1.1.2⟩
      have hiffmb := Value.hasDeadBorrow_openLft_iff hlive (Value.mutBorrow β f p) k hfrmb
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      have hfix' := hfix
      simp only [Value.mapOptLifetimes, Value.resBorrow.injEq] at hfix'
      have hw' := Value.WellFormedRec.resBorrow_iff.mp hw
      have hwmb : (Value.mutBorrow β f p).WellFormedRec D Δ :=
        Value.WellFormedRec.mutBorrow_iff.mpr ⟨hw'.1.symm, hw'.2.2, hw'.2.1⟩
      have hfixmb : (Value.mutBorrow β f p).mapOptLifetimes (Lifetime.killFree βs) =
          Value.mutBorrow β f p := by
        simp only [Value.mapOptLifetimes, hfix'.2.2.1, hfix'.2.2.2, hfix'.2.1]
      have hF := hforget k hw hfix
      have hFmb := hforget k hwmb hfixmb
      have hα := LftDead.openLft_iff hlive k (α := α) (fun b hb => (hfr b hb).1.1.1)
      simp only [Value.openLft] at hiff hiffmb hF hFmb ⊢
      simp only [Value.StrongEndable] at hse ⊢
      refine ⟨hle k hfix'.1 hfix'.2.2.1 hse.1, ?_⟩
      have hse2 := hse.2
      by_cases hdα : LftDead Ξ α
      · rw [if_pos hdα] at hse2
        rw [if_pos (hα.mpr hdα)]
        by_cases hd : (Value.mutBorrow β f p).HasDeadBorrow Ξ
        · rw [if_pos hd] at hse2
          rw [if_pos (hiffmb.mpr hd)]
          exact hFmb hse2
        · rw [if_neg hd] at hse2
          rw [if_neg (fun h => hd (hiffmb.mp h))]
          exact ⟨ihf k hw'.2.2 (fun b hb => (hfr b hb).2) hfix'.2.2.2 hse2.1,
            ihp k hw'.2.1 (fun b hb => (hfr b hb).1.1.2) hfix'.2.1 hse2.2⟩
      · rw [if_neg hdα] at hse2
        rw [if_neg (fun h => hdα (hα.mp h))]
        by_cases hd : (Value.resBorrow α p β f).HasDeadBorrow Ξ
        · rw [if_pos hd] at hse2
          rw [if_pos (hiff.mpr hd)]
          exact hF hse2
        · rw [if_neg hd] at hse2
          rw [if_neg (fun h => hd (hiff.mp h))]
          exact ⟨ihp k hw'.2.1 (fun b hb => (hfr b hb).1.1.2) hfix'.2.1 hse2.1,
            ihf k hw'.2.2 (fun b hb => (hfr b hb).2) hfix'.2.2.2 hse2.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro k hw hfr hfix hse
      have hfrmb : ∀ b ∈ βs, b ∉ (Value.mutBorrow α p c).lifetimes := fun b hb => by
        have h := hfr b hb
        simp only [Value.lifetimes, Finset.mem_union, not_or] at h ⊢
        exact ⟨⟨h.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩
      simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
      have hiffp := Value.hasDeadBorrow_openLft_iff hlive p k (fun b hb => (hfr b hb).1.1.1.2)
      have hfix' := hfix
      simp only [Value.mapOptLifetimes, Value.resLoan.injEq] at hfix'
      have hw' := Value.WellFormedRec.resLoan_iff.mp hw
      have hwmb : (Value.mutBorrow α p c).WellFormedRec D Δ :=
        Value.WellFormedRec.mutBorrow_iff.mpr ⟨hw'.1, hw'.2.2.1, hw'.2.2.2.1⟩
      have hfixmb : (Value.mutBorrow α p c).mapOptLifetimes (Lifetime.killFree βs) =
          Value.mutBorrow α p c := by
        simp only [Value.mapOptLifetimes, hfix'.1, hfix'.2.1, hfix'.2.2.1]
      have hFmb := hforget k hwmb hfixmb
      have hα := LftDead.openLft_iff hlive k (α := α) (fun b hb => (hfr b hb).1.1.1.1)
      simp only [Value.openLft] at hFmb ⊢
      simp only [Value.StrongEndable] at hse ⊢
      refine ⟨hle k hfix'.1 hfix'.2.2.2.1 hse.1, ?_⟩
      have hse2 := hse.2
      by_cases hdα : LftDead Ξ α
      · rw [if_pos hdα] at hse2
        rw [if_pos (hα.mpr hdα)]
        exact ⟨hFmb hse2.1,
          ihf k hw'.2.2.2.2 (fun b hb => (hfr b hb).2) hfix'.2.2.2.2 hse2.2⟩
      · rw [if_neg hdα] at hse2
        rw [if_neg (fun h => hdα (hα.mp h))]
        exact ⟨fun h => hse2.1 (hiffp.mp h),
          ihp k hw'.2.2.1 (fun b hb => (hfr b hb).1.1.1.2) hfix'.2.1 hse2.2.1,
          ihc k hw'.2.2.2.1 (fun b hb => (hfr b hb).1.1.2) hfix'.2.2.1 hse2.2.2.1,
          ihf k hw'.2.2.2.2 (fun b hb => (hfr b hb).2) hfix'.2.2.2.2 hse2.2.2.2⟩

/-- `Ξ ∪ {β⃗, ∅}` is weaker than any extension of `Ξ` at `β⃗`. -/
private theorem Ctx.Le.extend_nil (Ξ : LftCtx) (βs : List Lifetime) (C : List LftVarConstraint) :
    Ctx.Le (Ξ.extend βs []) (Ξ.extend βs C) := by
  have hlive : (Ξ.extendPre βs []).live = (Ξ.extendPre βs C).live := by
    ext x
    rw [LftCtx.mem_extendPre_live, LftCtx.mem_extendPre_live]
  have hc : (Ξ.extendPre βs []).constraints ⊆ (Ξ.extendPre βs C).constraints := by
    intro c hc
    rcases c with ⟨u, v⟩
    rcases LftCtx.mem_extendPre_constraints hc with h | ⟨⟨c₀, hc₀, -, -⟩, -, -⟩
    · exact Finset.mem_union_left _ h
    · simp at hc₀
  rw [LftCtx.extend_eq_killSet, LftCtx.extend_eq_killSet]
  refine Ctx.Le.killSet_of_sub hlive hc (fun x hx => ?_)
  obtain ⟨-, c, hcC, -⟩ := LftCtx.mem_extendKilled.mp hx
  simp at hcC

/-- The free part of `openK` fixes a lifetime none of whose free lifetimes is in
    `β⃗`. -/
private theorem LftVar.mapFree_killFree_of_fresh {βs : List Lifetime} {α : Option LftVar}
    (h : ∀ β ∈ βs, β ∉ LftVar.freeLifetimes α) :
    LftVar.mapFree (Lifetime.killFree βs) α = α := by
  rcases α with _ | ⟨x⟩ | b
  · rfl
  · have hx : x ∉ βs := fun hm => h x hm (by simp [LftVar.freeLifetimes, LftVar.toFree?])
    simp [LftVar.mapFree, Lifetime.killFree, hx, LftVar.ofOpt]
  · rfl

/-- The free part of `openK` fixes a type in which no lifetime of `β⃗` occurs,
    layout annotations included. -/
private theorem Value.mapOptLifetimes_killFree_of_fresh {βs : List Lifetime} (τ : Value) :
    (∀ β ∈ βs, β ∉ τ.allLifetimes) → τ.mapOptLifetimes (Lifetime.killFree βs) = τ := by
  have hlist : ∀ (τs : List Value),
      (∀ τ ∈ τs, (∀ β ∈ βs, β ∉ τ.allLifetimes) →
        τ.mapOptLifetimes (Lifetime.killFree βs) = τ) →
      (∀ β ∈ βs, β ∉ τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅) →
      τs.map (Value.mapOptLifetimes (Lifetime.killFree βs)) = τs := by
    intro τs ih h
    refine (List.map_congr_left (fun τ hτ => ?_)).trans (List.map_id τs)
    exact ih τ hτ (fun β hβ hm => h β hβ (Values.mem_foldl_allLifetimes hτ hm))
  induction τ using Value.induct with
  | lit l => intro _; simp only [Value.mapOptLifetimes]
  | var a => intro _; simp only [Value.mapOptLifetimes]
  | symbolic s l => intro _; simp only [Value.mapOptLifetimes]
  | tuple τs ih =>
      intro h
      simp only [Value.allLifetimes] at h
      simp only [Value.mapOptLifetimes, hlist τs ih h]
  | mutBorrow α p c ihp ihc =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union, not_or] at h
      simp only [Value.mapOptLifetimes,
        LftVar.mapFree_killFree_of_fresh (fun β hβ => (h β hβ).1.1),
        ihp (fun β hβ => (h β hβ).1.2), ihc (fun β hβ => (h β hβ).2)]
  | shrBorrow α τ ih =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union, not_or] at h
      simp only [Value.mapOptLifetimes,
        LftVar.mapFree_killFree_of_fresh (fun β hβ => (h β hβ).1), ih (fun β hβ => (h β hβ).2)]
  | mutLoan α τ ih =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union, not_or] at h
      simp only [Value.mapOptLifetimes,
        LftVar.mapFree_killFree_of_fresh (fun β hβ => (h β hβ).1), ih (fun β hβ => (h β hβ).2)]
  | shrLoan α τ ih =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union, not_or] at h
      simp only [Value.mapOptLifetimes,
        LftVar.mapFree_killFree_of_fresh (fun β hβ => (h β hβ).1), ih (fun β hβ => (h β hβ).2)]
  | resLoan α p c β f ihp ihc ihf =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union, not_or] at h
      simp only [Value.mapOptLifetimes,
        LftVar.mapFree_killFree_of_fresh (fun b hb => (h b hb).1.1.1.1),
        ihp (fun b hb => (h b hb).1.1.1.2), ihc (fun b hb => (h b hb).1.1.2),
        LftVar.mapFree_killFree_of_fresh (fun b hb => (h b hb).1.2),
        ihf (fun b hb => (h b hb).2)]
  | resBorrow α p β f ihp ihf =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union, not_or] at h
      simp only [Value.mapOptLifetimes,
        LftVar.mapFree_killFree_of_fresh (fun b hb => (h b hb).1.1.1),
        ihp (fun b hb => (h b hb).1.1.2),
        LftVar.mapFree_killFree_of_fresh (fun b hb => (h b hb).1.2),
        ihf (fun b hb => (h b hb).2)]
  | box τ ih =>
      intro h
      simp only [Value.allLifetimes] at h
      simp only [Value.mapOptLifetimes, ih h]
  | bot τ ih =>
      intro h
      simp only [Value.allLifetimes] at h
      simp only [Value.mapOptLifetimes, ih h]
  | adt T αs τs ih =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union, not_or] at h
      have hαs : αs.map (LftVar.mapFree (Lifetime.killFree βs)) = αs := by
        refine (List.map_congr_left (fun α hα => ?_)).trans (List.map_id αs)
        refine LftVar.mapFree_killFree_of_fresh (fun β hβ hm => (h β hβ).1 ?_)
        simp only [List.mem_toFinset, List.mem_flatMap]
        exact ⟨α, hα, by simpa [LftVar.freeLifetimes] using hm⟩
      simp only [Value.mapOptLifetimes, hαs, hlist τs ih (fun β hβ => (h β hβ).2)]
  | cons T n τs υs ihτ ihυ =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union, not_or] at h
      simp only [Value.mapOptLifetimes, hlist τs ihτ (fun β hβ => (h β hβ).1),
        hlist υs ihυ (fun β hβ => (h β hβ).2)]
  | fnPtr n C τs τ ihs ih =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union, not_or] at h
      have hC : LftVarConstraint.mapFree (Lifetime.killFree βs) C = C := by
        refine (List.map_congr_left (fun c hc => ?_)).trans (List.map_id C)
        rw [LftVar.mapFree_killFree_of_fresh (fun β hβ hm => (h β hβ).1.1
            (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inl hm⟩)),
          LftVar.mapFree_killFree_of_fresh (fun β hβ hm => (h β hβ).1.1
            (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inr hm⟩))]
        rfl
      simp only [Value.mapOptLifetimes, hC, hlist τs ihs (fun β hβ => (h β hβ).1.2),
        ih (fun β hβ => (h β hβ).2)]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union, not_or] at h
      simp only [Value.mapOptLifetimes, ih₀ (fun β hβ => (h β hβ).1),
        ih₁ (fun β hβ => (h β hβ).2)]

/-- The hypotheses on the compared type of `Value.endLifetimes_strongEnd`: the
    recursive well-formedness, closedness, and a bound `N` on its size, for the
    recursion on the opened components of function pointers. Proof-only. -/
private def EndGood (D : DeclCtx) (Δ : TyVarCtx) (N : Nat) (τ : Value) : Prop :=
  τ.WellFormedRec D Δ ∧ τ.LC [] ∧ τ.nodes ≤ N

private theorem Values.nodes_mem_le {τs : List Value} {τ : Value} (h : τ ∈ τs) :
    τ.nodes ≤ Values.nodes τs := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  exact Values.nodes_getElem_le τs i hi

private theorem EndGood.tuple {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {τs : List Value}
    (h : EndGood D Δ N (.tuple τs)) : ∀ τ ∈ τs, EndGood D Δ N τ := by
  obtain ⟨hw, hlc, hN⟩ := h
  simp only [Value.WellFormedRec.tuple_iff] at hw
  simp only [Value.LC, Values.LC_iff] at hlc
  simp only [Value.nodes] at hN
  exact fun τ hτ => ⟨hw τ hτ, hlc τ hτ, by have := Values.nodes_mem_le hτ; omega⟩

private theorem EndGood.box {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {τ : Value}
    (h : EndGood D Δ N (.box τ)) : EndGood D Δ N τ := by
  obtain ⟨hw, hlc, hN⟩ := h
  simp only [Value.nodes] at hN
  exact ⟨Value.WellFormedRec.box_iff.mp hw, hlc, by omega⟩

private theorem EndGood.shrBorrow {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {α : Option LftVar}
    {τ : Value} (h : EndGood D Δ N (.shrBorrow α τ)) : EndGood D Δ N τ := by
  obtain ⟨hw, hlc, hN⟩ := h
  simp only [Value.nodes] at hN
  exact ⟨Value.WellFormedRec.shrBorrow_iff.mp hw, hlc.2, by omega⟩

private theorem EndGood.mutLoan {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {α : Option LftVar}
    {τ : Value} (h : EndGood D Δ N (.mutLoan α τ)) : EndGood D Δ N τ := by
  obtain ⟨hw, hlc, hN⟩ := h
  simp only [Value.nodes] at hN
  exact ⟨Value.WellFormedRec.mutLoan_iff.mp hw, hlc.2, by omega⟩

private theorem EndGood.shrLoan {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {α : Option LftVar}
    {τ : Value} (h : EndGood D Δ N (.shrLoan α τ)) : EndGood D Δ N τ := by
  obtain ⟨hw, hlc, hN⟩ := h
  simp only [Value.nodes] at hN
  exact ⟨Value.WellFormedRec.shrLoan_iff.mp hw, hlc.2, by omega⟩

private theorem EndGood.mutBorrow {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {α : Option LftVar}
    {p c : Value} (h : EndGood D Δ N (.mutBorrow α p c)) :
    Compat D p c ∧ EndGood D Δ N p ∧ EndGood D Δ N c := by
  obtain ⟨hw, hlc, hN⟩ := h
  have hw' := Value.WellFormedRec.mutBorrow_iff.mp hw
  simp only [Value.nodes] at hN
  exact ⟨hw'.1, ⟨hw'.2.1, hlc.2.1, by omega⟩, ⟨hw'.2.2, hlc.2.2, by omega⟩⟩

private theorem EndGood.resBorrow {D : DeclCtx} {Δ : TyVarCtx} {N : Nat}
    {α β : Option LftVar} {p f : Value} (h : EndGood D Δ N (.resBorrow α p β f)) :
    Compat D p f ∧ EndGood D Δ N p ∧ EndGood D Δ N f := by
  obtain ⟨hw, hlc, hN⟩ := h
  have hw' := Value.WellFormedRec.resBorrow_iff.mp hw
  simp only [Value.nodes] at hN
  exact ⟨hw'.1, ⟨hw'.2.1, hlc.2.1, by omega⟩, ⟨hw'.2.2, hlc.2.2.2, by omega⟩⟩

private theorem EndGood.resLoan {D : DeclCtx} {Δ : TyVarCtx} {N : Nat}
    {α β : Option LftVar} {p c f : Value} (h : EndGood D Δ N (.resLoan α p c β f)) :
    Compat D p c ∧ Compat D p f ∧ EndGood D Δ N p ∧ EndGood D Δ N c ∧ EndGood D Δ N f := by
  obtain ⟨hw, hlc, hN⟩ := h
  have hw' := Value.WellFormedRec.resLoan_iff.mp hw
  simp only [Value.nodes] at hN
  exact ⟨hw'.1, hw'.2.1, ⟨hw'.2.2.1, hlc.2.1, by omega⟩, ⟨hw'.2.2.2.1, hlc.2.2.1, by omega⟩,
    ⟨hw'.2.2.2.2, hlc.2.2.2.2, by omega⟩⟩

private theorem EndGood.ifThenElse {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {s : SymbolId}
    {τ₀ τ₁ : Value} (h : EndGood D Δ N (.ifThenElse s τ₀ τ₁)) :
    Compat D τ₀ τ₁ ∧ EndGood D Δ N τ₀ ∧ EndGood D Δ N τ₁ := by
  obtain ⟨hw, hlc, hN⟩ := h
  have hw' := Value.WellFormedRec.ifThenElse_iff.mp hw
  simp only [Value.nodes] at hN
  exact ⟨hw'.1, ⟨hw'.2.1, hlc.1, by omega⟩, ⟨hw'.2.2, hlc.2, by omega⟩⟩

private theorem EndGood.adt {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {T : String}
    {αs : List (Option LftVar)} {τs : List Value} (h : EndGood D Δ N (.adt T αs τs)) :
    (∃ T_d, D.HasTypeDecl T T_d ∧ T_d.lifetimes.length = αs.length ∧
      T_d.typeVars.length = τs.length) ∧ ∀ τ ∈ τs, EndGood D Δ N τ := by
  obtain ⟨hw, hlc, hN⟩ := h
  have hw' := Value.WellFormedRec.adt_iff.mp hw
  simp only [Value.LC, Values.LC_iff] at hlc
  simp only [Value.nodes] at hN
  exact ⟨hw'.1, fun τ hτ => ⟨hw'.2 τ hτ, hlc.2 τ hτ,
    by have := Values.nodes_mem_le hτ; omega⟩⟩

private theorem EndGood.cons {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {T : String} {n : Nat}
    {τs υs : List Value} (h : EndGood D Δ N (.cons T n τs υs)) :
    ∀ υ ∈ υs, EndGood D Δ N υ := by
  obtain ⟨hw, hlc, hN⟩ := h
  have hw' := (Value.WellFormedRec.cons_iff.mp hw).2.2
  simp only [Value.LC, Values.LC_iff] at hlc
  simp only [Value.nodes] at hN
  exact fun υ hυ => ⟨hw' υ hυ, hlc.2 υ hυ, by have := Values.nodes_mem_le hυ; omega⟩

/-- The activated reserved borrow is as large as the reserved borrow. -/
private theorem EndGood.resBorrow_activate {D : DeclCtx} {Δ : TyVarCtx} {N : Nat}
    {α β : Option LftVar} {p f : Value} (h : EndGood D Δ N (.resBorrow α p β f)) :
    EndGood D Δ N (.mutBorrow β f p) := by
  obtain ⟨hw, hlc, hN⟩ := h
  have hw' := Value.WellFormedRec.resBorrow_iff.mp hw
  simp only [Value.nodes] at hN
  refine ⟨Value.WellFormedRec.mutBorrow_iff.mpr ⟨hw'.1.symm, hw'.2.2, hw'.2.1⟩,
    ⟨hlc.2.2.1, hlc.2.2.2, hlc.2.1⟩, ?_⟩
  simp only [Value.nodes]
  omega

private theorem EndGood.resLoan_activate {D : DeclCtx} {Δ : TyVarCtx} {N : Nat}
    {α β : Option LftVar} {p c f : Value} (h : EndGood D Δ N (.resLoan α p c β f)) :
    EndGood D Δ N (.mutLoan β f) := by
  obtain ⟨hw, hlc, hN⟩ := h
  have hw' := Value.WellFormedRec.resLoan_iff.mp hw
  simp only [Value.nodes] at hN
  refine ⟨Value.WellFormedRec.mutLoan_iff.mpr hw'.2.2.2.2, ⟨hlc.2.2.2.1, hlc.2.2.2.2⟩, ?_⟩
  simp only [Value.nodes]
  omega

private theorem Value.endLifetimes_strongEnd {D : DeclCtx}
    (hD : D.WellFormed) {Δ : TyVarCtx} (N : Nat) :
    ∀ {Ξ : LftCtx} {τ τ_e τ_s : Value},
    τ.EndLifetimes D Ξ τ_e → τ.StrongEndLifetimes D Ξ τ_s → ∀ (polarity : EndPol),
    EndGood D Δ N τ → τ.StrongEndable D Δ Ξ → NegClean Ξ polarity τ →
    EndingSubtype D Δ polarity Ξ τ_e τ_s := by
  induction N using Nat.strong_induction_on with
  | _ N IHN =>
  intro Ξ τ τ_e τ_s hend hstrong polarity hvalueWf hendable hneg
  induction hstrong generalizing τ_e polarity with
  | symbolic he he' =>
      subst he; subst he'
      rw [hend.symbolic_inv]
      cases polarity with
      | positive => exact .refl rfl
      | negative => exact .refl rfl
  | ifThenElse he he' hs₀ hs₁ ih₀ ih₁ =>
      subst he; subst he'
      obtain ⟨e₀, e₁, ho, he₀, he₁⟩ := hend.ifThenElse_inv
      rw [ho]
      have hw := EndGood.ifThenElse hvalueWf
      simp only [Value.StrongEndable] at hendable
      have hn₀ := hneg.mono fun h => Value.hasDeadBorrow_ifThenElse.mpr (.inl h)
      have hn₁ := hneg.mono fun h => Value.hasDeadBorrow_ifThenElse.mpr (.inr h)
      cases polarity with
      | positive =>
          exact .ifThenElse rfl rfl
            (ih₀ he₀ .positive hw.2.1 hendable.1 hn₀) (ih₁ he₁ .positive hw.2.2 hendable.2 hn₁)
      | negative =>
          exact .ifThenElse rfl rfl
            (ih₀ he₀ .negative hw.2.1 hendable.1 hn₀) (ih₁ he₁ .negative hw.2.2 hendable.2 hn₁)
  | resLoanLive hτ hτs hlive hstrongp hstrongc hstrongf ihp ihc ihf =>
      subst hτ; subst hτs
      obtain ⟨ep, ec, ef, ho, hp, hc, hf⟩ := hend.resLoan_inv
      have hw := EndGood.resLoan hvalueWf
      simp only [Value.StrongEndable, if_neg hlive] at hendable
      have hβ : ¬ LftDead _ _ :=
        (fun hd => hlive (hd.leDead hendable.1))
      have hnc := hneg.mono fun h =>
        (Value.hasDeadBorrow_resLoan_live hlive).mpr (.inr (.inl h))
      have hnf := hneg.mono fun h =>
        (Value.hasDeadBorrow_resLoan_live hlive).mpr (.inr (.inr h))
      rw [ho, endLifetime, if_neg hlive, endLifetime, if_neg hβ]
      cases polarity with
      | positive =>
          exact .resLoan rfl rfl (.refl rfl) (.refl rfl)
            (ihp hp .negative hw.2.2.1 hendable.2.2.1 (.of_clean hendable.2.1))
            (Subtype.of_empty_alpha (ihc hc .positive hw.2.2.2.1 hendable.2.2.2.1 hnc))
            (ihf hf .positive hw.2.2.2.2 hendable.2.2.2.2 hnf)
      | negative =>
          exact .resLoan rfl rfl (.refl rfl) (.refl rfl)
            (ihp hp .positive hw.2.2.1 hendable.2.2.1 (.of_clean hendable.2.1))
            (Subtype.of_empty_alpha (ihc hc .negative hw.2.2.2.1 hendable.2.2.2.1 hnc))
            (ihf hf .negative hw.2.2.2.2 hendable.2.2.2.2 hnf)
  | resBorrowLive hτ hτs hlive hclean hstrongp hstrongf ihp ihf =>
      subst hτ; subst hτs
      obtain ⟨ep, ef, ho, hp, hf⟩ := hend.resBorrow_inv
      have hw := EndGood.resBorrow hvalueWf
      simp only [Value.StrongEndable, if_neg hlive, if_neg hclean] at hendable
      have hβ : ¬ LftDead _ _ :=
        (fun hd => hlive (hd.leDead hendable.1))
      have hnp : ¬ _ := fun h => hclean (Value.hasDeadBorrow_resBorrow.mpr (.inr (.inl h)))
      have hnf : ¬ _ := fun h => hclean (Value.hasDeadBorrow_resBorrow.mpr (.inr (.inr h)))
      rw [ho, endLifetime, if_neg hlive, endLifetime, if_neg hβ]
      cases polarity with
      | positive =>
          exact .resBorrow rfl rfl (.refl rfl) (.refl rfl)
            (Subtype.of_empty_alpha (ihp hp .positive hw.2.1 hendable.2.1 (.of_clean hnp)))
            (ihf hf .negative hw.2.2 hendable.2.2 (.of_clean hnf))
      | negative =>
          exact .resBorrow rfl rfl (.refl rfl) (.refl rfl)
            (Subtype.of_empty_alpha (ihp hp .negative hw.2.1 hendable.2.1 (.of_clean hnp)))
            (ihf hf .positive hw.2.2 hendable.2.2 (.of_clean hnf))
  | resLoanActivate hτ hd hs ih =>
      rename_i τ_p τ_c τ_f α β
      subst hτ
      obtain ⟨ep, ec, ef, ho, hp, hc, hf⟩ := hend.resLoan_inv
      have hα : endLifetime Ξ α = none := by simp [endLifetime, hd]
      rw [ho, hα]
      have hw := EndGood.resLoan hvalueWf
      simp only [Value.StrongEndable, if_pos hd] at hendable
      have heml := Value.EndLifetimes.mutLoan_normalize (α := β) hf
      have hwml : EndGood D Δ N (Value.mutLoan β τ_f) := EndGood.resLoan_activate hvalueWf
      have hn : NegClean _ polarity (Value.mutLoan β τ_f) := hneg.mono fun h =>
        (Value.hasDeadBorrow_resLoan_dead hd).mpr (Value.hasDeadBorrow_mutLoan.mp h)
      have hmlEndable : (Value.mutLoan β τ_f).StrongEndable D Δ Ξ := by
        simpa only [Value.StrongEndable] using hendable.2.2
      have hpc := hw.1.endLifetimesRec hD hw.2.2.1.1 hp hc
      have hcf := (hw.1.symm.trans hw.2.1).endLifetimesRec hD hw.2.2.2.1.1 hc hf
      cases polarity with
      | positive =>
          have hemb : Value.EndLifetimes D Ξ
              (.mutBorrow α τ_p τ_c) (.mutBorrow none ep ec) := by
            simpa only [hα] using Value.EndLifetimes.mutBorrow_normalize (α := α) hp hc
          have hlv := hvalueWf.2.1
          have hfg := hendable.2.1.endLifetimesCtxRec hD (EndCtx.refl Ξ)
            (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1.1, hw.2.2.2.1.1⟩) hemb
          exact .transRule (.resLoanActivate rfl rfl .empty hcf hfg)
            (ih heml .positive hwml hmlEndable hn)
      | negative =>
          exact .transRule (ih heml .negative hwml hmlEndable hn)
            (.resLoanDeadRight rfl rfl .empty hpc hcf)
  | resBorrowActivate hτ hd hs ih =>
      rename_i τ_p τ_f α β
      subst hτ
      obtain ⟨ep, ef, ho, hp, hf⟩ := hend.resBorrow_inv
      have hα : endLifetime Ξ α = none := by simp [endLifetime, hd]
      rw [ho, hα]
      have hw := EndGood.resBorrow hvalueWf
      have hemb := Value.EndLifetimes.mutBorrow_normalize (α := β) hf hp
      have hwmb : EndGood D Δ N (Value.mutBorrow β τ_f τ_p) := EndGood.resBorrow_activate hvalueWf
      simp only [Value.StrongEndable, if_pos hd] at hendable
      have hmbEndable : (Value.mutBorrow β τ_f τ_p).StrongEndable D Δ Ξ := by
        simpa only [Value.StrongEndable] using hendable.2
      have hn : NegClean _ polarity (Value.mutBorrow β τ_f τ_p) := hneg.mono fun h => by
        rcases Value.hasDeadBorrow_mutBorrow.mp h with h | h | h
        · exact Value.hasDeadBorrow_resBorrow.mpr (.inl h)
        · exact Value.hasDeadBorrow_resBorrow.mpr (.inr (.inr h))
        · exact Value.hasDeadBorrow_resBorrow.mpr (.inr (.inl h))
      cases polarity with
      | positive =>
          exact .transRule (.resBorrowActivate rfl rfl .empty)
            (ih hemb .positive hwmb hmbEndable hn)
      | negative =>
          exact .transRule (ih hemb .negative hwmb hmbEndable hn)
            (.resBorrowRight rfl rfl)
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
      have hn : ∀ i (hi : i < τs.length), NegClean Ξ polarity τs[i] :=
        fun i hi => hneg.mono fun h => Value.hasDeadBorrow_tuple.mpr ⟨i, hi, h⟩
      replace hvalueWf := EndGood.tuple hvalueWf
      simp only [Value.StrongEndable] at hendable
      cases hend with
      | tuple hsource hout hlenEnd hends =>
        injection hsource
        subst_vars
        cases polarity
        · exact .tuple rfl rfl
            (hlenEnd.symm.trans hlenStrong)
            (fun i hi =>
              ih i (by grind) (hends i (by grind)) .positive
                (hvalueWf _ (List.getElem_mem (by omega)))
                (hendable _ (List.getElem_mem (by omega))) (hn i (by omega)))
        · exact .tuple rfl rfl
            (hlenStrong.symm.trans hlenEnd)
            (fun i hi =>
              ih i (by grind) (hends i (by grind)) .negative
                (hvalueWf _ (List.getElem_mem (by omega)))
                (hendable _ (List.getElem_mem (by omega))) (hn i (by omega)))
      | _ => simp only [reduceCtorEq] at *
  | box hτ hτs hstrong ih =>
      subst hτ
      subst hτs
      have hn := hneg.mono fun h => Value.hasDeadBorrow_box.mpr h
      replace hvalueWf := EndGood.box hvalueWf
      simp only [Value.StrongEndable] at hendable
      cases hend with
      | box hsource hout hended =>
        injection hsource
        subst_vars
        cases polarity
        · exact .box rfl rfl (ih hended .positive hvalueWf hendable hn)
        · exact .box rfl rfl (ih hended .negative hvalueWf hendable hn)
      | _ => simp only [reduceCtorEq] at *
  | mutBorrowDead hτ hτs hdead hcompat =>
      subst hτ
      subst hτs
      simp only [Value.StrongEndable, if_pos hdead] at hendable
      cases polarity with
      | positive =>
          exact Value.endLifetimes_below_bot hD hendable hvalueWf.1 hend hcompat
            hvalueWf.2.1.toLCv
      | negative => exact (hneg rfl hdead).elim
  | mutBorrowLive hτ hτs hclean hstrongp hstrongc ihp ihc =>
      rename_i τ_p τ_c τ'_p τ'_c α
      subst hτ
      subst hτs
      replace hvalueWf := EndGood.mutBorrow hvalueWf
      simp only [Value.StrongEndable, if_neg hclean] at hendable
      have hnα : ¬ LftDead Ξ α := fun h =>
        hclean (Value.hasDeadBorrow_mutBorrow.mpr (.inl h))
      have hnp : ¬ _ := fun h => hclean (Value.hasDeadBorrow_mutBorrow.mpr (.inr (.inl h)))
      have hnc : ¬ _ := fun h => hclean (Value.hasDeadBorrow_mutBorrow.mpr (.inr (.inr h)))
      obtain ⟨τ_ep, τ_ec, hout, hp, hc⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Ξ α = α := by
        simp [endLifetime, hnα]
      rw [hα]
      cases polarity
      · exact .mutBorrow rfl rfl (LftLe.refl rfl)
          (ihp hp .negative hvalueWf.2.1 hendable.1 (.of_clean hnp))
          (Subtype.of_empty_alpha (ihc hc .positive hvalueWf.2.2 hendable.2 (.of_clean hnc)))
      · exact .mutBorrow rfl rfl (LftLe.refl rfl)
          (ihp hp .positive hvalueWf.2.1 hendable.1 (.of_clean hnp))
          (Subtype.of_empty_alpha (ihc hc .negative hvalueWf.2.2 hendable.2 (.of_clean hnc)))
  | shrBorrowDead hτ hτs hdead hcompat =>
      subst hτ
      subst hτs
      simp only [Value.StrongEndable, if_pos hdead] at hendable
      cases polarity with
      | positive =>
          exact Value.endLifetimes_below_bot hD hendable hvalueWf.1 hend hcompat
            hvalueWf.2.1.toLCv
      | negative => exact (hneg rfl hdead).elim
  | shrBorrowLive hτ hτs hclean hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      replace hvalueWf := EndGood.shrBorrow hvalueWf
      simp only [Value.StrongEndable, if_neg hclean] at hendable
      have hnα : ¬ LftDead Ξ α := fun h =>
        hclean (Value.hasDeadBorrow_shrBorrow.mpr (.inl h))
      have hn : ¬ _ := fun h => hclean (Value.hasDeadBorrow_shrBorrow.mpr (.inr h))
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Ξ α = α := by
        simp [endLifetime, hnα]
      rw [hα]
      /- The pointees are compared with shared subtyping: the regular
         comparison of the inner type gives it by `Subtype.toShared`. -/
      have hwe : τ_ei.WellFormedRec D Δ := (hi.wellFormedRec_compat hD).1.mp hvalueWf.1
      have hws : τ'.WellFormedRec D Δ :=
        ((hstrong.wellFormedRec_compat hD hvalueWf.1).1).mp hvalueWf.1
      cases polarity
      · exact .shrBorrow rfl rfl (LftLe.refl rfl)
          ((ih hi .positive hvalueWf hendable (.of_clean hn)).toSharedRec hD hwe)
      · exact .shrBorrow rfl rfl (LftLe.refl rfl)
          ((ih hi .negative hvalueWf hendable (.of_clean hn)).toSharedRec hD hws)
  | mutLoanDead hτ hτs hdead hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      have hn := hneg.mono fun h => Value.hasDeadBorrow_mutLoan.mpr h
      replace hvalueWf := EndGood.mutLoan hvalueWf
      simp only [Value.StrongEndable] at hendable
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Ξ α = none := by
        simp [endLifetime, hdead]
      rw [hα]
      cases polarity
      · exact .mutLoanDeadLeft rfl rfl LftDead.empty
          (ih hi .positive hvalueWf hendable hn)
      · exact .mutLoanSame rfl rfl
          (ih hi .negative hvalueWf hendable hn)
  | mutLoanLive hτ hτs hlive hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      have hn := hneg.mono fun h => Value.hasDeadBorrow_mutLoan.mpr h
      replace hvalueWf := EndGood.mutLoan hvalueWf
      simp only [Value.StrongEndable] at hendable
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Ξ α = α := by
        simp [endLifetime, hlive]
      rw [hα]
      cases polarity
      · exact .mutLoan rfl rfl (LftLe.refl rfl)
          (ih hi .positive hvalueWf hendable hn)
      · exact .mutLoan rfl rfl (LftLe.refl rfl)
          (ih hi .negative hvalueWf hendable hn)
  | shrLoanDead hτ hτs hdead hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      have hn := hneg.mono fun h => Value.hasDeadBorrow_shrLoan.mpr h
      replace hvalueWf := EndGood.shrLoan hvalueWf
      simp only [Value.StrongEndable] at hendable
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Ξ α = none := by
        simp [endLifetime, hdead]
      rw [hα]
      cases polarity
      · exact .shrLoanDeadLeft rfl rfl LftDead.empty
          (ih hi .positive hvalueWf hendable hn)
      · exact .shrLoanRight rfl rfl
          (Subtype.of_empty_alpha (ih hi .negative hvalueWf hendable hn))
  | shrLoanLive hτ hτs hlive hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      have hn := hneg.mono fun h => Value.hasDeadBorrow_shrLoan.mpr h
      replace hvalueWf := EndGood.shrLoan hvalueWf
      simp only [Value.StrongEndable] at hendable
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Ξ α = α := by
        simp [endLifetime, hlive]
      rw [hα]
      cases polarity
      · exact .shrLoan rfl rfl (LftLe.refl rfl)
          (Subtype.of_empty_alpha (ih hi .positive hvalueWf hendable hn))
      · exact .shrLoan rfl rfl (LftLe.refl rfl)
          (Subtype.of_empty_alpha (ih hi .negative hvalueWf hendable hn))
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
  | fnPtrDead hτ hτs hdead hcompat =>
      subst hτ
      subst hτs
      cases polarity with
      | positive =>
          exact Value.endLifetimes_below_bot hD (.fnPtr rfl) hvalueWf.1 hend hcompat
            hvalueWf.2.1.toLCv
      | negative => exact (hneg rfl hdead).elim
  | @fnPtrLive τ τ' τ₀ τ'₀ n C τs τs' hτ hτ' hclean hlen hstrongs hstrong₀ _ _ =>
      subst hτ hτ'
      obtain ⟨τe, τe₀, hout, hlenE, hendsE, hendE₀⟩ := Value.EndLifetimes.fnPtr_inv hend
      subst hout
      obtain ⟨hw, hlc, hN⟩ := hvalueWf
      have hw' := Value.WellFormedRec.fnPtr_iff.mp hw
      simp only [Value.LC, Values.LC_iff] at hlc
      simp only [Value.nodes] at hN
      simp only [Value.StrongEndable, if_neg hclean] at hendable
      /- One opened component: its ending and strong ending are compared by the
         induction on the size, in `Ξ ∪ {β⃗, ∅}`, then in the context of the
         function-pointer premise. -/
      have hrec : ∀ (βs : List Lifetime), βs.length = n → (∀ β ∈ βs, β ∉ Ξ.live) →
          ∀ (pol : EndPol) {c e s : Value}, c.nodes < N → c.LC [n] →
          c.WellFormedRec D Δ → c.StrongEndable D Δ Ξ → ¬ c.HasDeadBorrow Ξ →
          (∀ β ∈ βs, β ∉ c.lifetimes) → c.mapOptLifetimes (Lifetime.killFree βs) = c →
          c.EndLifetimes D Ξ e → c.StrongEndLifetimes D Ξ s →
          EndingSubtype D Δ pol
            (Ξ.extend βs (LftVarConstraint.openBody (βs.map some) (endConstraints Ξ C)))
            (e.openBody (βs.map some)) (s.openBody (βs.map some)) := by
        intro βs hβn hβΞ pol c e s hcN hclc hcw hcse hcclean hcfr hcfix hce hcs
        have hlive' := LftCtx.extend_nil_live Ξ βs
        have hend' := hce.openLft hD hlive' hcw hcfr 0
        have hstrong' := hcs.openLft hD hlive' hcw hcfr 0
        have hgood : EndGood D Δ c.nodes (c.openLft 0 (βs.map some)) :=
          ⟨(Value.WellFormedRec.openLft_iff hD _ c 0).mpr hcw,
            Value.LC_openBody (by rw [List.length_map]; exact hβn) hclc,
            by rw [Value.nodes_openLft]⟩
        have hse' := Value.StrongEndable.openLft hD hβΞ c 0 hcw hcfr hcfix hcse
        have hneg' : NegClean (Ξ.extend βs []) pol (c.openLft 0 (βs.map some)) :=
          .of_clean (fun h => hcclean ((Value.hasDeadBorrow_openLft_iff hlive' c 0 hcfr).mp h))
        have hr := IHN c.nodes hcN hend' hstrong' pol hgood hse' hneg'
        have hle := Ctx.Le.extend_nil Ξ βs
          (LftVarConstraint.openBody (βs.map some) (endConstraints Ξ C))
        cases pol with
        | positive => exact Subtype.mono hle hr
        | negative => exact Subtype.mono hle hr
      have hCe : ∀ c ∈ endConstraints Ξ C, LftVar.LC [n] c.shorter ∧ LftVar.LC [n] c.longer :=
        endConstraints_LC hlc.1
      have hτsnodes : ∀ k (hk : k < τs.length), τs[k].nodes < N := fun k hk => by
        have := Values.nodes_getElem_le τs k hk
        omega
      have hτ₀nodes : τ₀.nodes < N := by omega
      have hcleans : ∀ k (hk : k < τs.length), ¬ τs[k].HasDeadBorrow Ξ := fun k hk h =>
        hclean (Value.hasDeadBorrow_fnPtr.mpr (.inl ⟨k, hk, h⟩))
      have hclean₀ : ¬ τ₀.HasDeadBorrow Ξ := fun h =>
        hclean (Value.hasDeadBorrow_fnPtr.mpr (.inr (.inl h)))
      /- The cofinite set: the live lifetimes of `Ξ`, and the lifetimes of the
         function pointer, layout annotations included. -/
      let L : Finset Lifetime := Ξ.live ∪ (Value.fnPtr n C τs τ₀).lifetimes ∪
        (Value.fnPtr n C τs τ₀).allLifetimes
      have hfresh : ∀ βs : List Lifetime, (∀ β ∈ βs, β ∉ L) →
          (∀ β ∈ βs, β ∉ Ξ.live) ∧
          (∀ k (hk : k < τs.length), ∀ β ∈ βs, β ∉ τs[k].lifetimes) ∧
          (∀ β ∈ βs, β ∉ τ₀.lifetimes) ∧
          (∀ k (hk : k < τs.length), τs[k].mapOptLifetimes (Lifetime.killFree βs) = τs[k]) ∧
          τ₀.mapOptLifetimes (Lifetime.killFree βs) = τ₀ := by
        intro βs hβL
        have hfix := Value.mapOptLifetimes_killFree_of_fresh (Value.fnPtr n C τs τ₀)
          (fun β hβ hm => hβL β hβ (Finset.mem_union_right _ hm))
        have hfr : ∀ β ∈ βs, β ∉ (Value.fnPtr n C τs τ₀).lifetimes := fun β hβ hm =>
          hβL β hβ (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
        simp only [Value.lifetimes, Finset.mem_union, not_or] at hfr
        simp only [Value.mapOptLifetimes, Value.fnPtr.injEq] at hfix
        exact ⟨fun β hβ hm => hβL β hβ (Finset.mem_union_left _ (Finset.mem_union_left _ hm)),
          fun k hk => fresh_of_mem (fun β hβ => (hfr β hβ).1.2) hk,
          fun β hβ => (hfr β hβ).2,
          fun k hk => List.fixed_of_map_eq hfix.2.2.1 _ (List.getElem_mem hk),
          hfix.2.2.2⟩
      have harg : ∀ (pol : EndPol) βs, βs.length = n → (∀ β ∈ βs, β ∉ L) →
          ∀ k (hk : k < τs.length),
            EndingSubtype D Δ pol
              (Ξ.extend βs (LftVarConstraint.openBody (βs.map some) (endConstraints Ξ C)))
              ((τe[k]'(by omega)).openBody (βs.map some))
              ((τs'[k]'(by omega)).openBody (βs.map some)) := by
        intro pol βs hβn hβL k hk
        obtain ⟨hβΞ, hfrs, -, hfixs, -⟩ := hfresh βs hβL
        exact hrec βs hβn hβΞ pol (hτsnodes k hk) (hlc.2.1 _ (List.getElem_mem hk))
          (hw'.1 _ (List.getElem_mem hk)) (hendable.1 _ (List.getElem_mem hk)) (hcleans k hk)
          (hfrs k hk) (hfixs k hk) (hendsE k hk) (hstrongs k hk)
      have hret : ∀ (pol : EndPol) βs, βs.length = n → (∀ β ∈ βs, β ∉ L) →
          EndingSubtype D Δ pol
            (Ξ.extend βs (LftVarConstraint.openBody (βs.map some) (endConstraints Ξ C)))
            (τe₀.openBody (βs.map some)) (τ'₀.openBody (βs.map some)) := by
        intro pol βs hβn hβL
        obtain ⟨hβΞ, -, hfr₀, -, hfix₀⟩ := hfresh βs hβL
        exact hrec βs hβn hβΞ pol hτ₀nodes hlc.2.2 hw'.2 hendable.2 hclean₀ hfr₀ hfix₀
          hendE₀ hstrong₀
      cases polarity with
      | positive =>
          refine .fnPtr rfl rfl (by omega) L
            (fun βs hβn _ _ => Ξ.extend_satisfiesList_openBody hCe hβn)
            (fun βs hβn _ hβL k hk => harg .negative βs hβn hβL k (by omega))
            (fun βs hβn _ hβL => hret .positive βs hβn hβL)
      | negative =>
          refine .fnPtr rfl rfl (by omega) L
            (fun βs hβn _ _ => Ξ.extend_satisfiesList_openBody hCe hβn)
            (fun βs hβn _ hβL k hk => harg .positive βs hβn hβL k (by omega))
            (fun βs hβn _ hβL => hret .negative βs hβn hβL)
  | adtDead hτ hτs hdead hcompat =>
      subst hτ
      subst hτs
      simp only [Value.StrongEndable, if_pos hdead] at hendable
      cases polarity with
      | positive =>
          exact Value.endLifetimes_below_bot hD hendable hvalueWf.1 hend hcompat
            hvalueWf.2.1.toLCv
      | negative => exact (hneg rfl hdead).elim
  | resBorrowDead hτ hτs hlive hdead hcompat =>
      subst hτ
      subst hτs
      simp only [Value.StrongEndable, if_neg hlive, if_pos hdead] at hendable
      cases polarity with
      | positive =>
          exact Value.endLifetimes_below_bot hD hendable.2 hvalueWf.1 hend hcompat
            hvalueWf.2.1.toLCv
      | negative => exact (hneg rfl hdead).elim
  | adt hτ hτs hclean hlenStrong hstrongs ih =>
      rename_i T αs τs ss
      subst hτ
      subst hτs
      obtain ⟨⟨T_d, hd, hlenαd, hlenτd⟩, hargsWf⟩ := EndGood.adt hvalueWf
      simp only [Value.StrongEndable, if_neg hclean] at hendable
      obtain ⟨τe, hout, hlenEnd, hends⟩ :=
        Value.EndLifetimes.adt_inv (out := τ_e) hend
      rw [endLftArgs_of_clean hclean] at hout
      subst hout
      have hargWf : ∀ j (hj : j < τs.length), EndGood D Δ N τs[j] :=
        fun j hj => hargsWf _ (List.getElem_mem hj)
      have hn : ∀ (p : EndPol) j (hj : j < τs.length), NegClean Ξ p τs[j] :=
        fun _ j hj => .of_clean (adtArg_clean hclean j hj)
      cases polarity with
      | positive =>
        refine .adt rfl rfl hd rfl (fun _ _ => LftComp.refl_self)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
        generalize T_d.tyVarVariance j = p
        cases p with
        | covariant =>
            exact .covariant (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀)
              (hendable j hj₀) (hn _ j hj₀))
        | contravariant =>
            exact .contravariant
              (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀)
                (hendable j hj₀) (hn _ j hj₀))
        | invariant =>
            exact .invariant
              (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀)
                (hendable j hj₀) (hn _ j hj₀))
              (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀)
                (hendable j hj₀) (hn _ j hj₀))
      | negative =>
        refine .adt rfl rfl hd rfl (fun _ _ => LftComp.refl_self)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
        generalize T_d.tyVarVariance j = p
        cases p with
        | covariant =>
            exact .covariant (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀)
              (hendable j hj₀) (hn _ j hj₀))
        | contravariant =>
            exact .contravariant
              (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀)
                (hendable j hj₀) (hn _ j hj₀))
        | invariant =>
            exact .invariant
              (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀)
                (hendable j hj₀) (hn _ j hj₀))
              (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀)
                (hendable j hj₀) (hn _ j hj₀))
  | cons hτ hτs hlenτStrong hstrongτ hlenυStrong hstrongυ ihυ =>
      rename_i T n τs ss υs υss
      subst hτ
      subst hτs
      have hn : ∀ k (hk : k < υs.length), NegClean Ξ polarity υs[k] := fun k hk =>
        hneg.mono fun h => Value.hasDeadBorrow_cons.mpr ⟨k, hk, h⟩
      have hfieldsWf := EndGood.cons hvalueWf
      obtain ⟨τe, υe, hout, hlenτEnd, hlenυEnd, hendsτ, hendsυ⟩ :=
        Value.EndLifetimes.cons_inv (out := τ_e) hend
      subst hout
      simp only [Value.StrongEndable] at hendable
      cases polarity with
      | positive =>
          exact .cons rfl rfl (by omega)
            (fun j hj => (hendsτ j (by omega)).symm.trans (hstrongτ j (by omega)))
            (by omega) (fun k hk =>
              ihυ k (by omega) (hendsυ k (by omega)) .positive
                (hfieldsWf _ (List.getElem_mem (by omega)))
                (hendable _ (List.getElem_mem (by omega))) (hn k (by omega)))
      | negative =>
          exact .cons rfl rfl (by omega)
            (fun j hj => (hstrongτ j (by omega)).symm.trans (hendsτ j (by omega)))
            (by omega) (fun k hk =>
              ihυ k (by omega) (hendsυ k (by omega)) .negative
                (hfieldsWf _ (List.getElem_mem (by omega)))
                (hendable _ (List.getElem_mem (by omega))) (hn k (by omega)))

theorem Env.regularEndingBelowStrongEnding {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω Ω' Ω'' : Env}
    (hΩwf : Ω.WellFormed D Δ)
    (hendable : Ω.StrongEndable D Δ (Γ.killSet Alpha))
    (hend : Ω.EndLifetimes D (Γ.killSet Alpha) Ω')
    (hstrong : Ω.StrongEndLifetimes D (Γ.killSet Alpha) Ω'') :
    EnvSubtype D Δ (Γ.endLifetimes Alpha) Ω' Ω'' := by
  rcases Ω with ⟨bindings⟩
  rcases Ω' with ⟨bindings'⟩
  rcases Ω'' with ⟨bindings''⟩
  change List.Forall₂
    (fun p p' => p.1 = p'.1 ∧
      Value.EndLifetimes D (Γ.killSet Alpha) p.2 p'.2)
    bindings bindings' at hend
  change List.Forall₂
    (fun p p' => p.1 = p'.1 ∧
      Value.StrongEndLifetimes D (Γ.killSet Alpha) p.2 p'.2)
    bindings bindings'' at hstrong
  change bindings.Forall
    (fun p => p.2.StrongEndable D Δ (Γ.killSet Alpha)) at hendable
  change bindings.Forall
    (fun p => p.2.WellFormed D Δ) at hΩwf
  change List.Forall₂
    (fun p p' => p.1 = p'.1 ∧
      Subtype D Δ (Γ.endLifetimes Alpha) ∅ p.2 p'.2)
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
              Value.endLifetimes_strongEnd hD _
                hhead.2 hstrongHead.2 .positive
                ⟨hΩwf.1.toRec, hΩwf.1.toLC, Nat.le_refl _⟩ hendable.1 (fun h => nomatch h)⟩
            (ih _ hstrongTail hendable.2 hΩwf.2)


end BorrowCheck.BC

end
