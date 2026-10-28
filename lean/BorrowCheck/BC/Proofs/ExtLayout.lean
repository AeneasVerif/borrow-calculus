module

public import BorrowCheck.BC.Proofs.ExtSubtyping
public import BorrowCheck.BC.Proofs.ExtFieldTypes
public import BorrowCheck.BC.Proofs.ExtEquivTypes
public import BorrowCheck.BC.Proofs.LayoutEquivalent
public import BorrowCheck.BC.Proofs.LayoutEquivalentSubtyping
public import BorrowCheck.BC.Proofs.FnPtrInst
public import BorrowCheck.BC.Proofs.WeakenExcept
public import BorrowCheck.BC.Proofs.HR.CallPtrInst

@[expose] public section

/-!
# Extended subtyping between layout-equivalent types

Layout-equivalent types (`Value.LayoutEquivalent`: they differ only in their layout
annotations, the contents of `⊥` and the type arguments of constructor applications) are
related both ways by extended subtyping in every context binding no lifetime
(`ExtSubtype.of_layout`), provided their lifetimes are not forbidden. The derivations bind
nothing: they follow the structure of the types (ExtSubtype-Bot / -Shared-Bot relate two `⊥`
with compatible contents, ExtSubtype-Cons compatible type arguments).
-/

namespace BorrowCheck.BC

/-! ### Forbidden lifetimes of components -/

theorem ExtLftCtx.NoForbidden.not_mem {Γ : ExtLftCtx} {τ : Value} (h : Γ.NoForbidden τ)
    {x : Lifetime} (hx : x ∈ τ.lifetimes) : x ∉ Γ.forbidden := fun hf => by
  have hm : x ∈ τ.lifetimes ∩ Γ.forbidden := Finset.mem_inter.mpr ⟨hx, hf⟩
  rw [show τ.lifetimes ∩ Γ.forbidden = ∅ from h] at hm
  exact Finset.notMem_empty x hm

theorem ExtLftCtx.noForbidden_of_forall {Γ : ExtLftCtx} {τ : Value}
    (h : ∀ x ∈ τ.lifetimes, x ∉ Γ.forbidden) : Γ.NoForbidden τ :=
  Finset.eq_empty_of_forall_notMem fun x hx =>
    h x (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2

/-- The lifetimes of a component of a type are not forbidden when those of the type are not. -/
theorem ExtLftCtx.NoForbidden.of_subset {Γ : ExtLftCtx} {τ τ' : Value} (h : Γ.NoForbidden τ)
    (hs : ∀ x ∈ τ'.lifetimes, x ∈ τ.lifetimes) : Γ.NoForbidden τ' :=
  ExtLftCtx.noForbidden_of_forall fun x hx => h.not_mem (hs x hx)

/-- A lifetime of a type whose lifetimes are not forbidden is not forbidden. -/
theorem ExtLftCtx.NoForbidden.notForbidden {Γ : ExtLftCtx} {τ : Value} (h : Γ.NoForbidden τ)
    {α : Option Lifetime} (hs : ∀ x, α = some x → x ∈ τ.lifetimes) : Γ.NotForbidden α :=
  fun x hx => h.not_mem (hs x hx)

theorem ExtLftCtx.NoForbidden.mono {Γ Γ' : ExtLftCtx} {τ : Value} (h : Γ.NoForbidden τ)
    (hF : Γ'.forbidden ⊆ Γ.forbidden) : Γ'.NoForbidden τ :=
  ExtLftCtx.noForbidden_of_forall fun _ hx hf => h.not_mem hx (hF hf)

theorem Values.mem_lifetimes_of_mem {τs : List Value} {τ : Value} (hτ : τ ∈ τs)
    {x : Lifetime} (hx : x ∈ τ.lifetimes) :
    x ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ :=
  Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨τ, hτ, hx⟩)

theorem LftVar.mem_freeLifetimes_ofOpt {a : Option Lifetime} {x : Lifetime} (h : a = some x) :
    x ∈ LftVar.freeLifetimes (LftVar.ofOpt a) := by
  subst h
  simp [LftVar.freeLifetimes, LftVar.ofOpt, LftVar.toFree?]



theorem LftVar.mem_freeLifetimes_of_toFree {α : Option LftVar} {x : Lifetime}
    (h : LftVar.toFree? α = some x) : x ∈ LftVar.freeLifetimes α := by
  simp [LftVar.freeLifetimes, h]

namespace ExtLftCtx.NoForbidden

variable {Γ : ExtLftCtx}

theorem mutBorrow_parts {α : Option LftVar} {p c : Value}
    (h : Γ.NoForbidden (.mutBorrow α p c)) :
    Γ.NotForbidden (LftVar.toFree? α) ∧ Γ.NoForbidden p ∧ Γ.NoForbidden c :=
  ⟨h.notForbidden fun x hx => by
      simp only [Value.lifetimes, Finset.mem_union]
      exact Or.inl (Or.inl (LftVar.mem_freeLifetimes_of_toFree hx)),
    h.of_subset fun x hx => by
      simp only [Value.lifetimes, Finset.mem_union]
      exact Or.inl (Or.inr hx),
    h.of_subset fun x hx => by
      simp only [Value.lifetimes, Finset.mem_union]
      exact Or.inr hx⟩

theorem shrBorrow_parts {α : Option LftVar} {τ : Value} (h : Γ.NoForbidden (.shrBorrow α τ)) :
    Γ.NotForbidden (LftVar.toFree? α) ∧ Γ.NoForbidden τ :=
  ⟨h.notForbidden fun x hx => by
      simp only [Value.lifetimes, Finset.mem_union]
      exact Or.inl (LftVar.mem_freeLifetimes_of_toFree hx),
    h.of_subset fun x hx => by
      simp only [Value.lifetimes, Finset.mem_union]
      exact Or.inr hx⟩

theorem mutLoan_parts {α : Option LftVar} {τ : Value} (h : Γ.NoForbidden (.mutLoan α τ)) :
    Γ.NotForbidden (LftVar.toFree? α) ∧ Γ.NoForbidden τ :=
  ⟨h.notForbidden fun x hx => by
      simp only [Value.lifetimes, Finset.mem_union]
      exact Or.inl (LftVar.mem_freeLifetimes_of_toFree hx),
    h.of_subset fun x hx => by
      simp only [Value.lifetimes, Finset.mem_union]
      exact Or.inr hx⟩

theorem shrLoan_parts {α : Option LftVar} {τ : Value} (h : Γ.NoForbidden (.shrLoan α τ)) :
    Γ.NotForbidden (LftVar.toFree? α) ∧ Γ.NoForbidden τ :=
  ⟨h.notForbidden fun x hx => by
      simp only [Value.lifetimes, Finset.mem_union]
      exact Or.inl (LftVar.mem_freeLifetimes_of_toFree hx),
    h.of_subset fun x hx => by
      simp only [Value.lifetimes, Finset.mem_union]
      exact Or.inr hx⟩

theorem resBorrow_parts {α β : Option LftVar} {p f : Value}
    (h : Γ.NoForbidden (.resBorrow α p β f)) :
    Γ.NotForbidden (LftVar.toFree? α) ∧ Γ.NoForbidden p ∧ Γ.NotForbidden (LftVar.toFree? β) ∧
      Γ.NoForbidden f :=
  ⟨h.notForbidden fun x hx => by
      simp only [Value.lifetimes, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (LftVar.mem_freeLifetimes_of_toFree hx))),
    h.of_subset fun x hx => by
      simp only [Value.lifetimes, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inr hx)),
    h.notForbidden fun x hx => by
      simp only [Value.lifetimes, Finset.mem_union]
      exact Or.inl (Or.inr (LftVar.mem_freeLifetimes_of_toFree hx)),
    h.of_subset fun x hx => by
      simp only [Value.lifetimes, Finset.mem_union]
      exact Or.inr hx⟩

theorem resLoan_parts {α β : Option LftVar} {p c f : Value}
    (h : Γ.NoForbidden (.resLoan α p c β f)) :
    Γ.NotForbidden (LftVar.toFree? α) ∧ Γ.NoForbidden p ∧ Γ.NoForbidden c ∧
      Γ.NotForbidden (LftVar.toFree? β) ∧ Γ.NoForbidden f :=
  ⟨h.notForbidden fun x hx => by
      simp only [Value.lifetimes, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (LftVar.mem_freeLifetimes_of_toFree hx)))),
    h.of_subset fun x hx => by
      simp only [Value.lifetimes, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inr hx))),
    h.of_subset fun x hx => by
      simp only [Value.lifetimes, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inr hx)),
    h.notForbidden fun x hx => by
      simp only [Value.lifetimes, Finset.mem_union]
      exact Or.inl (Or.inr (LftVar.mem_freeLifetimes_of_toFree hx)),
    h.of_subset fun x hx => by
      simp only [Value.lifetimes, Finset.mem_union]
      exact Or.inr hx⟩

theorem box_parts {τ : Value} (h : Γ.NoForbidden (.box τ)) : Γ.NoForbidden τ :=
  h.of_subset fun x hx => by simpa only [Value.lifetimes] using hx

theorem ifThenElse_parts {s : SymbolId} {τ₀ τ₁ : Value}
    (h : Γ.NoForbidden (.ifThenElse s τ₀ τ₁)) : Γ.NoForbidden τ₀ ∧ Γ.NoForbidden τ₁ :=
  ⟨h.of_subset fun x hx => by
      simp only [Value.lifetimes, Finset.mem_union]
      exact Or.inl hx,
    h.of_subset fun x hx => by
      simp only [Value.lifetimes, Finset.mem_union]
      exact Or.inr hx⟩

theorem tuple_parts {τs : List Value} (h : Γ.NoForbidden (.tuple τs)) :
    ∀ τ ∈ τs, Γ.NoForbidden τ := fun _ hτ =>
  h.of_subset fun x hx => by
    simp only [Value.lifetimes]
    exact Values.mem_lifetimes_of_mem hτ hx

theorem adt_parts {T : String} {αs : List (Option LftVar)} {τs : List Value}
    (h : Γ.NoForbidden (.adt T αs τs)) :
    (∀ α ∈ αs, Γ.NotForbidden (LftVar.toFree? α)) ∧ ∀ τ ∈ τs, Γ.NoForbidden τ :=
  ⟨fun α hα => h.notForbidden fun x hx => by
      simp only [Value.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
      exact Or.inl ⟨α, hα, by simp [hx]⟩,
    fun _ hτ => h.of_subset fun x hx => by
      simp only [Value.lifetimes, Finset.mem_union]
      exact Or.inr (Values.mem_lifetimes_of_mem hτ hx)⟩

theorem cons_parts {T : String} {n : Nat} {τs υs : List Value}
    (h : Γ.NoForbidden (.cons T n τs υs)) : ∀ υ ∈ υs, Γ.NoForbidden υ := fun _ hυ =>
  h.of_subset fun x hx => by
    simp only [Value.lifetimes]
    exact Values.mem_lifetimes_of_mem hυ hx

theorem fnPtr_parts {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ : Value}
    (h : Γ.NoForbidden (.fnPtr n C τs τ)) :
    (∀ σ ∈ τs, Γ.NoForbidden σ) ∧ Γ.NoForbidden τ :=
  ⟨fun _ hσ => h.of_subset fun x hx => by
      simp only [Value.lifetimes, Finset.mem_union]
      exact Or.inl (Or.inr (Values.mem_lifetimes_of_mem hσ hx)),
    h.of_subset fun x hx => by
      simp only [Value.lifetimes, Finset.mem_union]
      exact Or.inr hx⟩

end ExtLftCtx.NoForbidden

/-! ### Layout-equivalent types in a context binding no lifetime -/

/-- Unfold the recursive well-formedness of a value at its head constructor. -/
local macro "unfold_wfr" hs:(ppSpace colGt ident)+ : tactic =>
  `(tactic| simp only [Value.WellFormedL.tuple_iff, Value.WellFormedL.mutBorrow_iff,
    Value.WellFormedL.shrBorrow_iff, Value.WellFormedL.mutLoan_iff,
    Value.WellFormedL.shrLoan_iff, Value.WellFormedL.box_iff,
    Value.WellFormedL.resLoan_iff, Value.WellFormedL.resBorrow_iff,
    Value.WellFormedL.bot_iff, Value.WellFormedL.ifThenElse_iff,
    Value.WellFormedL.adt_iff, Value.WellFormedL.cons_iff] at $hs*)

/-- The conclusion of `ExtSubtype.of_layout`: in every context binding no lifetime in which
    the lifetimes of the types are not forbidden, extended subtyping relates them both ways,
    in every mode and at every enclosing shared-loan set. Proof-only. -/
def ExtLayoutRel (D : DeclCtx) (Δ : TyVarCtx) (v w : Value) : Prop :=
  ∀ (Γ : ExtLftCtx) (Α : LftSet) (m : ExtSubtypeMode), Γ.exists = ∅ → Γ.NoForbidden v →
    Γ.NoForbidden w → ExtSubtype D Δ Γ Α m v w ∧ ExtSubtype D Δ Γ Α m w v

theorem ExtLftCtx.restrict_exists_empty {Γ : ExtLftCtx} (hX : Γ.exists = ∅)
    (α : Option Lifetime) : (Γ.restrict α).exists = ∅ := by
  simp [ExtLftCtx.restrict, hX]

/- One step of the strong induction on `Value.nodes` behind `ExtSubtype.of_layout`: the
   structural induction handles every case but the opened function-pointer bodies, which use
   `IH`. -/
private theorem ExtLayoutRel.aux {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) (N : Nat)
    (IH : ∀ v w : Value, v.nodes < N → Value.LayoutEquivalent D v w →
      v.ClosedIn [] → w.ClosedIn [] → v.WellFormedL D Δ → w.WellFormedL D Δ →
      ExtLayoutRel D Δ v w)
    {v w : Value} (h : Value.LayoutEquivalent D v w) :
    v.nodes ≤ N → v.ClosedIn [] → w.ClosedIn [] → v.WellFormedL D Δ → w.WellFormedL D Δ →
      ExtLayoutRel D Δ v w := by
  induction h with
  | refl he =>
      subst he
      intro _ _ _ _ _ Γ Α m _ hnf _
      exact ⟨.refl rfl rfl hnf, .refl rfl rfl hnf⟩
  | @tuple v w vs ws he₀ he₁ hlen hs ih =>
      subst he₀; subst he₁
      intro hN hlc hlc' hw hw' Γ Α m hX hnf hnf'
      simp only [Value.nodes] at hN
      have hb : ∀ i (hi : i < vs.length), vs[i].nodes ≤ N := fun i hi => by
        have := Values.nodes_getElem_le vs i hi
        omega
      simp only [Value.ClosedIn] at hlc hlc'
      unfold_wfr hw hw'
      have hc : ∀ i (hi : i < vs.length), ExtSubtype D Δ Γ Α m vs[i] ws[i] ∧
          ExtSubtype D Δ Γ Α m ws[i] vs[i] := fun i hi =>
        ih i hi (hb i hi) (by lcv_close) (by lcv_close) (hw _ (List.getElem_mem hi))
          (hw' _ (List.getElem_mem (by omega))) Γ Α m hX
          (hnf.tuple_parts _ (List.getElem_mem hi)) (hnf'.tuple_parts _ (List.getElem_mem _))
      constructor
      · refine .tuple rfl rfl hlen (ExtLftCtx.split_replicate hX vs.length) (by simp) ?_
        intro i hi
        simpa using (hc i hi).1
      · refine .tuple rfl rfl hlen.symm (ExtLftCtx.split_replicate hX ws.length) (by simp) ?_
        intro i hi
        simpa using (hc i (by omega)).2
  | mutBorrow he₀ he₁ hp hc ihp ihc =>
      subst he₀; subst he₁
      intro hN hlc hlc' hw hw' Γ Α m hX hnf hnf'
      simp only [Value.nodes] at hN
      simp only [Value.ClosedIn] at hlc hlc'
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      unfold_wfr hw hw'
      obtain ⟨hna, hnp, hnc⟩ := hnf.mutBorrow_parts
      obtain ⟨-, hnp', hnc'⟩ := hnf'.mutBorrow_parts
      rw [LftVar.toFree?_ofOpt] at hna
      have hp' := ihp (by omega) (by lcv_close) (by lcv_close) hw.2.1 hw'.2.1 Γ.seal ∅ m.strict
        rfl (hnp.mono (ExtLftCtx.forbidden_seal Γ).le) (hnp'.mono (ExtLftCtx.forbidden_seal Γ).le)
      have hc' := ihc (by omega) (by lcv_close) (by lcv_close) hw.2.2 hw'.2.2 Γ
        (LftSet.filterLe Γ.ctx a Α) m.strict hX hnc hnc'
      rw [← LftVar.monadLift_eq_ofOpt]
      exact ⟨.mutBorrow rfl rfl (.refl rfl) ⟨hna, hna⟩ hp'.2 hc'.1,
        .mutBorrow rfl rfl (.refl rfl) ⟨hna, hna⟩ hp'.1 hc'.2⟩
  | shrBorrow he₀ he₁ hv ih =>
      subst he₀; subst he₁
      intro hN hlc hlc' hw hw' Γ Α m hX hnf hnf'
      simp only [Value.nodes] at hN
      simp only [Value.ClosedIn] at hlc hlc'
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      unfold_wfr hw hw'
      obtain ⟨hna, hnτ⟩ := hnf.shrBorrow_parts
      obtain ⟨-, hnτ'⟩ := hnf'.shrBorrow_parts
      rw [LftVar.toFree?_ofOpt] at hna
      have hh := ih (by omega) (by lcv_close) (by lcv_close) hw hw' Γ.seal ∅ (m.share a) rfl
        (hnτ.mono (ExtLftCtx.forbidden_seal Γ).le) (hnτ'.mono (ExtLftCtx.forbidden_seal Γ).le)
      rw [← LftVar.monadLift_eq_ofOpt]
      exact ⟨.shrBorrow rfl rfl (.refl rfl) ⟨hna, hna⟩ hh.1,
        .shrBorrow rfl rfl (.refl rfl) ⟨hna, hna⟩ hh.2⟩
  | mutLoan he₀ he₁ hv ih =>
      subst he₀; subst he₁
      intro hN hlc hlc' hw hw' Γ Α m hX hnf hnf'
      simp only [Value.nodes] at hN
      simp only [Value.ClosedIn] at hlc hlc'
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      unfold_wfr hw hw'
      obtain ⟨hna, hnτ⟩ := hnf.mutLoan_parts
      obtain ⟨-, hnτ'⟩ := hnf'.mutLoan_parts
      rw [LftVar.toFree?_ofOpt] at hna
      have hh := ih (by omega) (by lcv_close) (by lcv_close) hw hw' Γ.seal Α m.strict rfl
        (hnτ.mono (ExtLftCtx.forbidden_seal Γ).le) (hnτ'.mono (ExtLftCtx.forbidden_seal Γ).le)
      rw [← LftVar.monadLift_eq_ofOpt]
      exact ⟨.mutLoan rfl rfl (.refl rfl) ⟨hna, hna⟩ hh.1,
        .mutLoan rfl rfl (.refl rfl) ⟨hna, hna⟩ hh.2⟩
  | shrLoan he₀ he₁ hv ih =>
      subst he₀; subst he₁
      intro hN hlc hlc' hw hw' Γ Α m hX hnf hnf'
      simp only [Value.nodes] at hN
      simp only [Value.ClosedIn] at hlc hlc'
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      unfold_wfr hw hw'
      obtain ⟨hna, hnτ⟩ := hnf.shrLoan_parts
      obtain ⟨-, hnτ'⟩ := hnf'.shrLoan_parts
      rw [LftVar.toFree?_ofOpt] at hna
      have hh := ih (by omega) (by lcv_close) (by lcv_close) hw hw' (Γ.restrict a) (insert a Α) m
        (ExtLftCtx.restrict_exists_empty hX a)
        (hnτ.mono (ExtLftCtx.forbidden_restrict Γ a).le)
        (hnτ'.mono (ExtLftCtx.forbidden_restrict Γ a).le)
      rw [← LftVar.monadLift_eq_ofOpt]
      exact ⟨.shrLoan rfl rfl (.refl rfl) ⟨hna, hna⟩ hh.1,
        .shrLoan rfl rfl (.refl rfl) ⟨hna, hna⟩ hh.2⟩
  | resBorrow he₀ he₁ hp hf ihp ihf =>
      subst he₀; subst he₁
      intro hN hlc hlc' hw hw' Γ Α m hX hnf hnf'
      simp only [Value.nodes] at hN
      simp only [Value.ClosedIn] at hlc hlc'
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.2.2.1
      unfold_wfr hw hw'
      obtain ⟨hna, hnp, hnb, hnf₀⟩ := hnf.resBorrow_parts
      obtain ⟨-, hnp', -, hnf₀'⟩ := hnf'.resBorrow_parts
      rw [LftVar.toFree?_ofOpt] at hna hnb
      have hp' := ihp (by omega) (by lcv_close) (by lcv_close) hw.2.1 hw'.2.1 Γ.seal
        (LftSet.filterLe Γ.ctx b Α) m.strict rfl
        (hnp.mono (ExtLftCtx.forbidden_seal Γ).le) (hnp'.mono (ExtLftCtx.forbidden_seal Γ).le)
      have hf' := ihf (by omega) (by lcv_close) (by lcv_close) hw.2.2 hw'.2.2 Γ.seal ∅ m.strict
        rfl (hnf₀.mono (ExtLftCtx.forbidden_seal Γ).le)
        (hnf₀'.mono (ExtLftCtx.forbidden_seal Γ).le)
      rw [← LftVar.monadLift_eq_ofOpt a, ← LftVar.monadLift_eq_ofOpt b]
      exact ⟨.resBorrow rfl rfl (.refl rfl) (.refl rfl) ⟨hna, hna, hnb, hnb⟩ hp'.1 hf'.2,
        .resBorrow rfl rfl (.refl rfl) (.refl rfl) ⟨hna, hna, hnb, hnb⟩ hp'.2 hf'.1⟩
  | resLoan he₀ he₁ hp hc hf ihp ihc ihf =>
      subst he₀; subst he₁
      intro hN hlc hlc' hw hw' Γ Α m hX hnf hnf'
      simp only [Value.nodes] at hN
      simp only [Value.ClosedIn] at hlc hlc'
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.2.2.2.1
      unfold_wfr hw hw'
      obtain ⟨hna, hnp, hnc, hnb, hnf₀⟩ := hnf.resLoan_parts
      obtain ⟨-, hnp', hnc', -, hnf₀'⟩ := hnf'.resLoan_parts
      rw [LftVar.toFree?_ofOpt] at hna hnb
      have hp' := ihp (by omega) (by lcv_close) (by lcv_close) hw.2.2.1 hw'.2.2.1 Γ.seal ∅
        m.strict rfl (hnp.mono (ExtLftCtx.forbidden_seal Γ).le)
        (hnp'.mono (ExtLftCtx.forbidden_seal Γ).le)
      have hc' := ihc (by omega) (by lcv_close) (by lcv_close) hw.2.2.2.1 hw'.2.2.2.1 Γ
        (LftSet.filterLe Γ.ctx a Α) m.strict hX hnc hnc'
      have hf' := ihf (by omega) (by lcv_close) (by lcv_close) hw.2.2.2.2 hw'.2.2.2.2 Γ.seal Α
        m.strict rfl (hnf₀.mono (ExtLftCtx.forbidden_seal Γ).le)
        (hnf₀'.mono (ExtLftCtx.forbidden_seal Γ).le)
      rw [← LftVar.monadLift_eq_ofOpt a, ← LftVar.monadLift_eq_ofOpt b]
      exact ⟨.resLoan rfl rfl (.refl rfl) (.refl rfl) ⟨hna, hna, hnb, hnb⟩ hp'.2 hc'.1 hf'.1,
        .resLoan rfl rfl (.refl rfl) (.refl rfl) ⟨hna, hna, hnb, hnb⟩ hp'.1 hc'.2 hf'.2⟩
  | box he₀ he₁ hv ih =>
      subst he₀; subst he₁
      intro hN hlc hlc' hw hw' Γ Α m hX hnf hnf'
      simp only [Value.nodes] at hN
      simp only [Value.ClosedIn] at hlc hlc'
      unfold_wfr hw hw'
      have hh := ih (by omega) (by lcv_close) (by lcv_close) hw hw' Γ Α m hX hnf.box_parts
        hnf'.box_parts
      exact ⟨.box rfl rfl hh.1, .box rfl rfl hh.2⟩
  | ifThenElse he₀ he₁ h₀ h₁ ih₀ ih₁ =>
      subst he₀; subst he₁
      intro hN hlc hlc' hw hw' Γ Α m hX hnf hnf'
      simp only [Value.nodes] at hN
      simp only [Value.ClosedIn] at hlc hlc'
      unfold_wfr hw hw'
      have hh₀ := ih₀ (by omega) (by lcv_close) (by lcv_close) hw.2.1 hw'.2.1 Γ Α m hX
        hnf.ifThenElse_parts.1 hnf'.ifThenElse_parts.1
      have hh₁ := ih₁ (by omega) (by lcv_close) (by lcv_close) hw.2.2 hw'.2.2 Γ Α m hX
        hnf.ifThenElse_parts.2 hnf'.ifThenElse_parts.2
      exact ⟨.ifThenElse rfl rfl hh₀.1 hh₁.1, .ifThenElse rfl rfl hh₀.2 hh₁.2⟩
  | bot he₀ he₁ hc =>
      subst he₀; subst he₁
      intro _ _ _ _ _ Γ Α m _ _ _
      exact ⟨.bot rfl rfl (.bot rfl) (.symm (.bot rfl hc)) (fun _ => ⟨_, rfl⟩),
        .bot rfl rfl (.bot rfl) (.symm (.bot rfl hc.symm)) (fun _ => ⟨_, rfl⟩)⟩
  | @adt v w T T_d αs vs ws he₀ he₁ hd hlen hs ih =>
      subst he₀; subst he₁
      intro hN hlc hlc' hw hw' Γ Α m hX hnf hnf'
      simp only [Value.nodes] at hN
      have hb : ∀ i (hi : i < vs.length), vs[i].nodes ≤ N := fun i hi => by
        have := Values.nodes_getElem_le vs i hi
        omega
      simp only [Value.ClosedIn] at hlc hlc'
      obtain ⟨hnα, hnτ⟩ := hnf.adt_parts
      obtain ⟨-, hnτ'⟩ := hnf'.adt_parts
      rw [← LftVar.map_ofOpt_toFree?_of_closed hlc.1]
      unfold_wfr hw hw'
      have hv : ∀ i (hi : i < vs.length) (m' : ExtSubtypeMode),
          ExtSubtype D Δ Γ.seal ∅ m' vs[i] ws[i] ∧ ExtSubtype D Δ Γ.seal ∅ m' ws[i] vs[i] :=
        fun i hi m' => ih i hi (hb i hi) (by lcv_close) (by lcv_close)
          (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega))) Γ.seal ∅ m' rfl
          ((hnτ _ (List.getElem_mem hi)).mono (ExtLftCtx.forbidden_seal Γ).le)
          ((hnτ' _ (List.getElem_mem (by omega))).mono (ExtLftCtx.forbidden_seal Γ).le)
      have hnα' : ∀ i (hi : i < (αs.map LftVar.toFree?).length),
          Γ.NotForbidden (αs.map LftVar.toFree?)[i] := fun i hi => by
        simp only [List.getElem_map]
        exact hnα _ (List.getElem_mem _)
      constructor
      · refine .adt rfl rfl hd rfl hlen (fun i hi => LftComp.refl_self)
          (fun i hi => ⟨hnα' i hi, hnα' i hi⟩)
          (fun j hj => ⟨hnτ _ (List.getElem_mem hj), hnτ' _ (List.getElem_mem (by omega))⟩) ?_
        intro j hj
        exact ExtSubtypeV.of_both' (hv j hj _).1 (hv j hj _).2 _
      · refine .adt rfl rfl hd rfl hlen.symm (fun i hi => LftComp.refl_self)
          (fun i hi => ⟨hnα' i hi, hnα' i hi⟩)
          (fun j hj => ⟨hnτ' _ (List.getElem_mem hj), hnτ _ (List.getElem_mem (by omega))⟩) ?_
        intro j hj
        exact ExtSubtypeV.of_both' (hv j (by omega) _).2 (hv j (by omega) _).1 _
  | @cons v w T n ts us vs ws he₀ he₁ hlent ht hlenv hv ih =>
      subst he₀; subst he₁
      intro hN hlc hlc' hw hw' Γ Α m hX hnf hnf'
      simp only [Value.nodes] at hN
      have hb : ∀ i (hi : i < vs.length), vs[i].nodes ≤ N := fun i hi => by
        have := Values.nodes_getElem_le vs i hi
        omega
      simp only [Value.ClosedIn] at hlc hlc'
      unfold_wfr hw hw'
      have hc : ∀ i (hi : i < vs.length), ExtSubtype D Δ Γ Α m vs[i] ws[i] ∧
          ExtSubtype D Δ Γ Α m ws[i] vs[i] := fun i hi =>
        ih i hi (hb i hi) (by lcv_close) (by lcv_close) (hw.2.2 _ (List.getElem_mem hi))
          (hw'.2.2 _ (List.getElem_mem (by omega))) Γ Α m hX
          (hnf.cons_parts _ (List.getElem_mem hi)) (hnf'.cons_parts _ (List.getElem_mem _))
      constructor
      · refine .cons rfl rfl hlent ht hlenv (ExtLftCtx.split_replicate hX vs.length) (by simp) ?_
        intro i hi
        simpa using (hc i hi).1
      · refine .cons rfl rfl hlent.symm (fun i hi => (ht i (by omega)).symm) hlenv.symm
          (ExtLftCtx.split_replicate hX ws.length) (by simp) ?_
        intro i hi
        simpa using (hc i (by omega)).2
  | @fnPtr v w n C τs τs' τ τ' he₀ he₁ hlen hs hτ =>
      subst he₀; subst he₁
      intro hN hlc hlc' hw hw' Γ Α m hX hnf hnf'
      simp only [Value.nodes] at hN
      have hF : Γ.forbidden = Γ.consumed := by simp [ExtLftCtx.forbidden, hX]
      obtain ⟨γ, hγ⟩ := Infinite.exists_notMem_finset (Γ.lifetimes ∪
        (Value.fnPtr n C τs τ).allLifetimes ∪ (Value.fnPtr n C τs' τ').allLifetimes)
      have hγ' : γ ∉ Γ.lifetimes ∪ (Value.fnPtr n C τs' τ').allLifetimes ∪
          (Value.fnPtr n C τs τ).allLifetimes := by
        rwa [Finset.union_right_comm]
      have hγF : γ ∉ Γ.forbidden := fun hm => hγ (by
        rw [hF] at hm
        simp only [ExtLftCtx.lifetimes, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inr hm)))
      set g := Γ.ctx.substDead γ with hg
      have hLE := (Value.LayoutEquivalent.fnPtr rfl rfl hlen hs hτ).mapOptLifetimes hD g
        hlc hlc' hw hw'
      simp only [Value.mapOptLifetimes] at hLE
      obtain ⟨hlenm, hsm, hτm⟩ := Value.LayoutEquivalent.fnPtr_inv hLE
      have hwm := (Value.WellFormedL.mapOptLifetimes_iff hD _ g hlc).mpr hw
      have hwm' := (Value.WellFormedL.mapOptLifetimes_iff hD _ g hlc').mpr hw'
      have hlcm := (Value.closedIn_mapOptLifetimes_iff g _).mpr hlc
      have hlcm' := (Value.closedIn_mapOptLifetimes_iff g _).mpr hlc'
      simp only [Value.mapOptLifetimes] at hwm hwm' hlcm hlcm'
      obtain ⟨βs, hlenβ, hnd, hfr⟩ := Lifetime.exists_fresh_list
        ((Γ.seal.freshBelow γ).lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
          (Value.fnPtr n C τs' τ').allLifetimes) n
      have hFr : Fresh n βs ((Γ.seal.freshBelow γ).lifetimes ∪
          (Value.fnPtr n C τs τ).allLifetimes ∪ (Value.fnPtr n C τs' τ').allLifetimes) := by
        refine ⟨hlenβ, hnd, ?_⟩
        ext x
        simp only [Finset.mem_inter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and]
        exact fun hx hxY => hfr x hx hxY
      have hFr' : Fresh n βs ((Γ.seal.freshBelow γ).lifetimes ∪
          (Value.fnPtr n C τs' τ').allLifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes) := by
        rwa [Finset.union_right_comm]
      have hβF : ∀ β ∈ βs, β ∉ Γ.forbidden := fun β hβ hm => hfr β hβ (by
        simp only [ExtLftCtx.lifetimes, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inr (by simpa [ExtLftCtx.freshBelow, ExtLftCtx.seal] using hm))))
      have hβ' : (βs.map some).length = n := by rw [List.length_map]; exact hlenβ
      have hwβ := (Value.WellFormedL.fnPtr_iff_at hD βs hlenβ hlcm).mp hwm
      have hwβ' := (Value.WellFormedL.fnPtr_iff_at hD βs hlenβ hlcm').mp hwm'
      obtain ⟨δ, hδ⟩ := Infinite.exists_notMem_finset
        (((Γ.seal.freshBelow γ).extend βs
          (LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree g C))).lifetimes ∪
        (Value.fnPtr n C τs τ).allLifetimes ∪ (Value.fnPtr n C τs' τ').allLifetimes ∪
        LftVarConstraint.lifetimes (LftVarConstraint.mapFree g C) ∪ βs.toFinset)
      simp only [Finset.mem_union, List.mem_toFinset, not_or] at hδ
      obtain ⟨⟨⟨⟨hδΓ, hδv⟩, hδw⟩, hδC⟩, hδβ⟩ := hδ
      have hδ₁ : δ ∉ ((Γ.seal.freshBelow γ).extend βs
          (LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree g C))).lifetimes ∪
          (Value.fnPtr n C τs τ).allLifetimes ∪ (Value.fnPtr n C τs' τ').allLifetimes := by
        simp only [Finset.mem_union, not_or]
        exact ⟨⟨hδΓ, hδv⟩, hδw⟩
      have hδ₂ : δ ∉ ((Γ.seal.freshBelow γ).extend βs
          (LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree g C))).lifetimes ∪
          (Value.fnPtr n C τs' τ').allLifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes := by
        simp only [Finset.mem_union, not_or]
        exact ⟨⟨hδΓ, hδw⟩, hδv⟩
      set Γ''' := ((Γ.seal.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree g C))).freshBelow δ
        with hΓ'''
      have hX''' : Γ'''.exists = ∅ := by
        simp [hΓ''', ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal]
      have hF''' : Γ'''.forbidden = Γ.forbidden := by
        simp [hΓ''', ExtLftCtx.forbidden, ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal]
      have hnfo : ∀ x : Value, Γ.NoForbidden x →
          Γ'''.NoForbidden ((x.mapOptLifetimes g).openBody (βs.map some)) := by
        intro x hx
        refine ExtLftCtx.noForbidden_of_forall fun y hy => ?_
        rw [hF''']
        rcases (Value.mem_lifetimes_openLft βs _ 0 y).2 hy with hy | hy
        · rcases Value.mem_lifetimes_mapOpt g x hy with hy | ⟨z, hz, hgz⟩
          · simp only [hg, LftCtx.substDead] at hy
            have : y = γ := by
              by_cases hd : LftDead Γ.ctx none
              · simp only [hd, if_true, Option.some.injEq] at hy
                exact hy.symm
              · simp only [hd, if_false, reduceCtorEq] at hy
            subst this
            exact hγF
          · simp only [hg, LftCtx.substDead] at hgz
            by_cases hd : LftDead Γ.ctx (some z)
            · simp only [hd, if_true, Option.some.injEq] at hgz
              subst hgz
              exact hγF
            · simp only [hd, if_false, Option.some.injEq] at hgz
              subst hgz
              exact hx.not_mem hz
        · exact hβF y hy
      have hrec : ∀ a b : Value,
          Value.LayoutEquivalent D (a.openBody (βs.map some)) (b.openBody (βs.map some)) →
          a.nodes < N → a.ClosedIn [n] → b.ClosedIn [n] →
          (a.openBody (βs.map some)).WellFormedL D Δ →
          (b.openBody (βs.map some)).WellFormedL D Δ →
          Γ'''.NoForbidden (a.openBody (βs.map some)) →
          Γ'''.NoForbidden (b.openBody (βs.map some)) →
          ExtSubtype D Δ Γ''' ∅ .fnptr (a.openBody (βs.map some)) (b.openBody (βs.map some)) ∧
            ExtSubtype D Δ Γ''' ∅ .fnptr (b.openBody (βs.map some))
              (a.openBody (βs.map some)) := by
        intro a b hab ha hlca hlcb hwa hwb hna hnb
        exact IH (a.openBody (βs.map some)) (b.openBody (βs.map some))
          (by rw [Value.openBody, Value.nodes_openLft]; exact ha) hab
          (Value.LC_openLft hβ' _ [] hlca) (Value.LC_openLft hβ' _ [] hlcb) hwa hwb
          Γ''' ∅ .fnptr hX''' hna hnb
      simp only [Value.ClosedIn] at hlcm hlcm'
      have hlcs := Values.LC_iff.mp hlcm.2.1
      have hlcs' := Values.LC_iff.mp hlcm'.2.1
      obtain ⟨hnfs, hnfτ⟩ := hnf.fnPtr_parts
      obtain ⟨hnfs', hnfτ'⟩ := hnf'.fnPtr_parts
      have hcomp : ∀ k (hk : k < (τs.map (Value.mapOptLifetimes g)).length),
          ExtSubtype D Δ Γ''' ∅ .fnptr
              ((τs.map (Value.mapOptLifetimes g))[k].openBody (βs.map some))
              ((τs'.map (Value.mapOptLifetimes g))[k].openBody (βs.map some)) ∧
            ExtSubtype D Δ Γ''' ∅ .fnptr
              ((τs'.map (Value.mapOptLifetimes g))[k].openBody (βs.map some))
              ((τs.map (Value.mapOptLifetimes g))[k].openBody (βs.map some)) := by
        intro k hk
        have hk' : k < τs.length := by simpa only [List.length_map] using hk
        have hk'' : k < τs'.length := by omega
        refine hrec _ _ (hsm βs hlenβ k hk) ?_ (hlcs _ (List.getElem_mem hk))
          (hlcs' _ (List.getElem_mem (hlenm ▸ hk))) (hwβ.2.1 _ (List.getElem_mem hk))
          (hwβ'.2.1 _ (List.getElem_mem (hlenm ▸ hk))) ?_ ?_
        · have := Values.nodes_getElem_le τs k hk'
          rw [List.getElem_map, Value.nodes_mapOptLifetimes]
          omega
        · rw [List.getElem_map]
          exact hnfo _ (hnfs _ (List.getElem_mem hk'))
        · rw [List.getElem_map]
          exact hnfo _ (hnfs' _ (List.getElem_mem hk''))
      have hret := hrec _ _ (hτm βs hlenβ) (by rw [Value.nodes_mapOptLifetimes]; omega)
        hlcm.2.2 hlcm'.2.2 hwβ.2.2 hwβ'.2.2 (hnfo _ hnfτ) (hnfo _ hnfτ')
      have hlive : ∀ ι ∈ βs, LftLive Γ'''.ctx ι := fun ι hι =>
        Finset.mem_insert_of_mem (LftCtx.mem_extend_replaced_live hwβ.1 (Or.inr hι))
      have hsat : Γ'''.ctx.SatisfiesList
          (LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree g C)) := by
        intro c hc
        refine LftLe.freshBelow_of_ne (LftCtx.extend_satisfiesList_self _ βs _ c hc) ?_
        intro he
        rcases (LftVarConstraint.openFree_endpoints hc).1 δ he with h | h
        · exact hδβ h
        · exact hδC h
      constructor
      · exact .fnPtr hnf hnf' hγ rfl
          (show Value.replaceDead Γ.ctx γ (.fnPtr n C τs τ) = .fnPtr n
            (LftVarConstraint.mapFree g C) (τs.map (Value.mapOptLifetimes g))
            (τ.mapOptLifetimes g) by simp only [Value.replaceDead, Value.mapOptLifetimes, hg])
          (show Value.replaceDead Γ.ctx γ (.fnPtr n C τs' τ') = .fnPtr n
            (LftVarConstraint.mapFree g C) (τs'.map (Value.mapOptLifetimes g))
            (τ'.mapOptLifetimes g) by simp only [Value.replaceDead, Value.mapOptLifetimes, hg])
          hlenm hFr hwβ.1 rfl hδ₁ rfl hlenβ hlive hwβ.1 hsat (fun k hk => (hcomp k hk).2)
          hret.1
      · exact .fnPtr hnf' hnf hγ' rfl
          (show Value.replaceDead Γ.ctx γ (.fnPtr n C τs' τ') = .fnPtr n
            (LftVarConstraint.mapFree g C) (τs'.map (Value.mapOptLifetimes g))
            (τ'.mapOptLifetimes g) by simp only [Value.replaceDead, Value.mapOptLifetimes, hg])
          (show Value.replaceDead Γ.ctx γ (.fnPtr n C τs τ) = .fnPtr n
            (LftVarConstraint.mapFree g C) (τs.map (Value.mapOptLifetimes g))
            (τ.mapOptLifetimes g) by simp only [Value.replaceDead, Value.mapOptLifetimes, hg])
          hlenm.symm hFr' hwβ'.1 rfl hδ₂ rfl hlenβ hlive hwβ'.1 hsat
          (fun k hk => (hcomp k (hlenm ▸ hk)).1) hret.2

/-- **Layout-equivalent types are related both ways by extended subtyping** in every context
    binding no lifetime, every mode and every enclosing shared-loan set, when their lifetimes
    (outside the layout annotations) are not forbidden. -/
theorem ExtSubtype.of_layout {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {v w : Value}
    (h : Value.LayoutEquivalent D v w) (hlc : v.ClosedIn []) (hlc' : w.ClosedIn [])
    (hw : v.WellFormedL D Δ) (hw' : w.WellFormedL D Δ) {Γ : ExtLftCtx} (Α : LftSet)
    (m : ExtSubtypeMode) (hX : Γ.exists = ∅) (hnf : Γ.NoForbidden v) (hnf' : Γ.NoForbidden w) :
    ExtSubtype D Δ Γ Α m v w ∧ ExtSubtype D Δ Γ Α m w v := by
  have key : ∀ N (v w : Value), v.nodes < N → Value.LayoutEquivalent D v w →
      v.ClosedIn [] → w.ClosedIn [] → v.WellFormedL D Δ → w.WellFormedL D Δ →
      ExtLayoutRel D Δ v w := by
    intro N
    induction N with
    | zero => exact fun v _ hv => absurd hv (Nat.not_lt_zero _)
    | succ N ihN =>
        intro v w hv h
        exact ExtLayoutRel.aux hD N ihN h (by omega)
  exact key _ v w (Nat.lt_succ_self _) h hlc hlc' hw hw' Γ Α m hX hnf hnf'

/-! ### Inverting layout equivalence at a known head -/

namespace Value.LayoutEquivalent

variable {D : DeclCtx} {a : Value}

theorem inv_mutBorrow {α : Option LftVar} {p c : Value}
    (h : LayoutEquivalent D a (.mutBorrow α p c)) :
    ∃ p' c', a = .mutBorrow α p' c' ∧ LayoutEquivalent D p' p ∧ LayoutEquivalent D c' c := by
  cases h with
  | refl he => exact ⟨p, c, he, .refl rfl, .refl rfl⟩
  | mutBorrow hv hw hp hc =>
      cases hw
      exact ⟨_, _, hv, hp, hc⟩
  | tuple _ hw | shrBorrow _ hw | mutLoan _ hw | shrLoan _ hw | resBorrow _ hw | resLoan _ hw
  | box _ hw | adt _ hw | cons _ hw | bot _ hw | fnPtr _ hw | ifThenElse _ hw => cases hw

theorem inv_shrBorrow {α : Option LftVar} {τ : Value}
    (h : LayoutEquivalent D a (.shrBorrow α τ)) :
    ∃ τ', a = .shrBorrow α τ' ∧ LayoutEquivalent D τ' τ := by
  cases h with
  | refl he => exact ⟨τ, he, .refl rfl⟩
  | shrBorrow hv hw h =>
      cases hw
      exact ⟨_, hv, h⟩
  | tuple _ hw | mutBorrow _ hw | mutLoan _ hw | shrLoan _ hw | resBorrow _ hw | resLoan _ hw
  | box _ hw | adt _ hw | cons _ hw | bot _ hw | fnPtr _ hw | ifThenElse _ hw => cases hw

theorem inv_mutLoan {α : Option LftVar} {τ : Value}
    (h : LayoutEquivalent D a (.mutLoan α τ)) :
    ∃ τ', a = .mutLoan α τ' ∧ LayoutEquivalent D τ' τ := by
  cases h with
  | refl he => exact ⟨τ, he, .refl rfl⟩
  | mutLoan hv hw h =>
      cases hw
      exact ⟨_, hv, h⟩
  | tuple _ hw | mutBorrow _ hw | shrBorrow _ hw | shrLoan _ hw | resBorrow _ hw | resLoan _ hw
  | box _ hw | adt _ hw | cons _ hw | bot _ hw | fnPtr _ hw | ifThenElse _ hw => cases hw

theorem inv_shrLoan {α : Option LftVar} {τ : Value}
    (h : LayoutEquivalent D a (.shrLoan α τ)) :
    ∃ τ', a = .shrLoan α τ' ∧ LayoutEquivalent D τ' τ := by
  cases h with
  | refl he => exact ⟨τ, he, .refl rfl⟩
  | shrLoan hv hw h =>
      cases hw
      exact ⟨_, hv, h⟩
  | tuple _ hw | mutBorrow _ hw | shrBorrow _ hw | mutLoan _ hw | resBorrow _ hw | resLoan _ hw
  | box _ hw | adt _ hw | cons _ hw | bot _ hw | fnPtr _ hw | ifThenElse _ hw => cases hw

theorem inv_resBorrow {α β : Option LftVar} {p f : Value}
    (h : LayoutEquivalent D a (.resBorrow α p β f)) :
    ∃ p' f', a = .resBorrow α p' β f' ∧ LayoutEquivalent D p' p ∧ LayoutEquivalent D f' f := by
  cases h with
  | refl he => exact ⟨p, f, he, .refl rfl, .refl rfl⟩
  | resBorrow hv hw hp hf =>
      cases hw
      exact ⟨_, _, hv, hp, hf⟩
  | tuple _ hw | mutBorrow _ hw | shrBorrow _ hw | mutLoan _ hw | shrLoan _ hw | resLoan _ hw
  | box _ hw | adt _ hw | cons _ hw | bot _ hw | fnPtr _ hw | ifThenElse _ hw => cases hw

theorem inv_resLoan {α β : Option LftVar} {p c f : Value}
    (h : LayoutEquivalent D a (.resLoan α p c β f)) :
    ∃ p' c' f', a = .resLoan α p' c' β f' ∧ LayoutEquivalent D p' p ∧
      LayoutEquivalent D c' c ∧ LayoutEquivalent D f' f := by
  cases h with
  | refl he => exact ⟨p, c, f, he, .refl rfl, .refl rfl, .refl rfl⟩
  | resLoan hv hw hp hc hf =>
      cases hw
      exact ⟨_, _, _, hv, hp, hc, hf⟩
  | tuple _ hw | mutBorrow _ hw | shrBorrow _ hw | mutLoan _ hw | shrLoan _ hw | resBorrow _ hw
  | box _ hw | adt _ hw | cons _ hw | bot _ hw | fnPtr _ hw | ifThenElse _ hw => cases hw

theorem inv_box {τ : Value} (h : LayoutEquivalent D a (.box τ)) :
    ∃ τ', a = .box τ' ∧ LayoutEquivalent D τ' τ := by
  cases h with
  | refl he => exact ⟨τ, he, .refl rfl⟩
  | box hv hw h =>
      cases hw
      exact ⟨_, hv, h⟩
  | tuple _ hw | mutBorrow _ hw | shrBorrow _ hw | mutLoan _ hw | shrLoan _ hw | resBorrow _ hw
  | resLoan _ hw | adt _ hw | cons _ hw | bot _ hw | fnPtr _ hw | ifThenElse _ hw => cases hw

theorem inv_bot {τ : Value} (h : LayoutEquivalent D a (.bot τ)) :
    ∃ τ', a = .bot τ' ∧ Compat D τ' τ := by
  cases h with
  | refl he => exact ⟨τ, he, .refl rfl⟩
  | bot hv hw h =>
      cases hw
      exact ⟨_, hv, h⟩
  | tuple _ hw | mutBorrow _ hw | shrBorrow _ hw | mutLoan _ hw | shrLoan _ hw | resBorrow _ hw
  | resLoan _ hw | box _ hw | adt _ hw | cons _ hw | fnPtr _ hw | ifThenElse _ hw => cases hw

theorem inv_ifThenElse {s : SymbolId} {τ₀ τ₁ : Value}
    (h : LayoutEquivalent D a (.ifThenElse s τ₀ τ₁)) :
    ∃ τ₀' τ₁', a = .ifThenElse s τ₀' τ₁' ∧ LayoutEquivalent D τ₀' τ₀ ∧
      LayoutEquivalent D τ₁' τ₁ := by
  cases h with
  | refl he => exact ⟨τ₀, τ₁, he, .refl rfl, .refl rfl⟩
  | ifThenElse hv hw h₀ h₁ =>
      cases hw
      exact ⟨_, _, hv, h₀, h₁⟩
  | tuple _ hw | mutBorrow _ hw | shrBorrow _ hw | mutLoan _ hw | shrLoan _ hw | resBorrow _ hw
  | resLoan _ hw | box _ hw | adt _ hw | cons _ hw | bot _ hw | fnPtr _ hw => cases hw

theorem inv_tuple {τs : List Value} (h : LayoutEquivalent D a (.tuple τs)) :
    ∃ τs', a = .tuple τs' ∧ ∃ hlen : τs'.length = τs.length,
      ∀ i (hi : i < τs'.length), LayoutEquivalent D τs'[i] (τs[i]'(hlen ▸ hi)) := by
  cases h with
  | refl he => exact ⟨τs, he, rfl, fun _ _ => .refl rfl⟩
  | tuple hv hw hlen hs =>
      cases hw
      exact ⟨_, hv, hlen, hs⟩
  | mutBorrow _ hw | shrBorrow _ hw | mutLoan _ hw | shrLoan _ hw | resBorrow _ hw
  | resLoan _ hw | box _ hw | adt _ hw | cons _ hw | bot _ hw | fnPtr _ hw
  | ifThenElse _ hw => cases hw

theorem inv_adt {T : String} {αs : List (Option LftVar)} {τs : List Value}
    (h : LayoutEquivalent D a (.adt T αs τs)) :
    ∃ τs', a = .adt T αs τs' ∧ ∃ hlen : τs'.length = τs.length,
      ∀ i (hi : i < τs'.length), LayoutEquivalent D τs'[i] (τs[i]'(hlen ▸ hi)) := by
  cases h with
  | refl he => exact ⟨τs, he, rfl, fun _ _ => .refl rfl⟩
  | adt hv hw _ hlen hs =>
      cases hw
      exact ⟨_, hv, hlen, hs⟩
  | tuple _ hw | mutBorrow _ hw | shrBorrow _ hw | mutLoan _ hw | shrLoan _ hw | resBorrow _ hw
  | resLoan _ hw | box _ hw | cons _ hw | bot _ hw | fnPtr _ hw | ifThenElse _ hw => cases hw

theorem inv_cons {T : String} {n : Nat} {ts υs : List Value}
    (h : LayoutEquivalent D a (.cons T n ts υs)) :
    ∃ ts' υs', a = .cons T n ts' υs' ∧ (∃ hlen : ts'.length = ts.length,
      ∀ i (hi : i < ts'.length), Compat D ts'[i] (ts[i]'(hlen ▸ hi))) ∧
      ∃ hlen : υs'.length = υs.length,
        ∀ i (hi : i < υs'.length), LayoutEquivalent D υs'[i] (υs[i]'(hlen ▸ hi)) := by
  cases h with
  | refl he => exact ⟨ts, υs, he, ⟨rfl, fun _ _ => .refl rfl⟩, rfl, fun _ _ => .refl rfl⟩
  | cons hv hw hlent ht hlen hs =>
      cases hw
      exact ⟨_, _, hv, ⟨hlent, ht⟩, hlen, hs⟩
  | tuple _ hw | mutBorrow _ hw | shrBorrow _ hw | mutLoan _ hw | shrLoan _ hw | resBorrow _ hw
  | resLoan _ hw | box _ hw | adt _ hw | bot _ hw | fnPtr _ hw | ifThenElse _ hw => cases hw

theorem inv_fnPtr {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ : Value}
    (h : LayoutEquivalent D a (.fnPtr n C τs τ)) :
    ∃ τs' τ', a = .fnPtr n C τs' τ' := by
  cases h with
  | refl he => exact ⟨τs, τ, he⟩
  | fnPtr hv hw =>
      cases hw
      exact ⟨_, _, hv⟩
  | tuple _ hw | mutBorrow _ hw | shrBorrow _ hw | mutLoan _ hw | shrLoan _ hw | resBorrow _ hw
  | resLoan _ hw | box _ hw | adt _ hw | cons _ hw | bot _ hw | ifThenElse _ hw => cases hw

theorem inv_lit {l : Literal.Ty} (h : LayoutEquivalent D a (.lit l)) : a = .lit l := by
  cases h with
  | refl he => exact he
  | tuple _ hw | mutBorrow _ hw | shrBorrow _ hw | mutLoan _ hw | shrLoan _ hw | resBorrow _ hw
  | resLoan _ hw | box _ hw | adt _ hw | cons _ hw | bot _ hw | fnPtr _ hw
  | ifThenElse _ hw => cases hw

theorem inv_var {x : String} (h : LayoutEquivalent D a (.var x)) : a = .var x := by
  cases h with
  | refl he => exact he
  | tuple _ hw | mutBorrow _ hw | shrBorrow _ hw | mutLoan _ hw | shrLoan _ hw | resBorrow _ hw
  | resLoan _ hw | box _ hw | adt _ hw | cons _ hw | bot _ hw | fnPtr _ hw
  | ifThenElse _ hw => cases hw

theorem inv_symbolic {s : SymbolId} {l : Literal.Ty}
    (h : LayoutEquivalent D a (.symbolic s l)) : a = .symbolic s l := by
  cases h with
  | refl he => exact he
  | tuple _ hw | mutBorrow _ hw | shrBorrow _ hw | mutLoan _ hw | shrLoan _ hw | resBorrow _ hw
  | resLoan _ hw | box _ hw | adt _ hw | cons _ hw | bot _ hw | fnPtr _ hw
  | ifThenElse _ hw => cases hw

end Value.LayoutEquivalent

end BorrowCheck.BC

end
