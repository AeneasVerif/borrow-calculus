/-
  BorrowCheck.LLBCA.Proofs.Sim.Core.HiddenWrite — preservation of `hidden_wf(Γ, Ω)`
  (`Env.HiddenWf`, `doc/Proofs/llbca.typ`, § Lifetime contexts) by the writes of the
  non-reorganization steps.

  - The named-binding point (point 3) follows from the BC view of the current frame,
    which BC computes in `toBC(Γ)`, where the hidden lifetimes are dead: every lifetime
    of a BC type valid there avoids them (`LftCtx.HiddenCtxWf.avoids_of_allValid`), and
    the outer frames are unchanged.
  - The ADT reads (point 2) move with the values: a value wrapped in place
    (Rv-ReservedBorrow, Rv-SharedBorrow-*), or moved out and wrapped in a pushed
    anonymous value (Rv-MutBorrow).
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Core.ToBCTransport

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (Lifetime)

/-- A named binding of the current frame is represented in the BC view. -/
theorem Env.mem_toBC_of_named_curFrame {Ω : Env} {x : String} {v : Value}
    (h : (BC.Binder.named x, v) ∈ Ω.curFrame.bindings) :
    (x, v.toBC) ∈ Ω.toBC.bindings :=
  List.mem_filterMap.mpr ⟨_, h, rfl⟩

/-- Avoidance is invariant under renaming the symbolic identifiers. -/
theorem BCEnvAvoids.substSymbols {Z : Finset Lifetime} {Ω : BC.Env}
    (h : BCEnvAvoids Z Ω) (σ : SymbolId → SymbolId) : BCEnvAvoids Z (Ω.substSymbols σ) := by
  intro p hp z hz hzl
  simp only [BC.Env.substSymbols] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  refine h q hq z hz ?_
  simpa only [bcValue_lifetimes_substSymbols] using hzl

/-- Converse of `BCEnvAvoids.substSymbols`. -/
theorem BCEnvAvoids.of_substSymbols {Z : Finset Lifetime} {Ω : BC.Env}
    {σ : SymbolId → SymbolId} (h : BCEnvAvoids Z (Ω.substSymbols σ)) : BCEnvAvoids Z Ω := by
  intro p hp z hz hzl
  have hm : (p.1, p.2.substSymbols σ) ∈ (Ω.substSymbols σ).bindings := by
    simp only [BC.Env.substSymbols]
    exact List.mem_map_of_mem hp
  refine h _ hm z hz ?_
  simpa only [bcValue_lifetimes_substSymbols] using hzl

theorem BCAvoids.ifThenElse {Z : Finset Lifetime} {s : SymbolId} {τ₀ τ₁ : BC.Value}
    (h₀ : BCAvoids Z τ₀) (h₁ : BCAvoids Z τ₁) : BCAvoids Z (.ifThenElse s τ₀ τ₁) := by
  intro z hz hm
  simp only [BC.Value.lifetimes, Finset.mem_union] at hm
  rcases hm with hm | hm
  · exact h₀ z hz hm
  · exact h₁ z hz hm

/-- Point 3 of `hidden_wf` from the BC view: when the outer frames are unchanged and the
    BC view of the environment avoids `Z`, every named binding avoids `Z`. -/
theorem Env.namedAvoid_of_toBC {Z : Finset Lifetime} {Ω Ω' : Env}
    (hout : Ω'.outFrames = Ω.outFrames)
    (h3 : ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → v.toBC.lifetimes ∩ Z = ∅)
    (hbc : BCEnvAvoids Z Ω'.toBC) :
    ∀ x v, (BC.Binder.named x, v) ∈ Ω'.bindings → v.toBC.lifetimes ∩ Z = ∅ := by
  intro x v hm
  rw [Env.bindings_eq_curFrame_append, List.mem_append] at hm
  rcases hm with hc | ho
  · refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨hzl, hzZ⟩ := Finset.mem_inter.mp hz
    exact hbc _ (Env.mem_toBC_of_named_curFrame hc) z hzZ hzl
  · rw [← Env.outFrames_bindings, hout] at ho
    exact h3 x v (Env.mem_bindings_of_mem_outFrames ho)

/-- A write at a position of the current frame leaves the outer frames unchanged. -/
theorem EnvWrite.outFrames_eq_of_curFrame {Ω Ω' : Env} {π : Path} {v : Value}
    (hi : π.pos < Ω.curFrame.bindings.length) (hw : EnvWrite Ω π v Ω') :
    Ω'.outFrames = Ω.outFrames := by
  cases hw with
  | base hl hv he =>
      subst Ω'
      obtain ⟨es⟩ := Ω
      obtain ⟨i, P⟩ := π
      dsimp only at hi ⊢
      clear hl hv
      induction es generalizing i with
      | nil => simp [Env.curFrame, Env.bindings] at hi
      | cons e es ih =>
          cases e with
          | frame => simp [Env.curFrame, Env.bindings] at hi
          | binding b w =>
              cases i with
              | zero => rfl
              | succ i =>
                  exact ih i (by simpa [Env.curFrame, Env.bindings] using hi)

/-- A non-ADT value without children has no ADT read. -/
theorem Read.not_adt_of_leaf {w : Value} (hleaf : ∀ e, w.childAt e = none)
    (hna : ∀ T n c a t u η p, w ≠ .adt T n c a t u η p) :
    ∀ S T n c a t u η p, ¬ Read w S (.adt T n c a t u η p) := by
  intro S T n c a t u η p hr
  cases S with
  | nil => exact hna _ _ _ _ _ _ _ _ (hr.det (.base rfl rfl)).symm
  | cons e S =>
      rw [Read.cons_iff] at hr
      obtain ⟨child, hchild, -⟩ := hr
      rw [hleaf e] at hchild
      cases hchild

/-- The ADT reads of a non-ADT value with a single child `v` (at `e₀`) are the ADT reads
    of `v`, one element below. -/
theorem Read.adt_of_single_child {w v : Value} {e₀ : PathElem}
    (hna : ∀ T n c a t u η p, w ≠ .adt T n c a t u η p)
    (hch : ∀ e c, w.childAt e = some c → e = e₀ ∧ c = v)
    {S : PathElems} {T : String} {n : Nat} {c : Bool} {a : Option (List (Option Lifetime))}
    {t : List BC.Value} {u : List Value} {η : List Lifetime} {p : Option BC.Value}
    (hr : Read w S (.adt T n c a t u η p)) :
    ∃ S', S = [e₀] ++ S' ∧ Read v S' (.adt T n c a t u η p) := by
  cases S with
  | nil => exact absurd (hr.det (.base rfl rfl)).symm (hna _ _ _ _ _ _ _ _)
  | cons e S =>
      rw [Read.cons_iff] at hr
      obtain ⟨child, hchild, hr⟩ := hr
      obtain ⟨rfl, rfl⟩ := hch e child hchild
      exact ⟨S, rfl, hr⟩

/-- Point 3 of `hidden_wf` survives replacing the root `root` at position `i` by a root
    whose BC view has no more lifetimes. -/
theorem Env.namedAvoid_update {Z : Finset Lifetime} {Ω : Env} {i : Nat} {root out : Value}
    (h3 : ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → v.toBC.lifetimes ∩ Z = ∅)
    (hl : Ω.lookup i = some root) (hto : out.toBC.lifetimes ⊆ root.toBC.lifetimes) :
    ∀ x v, (BC.Binder.named x, v) ∈ (Ω.update i out).bindings →
      v.toBC.lifetimes ∩ Z = ∅ := by
  obtain ⟨⟨b, r⟩, hq, hr⟩ := Option.map_eq_some_iff.mp hl
  change r = root at hr
  subst hr
  intro x v hm
  rw [Env.bindings_update _ _ _ hq] at hm
  rcases List.mem_or_eq_of_mem_set hm with hm | he
  · exact h3 x v hm
  · cases he
    refine Finset.subset_empty.mp ?_
    rw [← h3 x r (List.mem_of_getElem? hq)]
    exact Finset.inter_subset_inter_right hto

/-- Point 3 of `hidden_wf` survives replacing the root `root` at position `i` by a root
    whose BC view only adds lifetimes of a set `W` avoiding `Z`. -/
theorem Env.namedAvoid_update_union {Z W : Finset Lifetime} {Ω : Env} {i : Nat}
    {root out : Value}
    (h3 : ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → v.toBC.lifetimes ∩ Z = ∅)
    (hl : Ω.lookup i = some root) (hto : out.toBC.lifetimes ⊆ root.toBC.lifetimes ∪ W)
    (hW : W ∩ Z = ∅) :
    ∀ x v, (BC.Binder.named x, v) ∈ (Ω.update i out).bindings →
      v.toBC.lifetimes ∩ Z = ∅ := by
  obtain ⟨⟨b, r⟩, hq, hr⟩ := Option.map_eq_some_iff.mp hl
  change r = root at hr
  subst hr
  intro x v hm
  rw [Env.bindings_update _ _ _ hq] at hm
  rcases List.mem_or_eq_of_mem_set hm with hm | he
  · exact h3 x v hm
  · cases he
    have hr3 := h3 x r (List.mem_of_getElem? hq)
    refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨hzl, hzZ⟩ := Finset.mem_inter.mp hz
    rcases Finset.mem_union.mp (hto hzl) with h | h
    · have hm' : z ∈ r.toBC.lifetimes ∩ Z := Finset.mem_inter.mpr ⟨h, hzZ⟩
      rw [hr3] at hm'
      exact Finset.notMem_empty z hm'
    · have hm' : z ∈ W ∩ Z := Finset.mem_inter.mpr ⟨h, hzZ⟩
      rw [hW] at hm'
      exact Finset.notMem_empty z hm'

theorem Value.childAt_ifThenElse {s : SymbolId} {b : Bool} {τ_i_0 τ : BC.Value}
    {t c : Value} {e : PathElem} (h : (Value.ifThenElse s b t τ_i_0 τ).childAt e = some c) :
    e = .ifThenElse ∧ c = t := by
  cases e with
  | ifThenElse =>
      simp only [Value.childAt, Option.some.injEq] at h
      exact ⟨rfl, h.symm⟩
  | var | deref | loan | cycle | bot | field _ => simp [Value.childAt] at h

theorem Value.childAt_shrLoan {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {t c : Value} {e : PathElem} (h : (Value.shrLoan vis ℓ α t).childAt e = some c) :
    e = .loan ∧ c = t := by
  cases e with
  | loan =>
      simp only [Value.childAt, Option.some.injEq] at h
      exact ⟨rfl, h.symm⟩
  | var | deref | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at h

theorem Value.childAt_resLoan {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Value} {τs : List BC.Value} {t c : Value}
    {e : PathElem}
    (h : (Value.resLoan res ℓ α₀ α τ_p t vis β₀ β τ_f τs).childAt e = some c) :
    e = .loan ∧ c = t := by
  cases e with
  | loan =>
      simp only [Value.childAt, Option.some.injEq] at h
      exact ⟨rfl, h.symm⟩
  | var | deref | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at h

theorem Value.childAt_mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Value} {t c : Value} {e : PathElem}
    (h : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p t).childAt e = some c) :
    e = .deref ∧ c = t := by
  cases e with
  | deref =>
      simp only [Value.childAt, Option.some.injEq] at h
      exact ⟨rfl, h.symm⟩
  | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at h

open Classical in
/-- `hidden_wf` survives wrapping the value `v` at `π` in place: the ADT reads of the
    written value at `E ++ S` are the ADT reads of `v` at `S`. The named-binding point is
    a hypothesis. -/
theorem Env.HiddenWf.wrapInPlace {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {v new : Value}
    (E : PathElems) (h : Env.HiddenWf Γ Ω) (hr : EnvRead Ω π v) (hw : EnvWrite Ω π new Ω')
    (hwrap : ∀ {S T n c a t u η p}, Read new S (.adt T n c a t u η p) →
      ∃ S', S = E ++ S' ∧ Read v S' (.adt T n c a t u η p))
    (hnamed : ∀ x w, (BC.Binder.named x, w) ∈ Ω'.bindings →
      w.toBC.lifetimes ∩ Γ.hidden = ∅) :
    Env.HiddenWf Γ Ω' := by
  obtain ⟨pos, P⟩ := π
  let F : Path → Prop := fun q => ∃ S', q = (⟨pos, P⟩ : Path) ++ (E ++ S')
  let g : Path → Path := fun q =>
    if hq : F q then (⟨pos, P⟩ : Path) ++ hq.choose else q
  have hgF : ∀ {S'}, g ((⟨pos, P⟩ : Path) ++ (E ++ S')) = (⟨pos, P⟩ : Path) ++ S' := by
    intro S'
    have hq : F ((⟨pos, P⟩ : Path) ++ (E ++ S')) := ⟨S', rfl⟩
    simp only [g, dif_pos hq]
    have hc : P ++ (E ++ S') = P ++ (E ++ hq.choose) := congrArg Path.projs hq.choose_spec
    rw [← List.append_cancel_left (List.append_cancel_left hc)]
  have hgN : ∀ {q}, ¬ F q → g q = q := fun hq => by simp only [g, dif_neg hq]
  -- an ADT read of `Ω'` below `π` is in the image of `E`
  have hinF : ∀ {S : PathElems} {T n c a t u η p},
      EnvRead Ω' ((⟨pos, P⟩ : Path) ++ S) (.adt T n c a t u η p) →
      F ((⟨pos, P⟩ : Path) ++ S) := by
    intro S T n c a t u η p hr'
    obtain ⟨S', rfl, -⟩ := hwrap (hw.read_append.mp hr')
    exact ⟨S', rfl⟩
  refine h.transferLists g ?_ ?_ hnamed
  · intro q T n c a t u η p hq
    rcases hw.read_cases hq with ⟨hdisj, hr₀⟩ | ⟨S, rfl, hS⟩ | ⟨S, hp, hS, old, hold, hwold⟩
    · have hnF : ¬ F q := by
        rintro ⟨S', rfl⟩
        exact hdisj.1 ⟨rfl, List.prefix_append _ _⟩
      rw [hgN hnF]
      exact ⟨_, _, _, _, _, _, _, hr₀⟩
    · obtain ⟨S', rfl, hS'⟩ := hwrap hS
      rw [hgF]
      exact ⟨_, _, _, _, _, _, _, hr.append hS'⟩
    · have hnF : ¬ F q := by
        rintro ⟨S', rfl⟩
        simp only [HAppend.hAppend, Append.append, Path.mk.injEq] at hp
        have hl := congrArg List.length hp.2
        simp only [List.append_eq, List.length_append] at hl
        exact hS (List.eq_nil_of_length_eq_zero (by omega))
      rw [hgN hnF]
      obtain ⟨υs₀, rfl⟩ := hwold.adt_out_inv hS rfl
      exact ⟨_, _, _, _, _, _, _, hold⟩
  · intro q₁ q₂ T n c a t u η p T' n' c' a' t' u' η' p' hr₁ hr₂ he
    by_cases h₁ : F q₁
    · obtain ⟨S₁, rfl⟩ := h₁
      by_cases h₂ : F q₂
      · obtain ⟨S₂, rfl⟩ := h₂
        rw [hgF, hgF] at he
        simp only [HAppend.hAppend, Append.append, Path.mk.injEq, true_and] at he
        rw [List.append_cancel_left he]
      · rw [hgF, hgN h₂] at he
        subst he
        exact absurd (hinF hr₂) h₂
    · by_cases h₂ : F q₂
      · obtain ⟨S₂, rfl⟩ := h₂
        rw [hgF, hgN h₁] at he
        subst he
        exact absurd (hinF hr₁) h₁
      · rwa [hgN h₁, hgN h₂] at he

/-- `hidden_wf` survives moving the value `v` out of `π` (writing there a value with no
    ADT) into a pushed anonymous value `w` whose ADT reads at `E ++ S` are the ADT reads of
    `v` at `S`. The named-binding point is a hypothesis. -/
theorem Env.HiddenWf.moveWrap {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {v new w : Value}
    (E : PathElems) (h : Env.HiddenWf Γ Ω) (hr : EnvRead Ω π v) (hw : EnvWrite Ω π new Ω')
    (hnew : ∀ S T n c a t u η p, ¬ Read new S (.adt T n c a t u η p))
    (hwrap : ∀ {S T n c a t u η p}, Read w S (.adt T n c a t u η p) →
      ∃ S', S = E ++ S' ∧ Read v S' (.adt T n c a t u η p))
    (hnamed : ∀ x u, (BC.Binder.named x, u) ∈ Ω'.bindings →
      u.toBC.lifetimes ∩ Γ.hidden = ∅) :
    Env.HiddenWf Γ (Env.consAnon w Ω') := by
  obtain ⟨pos, P⟩ := π
  have hback : ∀ {π' : Path} {T : String} {n : Nat} {c : Bool}
      {a : Option (List (Option Lifetime))} {t : List BC.Value} {u : List Value}
      {η : List Lifetime} {p : Option BC.Value},
      EnvRead Ω' π' (.adt T n c a t u η p) →
      ∃ u₀, EnvRead Ω π' (.adt T n c a t u₀ η p) := by
    intro π' T n c a t u η p hr'
    rcases hw.read_cases hr' with ⟨-, hr₀⟩ | ⟨S, -, hS⟩ | ⟨S, -, hS, old, hold, hwold⟩
    · exact ⟨_, hr₀⟩
    · exact absurd hS (hnew _ _ _ _ _ _ _ _ _)
    · obtain ⟨u₀, rfl⟩ := hwold.adt_out_inv hS rfl
      exact ⟨u₀, hold⟩
  have hbelow : ∀ {S : PathElems} {T : String} {n : Nat} {c : Bool}
      {a : Option (List (Option Lifetime))} {t : List BC.Value} {u : List Value}
      {η : List Lifetime} {p : Option BC.Value},
      ¬ EnvRead Ω' ⟨pos, P ++ S⟩ (.adt T n c a t u η p) :=
    fun hr' => hnew _ _ _ _ _ _ _ _ _ (hw.read_append.mp hr')
  have htail : ∀ {k : Nat} {S : PathElems} {r : Value},
      EnvRead (Env.consAnon w Ω') ⟨k + 1, S⟩ r → EnvRead Ω' ⟨k, S⟩ r := by
    intro k S r hr'
    cases hr' with
    | base hl hr' =>
        refine .base ?_ hr'
        change ((Env.consAnon w Ω').bindings[k + 1]?).map Prod.snd = _ at hl
        rw [Env.bindings_consAnon, List.getElem?_cons_succ] at hl
        exact hl
  have hhead : ∀ {S : PathElems} {r : Value},
      EnvRead (Env.consAnon w Ω') ⟨0, S⟩ r → Read w S r := by
    intro S r hr'
    cases hr' with
    | base hl hr' =>
        simp only [Env.lookup, Env.bindings_consAnon, List.getElem?_cons_zero,
          Option.map_some, Option.some.injEq] at hl
        subst hl
        exact hr'
  refine h.transferLists
    (fun π' => if π'.pos = 0 then ⟨pos, P ++ π'.projs.drop E.length⟩ else
      ⟨π'.pos - 1, π'.projs⟩) ?_ ?_ ?_
  · intro π' T n c a t u η p hr'
    rcases π' with ⟨_ | k, S⟩
    · obtain ⟨S', rfl, hS'⟩ := hwrap (hhead hr')
      refine ⟨T, n, c, a, t, u, p, ?_⟩
      simp only [↓reduceIte, List.drop_left]
      exact hr.append hS'
    · obtain ⟨u₀, hr₀⟩ := hback (htail hr')
      exact ⟨_, _, _, _, _, _, _, by simpa using hr₀⟩
  · intro π₁ π₂ T n c a t u η p T' n' c' a' t' u' η' p' hr₁ hr₂ he
    rcases π₁ with ⟨_ | k₁, S₁⟩
    · obtain ⟨S₁', rfl, -⟩ := hwrap (hhead hr₁)
      rcases π₂ with ⟨_ | k₂, S₂⟩
      · obtain ⟨S₂', rfl, -⟩ := hwrap (hhead hr₂)
        simp only [↓reduceIte, List.drop_left, Path.mk.injEq, List.append_cancel_left_eq,
          true_and] at he
        rw [he]
      · simp only [↓reduceIte, List.drop_left, Nat.add_one_ne_zero, Nat.add_sub_cancel,
          Path.mk.injEq] at he
        obtain ⟨hk, hS⟩ := he
        have h₂ := htail hr₂
        rw [← hk, ← hS] at h₂
        exact (hbelow h₂).elim
    · rcases π₂ with ⟨_ | k₂, S₂⟩
      · obtain ⟨S₂', rfl, -⟩ := hwrap (hhead hr₂)
        simp only [↓reduceIte, List.drop_left, Nat.add_one_ne_zero, Nat.add_sub_cancel,
          Path.mk.injEq] at he
        obtain ⟨hk, hS⟩ := he
        have h₁ := htail hr₁
        rw [hk, hS] at h₁
        exact (hbelow h₁).elim
      · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Path.mk.injEq] at he
        rw [he.1, he.2]
  · intro x u hm
    rw [Env.bindings_consAnon] at hm
    rcases List.mem_cons.mp hm with he | hm
    · cases he
    · exact hnamed x u hm

/-- `hidden_wf` after Rv-SharedBorrow-Borrow / -Loan: a hidden shared loan wraps the
    value `v_a` in place (its BC view is unchanged) and the new shared borrow, which holds
    no ADT, is pushed. -/
theorem hiddenWf_hiddenWrap_consAnon {Γ : LftCtx} {Ω : Env} {π : Path} {root out v_a : Value}
    {ℓ ℓ' : LoanId} {β' : Option Lifetime} {β₀ : Lifetime} {τ₀ τ : BC.Value}
    {β : Option Lifetime}
    (h : Env.HiddenWf Γ (Env.consAnonList [] Ω)) (hl : Ω.lookup π.pos = some root)
    (hr : Read root π.projs v_a) (hw : Write root π.projs (.shrLoan false ℓ β' v_a) out) :
    Env.HiddenWf Γ (Env.consAnonList [.shrBorrow ℓ' β₀ τ₀ β τ] (Ω.update π.pos out)) := by
  rw [Env.consAnonList_nil] at h
  have hto : out.toBC = root.toBC := hw.toBC_congr hr (by simp only [Value.toBC])
  have hw' : Env.HiddenWf Γ (Ω.update π.pos out) :=
    h.wrapInPlace [.loan] (.base hl hr) (.base hl hw rfl)
      (fun hS => Read.adt_of_single_child (fun _ _ _ _ _ _ _ _ he => by cases he)
        (fun _ _ hc => Value.childAt_shrLoan hc) hS)
      (Env.namedAvoid_update h.2.2 hl (by rw [hto]))
  exact hw'.consAnon_leaf (fun e => by simp [Value.childAt])
    (fun _ _ _ _ _ _ _ _ he => by cases he)

theorem EnvRead.consAnon_succ_iff {Ω : Env} {x r : Value} {k : Nat} {S : PathElems} :
    EnvRead (Env.consAnon x Ω) ⟨k + 1, S⟩ r ↔ EnvRead Ω ⟨k, S⟩ r := by
  constructor
  · intro h
    cases h with
    | base hl hr =>
        refine .base ?_ hr
        change ((Env.consAnon x Ω).bindings[k + 1]?).map Prod.snd = _ at hl
        rw [Env.bindings_consAnon, List.getElem?_cons_succ] at hl
        exact hl
  · intro h
    cases h with
    | base hl hr =>
        refine .base ?_ hr
        change ((Env.consAnon x Ω).bindings[k + 1]?).map Prod.snd = _
        rw [Env.bindings_consAnon, List.getElem?_cons_succ]
        exact hl

theorem EnvRead.consAnon_zero_iff {Ω : Env} {x r : Value} {S : PathElems} :
    EnvRead (Env.consAnon x Ω) ⟨0, S⟩ r ↔ Read x S r := by
  constructor
  · intro h
    cases h with
    | base hl hr =>
        simp only [Env.lookup, Env.bindings_consAnon, List.getElem?_cons_zero,
          Option.map_some, Option.some.injEq] at hl
        subst hl
        exact hr
  · intro h
    exact .base (by simp [Env.lookup, Env.bindings_consAnon]) h

open Classical in
/-- `hidden_wf` survives an assignment: the held value `x` (at position `0`) is written at
    `π`, and the overwritten value `y` is pushed in its place. The named-binding point is a
    hypothesis. -/
theorem Env.HiddenWf.swapInto {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {x y : Value}
    (h : Env.HiddenWf Γ (Env.consAnon x Ω)) (hr : EnvRead Ω π y) (hw : EnvWrite Ω π x Ω')
    (hnamed : ∀ z u, (BC.Binder.named z, u) ∈ Ω'.bindings →
      u.toBC.lifetimes ∩ Γ.hidden = ∅) :
    Env.HiddenWf Γ (Env.consAnon y Ω') := by
  obtain ⟨pos, P⟩ := π
  let F : Path → Prop := fun q => ∃ S', q = ⟨pos + 1, P ++ S'⟩
  let g : Path → Path := fun q =>
    if q.pos = 0 then ⟨pos + 1, P ++ q.projs⟩ else
      if hq : F q then ⟨0, hq.choose⟩ else q
  have hg0 : ∀ {S}, g ⟨0, S⟩ = ⟨pos + 1, P ++ S⟩ := fun {S} => by simp only [g, ↓reduceIte]
  have hgF : ∀ {S'}, g ⟨pos + 1, P ++ S'⟩ = ⟨0, S'⟩ := by
    intro S'
    have hq : F ⟨pos + 1, P ++ S'⟩ := ⟨S', rfl⟩
    simp only [g, Nat.add_one_ne_zero, ↓reduceIte, dif_pos hq]
    have hc : P ++ S' = P ++ hq.choose := congrArg Path.projs hq.choose_spec
    rw [← List.append_cancel_left hc]
  have hgN : ∀ {q : Path}, q.pos ≠ 0 → ¬ F q → g q = q := by
    intro q h0 hq
    simp only [g, h0, ↓reduceIte, dif_neg hq]
  refine h.transferLists g ?_ ?_ ?_
  · intro q T n c a t u η p hq
    rcases q with ⟨_ | k, S⟩
    · rw [hg0]
      refine ⟨T, n, c, a, t, u, p, EnvRead.consAnon_succ_iff.mpr ?_⟩
      exact hr.append (EnvRead.consAnon_zero_iff.mp hq)
    · have hq' := EnvRead.consAnon_succ_iff.mp hq
      by_cases hF : F ⟨k + 1, S⟩
      · obtain ⟨S', he⟩ := hF
        simp only [Path.mk.injEq, Nat.add_right_cancel_iff] at he
        obtain ⟨rfl, rfl⟩ := he
        rw [hgF]
        exact ⟨T, n, c, a, t, u, p,
          EnvRead.consAnon_zero_iff.mpr (hw.read_append.mp hq')⟩
      · rw [hgN (Nat.add_one_ne_zero k) hF]
        rcases hw.read_cases hq' with ⟨-, hr₀⟩ | ⟨S', he, -⟩ | ⟨S', -, hS, old, hold, hwold⟩
        · exact ⟨T, n, c, a, t, u, p, EnvRead.consAnon_succ_iff.mpr hr₀⟩
        · simp only [HAppend.hAppend, Append.append, Path.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact absurd ⟨S', rfl⟩ hF
        · obtain ⟨u₀, rfl⟩ := hwold.adt_out_inv hS rfl
          exact ⟨T, n, c, a, t, u₀, p, EnvRead.consAnon_succ_iff.mpr hold⟩
  · intro q₁ q₂ T n c a t u η p T' n' c' a' t' u' η' p' hr₁ hr₂ he
    have key : ∀ {q : Path}, (g q).pos = 0 ↔ (q.pos ≠ 0 ∧ F q) := by
      intro q
      rcases q with ⟨_ | k, S⟩
      · simp only [hg0, Nat.add_one_ne_zero, ne_eq, not_true_eq_false, false_and]
      · by_cases hF : F ⟨k + 1, S⟩
        · obtain ⟨S', he⟩ := hF
          simp only [Path.mk.injEq, Nat.add_right_cancel_iff] at he
          obtain ⟨rfl, rfl⟩ := he
          simp only [hgF, ne_eq, Nat.add_one_ne_zero, not_false_eq_true, true_and]
          exact ⟨fun _ => ⟨S', rfl⟩, fun _ => trivial⟩
        · simp only [hgN (Nat.add_one_ne_zero k) hF, Nat.add_one_ne_zero, ne_eq,
            not_false_eq_true, true_and, hF]
    rcases q₁ with ⟨_ | k₁, S₁⟩
    · rcases q₂ with ⟨_ | k₂, S₂⟩
      · rw [hg0, hg0] at he
        simp only [Path.mk.injEq, List.append_cancel_left_eq, true_and] at he
        rw [he]
      · by_cases hF : F ⟨k₂ + 1, S₂⟩
        · have h0 := key.mpr ⟨Nat.add_one_ne_zero k₂, hF⟩
          rw [← he, hg0] at h0
          exact absurd h0 (Nat.add_one_ne_zero pos)
        · rw [hg0, hgN (Nat.add_one_ne_zero k₂) hF] at he
          exact absurd ⟨S₁, he.symm⟩ hF
    · rcases q₂ with ⟨_ | k₂, S₂⟩
      · by_cases hF : F ⟨k₁ + 1, S₁⟩
        · have h0 := key.mpr ⟨Nat.add_one_ne_zero k₁, hF⟩
          rw [he, hg0] at h0
          exact absurd h0 (Nat.add_one_ne_zero pos)
        · rw [hg0, hgN (Nat.add_one_ne_zero k₁) hF] at he
          exact absurd ⟨S₂, he⟩ hF
      · by_cases hF₁ : F ⟨k₁ + 1, S₁⟩
        · obtain ⟨S₁', he₁⟩ := hF₁
          simp only [Path.mk.injEq, Nat.add_right_cancel_iff] at he₁
          obtain ⟨rfl, rfl⟩ := he₁
          by_cases hF₂ : F ⟨k₂ + 1, S₂⟩
          · obtain ⟨S₂', he₂⟩ := hF₂
            simp only [Path.mk.injEq, Nat.add_right_cancel_iff] at he₂
            obtain ⟨rfl, rfl⟩ := he₂
            rw [hgF, hgF] at he
            simp only [Path.mk.injEq, true_and] at he
            rw [he]
          · have h0 := key.mpr ⟨Nat.add_one_ne_zero k₁, ⟨S₁', rfl⟩⟩
            rw [he, hgN (Nat.add_one_ne_zero k₂) hF₂] at h0
            exact absurd h0 (Nat.add_one_ne_zero k₂)
        · by_cases hF₂ : F ⟨k₂ + 1, S₂⟩
          · have h0 := key.mpr ⟨Nat.add_one_ne_zero k₂, hF₂⟩
            rw [← he, hgN (Nat.add_one_ne_zero k₁) hF₁] at h0
            exact absurd h0 (Nat.add_one_ne_zero k₁)
          · rwa [hgN (Nat.add_one_ne_zero k₁) hF₁, hgN (Nat.add_one_ne_zero k₂) hF₂] at he
  · intro z u hm
    rw [Env.bindings_consAnon] at hm
    rcases List.mem_cons.mp hm with he | hm
    · cases he
    · exact hnamed z u hm

end BorrowCheck.LLBCA

end
