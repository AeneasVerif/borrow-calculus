module

public import BorrowCheck.BC.EvalStatement
public import BorrowCheck.BC.FunDeclWellFormed
public import BorrowCheck.BC.Proofs.Basic
public import BorrowCheck.BC.Proofs.SubstDeclSyntax

@[expose] public section

/-!
# Weakest preconditions for BC statements and blocks

Forward reasoning principles for the borrow-checking tactics
(`BorrowCheck.BC.Tactics`). `WPBlock D Δ Γ Ω b Q` states that the block `b`
evaluates to *some* outcome set all of whose outcomes satisfy `Q`; the lemmas
below decompose it rule by rule, so that a proof of `𝒟 ⊢ f_d ✓` becomes a
symbolic execution of the body in which the outcome sets of the evaluation
judgements never appear.
-/

namespace BorrowCheck.BC.Tactics

open BorrowCheck.BC

/-- The block `b` evaluates, and every outcome satisfies `Q`. -/
def WPBlock (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (b : Block)
    (Q : Outcome → Prop) : Prop :=
  ∃ Out, EvalBlock D Δ Γ Ω b Out ∧ ∀ o ∈ Out, Q o

/-- The statement `s` evaluates, and every outcome satisfies `Q`. -/
def WPStmt (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (s : Statement)
    (Q : Outcome → Prop) : Prop :=
  ∃ Out, EvalStmt D Δ Γ Ω s Out ∧ ∀ o ∈ Out, Q o

/-- The postcondition of a statement followed by the block `b`: a successful
    outcome continues with `b`, any other outcome is final. -/
def SeqPost (D : DeclCtx) (Δ : TyVarCtx) (b : Block) (Q : Outcome → Prop) :
    Outcome → Prop
  | .state r Γ Ω => if r = .unit then WPBlock D Δ Γ Ω b Q else Q (.state r Γ Ω)

theorem SeqPost.unit {D : DeclCtx} {Δ : TyVarCtx} {b : Block} {Q : Outcome → Prop}
    {Γ : LftCtx} {Ω : Env} :
    SeqPost D Δ b Q (.state .unit Γ Ω) = WPBlock D Δ Γ Ω b Q := by
  simp [SeqPost]

theorem SeqPost.of_ne_unit {D : DeclCtx} {Δ : TyVarCtx} {b : Block} {Q : Outcome → Prop}
    {r : Result} {Γ : LftCtx} {Ω : Env} (hr : r ≠ .unit) :
    SeqPost D Δ b Q (.state r Γ Ω) = Q (.state r Γ Ω) := by
  simp [SeqPost, hr]

/-! ### Blocks -/

theorem wpBlock_nil {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    {Q : Outcome → Prop}
    (hr : Reorg D Δ Γ Ω Γ' Ω') (hq : Q (.state .unit Γ' Ω')) :
    WPBlock D Δ Γ Ω [] Q :=
  ⟨{.state .unit Γ' Ω'}, EvalBlock.empty rfl hr rfl, by
    intro o ho
    rw [Set.mem_singleton_iff] at ho
    exact ho ▸ hq⟩

open Classical in
theorem wpBlock_cons {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    {s : Statement} {b : Block} {Q : Outcome → Prop}
    (hr : Reorg D Δ Γ Ω Γ' Ω') (hs : WPStmt D Δ Γ' Ω' s (SeqPost D Δ b Q)) :
    WPBlock D Δ Γ Ω (s :: b) Q := by
  obtain ⟨Out_s, hev, hall⟩ := hs
  let cont : Outcome → Set Outcome := fun o =>
    match o with
    | .state r Γ_o Ω_o =>
      if hu : r = .unit then
        if h : WPBlock D Δ Γ_o Ω_o b Q then Classical.choose h else ∅
      else {.state r Γ_o Ω_o}
  refine ⟨⋃ (o) (_ : o ∈ Out_s), cont o, ?_, ?_⟩
  · refine EvalBlock.seq (cont := fun o _ => cont o) rfl hr hev ?_ ?_ rfl
    · intro o ho Γ_o Ω_o heq
      subst heq
      have hwp : WPBlock D Δ Γ_o Ω_o b Q := by
        have := hall _ ho
        rwa [SeqPost.unit] at this
      have hcont : cont (.state .unit Γ_o Ω_o) = Classical.choose hwp := by
        simp only [cont, hwp, dite_eq_left]
      rw [hcont]
      exact (Classical.choose_spec hwp).1
    · intro o _ hne
      obtain ⟨r, Γ_o, Ω_o⟩ := o
      have hr' : r ≠ .unit := by
        intro h
        exact hne Γ_o Ω_o (by rw [h])
      simp only [cont, hr', dite_eq_right, not_false_eq_true]
  · intro o' ho'
    rw [Set.mem_iUnion] at ho'
    obtain ⟨o, ho'⟩ := ho'
    rw [Set.mem_iUnion] at ho'
    obtain ⟨ho, ho'⟩ := ho'
    obtain ⟨r, Γ_o, Ω_o⟩ := o
    by_cases hu : r = .unit
    · subst hu
      have hwp : WPBlock D Δ Γ_o Ω_o b Q := by
        have := hall _ ho
        rwa [SeqPost.unit] at this
      have hcont : cont (.state .unit Γ_o Ω_o) = Classical.choose hwp := by
        simp only [cont, hwp, dite_eq_left]
      rw [hcont] at ho'
      exact (Classical.choose_spec hwp).2 o' ho'
    · have hcont : cont (.state r Γ_o Ω_o) = {.state r Γ_o Ω_o} := by
        simp only [cont, hu, dite_eq_right, not_false_eq_true]
      rw [hcont, Set.mem_singleton_iff] at ho'
      subst ho'
      have := hall _ ho
      rwa [SeqPost.of_ne_unit hu] at this

/-- A reorganization can be performed before any block: it is absorbed by the
    reorganization of `Eval-Block-Empty` or `Eval-Block-Seq`. -/
theorem wpBlock_reorg {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    {b : Block} {Q : Outcome → Prop}
    (hr : Reorg D Δ Γ Ω Γ' Ω') (h : WPBlock D Δ Γ' Ω' b Q) :
    WPBlock D Δ Γ Ω b Q := by
  obtain ⟨Out, hev, hall⟩ := h
  refine ⟨Out, ?_, hall⟩
  cases hev with
  | empty hb hr' hout => exact EvalBlock.empty hb (Reorg.trans hr hr') hout
  | seq hb hr' hs hcont hnc hout =>
    exact EvalBlock.seq hb (Reorg.trans hr hr') hs hcont hnc hout

/-- One direct reorganization step before a block. -/
theorem wpBlock_directReorg {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    {b : Block} {Q : Outcome → Prop}
    (hr : DirectReorg D Δ Γ Ω Γ' Ω') (h : WPBlock D Δ Γ' Ω' b Q) :
    WPBlock D Δ Γ Ω b Q :=
  wpBlock_reorg hr.toReorg h

/-- Rewrite the lifetime context of a block. -/
theorem wpBlock_congr_lftCtx {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env}
    {b : Block} {Q : Outcome → Prop}
    (heq : Γ = Γ') (h : WPBlock D Δ Γ' Ω b Q) : WPBlock D Δ Γ Ω b Q :=
  heq ▸ h

/-- Rewrite the environment of a block. -/
theorem wpBlock_congr_env {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {b : Block} {Q : Outcome → Prop}
    (heq : Ω = Ω') (h : WPBlock D Δ Γ Ω' b Q) : WPBlock D Δ Γ Ω b Q :=
  heq ▸ h

/-! ### Statements -/

theorem wpStmt_assign {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω₁ Ω₂ : Env}
    {p : Place} {rv : Rvalue} {τ_rv τ_dest : Ty} {π_dest : Path}
    {Q : Outcome → Prop}
    (hrv : EvalRv D Δ Γ Ω rv τ_rv Ω₁)
    (hacc : Env.PlaceProj Γ Ω₁ p .mut τ_dest π_dest)
    (hforget : Forgettable D Δ Γ ∅ false τ_dest)
    (hcompat : Compat D τ_rv τ_dest)
    (hwrite : Env.Write Ω₁ π_dest τ_rv Ω₂)
    (hq : Q (.state .unit Γ Ω₂)) :
    WPStmt D Δ Γ Ω (.assign p rv) Q :=
  ⟨_, EvalStmt.assign rfl hrv hacc hforget hcompat hwrite rfl, by
    intro o ho
    rw [Set.mem_singleton_iff] at ho
    exact ho ▸ hq⟩

theorem wpStmt_abort {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {Q : Outcome → Prop} :
    WPStmt D Δ Γ Ω .abort Q :=
  ⟨∅, EvalStmt.abort rfl rfl, by
    intro o ho
    exact absurd ho (Set.notMem_empty o)⟩

theorem wpStmt_nop {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {Q : Outcome → Prop} (hq : Q (.state .unit Γ Ω)) :
    WPStmt D Δ Γ Ω .nop Q :=
  ⟨_, EvalStmt.nop rfl rfl, by
    intro o ho
    rw [Set.mem_singleton_iff] at ho
    exact ho ▸ hq⟩

theorem wpStmt_return {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {Q : Outcome → Prop} (hq : Q (.state .return Γ Ω)) :
    WPStmt D Δ Γ Ω .return Q :=
  ⟨_, EvalStmt.return rfl rfl, by
    intro o ho
    rw [Set.mem_singleton_iff] at ho
    exact ho ▸ hq⟩

theorem wpStmt_break {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {n : Nat}
    {Q : Outcome → Prop} (hq : Q (.state (.break n) Γ Ω)) :
    WPStmt D Δ Γ Ω (.break n) Q :=
  ⟨_, EvalStmt.break rfl rfl, by
    intro o ho
    rw [Set.mem_singleton_iff] at ho
    exact ho ▸ hq⟩

theorem wpStmt_continue {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {n : Nat}
    {Q : Outcome → Prop} (hq : Q (.state (.continue n) Γ Ω)) :
    WPStmt D Δ Γ Ω (.continue n) Q :=
  ⟨_, EvalStmt.continue rfl rfl, by
    intro o ho
    rw [Set.mem_singleton_iff] at ho
    exact ho ▸ hq⟩

theorem wpStmt_free {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {p : Place} {τ τ_b : Ty} {π : Path} {Q : Outcome → Prop}
    (hacc : Env.PlaceProj Γ Ω p .mut (.box τ) π)
    (hforget : Forgettable D Δ Γ ∅ false τ)
    (hcompat : Compat D τ_b (.box τ))
    (hwrite : Env.Write Ω π (.bot τ_b) Ω')
    (hq : Q (.state .unit Γ Ω')) :
    WPStmt D Δ Γ Ω (.free p) Q :=
  ⟨_, EvalStmt.free rfl hacc hforget hcompat hwrite rfl, by
    intro o ho
    rw [Set.mem_singleton_iff] at ho
    exact ho ▸ hq⟩

/-- `m[k]? = some m[k]` for a key of the partial map `m`. -/
theorem partialMap_getElem?_of_mem {K V : Type} [DecidableEq K] {m : PartialMap K V} {k : K}
    (h : k ∈ m) : m[k]? = some m[k] := by
  change m.lookup k = some (m.get k h)
  simp only [PartialMap.lookup, dite_eq_left (show k ∈ m.dom from h)]

/-- A key with a value is a key of the partial map. -/
theorem partialMap_mem_of_getElem? {K V : Type} [DecidableEq K] {m : PartialMap K V} {k : K}
    {v : V} (h : m[k]? = some v) : k ∈ m := by
  change m.lookup k = some v at h
  unfold PartialMap.lookup at h
  split at h
  · assumption
  · exact absurd h (by simp)

/-- The value of a key is its lookup. -/
theorem partialMap_getElem_of_getElem? {K V : Type} [DecidableEq K] {m : PartialMap K V}
    {k : K} {v : V} (h : m[k]? = some v) : m[k]'(partialMap_mem_of_getElem? h) = v := by
  have := (partialMap_getElem?_of_mem (partialMap_mem_of_getElem? h)).symm.trans h
  exact Option.some.inj this

open Classical in
theorem wpStmt_switch {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : Place} {π : Path} {τ_lit : Ty}
    {branches : PartialMap Literal.Val Block} {fallback : Option Block}
    {Q : Outcome → Prop}
    (hacc : Env.PlaceProj Γ Ω p .immut τ_lit π)
    (hlit : τ_lit.IsLitType)
    (hcover : fallback = none → ∀ lv : Literal.Val, lv.HasType τ_lit → lv ∈ branches)
    (hbranches : ∀ (lv : Literal.Val) b, branches[lv]? = some b → WPBlock D Δ Γ Ω b Q)
    (hfallback : ∀ b, fallback = some b → WPBlock D Δ Γ Ω b Q) :
    WPStmt D Δ Γ Ω (.switch p branches fallback) Q := by
  have hb : ∀ lv (h : lv ∈ branches), WPBlock D Δ Γ Ω branches[lv] Q := fun lv h =>
    hbranches lv _ (partialMap_getElem?_of_mem h)
  let out_other : Set Outcome :=
    if h : ∃ b, fallback = some b ∧ WPBlock D Δ Γ Ω b Q then
      Classical.choose (Classical.choose_spec h).2
    else ∅
  have hother : ∀ b, fallback = some b →
      EvalBlock D Δ Γ Ω b out_other ∧ ∀ o ∈ out_other, Q o := by
    intro b hb
    have hex : ∃ b, fallback = some b ∧ WPBlock D Δ Γ Ω b Q := ⟨b, hb, hfallback b hb⟩
    have hb' : Classical.choose hex = b := by
      exact Option.some.inj ((Classical.choose_spec hex).1.symm.trans hb)
    have hspec := Classical.choose_spec (Classical.choose_spec hex).2
    simp only [out_other, hex, dite_eq_left]
    rw [← hb']
    exact hspec
  refine ⟨{o | Q o}, EvalStmt.switch (Outs := fun lv h => Classical.choose (hb lv h))
    (Out_other := out_other) rfl hacc hlit hcover
    (fun lv h => (Classical.choose_spec (hb lv h)).1)
    (fun lv h o ho => (Classical.choose_spec (hb lv h)).2 o ho)
    (fun b hb => (hother b hb).1) (fun b hb o ho => (hother b hb).2 o ho), fun o ho => ho⟩

/-- The instantiation of the binders of a constructor without existential lifetimes, at no
    existential argument, is the instantiation of the binders of the declaration. -/
theorem TypeDecl.substParamsExists_nil {T_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Ty} (hex : T_d.ctorExists n = []) :
    T_d.substParamsExists n αs τs [] = T_d.substParams αs τs := by
  simp only [TypeDecl.substParamsExists, TypeDecl.substParams, hex, List.append_nil,
    Subst.ofParams, Subst.mk.injEq, and_true]
  funext α
  split
  · rename_i i hi
    have hlt : i < T_d.lifetimes.length := by
      have := (List.findIdx?_eq_some_iff_getElem.mp hi).1
      simpa using this
    simp [hlt]
  · rfl

/-- `Eval-Match-Adt`, revealing the existential lifetimes of the constructor `k` as the
    fresh lifetimes `γs k`. -/
theorem wpStmt_matchAdtEx {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : Place} {π : Path} {T : String} {τs : List Ty} {T_d : TypeDecl}
    {branches : PartialMap Nat Block} {αs : List (Option Lifetime)}
    {γs : Nat → List Lifetime} {Q : Outcome → Prop}
    (hacc : Env.PlaceProj Γ Ω p .immut (.adt T (αs.map LftVar.ofOpt) τs) π)
    (hdecl : D.HasTypeDecl T T_d)
    (hlt : ∀ k ∈ branches, k < T_d.constructors.length)
    (hcover : ∀ n < T_d.constructors.length, n ∈ branches)
    (hbranches : ∀ (k : Nat) b, branches[k]? = some b →
      Fresh (T_d.ctorExists k).length (γs k) Γ.lifetimes ∧
      (T_d.ctorExists k ≠ [] → EnvNoShared Ω π) ∧
      ∃ Ω_k, Env.Write Ω π (.cons T k τs (T_d.fieldTypesExists k αs τs ((γs k).map some)))
          Ω_k ∧
        WPBlock D Δ (Γ.extend (γs k) []) Ω_k b Q) :
    WPStmt D Δ Γ Ω (.match p branches) Q := by
  have hb := fun k (h : k ∈ branches) => hbranches k _ (partialMap_getElem?_of_mem h)
  have hwp : ∀ k (h : k ∈ branches),
      WPBlock D Δ (Γ.extend (γs k) []) (Classical.choose (hb k h).2.2) branches[k] Q :=
    fun k h => (Classical.choose_spec (hb k h).2.2).2
  exact ⟨{o | Q o}, EvalStmt.matchAdt (γs := γs) (Γs := fun k => Γ.extend (γs k) [])
    (σs := fun k => T_d.substParamsExists k αs τs ((γs k).map some))
    (Ωs := fun k h => Classical.choose (hb k h).2.2)
    (Outs := fun k h => Classical.choose (hwp k h)) rfl hacc hdecl hlt hcover
    (fun k h => (hb k h).1) (fun _ _ => rfl) (fun k h => (hb k h).2.1) (fun _ _ => rfl)
    (fun k h => (Classical.choose_spec (hb k h).2.2).1)
    (fun k h => (Classical.choose_spec (hwp k h)).1)
    (fun k h o ho => (Classical.choose_spec (hwp k h)).2 o ho), fun o ho => ho⟩

/-- `Eval-Match-Adt` on a type without existential lifetimes. -/
theorem wpStmt_matchAdt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : Place} {π : Path} {T : String} {τs : List Ty} {T_d : TypeDecl}
    {branches : PartialMap Nat Block} {αs : List (Option Lifetime)}
    {Ωs : Nat → Env} {Q : Outcome → Prop}
    (hacc : Env.PlaceProj Γ Ω p .immut (.adt T (αs.map LftVar.ofOpt) τs) π)
    (hdecl : D.HasTypeDecl T T_d)
    (hlt : ∀ k ∈ branches, k < T_d.constructors.length)
    (hcover : ∀ n < T_d.constructors.length, n ∈ branches)
    (hnoex : ∀ n < T_d.constructors.length, T_d.ctorExists n = [])
    (hwrite : ∀ (k : Nat) b, branches[k]? = some b →
      Env.Write Ω π (.cons T k τs (T_d.fieldTypes k αs τs)) (Ωs k))
    (hbranches : ∀ (k : Nat) b, branches[k]? = some b → WPBlock D Δ Γ (Ωs k) b Q) :
    WPStmt D Δ Γ Ω (.match p branches) Q := by
  have hnil : ∀ k b, branches[k]? = some b → T_d.ctorExists k = [] := fun k b hb =>
    hnoex k (hlt k (partialMap_mem_of_getElem? hb))
  have hext : Γ.extend [] [] = Γ := by
    cases Γ
    simp [LftCtx.extend, LftCtx.kill]
  refine wpStmt_matchAdtEx (γs := fun _ => []) hacc hdecl hlt hcover
    (fun k b hb => ⟨?_, fun hne => absurd (hnil k b hb) hne, Ωs k, ?_, ?_⟩)
  · rw [hnil k b hb]
    exact ⟨rfl, List.nodup_nil, by simp⟩
  · have hσ := TypeDecl.substParamsExists_nil (αs := αs) (τs := τs) (hnil k b hb)
    simp only [List.map_nil, TypeDecl.fieldTypesExists, hσ]
    exact hwrite k b hb
  · rw [hext]
    exact hbranches k b hb

/-- `Eval-Match-Adt` on a type without existential lifetimes, with the environment of
    each branch given by the branch. -/
theorem wpStmt_matchAdt' {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : Place} {π : Path} {T : String} {τs : List Ty} {T_d : TypeDecl}
    {branches : PartialMap Nat Block} {αs : List (Option Lifetime)}
    {Q : Outcome → Prop}
    (hacc : Env.PlaceProj Γ Ω p .immut (.adt T (αs.map LftVar.ofOpt) τs) π)
    (hdecl : D.HasTypeDecl T T_d)
    (hlt : ∀ k ∈ branches, k < T_d.constructors.length)
    (hcover : ∀ n < T_d.constructors.length, n ∈ branches)
    (hnoex : ∀ n < T_d.constructors.length, T_d.ctorExists n = [])
    (hbranches : ∀ (k : Nat) b, branches[k]? = some b →
      ∃ Ω_k, Env.Write Ω π (.cons T k τs (T_d.fieldTypes k αs τs)) Ω_k ∧
        WPBlock D Δ Γ Ω_k b Q) :
    WPStmt D Δ Γ Ω (.match p branches) Q := by
  classical
  let Ωs : Nat → Env := fun k =>
    if h : ∃ b, branches[k]? = some b then Classical.choose (hbranches k _ (Classical.choose_spec h))
    else Ω
  have hΩs : ∀ (k : Nat) b, branches[k]? = some b →
      Env.Write Ω π (.cons T k τs (T_d.fieldTypes k αs τs)) (Ωs k) ∧ WPBlock D Δ Γ (Ωs k) b Q := by
    intro k b hb
    have hex : ∃ b, branches[k]? = some b := ⟨b, hb⟩
    have hb' : Classical.choose hex = b :=
      Option.some.inj ((Classical.choose_spec hex).symm.trans hb)
    have hspec := Classical.choose_spec (hbranches k _ (Classical.choose_spec hex))
    simp only [Ωs, hex, dite_eq_left]
    rw [← hb']
    exact hspec
  exact wpStmt_matchAdt hacc hdecl hlt hcover hnoex (fun k b hb => (hΩs k b hb).1)
    (fun k b hb => (hΩs k b hb).2)

theorem wpStmt_matchCons {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : Place} {π : Path} {T : String} {n : Nat} {τs υs : List Ty}
    {branches : PartialMap Nat Block} {b_l : Block} {Q : Outcome → Prop}
    (hacc : Env.PlaceProj Γ Ω p .immut (.cons T n τs υs) π)
    (hb : branches[n]? = some b_l)
    (hbranch : WPBlock D Δ Γ Ω b_l Q) :
    WPStmt D Δ Γ Ω (.match p branches) Q := by
  obtain ⟨Out_l, hev, hall⟩ := hbranch
  exact ⟨Out_l, EvalStmt.matchCons rfl hacc (partialMap_mem_of_getElem? hb)
    (partialMap_getElem_of_getElem? hb) hev (fun _ h => h), hall⟩

theorem lftCtx_le_refl' (Γ : LftCtx) : Γ.Le Γ :=
  ⟨fun _ h => h, fun _ h => h, fun _ _ h => h⟩

/-- The postcondition of a loop body with the loop invariant `(Γ_f, Ω_f)`: the
    body never terminates normally, a `continue 0` re-establishes the invariant,
    and every other outcome, lifted out of the loop, satisfies `Q`. -/
def LoopPost (D : DeclCtx) (Δ : TyVarCtx) (Γ_f : LftCtx) (Ω_f : Env)
    (Q : Outcome → Prop) : Outcome → Prop
  | .state r Γ' Ω' =>
    r ≠ .unit ∧
    (r = .continue 0 → Γ'.Le Γ_f ∧ Env.Subtype D Δ Γ' Ω' Ω_f) ∧
    (∀ o', (Outcome.state r Γ' Ω').lift = some o' → Q o')

theorem loopPost_return {D : DeclCtx} {Δ : TyVarCtx} {Γ_f Γ' : LftCtx} {Ω_f Ω' : Env}
    {Q : Outcome → Prop} (h : Q (.state .return Γ' Ω')) :
    LoopPost D Δ Γ_f Ω_f Q (.state .return Γ' Ω') := by
  unfold LoopPost
  refine ⟨(by intro h'; cases h'), (by intro h'; cases h'), ?_⟩
  intro o' ho'
  simp only [Outcome.lift, Option.some.injEq] at ho'
  exact ho' ▸ h

theorem loopPost_break_zero {D : DeclCtx} {Δ : TyVarCtx} {Γ_f Γ' : LftCtx} {Ω_f Ω' : Env}
    {Q : Outcome → Prop} (h : Q (.state .unit Γ' Ω')) :
    LoopPost D Δ Γ_f Ω_f Q (.state (.break 0) Γ' Ω') := by
  unfold LoopPost
  refine ⟨(by intro h'; cases h'), (by intro h'; cases h'), ?_⟩
  intro o' ho'
  simp only [Outcome.lift, Option.some.injEq] at ho'
  exact ho' ▸ h

theorem loopPost_break_succ {D : DeclCtx} {Δ : TyVarCtx} {Γ_f Γ' : LftCtx} {Ω_f Ω' : Env}
    {n : Nat} {Q : Outcome → Prop} (h : Q (.state (.break n) Γ' Ω')) :
    LoopPost D Δ Γ_f Ω_f Q (.state (.break (n + 1)) Γ' Ω') := by
  unfold LoopPost
  refine ⟨(by intro h'; cases h'), (by intro h'; cases h'), ?_⟩
  intro o' ho'
  simp only [Outcome.lift, Option.some.injEq] at ho'
  exact ho' ▸ h

theorem loopPost_continue_zero {D : DeclCtx} {Δ : TyVarCtx} {Γ_f Γ' : LftCtx} {Ω_f Ω' : Env}
    {Q : Outcome → Prop} (hle : Γ'.Le Γ_f) (hsub : Env.Subtype D Δ Γ' Ω' Ω_f) :
    LoopPost D Δ Γ_f Ω_f Q (.state (.continue 0) Γ' Ω') := by
  unfold LoopPost
  refine ⟨(by intro h'; cases h'), fun _ => ⟨hle, hsub⟩, ?_⟩
  intro o' ho'
  simp [Outcome.lift] at ho'

theorem loopPost_continue_succ {D : DeclCtx} {Δ : TyVarCtx} {Γ_f Γ' : LftCtx} {Ω_f Ω' : Env}
    {n : Nat} {Q : Outcome → Prop} (h : Q (.state (.continue n) Γ' Ω')) :
    LoopPost D Δ Γ_f Ω_f Q (.state (.continue (n + 1)) Γ' Ω') := by
  unfold LoopPost
  refine ⟨(by intro h'; cases h'), (by intro h'; cases h'), ?_⟩
  intro o' ho'
  simp only [Outcome.lift, Option.some.injEq] at ho'
  exact ho' ▸ h

theorem wpStmt_loop {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ_f : LftCtx} {Ω Ω_f : Env}
    {b : Block} {Q : Outcome → Prop}
    (hle : Γ.Le Γ_f)
    (hsub : Env.Subtype D Δ Γ Ω Ω_f)
    (hvalid : Env.ValidLifetimes Γ_f Ω_f)
    (hbody : WPBlock D Δ Γ_f Ω_f b (LoopPost D Δ Γ_f Ω_f Q)) :
    WPStmt D Δ Γ Ω (.loop b) Q := by
  obtain ⟨Out_b, hev, hall⟩ := hbody
  refine ⟨_, EvalStmt.loop rfl hle hsub hvalid hev ?_ rfl, ?_⟩
  · intro r Γ' Ω' ho
    exact ⟨(hall _ ho).1, (hall _ ho).2.1⟩
  · intro o' ho'
    obtain ⟨o, ho, hlift⟩ := ho'
    obtain ⟨r, Γ', Ω'⟩ := o
    exact (hall _ ho).2.2 o' hlift

theorem envSubtype_refl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (Ω : Env) :
    Env.Subtype D Δ Γ Ω Ω := by
  rcases Ω with ⟨bs⟩
  induction bs with
  | nil => simp [Env.Subtype]
  | cons p ps ih =>
      rcases p with ⟨x, τ⟩
      simp only [Env.Subtype, true_and]
      exact ⟨.refl, ih⟩

/-- `Eval-Loop` with the current state as loop invariant. -/
theorem wpStmt_loop_here {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {b : Block} {Q : Outcome → Prop}
    (hvalid : Env.ValidLifetimes Γ Ω)
    (hbody : WPBlock D Δ Γ Ω b (LoopPost D Δ Γ Ω Q)) :
    WPStmt D Δ Γ Ω (.loop b) Q :=
  wpStmt_loop (lftCtx_le_refl' Γ) (envSubtype_refl Ω) hvalid hbody

/-! ### Branches of a `switch` or a `match` -/

theorem mem_of_lookup_eq_some {K V : Type} [DecidableEq K] {k : K} {v : V} :
    ∀ {l : List (K × V)}, l.lookup k = some v → (k, v) ∈ l
  | [], h => by simp at h
  | (k', v') :: l, h => by
    by_cases hk : k = k'
    · subst hk
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · have hk' : (k == k') = false := by simpa using hk
      simp only [List.lookup, hk'] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)

theorem forall_ofList_intro {K V : Type} [DecidableEq K] {P : K → V → Prop}
    {l : List (K × V)} (h : ∀ kv ∈ l, P kv.1 kv.2) :
    ∀ k v, (PartialMap.ofList l)[k]? = some v → P k v := by
  intro k v hv
  change (PartialMap.ofList l).lookup k = some v at hv
  unfold PartialMap.lookup at hv
  split at hv
  · have hlookup : l.lookup k = some v := by
      rw [← Option.some.inj hv]
      exact (Option.some_get _).symm
    exact h (k, v) (mem_of_lookup_eq_some hlookup)
  · exact absurd hv (by simp)

theorem cover_bool {m : PartialMap Literal.Val Block}
    (ht : Literal.Val.bool true ∈ m) (hf : Literal.Val.bool false ∈ m) :
    ∀ lv : Literal.Val, lv.HasType (.lit .bool) → lv ∈ m := by
  intro lv hlv
  rcases hlv with h | h
  · cases lv with
    | bool b => cases b <;> assumption
    | int _ _ => simp [Literal.Val.toType, Literal.Val.ty] at h
  · cases lv with
    | bool b => simp at h
    | int _ _ => simp at h

/-- Evaluation of a list of operands, from left to right (a helper for the
    premises of `Eval-Call` and `Eval-CallPtr`). -/
inductive EvalOps (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    Env → List Operand → List Ty → Env → Prop where
  | nil : ∀ {Ω Ω' : Env}, Ω' = Ω → EvalOps D Δ Γ Ω [] [] Ω'
  | cons : ∀ {Ω Ω₁ Ω' : Env} {op : Operand} {ops : List Operand} {υ : Ty}
      {υs : List Ty},
      EvalOp D Δ Γ Ω op υ Ω₁ →
      EvalOps D Δ Γ Ω₁ ops υs Ω' →
      EvalOps D Δ Γ Ω (op :: ops) (υ :: υs) Ω'

/-- The environments and values of an evaluation of a list of operands, as the
    lists of `Eval-Call` and `Eval-CallPtr`. -/
theorem EvalOps.lists {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ {Ω Ω' : Env} {ops : List Operand} {υs : List Ty},
      EvalOps D Δ Γ Ω ops υs Ω' →
      ∃ (Ωs : List Env) (hΩs : Ωs.length = ops.length + 1),
        Ωs[0] = Ω ∧ Ωs[ops.length] = Ω' ∧ υs.length = ops.length ∧
        ∀ k (hk : k < ops.length) (hk' : k < υs.length),
          EvalOp D Δ Γ Ωs[k] ops[k] υs[k] Ωs[k + 1] := by
  intro Ω Ω' ops υs h
  induction h with
  | @nil Ω₀ Ω₁ heq =>
    exact ⟨[Ω₁], rfl, heq, rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | @cons Ω Ω₁ Ω' op ops υ υs hop _ ih =>
    obtain ⟨Ωs, hΩs, h0, hlast, hlen, hev⟩ := ih
    refine ⟨Ω :: Ωs, by simp [hΩs], rfl, ?_, by simp [hlen], ?_⟩
    · simpa using hlast
    · intro k hk hk'
      cases k with
      | zero => simpa [h0] using hop
      | succ k =>
          simpa using hev k (by simpa using hk) (by simpa using hk')

/-- `Eval-Call` with the operands evaluated by `EvalOps` and the arguments
    related to the inputs by `List.Forall₂`. -/
theorem wpStmt_call' {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : Place} {f : String} {αs : List Lifetime} {τs : List Ty}
    {ops : List Operand} {f_d : FunDecl} {υs : List Ty} {Ω_m : Env}
    {τ_dest : Ty} {π_dest : Path} {Ω' : Env} {Q : Outcome → Prop}
    (hdecl : D.HasFunDecl f f_d)
    (hαs : αs.length = f_d.lifetimes.length)
    (hτs : τs.length = f_d.typeVars.length)
    (hlive : ∀ α ∈ αs, LftLive Γ α)
    (hτlive : ∀ τ ∈ τs, Ty.LiveLifetimes Γ τ)
    (hτwf : ∀ τ ∈ τs, Ty.WellFormed D Δ τ)
    (hcs : ∀ c ∈ f_d.lifetimeConstraints,
      LftLe Γ (f_d.lftSubst αs c.shorter) (f_d.lftSubst αs c.longer))
    (hmove : ∀ j τ_j, τs[j]? = some τ_j → f_d.varIsMove j = true →
      τ_j.Moveable D Δ)
    (hcopy : ∀ j τ_j, τs[j]? = some τ_j → f_d.varIsCopy j = true →
      Copyable D Δ τ_j)
    (hforget : ∀ j τ_j, τs[j]? = some τ_j → f_d.varIsForget j = true →
      Forgettable D Δ Γ ∅ false τ_j)
    (hops : EvalOps D Δ Γ Ω ops υs Ω_m)
    (hargs : List.Forall₂ (fun υ (xτ : String × Ty) =>
      Subtype D Δ Γ ∅ υ (Ty.substFunDecl f_d αs τs xτ.2)) υs f_d.inputs)
    (hacc : Env.PlaceProj Γ Ω_m p .mut τ_dest π_dest)
    (hdforget : Forgettable D Δ Γ ∅ false τ_dest)
    (hcompat : Compat D (Ty.substFunDecl f_d αs τs f_d.output) τ_dest)
    (hwrite : Env.Write Ω_m π_dest (Ty.substFunDecl f_d αs τs f_d.output) Ω')
    (hq : Q (.state .unit Γ Ω')) :
    WPStmt D Δ Γ Ω (.call p f αs τs ops) Q := by
  obtain ⟨Ωs, hΩs, h0, hlast, hlen, hev⟩ := hops.lists
  have hlenin : ops.length = f_d.inputs.length := hlen ▸ hargs.length_eq
  refine ⟨_, EvalStmt.call (m := ops.length) (Ωs := Ωs) (υs := υs) (Ω' := Ω') rfl hdecl hαs hτs rfl hlenin
    rfl (fun i hi => hlive _ (List.getElem_mem hi))
    (fun j hj => hτlive _ (List.getElem_mem hj)) (fun j hj => hτwf _ (List.getElem_mem hj))
    ?_ (fun j hj => hmove j _ (List.getElem?_eq_getElem hj))
    (fun j hj => hcopy j _ (List.getElem?_eq_getElem hj))
    (fun j hj => hforget j _ (List.getElem?_eq_getElem hj)) hΩs h0 hlen
    (fun k hk => hev k hk (by omega)) ?_ rfl (by rw [hlast]; exact hacc) hdforget ?_ ?_ rfl, ?_⟩
  · intro c hc
    rw [FunDecl.substParams_lft, FunDecl.substParams_lft]
    exact hcs c hc
  · intro k hk
    have hk' : k < υs.length := by omega
    have hk'' : k < f_d.inputs.length := hlenin ▸ hk
    have := (List.forall₂_iff_get.mp hargs).2 k hk' hk''
    simp only [List.get_eq_getElem] at this
    rw [Ty.subst_funSubstParams]
    exact this
  · rw [Ty.subst_funSubstParams]
    exact hcompat
  · rw [hlast, Ty.subst_funSubstParams]
    exact hwrite
  · intro o ho
    rw [Set.mem_singleton_iff] at ho
    exact ho ▸ hq

/-- `Eval-CallPtr` with the operands evaluated by `EvalOps` and the arguments
    related to the opened input types by `List.Forall₂`. -/
theorem wpStmt_callPtr' {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : Place} {op : Operand} {αs : List Lifetime} {ops : List Operand}
    {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ_out : Ty}
    {Ω₁ : Env} {υs : List Ty} {Ω_m : Env}
    {τ_dest : Ty} {π_dest : Path} {Ω' : Env} {Q : Outcome → Prop}
    (hop : EvalOp D Δ Γ Ω op (.fnPtr n C τs τ_out) Ω₁)
    (hn : αs.length = n)
    (hlive : ∀ α ∈ αs, LftLive Γ α)
    (hclosed : LftVarConstraint.Closed (LftVarConstraint.open (αs.map some) 0 C))
    (hsat : Γ.SatisfiesList (LftVarConstraint.openFree (αs.map some) C))
    (hτlive : ∀ τ_k ∈ τs, Ty.LiveLifetimes Γ (τ_k.open (αs.map some)))
    (houtlive : Ty.LiveLifetimes Γ (τ_out.open (αs.map some)))
    (hops : EvalOps D Δ Γ Ω₁ ops υs Ω_m)
    (hargs : List.Forall₂ (fun υ τ_k =>
      Subtype D Δ Γ ∅ υ (τ_k.open (αs.map some))) υs τs)
    (hacc : Env.PlaceProj Γ Ω_m p .mut τ_dest π_dest)
    (hdforget : Forgettable D Δ Γ ∅ false τ_dest)
    (hcompat : Compat D (τ_out.open (αs.map some)) τ_dest)
    (hwrite : Env.Write Ω_m π_dest (τ_out.open (αs.map some)) Ω')
    (hq : Q (.state .unit Γ Ω')) :
    WPStmt D Δ Γ Ω (.callPtr p op αs ops) Q := by
  obtain ⟨Ωs, hΩs, h0, hlast, hlen, hev⟩ := hops.lists
  have hlenin : ops.length = τs.length := hlen ▸ hargs.length_eq
  refine ⟨_, EvalStmt.callPtr (Ωs := Ωs) (υs := υs) (m := ops.length) (Ω' := Ω')
    (τs' := τs.map (·.open (αs.map some))) rfl hΩs (h0 ▸ hop) hn
    (fun i hi => hlive _ (List.getElem_mem hi)) (fun k hk => by simp [hk]) rfl
    (LftVarConstraint.map_toFree_toVar_of_closed hclosed).symm hsat ?_ houtlive rfl hlenin
    (by simp) hlen (fun k hk => hev k hk (by omega)) ?_ (by rw [hlast]; exact hacc)
    hdforget hcompat (by rw [hlast]; exact hwrite) rfl, ?_⟩
  · intro k hk
    simp only [List.getElem_map]
    exact hτlive _ (List.getElem_mem (by simpa using hk))
  · intro k hk
    have hk₁ : k < υs.length := by omega
    have hk₂ : k < τs.length := hlenin ▸ hk
    have := (List.forall₂_iff_get.mp hargs).2 k hk₁ hk₂
    simp only [List.get_eq_getElem] at this
    simp only [List.getElem_map]
    exact this
  · intro o ho
    rw [Set.mem_singleton_iff] at ho
    exact ho ▸ hq

/-! ### Functions and declaration contexts -/

/-- The postcondition of a function body: the condition of `𝒟 ⊢ f_d ✓` on
    every outcome. -/
def FunPost (D : DeclCtx) (f_d : FunDecl) (Γ_f : LftCtx) : Outcome → Prop :=
  fun o =>
    ∃ Γ' Ω',
      o = .state .«return» Γ' Ω' ∧
      (∀ x τ, (x, τ) ∈ f_d.inputs ++ f_d.locals →
        ∃ τ', Ω'.lookupVar x = some (.bot τ')) ∧
      (∃ τ_out, Ω'.lookupVar outVar = some τ_out ∧
        Subtype D f_d.tyVarCtx Γ' ∅ τ_out f_d.output) ∧
      Γ'.Le Γ_f

/-- `x` is bound to a bottom value in `Ω` (computable). -/
def envIsBotVarB (Ω : Env) (x : String) : Bool :=
  match Ω.lookupVar x with
  | some (.bot _) => true
  | _ => false

/-- The postcondition of a function body at a `return`, with the condition on
    the locals (all bottom) checked by computation. -/
theorem funPost_of {D : DeclCtx} {f_d : FunDecl} {Γ_f Γ' : LftCtx} {Ω' : Env}
    (hbot : ((f_d.inputs ++ f_d.locals).all fun p => envIsBotVarB Ω' p.1) = true)
    (hout : ∃ τ_out, Ω'.lookupVar outVar = some τ_out ∧
      Subtype D f_d.tyVarCtx Γ' ∅ τ_out f_d.output)
    (hle : Γ'.Le Γ_f) :
    FunPost D f_d Γ_f (.state .return Γ' Ω') := by
  refine ⟨Γ', Ω', rfl, ?_, hout, hle⟩
  intro x τ hx
  have h := List.all_eq_true.mp hbot (x, τ) hx
  simp only [envIsBotVarB] at h
  split at h
  · rename_i τ' hl
    exact ⟨τ', hl⟩
  · exact absurd h Bool.false_ne_true

theorem borrowChecks_of_wp {D : DeclCtx} {f_d : FunDecl} (hwf : f_d.WellFormed D)
    (h : WPBlock D f_d.tyVarCtx (f_d.lftCtx hwf.validLftCtx) f_d.env f_d.body
      (FunPost D f_d (f_d.lftCtx hwf.validLftCtx))) :
    f_d.BorrowChecks D hwf :=
  h

/-- `borrowChecks_of_wp` with an explicit proof that the constraints are bound,
    so that the lifetime context of the body does not depend on `hwf`. -/
theorem borrowChecks_of_wp' {D : DeclCtx} {f_d : FunDecl} (hwf : f_d.WellFormed D)
    (hv : ∀ c ∈ f_d.lifetimeConstraints, c.shorter ∈ f_d.lifetimes ∧ c.longer ∈ f_d.lifetimes)
    (h : WPBlock D f_d.tyVarCtx (f_d.lftCtx hv) f_d.env f_d.body
      (FunPost D f_d (f_d.lftCtx hv))) :
    f_d.BorrowChecks D hwf :=
  h

theorem declCtx_borrowChecks_of {D : DeclCtx} (hD : D.WellFormed)
    (h : ∀ f_d ∈ D.funs, ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf) :
    D.BorrowChecks :=
  ⟨hD, fun _ f_d hf => h f_d (List.mem_of_find?_eq_some hf) _⟩

end BorrowCheck.BC.Tactics

end
