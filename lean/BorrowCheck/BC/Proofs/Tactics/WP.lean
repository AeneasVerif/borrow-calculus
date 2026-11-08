module

public import BorrowCheck.BC.EvalStatement
public import BorrowCheck.BC.Proofs.PartialMap
public import BorrowCheck.BC.Proofs.HR.Ctx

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
  refine ⟨{o' | ∃ o ∈ Out_s, o' ∈ cont o}, ?_, ?_⟩
  · refine EvalBlock.seq rfl hr hev ?_ ?_ rfl
    · intro o ho Γ_o Ω_o heq
      subst heq
      have hwp : WPBlock D Δ Γ_o Ω_o b Q := by
        have := hall _ ho
        rwa [SeqPost.unit] at this
      have hcont : cont (.state .unit Γ_o Ω_o) = Classical.choose hwp := by
        simp only [cont, hwp, dif_pos]
      rw [hcont]
      exact (Classical.choose_spec hwp).1
    · intro o _ hne
      obtain ⟨r, Γ_o, Ω_o⟩ := o
      have hr' : r ≠ .unit := by
        intro h
        exact hne Γ_o Ω_o (by rw [h])
      simp only [cont, hr', dif_neg, not_false_eq_true]
  · intro o' ho'
    obtain ⟨o, ho, ho'⟩ := ho'
    obtain ⟨r, Γ_o, Ω_o⟩ := o
    by_cases hu : r = .unit
    · subst hu
      have hwp : WPBlock D Δ Γ_o Ω_o b Q := by
        have := hall _ ho
        rwa [SeqPost.unit] at this
      have hcont : cont (.state .unit Γ_o Ω_o) = Classical.choose hwp := by
        simp only [cont, hwp, dif_pos]
      rw [hcont] at ho'
      exact (Classical.choose_spec hwp).2 o' ho'
    · have hcont : cont (.state r Γ_o Ω_o) = {.state r Γ_o Ω_o} := by
        simp only [cont, hu, dif_neg, not_false_eq_true]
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
  | empty hb hr' hout => exact EvalBlock.empty hb (Relation.ReflTransGen.trans hr hr') hout
  | seq hb hr' hs hcont hnc hout =>
    exact EvalBlock.seq hb (Relation.ReflTransGen.trans hr hr') hs hcont hnc hout

/-- One direct reorganization step before a block. -/
theorem wpBlock_directReorg {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    {b : Block} {Q : Outcome → Prop}
    (hr : DirectReorg D Δ Γ Ω Γ' Ω') (h : WPBlock D Δ Γ' Ω' b Q) :
    WPBlock D Δ Γ Ω b Q :=
  wpBlock_reorg (Relation.ReflTransGen.single hr) h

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
    {p : Place} {rv : Rvalue} {τ_rv τ_dest : Value} {π_dest : Path}
    {Q : Outcome → Prop}
    (hrv : EvalRv D Δ Γ Ω rv τ_rv Ω₁)
    (hacc : EnvAccess Γ Ω₁ p .mut τ_dest π_dest)
    (hforget : Forgettable D Δ Γ ∅ false τ_dest)
    (hcompat : Compat D τ_rv τ_dest)
    (hwrite : EnvWrite Ω₁ π_dest τ_rv Ω₂)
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
    {p : Place} {τ τ_b : Value} {π : Path} {Q : Outcome → Prop}
    (hacc : EnvAccess Γ Ω p .mut (.box τ) π)
    (hforget : Forgettable D Δ Γ ∅ false τ)
    (hcompat : Compat D τ_b (.box τ))
    (hwrite : EnvWrite Ω π (.bot τ_b) Ω')
    (hq : Q (.state .unit Γ Ω')) :
    WPStmt D Δ Γ Ω (.free p) Q :=
  ⟨_, EvalStmt.free rfl hacc hforget hcompat hwrite rfl, by
    intro o ho
    rw [Set.mem_singleton_iff] at ho
    exact ho ▸ hq⟩

open Classical in
theorem wpStmt_switch {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : Place} {π : Path} {τ_lit : Value}
    {branches : PartialMap Literal.Val Block} {fallback : Option Block}
    {Q : Outcome → Prop}
    (hacc : EnvAccess Γ Ω p .immut τ_lit π)
    (hlit : τ_lit.IsLitType)
    (hcover : fallback = none → ∀ lv : Literal.Val, lv.HasType τ_lit → lv ∈ branches)
    (hbranches : ∀ (lv : Literal.Val) b, branches[lv]? = some b → WPBlock D Δ Γ Ω b Q)
    (hfallback : ∀ b, fallback = some b → WPBlock D Δ Γ Ω b Q) :
    WPStmt D Δ Γ Ω (.switch p branches fallback) Q := by
  let outs : Literal.Val → Set Outcome := fun lv =>
    if h : ∃ b, branches[lv]? = some b ∧ WPBlock D Δ Γ Ω b Q then
      Classical.choose (Classical.choose_spec h).2
    else ∅
  let out_other : Set Outcome :=
    if h : ∃ b, fallback = some b ∧ WPBlock D Δ Γ Ω b Q then
      Classical.choose (Classical.choose_spec h).2
    else ∅
  have houts : ∀ lv b, branches[lv]? = some b →
      EvalBlock D Δ Γ Ω b (outs lv) ∧ ∀ o ∈ outs lv, Q o := by
    intro lv b hb
    have hex : ∃ b, branches[lv]? = some b ∧ WPBlock D Δ Γ Ω b Q := ⟨b, hb, hbranches lv b hb⟩
    have hb' : Classical.choose hex = b := by
      exact Option.some.inj ((Classical.choose_spec hex).1.symm.trans hb)
    have hspec := Classical.choose_spec (Classical.choose_spec hex).2
    simp only [outs, hex, dif_pos]
    rw [← hb']
    exact hspec
  have hother : ∀ b, fallback = some b →
      EvalBlock D Δ Γ Ω b out_other ∧ ∀ o ∈ out_other, Q o := by
    intro b hb
    have hex : ∃ b, fallback = some b ∧ WPBlock D Δ Γ Ω b Q := ⟨b, hb, hfallback b hb⟩
    have hb' : Classical.choose hex = b := by
      exact Option.some.inj ((Classical.choose_spec hex).1.symm.trans hb)
    have hspec := Classical.choose_spec (Classical.choose_spec hex).2
    simp only [out_other, hex, dif_pos]
    rw [← hb']
    exact hspec
  refine ⟨{o | Q o ∧ ((∃ (lv : Literal.Val) (b : Block), branches[lv]? = some b ∧ o ∈ outs lv) ∨
      (∃ b, fallback = some b ∧ o ∈ out_other))}, ?_, ?_⟩
  · refine EvalStmt.switch rfl hacc hlit hcover (fun lv b hb => (houts lv b hb).1) ?_
      (fun b hb => (hother b hb).1) ?_
    · intro lv b hb o ho
      exact ⟨(houts lv b hb).2 o ho, Or.inl ⟨lv, b, hb, ho⟩⟩
    · intro b hb o ho
      exact ⟨(hother b hb).2 o ho, Or.inr ⟨b, hb, ho⟩⟩
  · intro o ho
    exact ho.1

/-- Eval-Match-Adt, revealing the existential lifetimes of the constructor `k`
    as the fresh lifetimes `γs k` in its branch, with the environment of each
    branch given by the branch. -/
theorem wpStmt_matchAdtEx {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : Place} {π : Path} {T : String} {τs : List Value} {T_d : TypeDecl}
    {branches : PartialMap Nat Block} {αs : List (Option Lifetime)}
    {γs : Nat → List Lifetime} {Q : Outcome → Prop}
    (hacc : EnvAccess Γ Ω p .immut (.adt T (αs.map LftVar.ofOpt) τs) π)
    (hdecl : D.HasTypeDecl T T_d)
    (hlt : ∀ k ∈ branches, k < T_d.constructors.length)
    (hcover : ∀ n < T_d.constructors.length, n ∈ branches)
    (hbranches : ∀ (k : Nat) b, branches[k]? = some b →
      Fresh (T_d.ctorExists k).length (γs k) Γ.lifetimes ∧
      (T_d.ctorExists k ≠ [] → EnvNoShared Ω π) ∧
      ∃ Ω_k, EnvWrite Ω π (.cons T k τs (T_d.fieldTypes k αs τs ((γs k).map some))) Ω_k ∧
        WPBlock D Δ (Γ.extend (γs k) []) Ω_k b Q) :
    WPStmt D Δ Γ Ω (.match p branches) Q := by
  classical
  let Ωs : Nat → Env := fun k =>
    if h : ∃ b, branches[k]? = some b then
      Classical.choose (hbranches k _ (Classical.choose_spec h)).2.2
    else Ω
  have hΩs : ∀ (k : Nat) b, branches[k]? = some b →
      EnvWrite Ω π (.cons T k τs (T_d.fieldTypes k αs τs ((γs k).map some))) (Ωs k) ∧
        WPBlock D Δ (Γ.extend (γs k) []) (Ωs k) b Q := by
    intro k b hb
    have hex : ∃ b, branches[k]? = some b := ⟨b, hb⟩
    have hb' : Classical.choose hex = b :=
      Option.some.inj ((Classical.choose_spec hex).symm.trans hb)
    have hspec := Classical.choose_spec (hbranches k _ (Classical.choose_spec hex)).2.2
    simp only [Ωs, hex, dif_pos]
    rw [← hb']
    exact hspec
  let outs : Nat → Set Outcome := fun k =>
    if h : ∃ b, branches[k]? = some b ∧
        WPBlock D Δ (Γ.extend (γs k) []) (Ωs k) b Q then
      Classical.choose (Classical.choose_spec h).2
    else ∅
  have houts : ∀ k b, branches[k]? = some b →
      EvalBlock D Δ (Γ.extend (γs k) []) (Ωs k) b (outs k) ∧ ∀ o ∈ outs k, Q o := by
    intro k b hb
    have hex : ∃ b, branches[k]? = some b ∧
        WPBlock D Δ (Γ.extend (γs k) []) (Ωs k) b Q := ⟨b, hb, (hΩs k b hb).2⟩
    have hb' : Classical.choose hex = b :=
      Option.some.inj ((Classical.choose_spec hex).1.symm.trans hb)
    have hspec := Classical.choose_spec (Classical.choose_spec hex).2
    simp only [outs, hex, dif_pos]
    rw [← hb']
    exact hspec
  refine ⟨{o | Q o ∧ ∃ (k : Nat) (b : Block), branches[k]? = some b ∧ o ∈ outs k}, ?_, ?_⟩
  · refine EvalStmt.matchAdt (γs := γs) (Γs := fun k => Γ.extend (γs k) []) rfl hacc hdecl
      hlt hcover (fun k b hb => (hbranches k b hb).1) (fun _ _ _ => rfl)
      (fun k b hb => (hbranches k b hb).2.1) (fun k b hb => (hΩs k b hb).1)
      (fun k b hb => (houts k b hb).1) ?_
    intro k b hb o ho
    exact ⟨(houts k b hb).2 o ho, k, b, hb, ho⟩
  · intro o ho
    exact ho.1

/-- `Eval-Match-Adt` for an ADT none of whose constructors has existential lifetimes
    (the case of the crates written in the syntax): the existential lifetimes `γ⃗_k`
    are empty, `Γ_k = Γ`, and `no_shared` is not required: the instance
    `γ⃗_k = []` of `wpStmt_matchAdtEx`. -/
theorem wpStmt_matchAdt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : Place} {π : Path} {T : String} {τs : List Value} {T_d : TypeDecl}
    {branches : PartialMap Nat Block} {αs : List (Option Lifetime)}
    {Ωs : Nat → Env} {Q : Outcome → Prop}
    (hacc : EnvAccess Γ Ω p .immut (.adt T (αs.map LftVar.ofOpt) τs) π)
    (hdecl : D.HasTypeDecl T T_d)
    (hlt : ∀ k ∈ branches, k < T_d.constructors.length)
    (hcover : ∀ n < T_d.constructors.length, n ∈ branches)
    (hnoex : ∀ n < T_d.constructors.length, T_d.ctorExists n = [])
    (hwrite : ∀ (k : Nat) b, branches[k]? = some b →
      EnvWrite Ω π (.cons T k τs (T_d.fieldTypes k αs τs [])) (Ωs k))
    (hbranches : ∀ (k : Nat) b, branches[k]? = some b → WPBlock D Δ Γ (Ωs k) b Q) :
    WPStmt D Δ Γ Ω (.match p branches) Q := by
  have hnil : ∀ k b, branches[k]? = some b → T_d.ctorExists k = [] := fun k b hb =>
    hnoex k (hlt k (PartialMap.mem_of_getElem? hb))
  refine wpStmt_matchAdtEx (γs := fun _ => []) hacc hdecl hlt hcover
    (fun k b hb => ⟨?_, fun hne => absurd (hnil k b hb) hne, Ωs k, hwrite k b hb, ?_⟩)
  · rw [hnil k b hb]
    exact ⟨rfl, List.nodup_nil, by simp⟩
  · rw [LftCtx.extend_nil_nil]
    exact hbranches k b hb

/-- `Eval-Match-Adt` with the environment of each branch given by the branch. -/
theorem wpStmt_matchAdt' {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : Place} {π : Path} {T : String} {τs : List Value} {T_d : TypeDecl}
    {branches : PartialMap Nat Block} {αs : List (Option Lifetime)}
    {Q : Outcome → Prop}
    (hacc : EnvAccess Γ Ω p .immut (.adt T (αs.map LftVar.ofOpt) τs) π)
    (hdecl : D.HasTypeDecl T T_d)
    (hlt : ∀ k ∈ branches, k < T_d.constructors.length)
    (hcover : ∀ n < T_d.constructors.length, n ∈ branches)
    (hnoex : ∀ n < T_d.constructors.length, T_d.ctorExists n = [])
    (hbranches : ∀ (k : Nat) b, branches[k]? = some b →
      ∃ Ω_k, EnvWrite Ω π (.cons T k τs (T_d.fieldTypes k αs τs [])) Ω_k ∧
        WPBlock D Δ Γ Ω_k b Q) :
    WPStmt D Δ Γ Ω (.match p branches) Q := by
  classical
  let Ωs : Nat → Env := fun k =>
    if h : ∃ b, branches[k]? = some b then Classical.choose (hbranches k _ (Classical.choose_spec h))
    else Ω
  have hΩs : ∀ (k : Nat) b, branches[k]? = some b →
      EnvWrite Ω π (.cons T k τs (T_d.fieldTypes k αs τs [])) (Ωs k) ∧
        WPBlock D Δ Γ (Ωs k) b Q := by
    intro k b hb
    have hex : ∃ b, branches[k]? = some b := ⟨b, hb⟩
    have hb' : Classical.choose hex = b :=
      Option.some.inj ((Classical.choose_spec hex).symm.trans hb)
    have hspec := Classical.choose_spec (hbranches k _ (Classical.choose_spec hex))
    simp only [Ωs, hex, dif_pos]
    rw [← hb']
    exact hspec
  exact wpStmt_matchAdt hacc hdecl hlt hcover hnoex (fun k b hb => (hΩs k b hb).1)
    (fun k b hb => (hΩs k b hb).2)

theorem wpStmt_matchCons {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : Place} {π : Path} {T : String} {n : Nat} {τs υs : List Value}
    {branches : PartialMap Nat Block} {b_l : Block} {Q : Outcome → Prop}
    (hacc : EnvAccess Γ Ω p .immut (.cons T n τs υs) π)
    (hb : branches[n]? = some b_l)
    (hbranch : WPBlock D Δ Γ Ω b_l Q) :
    WPStmt D Δ Γ Ω (.match p branches) Q := by
  obtain ⟨Out_l, hev, hall⟩ := hbranch
  exact ⟨Out_l, EvalStmt.matchCons rfl hacc hb hev (fun _ h => h), hall⟩

theorem lftCtx_le_refl' (Γ : LftCtx) : Γ.Le Γ :=
  ⟨fun _ h => h, fun _ h => h, fun _ _ h => h⟩

/-- The postcondition of a loop body with the loop invariant `(Γ_f, Ω_f)`: the
    body never terminates normally, a `continue 0` re-establishes the invariant,
    and every other outcome, lifted out of the loop, satisfies `Q`. -/
def LoopPost (D : DeclCtx) (Δ : TyVarCtx) (Γ_f : LftCtx) (Ω_f : Env)
    (Q : Outcome → Prop) : Outcome → Prop
  | .state r Γ' Ω' =>
    r ≠ .unit ∧
    (r = .continue 0 → Γ'.Le Γ_f ∧ EnvSubtype D Δ Γ' Ω' Ω_f) ∧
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
    {Q : Outcome → Prop} (hle : Γ'.Le Γ_f) (hsub : EnvSubtype D Δ Γ' Ω' Ω_f) :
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
    (hsub : EnvSubtype D Δ Γ Ω Ω_f)
    (hvalid : Env.AllValidLifetimes Γ_f Ω_f)
    (hbody : WPBlock D Δ Γ_f Ω_f b (LoopPost D Δ Γ_f Ω_f Q)) :
    WPStmt D Δ Γ Ω (.loop b) Q := by
  obtain ⟨Out_b, hev, hall⟩ := hbody
  refine ⟨_, EvalStmt.loop rfl hle hsub hvalid hev ?_ ?_ rfl, ?_⟩
  · intro o ho r Γ' Ω' heq
    subst heq
    exact (hall _ ho).1
  · intro o ho Γ' Ω' heq
    subst heq
    exact (hall _ ho).2.1 rfl
  · intro o' ho'
    obtain ⟨o, ho, hlift⟩ := ho'
    obtain ⟨r, Γ', Ω'⟩ := o
    exact (hall _ ho).2.2 o' hlift

theorem envSubtype_refl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (Ω : Env) :
    EnvSubtype D Δ Γ Ω Ω := by
  unfold EnvSubtype
  induction Ω.bindings with
  | nil => exact List.Forall₂.nil
  | cons p ps ih => exact List.Forall₂.cons ⟨rfl, SubtypeM.refl rfl⟩ ih

/-- `Eval-Loop` with the current state as loop invariant. -/
theorem wpStmt_loop_here {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {b : Block} {Q : Outcome → Prop}
    (hvalid : Env.AllValidLifetimes Γ Ω)
    (hbody : WPBlock D Δ Γ Ω b (LoopPost D Δ Γ Ω Q)) :
    WPStmt D Δ Γ Ω (.loop b) Q :=
  wpStmt_loop (lftCtx_le_refl' Γ) (envSubtype_refl Ω) hvalid hbody

theorem wpStmt_call {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : Place} {f : String} {αs : List Lifetime} {τs : List Value}
    {ops : List Operand} {f_d : FunDecl} {m : Nat} {τ_out τ_dest : Value}
    {π_dest : Path} {Ω' : Env} {Ωs : Nat → Env} {υs : Nat → Value}
    {Q : Outcome → Prop}
    (hdecl : D.HasFunDecl f f_d)
    (hαs : αs.length = f_d.lifetimes.length)
    (hτs : τs.length = f_d.typeVars.length)
    (hm : m = ops.length)
    (hm' : m = f_d.inputs.length)
    (hlive : ∀ α ∈ αs, LftLive Γ α)
    (hτlive : ∀ τ ∈ τs, Value.AllLiveLifetimes Γ τ)
    (hτwf : ∀ τ ∈ τs, Value.WellFormed D Δ τ)
    (hcs : ∀ c ∈ f_d.lifetimeConstraints,
      LftLe Γ (f_d.lftSubst αs c.shorter) (f_d.lftSubst αs c.longer))
    (hmove : ∀ j τ_j, τs[j]? = some τ_j → f_d.moveClause j = true →
      τ_j.isMoveable D Δ)
    (hcopy : ∀ j τ_j, τs[j]? = some τ_j → f_d.copyClause j = true →
      Copyable D Δ τ_j)
    (hforget : ∀ j τ_j, τs[j]? = some τ_j → f_d.forgetClause j = true →
      Forgettable D Δ Γ ∅ false τ_j)
    (hΩ0 : Ωs 0 = Ω)
    (hops : ∀ k < m, ∀ op_k, ops[k]? = some op_k →
      EvalOp D Δ Γ (Ωs k) op_k (υs k) (Ωs (k + 1)))
    (hargs : ∀ k < m, ∀ x τ_k, f_d.inputs[k]? = some (x, τ_k) →
      Subtype D Δ Γ ∅ (υs k) (Value.substFunDecl f_d αs τs τ_k))
    (hout : τ_out = Value.substFunDecl f_d αs τs f_d.output)
    (hacc : EnvAccess Γ (Ωs m) p .mut τ_dest π_dest)
    (hdforget : Forgettable D Δ Γ ∅ false τ_dest)
    (hcompat : Compat D τ_out τ_dest)
    (hwrite : EnvWrite (Ωs m) π_dest τ_out Ω')
    (hq : Q (.state .unit Γ Ω')) :
    WPStmt D Δ Γ Ω (.call p f αs τs ops) Q :=
  ⟨_, EvalStmt.call rfl hdecl hαs hτs hm hm' hlive hτlive hτwf hcs hmove hcopy hforget
    hΩ0 hops hargs hout hacc hdforget hcompat hwrite rfl, by
    intro o ho
    rw [Set.mem_singleton_iff] at ho
    exact ho ▸ hq⟩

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
    Env → List Operand → List Value → Env → Prop where
  | nil : ∀ {Ω Ω' : Env}, Ω' = Ω → EvalOps D Δ Γ Ω [] [] Ω'
  | cons : ∀ {Ω Ω₁ Ω' : Env} {op : Operand} {ops : List Operand} {υ : Value}
      {υs : List Value},
      EvalOp D Δ Γ Ω op υ Ω₁ →
      EvalOps D Δ Γ Ω₁ ops υs Ω' →
      EvalOps D Δ Γ Ω (op :: ops) (υ :: υs) Ω'

theorem EvalOps.functions {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ {Ω Ω' : Env} {ops : List Operand} {υs : List Value},
      EvalOps D Δ Γ Ω ops υs Ω' →
      ∃ (Ωs : Nat → Env) (υf : Nat → Value),
        Ωs 0 = Ω ∧ Ωs ops.length = Ω' ∧ υs.length = ops.length ∧
        (∀ k < ops.length, υs[k]? = some (υf k)) ∧
        (∀ k < ops.length, ∀ op_k, ops[k]? = some op_k →
          EvalOp D Δ Γ (Ωs k) op_k (υf k) (Ωs (k + 1))) := by
  intro Ω Ω' ops υs h
  induction h with
  | @nil Ω₀ Ω₁ heq =>
    refine ⟨fun _ => Ω₁, fun _ => default, heq, rfl, rfl, ?_, ?_⟩
    · intro k hk; exact absurd hk (Nat.not_lt_zero k)
    · intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | @cons Ω Ω₁ Ω' op ops υ υs hop _ ih =>
    obtain ⟨Ωs, υf, h0, hlast, hlen, hυ, hops⟩ := ih
    refine ⟨fun k => match k with | 0 => Ω | k + 1 => Ωs k,
      fun k => match k with | 0 => υ | k + 1 => υf k, rfl, hlast, ?_, ?_, ?_⟩
    · simp [hlen]
    · intro k hk
      cases k with
      | zero => rfl
      | succ k => exact hυ k (by simpa using hk)
    · intro k hk op_k hk'
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk'
        subst hk'
        simp only
        rw [h0]
        exact hop
      | succ k => exact hops k (by simpa using hk) op_k (by simpa using hk')

/-- `Eval-Call` with the operands evaluated by `EvalOps` and the arguments
    related to the inputs by `List.Forall₂`. -/
theorem wpStmt_call' {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : Place} {f : String} {αs : List Lifetime} {τs : List Value}
    {ops : List Operand} {f_d : FunDecl} {υs : List Value} {Ω_m : Env}
    {τ_dest : Value} {π_dest : Path} {Ω' : Env} {Q : Outcome → Prop}
    (hdecl : D.HasFunDecl f f_d)
    (hαs : αs.length = f_d.lifetimes.length)
    (hτs : τs.length = f_d.typeVars.length)
    (hlive : ∀ α ∈ αs, LftLive Γ α)
    (hτlive : ∀ τ ∈ τs, Value.AllLiveLifetimes Γ τ)
    (hτwf : ∀ τ ∈ τs, Value.WellFormed D Δ τ)
    (hcs : ∀ c ∈ f_d.lifetimeConstraints,
      LftLe Γ (f_d.lftSubst αs c.shorter) (f_d.lftSubst αs c.longer))
    (hmove : ∀ j τ_j, τs[j]? = some τ_j → f_d.moveClause j = true →
      τ_j.isMoveable D Δ)
    (hcopy : ∀ j τ_j, τs[j]? = some τ_j → f_d.copyClause j = true →
      Copyable D Δ τ_j)
    (hforget : ∀ j τ_j, τs[j]? = some τ_j → f_d.forgetClause j = true →
      Forgettable D Δ Γ ∅ false τ_j)
    (hops : EvalOps D Δ Γ Ω ops υs Ω_m)
    (hargs : List.Forall₂ (fun υ (xτ : String × Value) =>
      Subtype D Δ Γ ∅ υ (Value.substFunDecl f_d αs τs xτ.2)) υs f_d.inputs)
    (hacc : EnvAccess Γ Ω_m p .mut τ_dest π_dest)
    (hdforget : Forgettable D Δ Γ ∅ false τ_dest)
    (hcompat : Compat D (Value.substFunDecl f_d αs τs f_d.output) τ_dest)
    (hwrite : EnvWrite Ω_m π_dest (Value.substFunDecl f_d αs τs f_d.output) Ω')
    (hq : Q (.state .unit Γ Ω')) :
    WPStmt D Δ Γ Ω (.call p f αs τs ops) Q := by
  obtain ⟨Ωs, υf, h0, hlast, hlen, hυ, hev⟩ := hops.functions
  have hlenin : ops.length = f_d.inputs.length := hlen ▸ hargs.length_eq
  refine wpStmt_call (m := ops.length) (Ωs := Ωs) (υs := υf) hdecl hαs hτs rfl hlenin
    hlive hτlive hτwf hcs hmove hcopy hforget h0 hev ?_ rfl (hlast ▸ hacc) hdforget hcompat
    (hlast ▸ hwrite) hq
  intro k hk x τ_k hin
  have hυk := hυ k hk
  have hk' : k < υs.length := hlen ▸ hk
  have hk'' : k < f_d.inputs.length := hlenin ▸ hk
  have := (List.forall₂_iff_get.mp hargs).2 k hk' hk''
  rw [List.getElem?_eq_getElem hk', Option.some.injEq] at hυk
  rw [List.getElem?_eq_getElem hk'', Option.some.injEq] at hin
  simp only [List.get_eq_getElem] at this
  rw [hυk, hin] at this
  exact this

/-- `Eval-CallPtr` with the operands evaluated by `EvalOps` and the arguments
    related to the opened input types by `List.Forall₂`. -/
theorem wpStmt_callPtr' {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : Place} {op : Operand} {αs : List Lifetime} {ops : List Operand}
    {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ_out : Value}
    {Ω₁ : Env} {υs : List Value} {Ω_m : Env}
    {τ_dest : Value} {π_dest : Path} {Ω' : Env} {Q : Outcome → Prop}
    (hop : EvalOp D Δ Γ Ω op (.fnPtr n C τs τ_out) Ω₁)
    (hn : αs.length = n)
    (hlive : ∀ α ∈ αs, LftLive Γ α)
    (hclosed : LftVarConstraint.Closed (LftVarConstraint.openBody (αs.map some) C))
    (hsat : Γ.SatisfiesList (LftVarConstraint.openFree (αs.map some) C))
    (hτlive : ∀ τ_k ∈ τs, Value.AllLiveLifetimes Γ (τ_k.openBody (αs.map some)))
    (houtlive : Value.AllLiveLifetimes Γ (τ_out.openBody (αs.map some)))
    (hops : EvalOps D Δ Γ Ω₁ ops υs Ω_m)
    (hargs : List.Forall₂ (fun υ τ_k =>
      Subtype D Δ Γ ∅ υ (τ_k.openBody (αs.map some))) υs τs)
    (hacc : EnvAccess Γ Ω_m p .mut τ_dest π_dest)
    (hdforget : Forgettable D Δ Γ ∅ false τ_dest)
    (hcompat : Compat D (τ_out.openBody (αs.map some)) τ_dest)
    (hwrite : EnvWrite Ω_m π_dest (τ_out.openBody (αs.map some)) Ω')
    (hq : Q (.state .unit Γ Ω')) :
    WPStmt D Δ Γ Ω (.callPtr p op αs ops) Q := by
  obtain ⟨Ωs, υf, h0, hlast, hlen, hυ, hev⟩ := hops.functions
  have hlenin : ops.length = τs.length := hlen ▸ hargs.length_eq
  let Ωs' : Nat → Env := fun k => match k with | 0 => Ω | k + 1 => Ωs k
  refine ⟨_, EvalStmt.callPtr (Ωs := Ωs') (υs := υf) (m := ops.length)
    (τs' := τs.map (·.openBody (αs.map some))) rfl rfl (by simpa [Ωs', h0] using hop) hn hlive
    (by simp) ?_ rfl hclosed hsat ?_ houtlive rfl hlenin ?_ ?_ (by simpa [Ωs', hlast] using hacc)
    hdforget hcompat (by simpa [Ωs', hlast] using hwrite) rfl, ?_⟩
  · intro k τ_k hk
    simp [hk]
  · intro τ' hτ'
    obtain ⟨τ_k, hk, rfl⟩ := List.mem_map.mp hτ'
    exact hτlive τ_k hk
  · intro k hk op_k hk'
    exact hev k hk op_k hk'
  · intro k hk τ'_k hk'
    have hυk := hυ k hk
    have hk₁ : k < υs.length := hlen ▸ hk
    have hk₂ : k < τs.length := hlenin ▸ hk
    have := (List.forall₂_iff_get.mp hargs).2 k hk₁ hk₂
    rw [List.getElem?_eq_getElem hk₁, Option.some.injEq] at hυk
    rw [List.getElem?_map, List.getElem?_eq_getElem hk₂] at hk'
    simp only [Option.map_some, Option.some.injEq] at hk'
    simp only [List.get_eq_getElem] at this
    rw [← hk', ← hυk]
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

theorem declCtx_borrowChecks_of {D : DeclCtx}
    (h : ∀ f_d ∈ D.funs, ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf) :
    D.BorrowChecks := by
  intro f f_d hf hwf
  exact h f_d (List.mem_of_find?_eq_some hf) hwf

end BorrowCheck.BC.Tactics

end
