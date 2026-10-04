/-
  Facts about LLBCα symbolic expansion `Value.expand`/`Env.expand`
  (doc/Proofs/llbca.typ, Eval-Switch-Symbolic): environment structure,
  commutation with the conversion to BC, lifetimes, and read pullback.
-/
module

public import BorrowCheck.BC.Proofs.Expand
public import BorrowCheck.LLBCA.Proofs.SimpIfs

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Every visible literal annotated with `s` inside `v`, including hidden
    payloads, has the value `c`. -/
def Value.TagsAgree (s : SymbolId) (c : Bool) (v : Value) : Prop :=
  ∀ {P : PathElems} {l : Literal}, Read v P (.lit (some (s, true)) l) → l.lit = .bool c

/-- Every visible literal annotated with `s` in the environment has the value `c`. -/
def Env.TagsAgree (s : SymbolId) (c : Bool) (Ω : Env) : Prop :=
  ∀ {π : Path} {l : Literal}, EnvRead Ω π (.lit (some (s, true)) l) → l.lit = .bool c

/-- Expansion relates every binding to itself or to its expansion, keeping the
    binders: it only expands the named bindings of the current frame. -/
theorem Env.expand_bindings_rel (s : SymbolId) (c : Bool) (Ω : Env) :
    List.Forall₂ (fun p q : Binder × Value => p.1 = q.1 ∧ (q.2 = p.2.expand s c ∨ q.2 = p.2))
      Ω.bindings (Ω.expand s c).bindings := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => exact .nil
      | cons e es ih =>
          cases e with
          | frame =>
              exact List.forall₂_same.mpr (fun p _ => ⟨rfl, Or.inr rfl⟩)
          | binding b v =>
              cases b with
              | named x => exact .cons ⟨rfl, Or.inl rfl⟩ ih
              | anon => exact .cons ⟨rfl, Or.inr rfl⟩ ih

private theorem forall₂_getElem? {α : Type} {R : α → α → Prop} :
    ∀ {l₁ l₂ : List α}, List.Forall₂ R l₁ l₂ → ∀ i : Nat,
      (l₁[i]? = none ∧ l₂[i]? = none) ∨ ∃ a b, l₁[i]? = some a ∧ l₂[i]? = some b ∧ R a b
  | _, _, .nil, _ => Or.inl ⟨rfl, rfl⟩
  | _, _, .cons h _, 0 => Or.inr ⟨_, _, rfl, rfl, h⟩
  | _, _, .cons _ ht, i + 1 => forall₂_getElem? ht i

theorem Env.lookup_expand_of {s : SymbolId} {c : Bool} {Ω : Env} {i : Nat} {x : Value}
    (h : (Ω.expand s c).lookup i = some x) :
    ∃ v, Ω.lookup i = some v ∧ (x = v.expand s c ∨ x = v) := by
  simp only [Env.lookup] at h ⊢
  rcases forall₂_getElem? (Env.expand_bindings_rel s c Ω) i with ⟨-, h₂⟩ | ⟨a, b, h₁, h₂, hr⟩
  · rw [h₂] at h
    cases h
  · rw [h₂] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact ⟨a.2, by rw [h₁]; rfl, hr.2⟩

theorem Env.lookup_expand_to {s : SymbolId} {c : Bool} {Ω : Env} {i : Nat} {v : Value}
    (h : Ω.lookup i = some v) :
    ∃ x, (Ω.expand s c).lookup i = some x ∧ (x = v.expand s c ∨ x = v) := by
  simp only [Env.lookup] at h ⊢
  rcases forall₂_getElem? (Env.expand_bindings_rel s c Ω) i with ⟨h₁, -⟩ | ⟨a, b, h₁, h₂, hr⟩
  · rw [h₁] at h
    cases h
  · rw [h₁] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact ⟨b.2, by rw [h₂]; rfl, hr.2⟩

theorem Env.mem_bindings_expand {s : SymbolId} {c : Bool} {Ω : Env} {q : Binder × Value}
    (hq : q ∈ (Ω.expand s c).bindings) :
    ∃ p ∈ Ω.bindings, p.1 = q.1 ∧ (q.2 = p.2.expand s c ∨ q.2 = p.2) := by
  have key : ∀ {ps qs : List (Binder × Value)},
      List.Forall₂ (fun p q : Binder × Value =>
        p.1 = q.1 ∧ (q.2 = p.2.expand s c ∨ q.2 = p.2)) ps qs →
      q ∈ qs → ∃ p ∈ ps, p.1 = q.1 ∧ (q.2 = p.2.expand s c ∨ q.2 = p.2) := by
    intro ps qs h
    induction h with
    | nil => intro hm; cases hm
    | @cons p q' ps qs hpq _ ih =>
        intro hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨p, List.mem_cons_self .., hpq⟩
        · obtain ⟨p', hp', hr⟩ := ih hm
          exact ⟨p', List.mem_cons_of_mem _ hp', hr⟩
  exact key (Env.expand_bindings_rel s c Ω) hq

/-- A binding of the expanded environment sits at the position of a binding of the
    original one, expanded or left as is. -/
theorem Env.mem_bindings_expand_idx {s : SymbolId} {c : Bool} {Ω : Env} {q : Binder × Value}
    (hq : q ∈ (Ω.expand s c).bindings) :
    ∃ i v, Ω.lookup i = some v ∧ (Ω.expand s c).lookup i = some q.2 ∧
      (q.2 = v.expand s c ∨ q.2 = v) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
  rcases forall₂_getElem? (Env.expand_bindings_rel s c Ω) i with ⟨-, h₂⟩ | ⟨a, b, h₁, h₂, hr⟩
  · rw [h₂] at hi
    cases hi
  · rw [h₂] at hi
    cases hi
    exact ⟨i, a.2, by simp only [Env.lookup, h₁, Option.map_some],
      by simp only [Env.lookup, h₂, Option.map_some], hr.2⟩

/-- Expansion leaves the anonymous bindings untouched. -/
theorem Env.mem_bindings_expand_anon {s : SymbolId} {c : Bool} {Ω : Env} {v : Value}
    (h : (BC.Binder.anon, v) ∈ (Ω.expand s c).bindings) : (BC.Binder.anon, v) ∈ Ω.bindings := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => exact h
      | cons e es ih =>
          cases e with
          | frame => exact h
          | binding b w =>
              cases b with
              | named x =>
                  rcases List.mem_cons.mp h with he | h
                  · cases he
                  · exact List.mem_cons_of_mem _ (ih h)
              | anon =>
                  rcases List.mem_cons.mp h with he | h
                  · rw [he]
                    exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem _ (ih h)

/-- Expansion leaves the outer frames untouched. -/
theorem Env.expand_outFrames (s : SymbolId) (c : Bool) (Ω : Env) :
    (Ω.expand s c).outFrames = Ω.outFrames := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v =>
              cases b with
              | named x => exact ih
              | anon => exact ih

theorem Env.TagsAgree.lookup {s : SymbolId} {c : Bool} {Ω : Env}
    (h : Ω.TagsAgree s c) {i : Nat} {v : Value} (hl : Ω.lookup i = some v) :
    v.TagsAgree s c :=
  fun hr => h (π := ⟨i, _⟩) (.base hl hr)

theorem Env.TagsAgree.mem {s : SymbolId} {c : Bool} {Ω : Env}
    (h : Ω.TagsAgree s c) {p : Binder × Value} (hm : p ∈ Ω.bindings) :
    p.2.TagsAgree s c := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  exact h.lookup (i := i) (by simp only [Env.lookup, hi, Option.map_some])

theorem Env.TagsAgree.outFrames {s : SymbolId} {c : Bool} {Ω : Env}
    (h : Ω.TagsAgree s c) {p : Binder × Value} (hm : p ∈ Ω.outFrames.bindings) :
    p.2.TagsAgree s c := by
  apply h.mem
  rw [Env.bindings_eq_curFrame_append, ← Env.outFrames_bindings]
  exact List.mem_append_right _ hm

theorem Literal.toBC_isBool (l : Literal) : (Literal.toBC l).isBool = l.lit.isBool := by
  rcases l with ⟨transparent, lit⟩
  cases transparent with
  | true => rfl
  | false =>
      cases lit with
      | bool b => rfl
      | u32 n => rfl
      | i32 n => rfl

/-- Under tag agreement, conversion to BC commutes with expansion. -/
theorem Value.toBC_expand (s : SymbolId) (c : Bool) (v : Value)
    (h : v.TagsAgree s c) :
    (v.expand s c).toBC = v.toBC.expand s c := by
  revert h
  apply Value.rec
    (motive_1 := fun v => v.TagsAgree s c →
      (v.expand s c).toBC = v.toBC.expand s c)
    (motive_2 := fun vs => ∀ v ∈ vs, v.TagsAgree s c →
      (v.expand s c).toBC = v.toBC.expand s c)
    (motive_3 := fun _ => True)
    (t := v)
  case lit =>
    intro q lv h
    rcases q with _ | ⟨t, vis⟩
    · simp only [Value.expand, Value.toBC, BC.Value.expand]
    · cases vis with
      | false => simp only [Value.expand, Value.toBC, BC.Value.expand]
      | true =>
          have hb : (Literal.toBC lv).isBool = lv.lit.isBool := Literal.toBC_isBool lv
          by_cases hs : s = t ∧ lv.lit.isBool = true
          · have hl : lv.lit = .bool c := by
              obtain ⟨rfl, -⟩ := hs
              exact h (.base rfl rfl)
            have hs' : s = t ∧ (Literal.toBC lv).isBool = true := by rwa [hb]
            simp only [Value.expand]
            rw [if_pos hs]
            simp only [Value.toBC, BC.Value.expand]
            rw [if_pos hs']
            simp only [Literal.toBC, hl]
          · have hs' : ¬ (s = t ∧ (Literal.toBC lv).isBool = true) := by rwa [hb]
            simp only [Value.expand]
            rw [if_neg hs]
            simp only [Value.toBC, BC.Value.expand]
            rw [if_neg hs']
  case var | virtualMutLoan | fakeMutLoan | activatedResBorrow =>
    intros
    simp only [Value.expand, Value.toBC, BC.Value.expand]
  case shrBorrow | activatedResLoan =>
    intros
    simp only [Value.expand, Value.toBC, BC.Value.expand]
  case cyclicMutBorrow =>
    intro ℓ β p c v _ _
    cases β with
    | none => simp only [Value.expand, Value.toBC, BC.Value.expand]
    | some β => simp only [Value.expand, Value.toBC, BC.Value.expand]
  case cyclicResBorrow =>
    intro ℓ β₀ β f p ts _
    cases β with
    | none => simp only [Value.expand, Value.toBC, BC.Value.expand]
    | some β => simp only [Value.expand, Value.toBC, BC.Value.expand, latestFuture_map]
  case deadMutBorrow =>
    intro α p c ov _ _
    cases α with
    | none => simp only [Value.expand, Value.toBC, BC.Value.expand]
    | some α => simp only [Value.expand, Value.toBC, BC.Value.expand]
  case deadShrBorrow =>
    intro α τ ov _ _
    cases ov with
    | none => simp only [Value.expand, Value.toBC, BC.Value.expand]
    | some v => simp only [Value.expand, Value.toBC, BC.Value.expand]
  case bot =>
    intro ov τ _ _
    cases ov with
    | none => simp only [Value.expand, Value.toBC, BC.Value.expand]
    | some v => simp only [Value.expand, Value.toBC, BC.Value.expand]
  case tuple =>
    intro vs ih h
    simp only [Value.expand, Value.toBC, BC.Value.expand, List.map_map]
    congr 1
    apply List.map_congr_left
    intro v hv
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
    exact ih v hv (fun hr => h (.fieldTuple rfl hi rfl hr))
  case mutLoan =>
    intro vis ℓ α₀ α f ts _
    cases vis with
    | false => simp only [Value.expand, Value.toBC, latestFuture_map]
    | true => simp only [Value.expand, Value.toBC, BC.Value.expand]
  case cyclicMutLoan =>
    intro vis ℓ α f ts _
    cases vis with
    | false => simp only [Value.expand, Value.toBC, latestFuture_map]
    | true => simp only [Value.expand, Value.toBC, BC.Value.expand]
  case mutBorrow =>
    intro ℓ α₀ α p v ih h
    cases α with
    | none => simp only [Value.expand, Value.toBC, BC.Value.expand]
    | some α =>
        simp only [Value.expand, Value.toBC, BC.Value.expand,
          ih (fun hr => h (.derefMutBorrow rfl rfl hr))]
  case shrLoan =>
    intro vis ℓ α v ih h
    have hv := ih (fun hr => h (.shrLoan rfl rfl hr))
    cases vis with
    | false => simp only [Value.expand, Value.toBC, hv]
    | true => simp only [Value.expand, Value.toBC, BC.Value.expand, hv]
  case resBorrow =>
    intro res ℓ α₀ α p ts β₀ β f _
    cases res with
    | false =>
        cases β with
        | none => simp only [Value.expand, Value.toBC, BC.Value.expand]
        | some β => simp only [Value.expand, Value.toBC, BC.Value.expand, latestFuture_map]
    | true => simp only [Value.expand, Value.toBC, BC.Value.expand]
  case resLoan =>
    intro res ℓ α₀ α p v vis β₀ β f ts ih h
    have hv := ih (fun hr => h (.resLoan rfl rfl hr))
    cases res with
    | true => simp only [Value.expand, Value.toBC, BC.Value.expand, hv]
    | false =>
        cases vis with
        | false => simp only [Value.expand, Value.toBC, latestFuture_map]
        | true => simp only [Value.expand, Value.toBC, BC.Value.expand]
  case cyclicResLoan =>
    intro vis ℓ β₀ β f ts v ih _
    cases vis with
    | false => simp only [Value.expand, Value.toBC, latestFuture_map]
    | true => simp only [Value.expand, Value.toBC, BC.Value.expand]
  case box =>
    intro v ih h
    simp only [Value.expand, Value.toBC, BC.Value.expand,
      ih (fun hr => h (.derefBox rfl rfl hr))]
  case adt =>
    intro T n cons αs ts vs ih h
    cases cons with
    | true =>
        simp only [Value.expand, Value.toBC, BC.Value.expand, List.map_map]
        congr 1
        apply List.map_congr_left
        intro v hv
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
        exact ih v hv (fun hr => h (.fieldAdt rfl hi rfl hr))
    | false =>
        cases αs with
        | none => simp only [Value.expand, Value.toBC, BC.Value.expand]
        | some αs => simp only [Value.expand, Value.toBC, BC.Value.expand]
  case ifThenElse =>
    intro s' b' v τ ih h
    have hv := ih (fun hr => h (.ifThenElse rfl rfl hr))
    cases b' with
    | false => simp only [Value.expand, Value.toBC, BC.Value.expand, hv, Bool.false_eq_true,
        ↓reduceIte]
    | true => simp only [Value.expand, Value.toBC, BC.Value.expand, hv, ↓reduceIte]
  case nil =>
    intro v hv
    cases hv
  case cons =>
    intro v vs ih iht w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ih
    · exact iht w hw
  case none => trivial
  case some => intros; trivial

/-- Under tag agreement, the BC image of an expanded environment is the
    expanded BC image. -/
theorem Env.toBC_expand {s : SymbolId} {c : Bool} {Ω : Env}
    (h : Ω.TagsAgree s c) :
    (Ω.expand s c).toBC = Ω.toBC.expand s c := by
  have hb : ∀ p ∈ Ω.bindings, p.2.TagsAgree s c := fun p hp => h.mem hp
  clear h
  cases Ω with
  | mk es =>
      simp only [Env.toBC, BC.Env.expand, Env.expand]
      congr 1
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v =>
              have ht : ∀ p ∈ (Env.mk es).bindings, p.2.TagsAgree s c :=
                fun p hp => hb p (List.mem_cons_of_mem _ hp)
              cases b with
              | named x =>
                  have hv := Value.toBC_expand s c v (hb (.named x, v) (List.mem_cons_self ..))
                  change bindingsToBC ((.named x, v.expand s c) ::
                      (Env.mk (EnvElem.expandCurrent s c es)).curFrame.bindings) =
                    (bindingsToBC ((.named x, v) :: (Env.mk es).curFrame.bindings)).map _
                  simp only [bindingsToBC, List.filterMap_cons, List.map_cons, hv]
                  exact congrArg _ (ih ht)
              | anon =>
                  change bindingsToBC ((.anon, v) ::
                      (Env.mk (EnvElem.expandCurrent s c es)).curFrame.bindings) =
                    (bindingsToBC ((.anon, v) :: (Env.mk es).curFrame.bindings)).map _
                  simp only [bindingsToBC, List.filterMap_cons]
                  exact ih ht

theorem Env.toBCWithSymbols_expand {s : SymbolId} {c : Bool} {Ω : Env}
    {ν : SymbolId → SymbolId} (hinj : Function.Injective ν) (h : Ω.TagsAgree s c) :
    (Ω.expand s c).toBCWithSymbols ν = (Ω.toBCWithSymbols ν).expand (ν s) c := by
  rw [Env.toBCWithSymbols, Env.toBC_expand h, BC.Env.substSymbols_expand ν hinj]
  rfl

/-! ### Reads in an expanded value -/

/-- Expansion either commutes with taking a child, or leaves the child as is
    (hidden payloads and fake mutable loans are not visited). -/
theorem Value.childAt_expand (s : SymbolId) (c : Bool) (v : Value) (e : PathElem) :
    (v.expand s c).childAt e = (v.childAt e).map (Value.expand s c) ∨
      (v.expand s c).childAt e = v.childAt e := by
  cases v with
  | lit q l =>
      right
      rcases q with _ | ⟨t, vis⟩
      · simp only [Value.expand]
      · cases vis with
        | false => simp only [Value.expand]
        | true =>
            simp only [Value.expand]
            split
            · rfl
            · rfl
  | tuple vs =>
      left
      simp only [Value.expand]
      cases e with
      | field i => simp only [Value.childAt, List.getElem?_map]
      | deref | var | loan | cycle | bot | ifThenElse => rfl
  | adt T n cons αs ts vs =>
      cases cons with
      | true =>
          left
          simp only [Value.expand]
          cases e with
          | field i => simp only [Value.childAt, List.getElem?_map]
          | deref | var | loan | cycle | bot | ifThenElse => rfl
      | false =>
          right
          simp only [Value.expand]
  | mutLoan vis ℓ α₀ α f ts =>
      right
      cases vis with
      | false =>
          simp only [Value.expand]
          rfl
      | true => simp only [Value.expand]
  | cyclicMutLoan vis ℓ α f ts =>
      right
      cases vis with
      | false =>
          simp only [Value.expand]
          rfl
      | true => simp only [Value.expand]
  | resBorrow res ℓ α₀ α p ts β₀ β f =>
      right
      cases res with
      | false =>
          cases β with
          | none => simp only [Value.expand]
          | some β =>
              simp only [Value.expand]
              rfl
      | true => simp only [Value.expand]
  | resLoan res ℓ α₀ α p w vis β₀ β f ts =>
      cases res with
      | true =>
          left
          simp only [Value.expand]
          cases e with
          | deref | var | loan | cycle | bot | field _ | ifThenElse => rfl
      | false =>
          right
          cases vis with
          | true => simp only [Value.expand]
          | false =>
              simp only [Value.expand]
              cases e with
              | deref | var | loan | cycle | bot | field _ | ifThenElse => rfl
  | cyclicResLoan vis ℓ β₀ β f ts w =>
      right
      cases vis with
      | true => simp only [Value.expand]
      | false =>
          simp only [Value.expand]
          cases e with
          | deref | var | loan | cycle | bot | field _ | ifThenElse => rfl
  | deadMutBorrow α p c' ow =>
      right
      cases α with
      | none => simp only [Value.expand]
      | some α =>
          cases ow with
          | none =>
              simp only [Value.expand]
              rfl
          | some w =>
              simp only [Value.expand]
              cases e with
              | deref | var | loan | cycle | bot | field _ | ifThenElse => rfl
  | deadShrBorrow α τ ow =>
      right
      cases ow with
      | none =>
          simp only [Value.expand]
          rfl
      | some w =>
          simp only [Value.expand]
          cases e with
          | deref | var | loan | cycle | bot | field _ | ifThenElse => rfl
  | cyclicMutBorrow ℓ β p c' w =>
      right
      cases β with
      | none => simp only [Value.expand]
      | some β =>
          simp only [Value.expand]
          cases e with
          | deref | var | loan | cycle | bot | field _ | ifThenElse => rfl
  | cyclicResBorrow ℓ β₀ β f p ts =>
      right
      cases β with
      | none => simp only [Value.expand]
      | some β =>
          simp only [Value.expand]
          rfl
  | shrBorrow | activatedResLoan =>
      right
      simp only [Value.expand]
      cases e with
      | deref | var | loan | cycle | bot | field _ | ifThenElse => rfl
  | var | virtualMutLoan | fakeMutLoan | activatedResBorrow | bot =>
      right
      simp only [Value.expand]
  | mutBorrow ℓ α₀ α p w =>
      cases α with
      | none =>
          right
          simp only [Value.expand]
      | some α =>
          left
          simp only [Value.expand]
          cases e with
          | deref | var | loan | cycle | bot | field _ | ifThenElse => rfl
  | shrLoan | box | ifThenElse =>
      left
      simp only [Value.expand]
      cases e with
      | deref | var | loan | cycle | bot | field _ | ifThenElse => rfl

/-- **Read pullback.** Every read in an expanded value is a read of the original
    value at the same path, of a value which is expanded or left as is. -/
theorem Read.of_expand {s : SymbolId} {c : Bool} {P : PathElems} :
    ∀ {v x : Value}, Read (v.expand s c) P x →
      ∃ y, Read v P y ∧ (x = y.expand s c ∨ x = y) := by
  induction P with
  | nil =>
      intro v x hr
      exact ⟨v, .base rfl rfl, Or.inl (hr.det (.base rfl rfl))⟩
  | cons e P ih =>
      intro v x hr
      obtain ⟨w', hw', hr'⟩ := Read.cons_iff.mp hr
      rcases Value.childAt_expand s c v e with hc | hc
      · rw [hc] at hw'
        obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hw'
        obtain ⟨y, hy, hx⟩ := ih hr'
        exact ⟨y, Read.cons_iff.mpr ⟨w, hw, hy⟩, hx⟩
      · rw [hc] at hw'
        exact ⟨x, Read.cons_iff.mpr ⟨w', hw', hr'⟩, Or.inr rfl⟩

/-- **Read pushforward.** Every read of the original value is a read of the
    expanded value at the same path, of a value which is expanded or left as is. -/
theorem Read.expand {s : SymbolId} {c : Bool} {P : PathElems} :
    ∀ {v y : Value}, Read v P y →
      ∃ x, Read (v.expand s c) P x ∧ (x = y.expand s c ∨ x = y) := by
  induction P with
  | nil =>
      intro v y hr
      have hy : y = v := hr.det (.base rfl rfl)
      subst hy
      exact ⟨y.expand s c, .base rfl rfl, Or.inl rfl⟩
  | cons e P ih =>
      intro v y hr
      obtain ⟨w, hw, hr'⟩ := Read.cons_iff.mp hr
      rcases Value.childAt_expand s c v e with hc | hc
      · obtain ⟨x, hx, hxy⟩ := ih hr'
        refine ⟨x, Read.cons_iff.mpr ⟨w.expand s c, ?_, hx⟩, hxy⟩
        rw [hc, hw]
        rfl
      · refine ⟨y, Read.cons_iff.mpr ⟨w, ?_, hr'⟩, Or.inr rfl⟩
        rw [hc, hw]

/-- Environment reads in an expanded environment come from reads of the original
    environment at the same path. -/
theorem EnvRead.of_expand {s : SymbolId} {c : Bool} {Ω : Env} {π : Path} {x : Value}
    (hr : EnvRead (Ω.expand s c) π x) :
    ∃ y, EnvRead Ω π y ∧ (x = y.expand s c ∨ x = y) := by
  cases hr with
  | base hl hr =>
      obtain ⟨root, hroot, hroot'⟩ := Env.lookup_expand_of hl
      rcases hroot' with rfl | rfl
      · obtain ⟨y, hy, hx⟩ := Read.of_expand hr
        exact ⟨y, .base hroot hy, hx⟩
      · exact ⟨x, .base hroot hr, Or.inr rfl⟩

theorem EnvRead.expand {s : SymbolId} {c : Bool} {Ω : Env} {π : Path} {y : Value}
    (hr : EnvRead Ω π y) :
    ∃ x, EnvRead (Ω.expand s c) π x ∧ (x = y.expand s c ∨ x = y) := by
  cases hr with
  | base hl hr =>
      obtain ⟨root, hroot, hroot'⟩ := Env.lookup_expand_to (s := s) (c := c) hl
      rcases hroot' with rfl | rfl
      · obtain ⟨x, hx, hxy⟩ := Read.expand (s := s) (c := c) hr
        exact ⟨x, .base hroot hx, hxy⟩
      · exact ⟨y, .base hroot hr, Or.inr rfl⟩

/-- Expansion keeps the conditionals: an expanded value is a conditional
    exactly when the original one is, with the same guard and selected branch. -/
theorem Value.expand_eq_ifThenElse {s : SymbolId} {c : Bool} {y : Value}
    {s' : SymbolId} {b : Bool} {w : Value} {τ : BC.Value}
    (h : y.expand s c = .ifThenElse s' b w τ) :
    ∃ w₀ τ₀, y = .ifThenElse s' b w₀ τ₀ := by
  cases y with
  | ifThenElse s'' b'' w₀ τ₀ =>
      simp only [Value.expand, Value.ifThenElse.injEq] at h
      obtain ⟨rfl, rfl, -, -⟩ := h
      exact ⟨w₀, τ₀, rfl⟩
  | lit q l =>
      rcases q with _ | ⟨t, vis'⟩
      · simp only [Value.expand, reduceCtorEq] at h
      · cases vis' with
        | false => simp only [Value.expand, reduceCtorEq] at h
        | true =>
            simp only [Value.expand] at h
            split at h
            · simp only [reduceCtorEq] at h
            · simp only [reduceCtorEq] at h
  | mutLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | cyclicResLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | mutBorrow ℓ' a₀' a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | deadMutBorrow a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutBorrow ℓ' a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | cyclicResBorrow ℓ' b₀' a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | resBorrow r' ℓ' a₀' a' p' ts' b₀' b' =>
      cases r' with
      | true => simp only [Value.expand, reduceCtorEq] at h
      | false =>
          cases b' with
          | none | some => simp only [Value.expand, reduceCtorEq] at h
  | resLoan r' ℓ' a₀' a' p' w' vis' =>
      cases r' with
      | true => simp only [Value.expand, reduceCtorEq] at h
      | false =>
          cases vis' with
          | false | true => simp only [Value.expand, reduceCtorEq] at h
  | adt T' n' cons' =>
      cases cons' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | var | tuple | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | activatedResBorrow | activatedResLoan | box | bot =>
      simp only [Value.expand, reduceCtorEq] at h

/-- Expansion does not visit the opaque type-variable payloads. -/
theorem Value.expand_eq_var {s : SymbolId} {c : Bool} {y : Value}
    {name : String} {w : Value} (h : y.expand s c = .var name w) :
    y = .var name w := by
  cases y with
  | var name' w₀ =>
      simp only [Value.expand] at h
      exact h
  | lit q l =>
      rcases q with _ | ⟨t, vis'⟩
      · simp only [Value.expand, reduceCtorEq] at h
      · cases vis' with
        | false => simp only [Value.expand, reduceCtorEq] at h
        | true =>
            simp only [Value.expand] at h
            split at h
            · simp only [reduceCtorEq] at h
            · simp only [reduceCtorEq] at h
  | mutLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | cyclicResLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | mutBorrow ℓ' a₀' a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | deadMutBorrow a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutBorrow ℓ' a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | cyclicResBorrow ℓ' b₀' a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | resBorrow r' ℓ' a₀' a' p' ts' b₀' b' =>
      cases r' with
      | true => simp only [Value.expand, reduceCtorEq] at h
      | false =>
          cases b' with
          | none | some => simp only [Value.expand, reduceCtorEq] at h
  | resLoan r' ℓ' a₀' a' p' w' vis' =>
      cases r' with
      | true => simp only [Value.expand, reduceCtorEq] at h
      | false =>
          cases vis' with
          | false | true => simp only [Value.expand, reduceCtorEq] at h
  | adt T' n' cons' =>
      cases cons' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | tuple | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | activatedResBorrow | activatedResLoan | box | bot | ifThenElse =>
      simp only [Value.expand, reduceCtorEq] at h

/-- Expansion keeps guard agreement. -/
theorem Env.GuardsAgree.expand {s : SymbolId} {c : Bool} {Ω : Env}
    (h : Ω.GuardsAgree s c) (s' : SymbolId) (c' : Bool) :
    (Ω.expand s' c').GuardsAgree s c := by
  intro π b w τ hr
  obtain ⟨y, hy, hx⟩ := EnvRead.of_expand hr
  rcases hx with hx | rfl
  · obtain ⟨w₀, τ₀, rfl⟩ := Value.expand_eq_ifThenElse hx.symm
    exact h hy
  · exact h hy

/-! ### Lifetimes of an expanded value -/

private theorem forall_mem_map_of' {α : Type} {P : α → Prop} {f : α → α} {xs : List α}
    (hf : ∀ x ∈ xs, P x → P (f x)) (h : ∀ x ∈ xs, P x) : ∀ y ∈ xs.map f, P y := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact hf x hx (h x hx)

theorem Value.AllValidLifetimes.expand {Γ : BC.LftCtx} (s : SymbolId) (b : Bool)
    (v : Value) : v.AllValidLifetimes Γ → (v.expand s b).AllValidLifetimes Γ := by
  have hτ := fun τ => BC.Value.AllValidLifetimes.expand (Γ := Γ) s b τ
  have hτs : ∀ τs : List BC.Value, (∀ τ ∈ τs, τ.AllValidLifetimes Γ) →
      ∀ τ ∈ τs.map (BC.Value.expand s b), τ.AllValidLifetimes Γ :=
    fun τs h => forall_mem_map_of' (fun τ _ => hτ τ) h
  apply Value.rec
    (motive_1 := fun v => v.AllValidLifetimes Γ → (v.expand s b).AllValidLifetimes Γ)
    (motive_2 := fun vs => Values.AllValidLifetimes Γ vs →
      Values.AllValidLifetimes Γ (vs.map (Value.expand s b)))
    (motive_3 := fun _ => True)
    (t := v)
  case lit =>
    intro q l _
    rcases q with _ | ⟨t, vis⟩
    · simp only [Value.expand, Value.AllValidLifetimes]
    · cases vis with
      | false => simp only [Value.expand, Value.AllValidLifetimes]
      | true =>
          simp only [Value.expand]
          split
          · simp only [Value.AllValidLifetimes]
          · simp only [Value.AllValidLifetimes]
  case var | virtualMutLoan | fakeMutLoan | activatedResBorrow | bot =>
    intros
    simp only [Value.expand]
    assumption
  case tuple =>
    intro vs ih h
    simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
    exact ih h
  case mutLoan =>
    intro vis ℓ α₀ α f ts h
    cases vis with
    | true =>
        simp only [Value.expand]
        exact h
    | false =>
        simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
        exact ⟨h.1, h.2.1, hτ f h.2.2.1, hτs ts h.2.2.2⟩
  case mutBorrow =>
    intro ℓ α₀ α p v ih h
    cases α with
    | none =>
        simp only [Value.expand]
        exact h
    | some α =>
        simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
        exact ⟨h.1, h.2.1, h.2.2.1, ih h.2.2.2⟩
  case deadMutBorrow =>
    intro α p c ov _ h
    cases α with
    | none =>
        simp only [Value.expand]
        exact h
    | some α =>
        cases ov with
        | none =>
            simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
            exact ⟨h.1, h.2.1, hτ c h.2.2⟩
        | some v =>
            simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
            exact ⟨h.1, h.2.1, hτ c h.2.2.1, h.2.2.2⟩
  case cyclicMutLoan =>
    intro vis ℓ α f ts h
    cases vis with
    | true =>
        simp only [Value.expand]
        exact h
    | false =>
        simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
        exact ⟨h.1, hτ f h.2.1, hτs ts h.2.2⟩
  case cyclicMutBorrow =>
    intro ℓ β p c v _ h
    cases β with
    | none =>
        simp only [Value.expand]
        exact h
    | some β =>
        simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
        exact ⟨h.1, h.2.1, hτ c h.2.2.1, h.2.2.2⟩
  case shrLoan =>
    intro vis ℓ α v ih h
    simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, ih h.2⟩
  case shrBorrow =>
    intro ℓ P α₀ τ₀ α τ h
    simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, hτ τ₀ h.2.1, h.2.2.1, hτ τ h.2.2.2⟩
  case deadShrBorrow =>
    intro α τ ov _ h
    cases ov with
    | none =>
        simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
        exact ⟨h.1, hτ τ h.2⟩
    | some v =>
        simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
        exact ⟨h.1, hτ τ h.2.1, h.2.2⟩
  case resBorrow =>
    intro res ℓ α₀ α p ts β₀ β f h
    cases res with
    | true =>
        simp only [Value.expand]
        exact h
    | false =>
        cases β with
        | none =>
            simp only [Value.expand]
            exact h
        | some β =>
            simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
            exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hτ p h.2.2.2.2.1, h.2.2.2.2.2.1,
              hτs ts h.2.2.2.2.2.2⟩
  case cyclicResBorrow =>
    intro ℓ β₀ β f p ts h
    cases β with
    | none =>
        simp only [Value.expand]
        exact h
    | some β =>
        simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
        exact ⟨h.1, h.2.1, h.2.2.1, hτ p h.2.2.2.1, hτs ts h.2.2.2.2⟩
  case resLoan =>
    intro res ℓ α₀ α p v vis β₀ β f ts ih h
    cases res with
    | true =>
        simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ih h.2.2.2.2.1, h.2.2.2.2.2⟩
    | false =>
        cases vis with
        | true =>
            simp only [Value.expand]
            exact h
        | false =>
            simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
            exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
              hτ f h.2.2.2.2.2.2.1, hτs ts h.2.2.2.2.2.2.2⟩
  case activatedResLoan =>
    intro α p c β f v _ h
    simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hτ c h.2.2.2.2.1, h.2.2.2.2.2⟩
  case cyclicResLoan =>
    intro vis ℓ β₀ β f ts v _ h
    cases vis with
    | true =>
        simp only [Value.expand]
        exact h
    | false =>
        simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
        exact ⟨h.1, h.2.1, h.2.2.1, hτ f h.2.2.2.1, hτs ts h.2.2.2.2⟩
  case box =>
    intro v ih h
    simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
    exact ih h
  case adt =>
    intro T n cons αs ts vs ih h
    cases cons with
    | false =>
        simp only [Value.expand]
        exact h
    | true =>
        cases αs with
        | none =>
            simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
            exact ih h
        | some αs =>
            simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
            exact ⟨h.1, h.2.1, ih h.2.2⟩
  case ifThenElse =>
    intro s' b' v τ ih h
    simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
    exact ⟨ih h.1, hτ τ h.2⟩
  case nil => intro h; exact h
  case cons =>
    intro v vs ih iht h
    simp only [Values.AllValidLifetimes, List.map_cons] at h ⊢
    exact ⟨ih h.1, iht h.2⟩
  case none => trivial
  case some => intros; trivial

/-- Expansion keeps every opaque payload frozen: it does not visit them. -/
theorem Env.varPayloads_expand {Γ₀ : BC.LftCtx} {s : SymbolId} {c : Bool} {Ω : Env}
    (hv : ∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) :
    ∀ q ∈ (Ω.expand s c).bindings, ∀ {P name w},
      Read q.2 P (.var name w) → w.Frozen Γ₀ := by
  intro q hq P name w hr
  obtain ⟨q₀, hq₀, -, hq'⟩ := Env.mem_bindings_expand hq
  rcases hq' with hq' | hq'
  · rw [hq'] at hr
    obtain ⟨y, hy, hx⟩ := Read.of_expand hr
    rcases hx with hx | rfl
    · rw [Value.expand_eq_var hx.symm] at hy
      exact hv q₀ hq₀ hy
    · exact hv q₀ hq₀ hy
  · rw [hq'] at hr
    exact hv q₀ hq₀ hr

end BorrowCheck.LLBCA

end
