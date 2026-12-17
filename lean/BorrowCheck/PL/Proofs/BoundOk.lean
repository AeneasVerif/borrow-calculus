module

public import BorrowCheck.PL.Step
public import BorrowCheck.PL.Proofs.Determinism.StateLemmas

@[expose] public section

set_option linter.unusedSectionVars false

/-! PL alone: a block bound to a variable holds a value, and no block is bound twice. Every step keeps
    it (`free` refuses bound blocks, `PopFrame` frees exactly the blocks it unbinds, `AllocFrame` binds fresh
    blocks). -/

namespace BorrowCheck.PL

/-- The blocks bound by an environment, innermost first. -/
def boundIds : Env → List BlockId
  | [] => []
  | .binding _ id :: Ω => id :: boundIds Ω
  | .frame :: Ω => boundIds Ω

theorem mem_boundIds {Ω : Env} {id : BlockId} : id ∈ boundIds Ω ↔ ∃ x, EnvElem.binding x id ∈ Ω := by
  induction Ω with
  | nil => simp [boundIds]
  | cons e Ω ih =>
    cases e with
    | binding y j =>
      simp only [boundIds, List.mem_cons, ih, EnvElem.binding.injEq]
      constructor
      · rintro (rfl | ⟨x, hx⟩)
        · exact ⟨y, .inl ⟨rfl, rfl⟩⟩
        · exact ⟨x, .inr hx⟩
      · rintro ⟨x, ⟨-, rfl⟩ | hx⟩
        · exact .inl rfl
        · exact .inr ⟨x, hx⟩
    | frame => simp [boundIds, ih]

theorem boundIds_suffix {Ω Ω' : Env} (h : Ω' <:+ Ω) : boundIds Ω' <:+ boundIds Ω := by
  obtain ⟨pre, rfl⟩ := h
  induction pre with
  | nil => exact List.suffix_refl _
  | cons e pre ih =>
    cases e with
    | binding y j => exact ih.trans (List.suffix_cons _ _)
    | frame => exact ih

/-- Every bound block holds a value; no block is bound twice. -/
def BoundOk (S : State) : Prop :=
  (∀ x id, EnvElem.binding x id ∈ S.env → ∃ v, S.heap.lookup id = some (.value v)) ∧ (boundIds S.env).Nodup

/-- The heap keeps every value block a value block. -/
def HeapKeeps (H H' : Heap) : Prop :=
  ∀ id v, H.lookup id = some (.value v) → ∃ v', H'.lookup id = some (.value v')

theorem HeapKeeps.refl (H : Heap) : HeapKeeps H H := fun _ v h => ⟨v, h⟩

theorem HeapKeeps.update_value (H : Heap) (j : BlockId) (w : Value) : HeapKeeps H (H.update j (.value w)) := by
  intro id v h
  by_cases e : id = j
  · subst e; exact ⟨w, Heap.lookup_update_self _ _ _⟩
  · exact ⟨v, by rw [Heap.lookup_update_ne _ _ e]; exact h⟩

theorem BoundOk.keeps {S S' : State} (h : BoundOk S) (hk : HeapKeeps S.heap S'.heap) (he : S'.env = S.env) :
    BoundOk S' := by
  refine ⟨fun x id hx => ?_, he ▸ h.2⟩
  rw [he] at hx
  obtain ⟨v, hv⟩ := h.1 x id hx
  exact hk id v hv

theorem stateWrite_keeps {D : BC.DeclCtx} {S S' : State} {π : Path} {v : Value} (h : StateWrite D S π v S') :
    HeapKeeps S.heap S'.heap ∧ S'.env = S.env := by
  obtain ⟨hw, he⟩ := h
  refine ⟨?_, he⟩
  cases hw with
  | base _ _ _ hH => rw [hH]; exact HeapKeeps.update_value _ _ _

theorem evalRv_keeps {D : BC.DeclCtx} {S S' : State} {rv : BC.Rvalue} {v : Value} (h : EvalRv D S rv v S') :
    HeapKeeps S.heap S'.heap ∧ S'.env = S.env := by
  cases h <;> subst_vars <;> first
    | exact ⟨HeapKeeps.refl _, rfl⟩
    | exact ⟨HeapKeeps.update_value _ _ _, rfl⟩

theorem allocFrame_boundOk : ∀ {S S' : State} {vars : List (String × Value)}, AllocFrame S vars S' → BoundOk S →
    BoundOk S' ∧ S.env <:+ S'.env := by
  intro S S' vars h hS
  induction h with
  | empty e₁ e₂ e₃ =>
    subst e₁ e₃
    exact ⟨⟨fun x id hx => hS.1 x id (by simpa using hx), by simpa [boundIds] using hS.2⟩,
      List.suffix_cons _ _⟩
  | @cons S S'' vars vars' H H' H'' Ω Ω' Ω'' x v id e₁ _ _ hfresh eH eΩ eS ih =>
    subst e₁ eH eΩ eS
    obtain ⟨⟨hb, hn⟩, hsuf⟩ := ih hS
    refine ⟨⟨fun y j hy => ?_, ?_⟩, hsuf.trans (List.suffix_cons _ _)⟩
    · rcases List.mem_cons.1 hy with e | hy
      · cases e; exact ⟨v, Heap.lookup_update_self _ _ _⟩
      · obtain ⟨w, hw⟩ := hb y j hy
        exact HeapKeeps.update_value H' id v j w hw
    · refine List.nodup_cons.2 ⟨fun hm => ?_, hn⟩
      obtain ⟨y, hy⟩ := mem_boundIds.1 hm
      obtain ⟨w, hw⟩ := hb y id hy
      exact hfresh (Heap.mem_dom_of_lookup hw)

theorem popFrame_boundOk : ∀ {S S' : State}, PopFrame S S' → BoundOk S → BoundOk S' ∧ S'.env <:+ S.env := by
  intro S S' h hS
  induction h with
  | frame e₁ e₂ =>
    subst e₁ e₂
    exact ⟨⟨fun x id hx => hS.1 x id (List.mem_cons_of_mem _ hx), by simpa [boundIds] using hS.2⟩,
      List.suffix_cons _ _⟩
  | @binding S S' H H' H'' Ω Ω' x id e₁ _ eH eS ih =>
    subst e₁ eH eS
    have hn : (id :: boundIds Ω).Nodup := by simpa [boundIds] using hS.2
    obtain ⟨⟨hb, hn'⟩, hsuf⟩ := ih ⟨fun y j hy => hS.1 y j (List.mem_cons_of_mem _ hy), (List.nodup_cons.1 hn).2⟩
    refine ⟨⟨fun y j hy => ?_, hn'⟩, hsuf.trans (List.suffix_cons _ _)⟩
    have hj : j ≠ id := by
      rintro rfl
      exact (List.nodup_cons.1 hn).1 ((boundIds_suffix hsuf).subset (mem_boundIds.2 ⟨y, hy⟩))
    obtain ⟨w, hw⟩ := hb y j hy
    exact ⟨w, by rw [Heap.lookup_update_ne _ _ hj]; exact hw⟩

theorem callInit_boundOk {D : BC.DeclCtx} {S S_e : State} {f : String} {αs : List BC.Lifetime} {τs : List BC.Ty}
    {ops : List BC.Operand} {b : BC.Block} (h : CallInit D S f αs τs ops S_e b) (hS : BoundOk S) : BoundOk S_e := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ha, _⟩ := h
  exact (allocFrame_boundOk ha hS).1

/-- Every step of PL keeps `BoundOk`. -/
theorem step_boundOk {D : BC.DeclCtx} {c c' : Cfg D × State} (h : Step D c c') (hS : BoundOk c.2) : BoundOk c'.2 := by
  cases h with
  | assign hrv _ _ hw =>
    obtain ⟨k₁, e₁⟩ := evalRv_keeps hrv
    obtain ⟨k₂, e₂⟩ := stateWrite_keeps hw
    exact (hS.keeps k₁ e₁).keeps k₂ e₂
  | @free p K S id τ π v _ _ hnb =>
    refine ⟨fun x j hx => ?_, hS.2⟩
    have hj : j ≠ id := by rintro rfl; exact hnb x hx
    obtain ⟨w, hw⟩ := hS.1 x j hx
    exact ⟨w, by rw [Heap.lookup_update_ne _ _ hj]; exact hw⟩
  | call hc => exact callInit_boundOk hc hS
  | callPtr _ _ hc => exact callInit_boundOk hc hS
  | callReturn _ hp _ _ hw =>
    obtain ⟨k₂, e₂⟩ := stateWrite_keeps hw
    exact (popFrame_boundOk hp hS).1.keeps k₂ e₂
  | _ => exact hS

theorem steps_boundOk {D : BC.DeclCtx} {c c' : Cfg D × State} (h : Steps D c c') (hS : BoundOk c.2) :
    BoundOk c'.2 := by
  induction h with
  | refl => exact hS
  | tail _ hst ih => exact step_boundOk hst ih

/-- The root of a bound variable can be read. -/
theorem BoundOk.read_root {S : State} (h : BoundOk S) {x : String} {id : BlockId}
    (hx : EnvElem.binding x id ∈ S.env) : ∃ v, S.heap.lookup id = some (.value v) :=
  h.1 x id hx

end BorrowCheck.PL
