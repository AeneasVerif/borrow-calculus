module

public import BorrowCheck.PL.Logic.WeakestPre
public import BorrowCheck.PL.Proofs.Memory
public import BorrowCheck.PL.Proofs.BoundOk
public import Iris.Instances.Lib.GhostMap
public import Iris.Instances.Lib.GhostVar
public import Iris.Std.HeapInstances
public import Std.Data.ExtTreeMap
public import Mathlib.Data.List.Induction

@[expose] public section

namespace BorrowCheck.PL.Logic

open Iris Iris.BI Iris.BI.BigSepL Iris.BI.BigSepM Std

/-- Where a block is: bound to a variable of a frame, or allocated by `new` — `heap` plain (freed by
    `pointsTo_free`), `tracked` with its token `allocTok` (freed only by `pointsTo_free_tracked`). -/
inductive Area where
  | stack
  | heap
  | tracked
  deriving DecidableEq

/-- The kind of a cell: its area, and the constructors that enclose it, the outermost first. -/
structure CellKind where
  area : Area
  tags : List Nat := []
  deriving DecidableEq

@[match_pattern] def CellKind.stack : CellKind := ⟨.stack, []⟩

@[match_pattern] def CellKind.heap : CellKind := ⟨.heap, []⟩

@[match_pattern] def CellKind.tracked : CellKind := ⟨.tracked, []⟩

inductive Shape where
  | tuple (n : Nat)
  | adt (T : String) (c : Nat) (τs : List BC.Ty) (n : Nat)

/-- The kind of the fields of a cell of shape `s`: a constructor adds its index. -/
@[reducible] def childKind (k : CellKind) : Shape → CellKind
  | .tuple _ => k
  | .adt _ c _ _ => ⟨k.area, k.tags ++ [c]⟩

theorem childKind_area (k : CellKind) (s : Shape) : (childKind k s).area = k.area := by
  cases s <;> rfl

def Shape.arity : Shape → Nat
  | .tuple n => n
  | .adt _ _ _ n => n

def Shape.build : Shape → List Value → Value
  | .tuple _, vs => .tuple vs
  | .adt T c τs _, vs => .adt T c τs vs

def shapeOf : Value → Option Shape
  | .tuple vs => some (.tuple vs.length)
  | .adt T c τs vs => some (.adt T c τs vs.length)
  | _ => none

/-- `val v` owns the whole value stored at a path, so no other cell lies below it.
    `shape s` owns only the head; each field is owned by a cell one step below. -/
inductive Cell where
  | val (v : Value)
  | shape (s : Shape)

def Cell.Holds : Cell → Value → Prop
  | .val w, v => v = w
  | .shape s, v => shapeOf v = some s

/-- Field keys start at `1`: the key `[id, 0]` is no path's, it holds the block token of `id`. -/
def pathKey (π : Path) : List Nat :=
  π.id_block.id :: π.projs.map fun | .field i => i + 1

def tokKey (id : BlockId) : List Nat := [id.id, 0]

theorem tokKey_inj {id id' : BlockId} (h : tokKey id = tokKey id') : id = id' := by
  obtain ⟨a⟩ := id; obtain ⟨b⟩ := id'
  simp only [tokKey, List.cons.injEq, and_true] at h
  subst h; rfl

theorem pathKey_ne_tokKey (π : Path) (id : BlockId) : pathKey π ≠ tokKey id := by
  obtain ⟨b, P⟩ := π
  cases P with
  | nil => simp [pathKey, tokKey]
  | cons e P => cases e; cases P <;> simp [pathKey, tokKey]

abbrev CellMapF := fun V => ExtTreeMap (List Nat) V compare

abbrev CellMap := CellMapF (CellKind × Cell)

def CellMap.set (m : CellMap) (π : Path) (c : CellKind × Cell) : CellMap :=
  Iris.Std.insert (M := CellMapF) m (pathKey π) c

def CellMap.del (m : CellMap) (π : Path) : CellMap :=
  Iris.Std.delete (M := CellMapF) m (pathKey π)

def Covers (π π' : Path) : Prop :=
  π.id_block = π'.id_block ∧ π.projs <+: π'.projs

theorem Path.eq_of {π π' : Path} (hb : π.id_block = π'.id_block)
    (hp : π.projs = π'.projs) : π = π' := by
  obtain ⟨b, P⟩ := π
  obtain ⟨b', P'⟩ := π'
  simp only at hb hp
  subst hb hp
  rfl

/-- `Read` with the constructors crossed, the outermost first. -/
inductive ReadC : Value → PathElems → List Nat → Value → Prop where
  | empty {v : Value} : ReadC v [] [] v
  | fieldTuple {vs : List Value} {i : Nat} {Q : PathElems} {cs : List Nat} {w : Value}
      (hi : i < vs.length) : ReadC vs[i] Q cs w → ReadC (.tuple vs) (.field i :: Q) cs w
  | fieldAdt {T : String} {n : Nat} {τs : List BC.Ty} {vs : List Value} {i : Nat}
      {Q : PathElems} {cs : List Nat} {w : Value} (hi : i < vs.length) :
      ReadC vs[i] Q cs w → ReadC (.adt T n τs vs) (.field i :: Q) (n :: cs) w

/-- `StateRead` with the constructors crossed. -/
def StateReadC (S : State) (π : Path) (cs : List Nat) (v : Value) : Prop :=
  ∃ v₀, S.heap.lookup π.id_block = some (.value v₀) ∧ ReadC v₀ π.projs cs v

theorem ReadC.read {v w : Value} {P : PathElems} {cs : List Nat} (h : ReadC v P cs w) :
    Read v P w := by
  induction h with
  | empty => exact .empty rfl rfl
  | fieldTuple hi _ ih => exact .fieldTuple rfl hi rfl ih
  | fieldAdt hi _ ih => exact .fieldAdt rfl hi rfl ih

theorem _root_.BorrowCheck.PL.Read.readC {v w : Value} {P : PathElems} (h : Read v P w) : ∃ cs, ReadC v P cs w := by
  induction h with
  | empty hP hw => subst hP hw; exact ⟨[], .empty⟩
  | fieldTuple hv hi hP _ ih =>
    subst hv hP
    obtain ⟨cs, h⟩ := ih
    exact ⟨cs, .fieldTuple hi h⟩
  | @fieldAdt _ _ _ n _ _ _ _ _ hv hi hP _ ih =>
    subst hv hP
    obtain ⟨cs, h⟩ := ih
    exact ⟨n :: cs, .fieldAdt hi h⟩

theorem ReadC.deterministic {v w w' : Value} {P : PathElems} {cs cs' : List Nat}
    (h : ReadC v P cs w) (h' : ReadC v P cs' w') : cs = cs' ∧ w = w' := by
  induction h generalizing cs' with
  | empty => cases h'; exact ⟨rfl, rfl⟩
  | fieldTuple hi _ ih =>
    cases h' with
    | fieldTuple _ h' => exact ih h'
  | fieldAdt hi _ ih =>
    cases h' with
    | fieldAdt _ h' =>
      obtain ⟨rfl, rfl⟩ := ih h'
      exact ⟨rfl, rfl⟩

theorem ReadC.append {v w u : Value} {P Q : PathElems} {xs ys : List Nat}
    (h : ReadC v P xs w) (h' : ReadC w Q ys u) : ReadC v (P ++ Q) (xs ++ ys) u := by
  induction h with
  | empty => exact h'
  | fieldTuple hi _ ih => exact .fieldTuple hi (ih h')
  | fieldAdt hi _ ih => exact .fieldAdt hi (ih h')

theorem ReadC.split {v u : Value} {P Q : PathElems} {cs : List Nat}
    (h : ReadC v (P ++ Q) cs u) :
    ∃ xs ys w, cs = xs ++ ys ∧ ReadC v P xs w ∧ ReadC w Q ys u := by
  induction P generalizing v cs with
  | nil => exact ⟨[], cs, v, rfl, .empty, h⟩
  | cons e P ih =>
    cases h with
    | fieldTuple hi h =>
      obtain ⟨xs, ys, w, rfl, h₁, h₂⟩ := ih h
      exact ⟨xs, ys, w, rfl, .fieldTuple hi h₁, h₂⟩
    | @fieldAdt _ n _ _ _ _ _ _ hi h =>
      obtain ⟨xs, ys, w, rfl, h₁, h₂⟩ := ih h
      exact ⟨n :: xs, ys, w, rfl, .fieldAdt hi h₁, h₂⟩

theorem StateReadC.read {S : State} {π : Path} {cs : List Nat} {v : Value}
    (h : StateReadC S π cs v) : StateRead S π v := by
  obtain ⟨v₀, hl, hr⟩ := h
  exact .base rfl hl hr.read

theorem _root_.BorrowCheck.PL.StateRead.readC {S : State} {π : Path} {v : Value} (h : StateRead S π v) :
    ∃ cs, StateReadC S π cs v := by
  obtain ⟨hπ, hl, hr⟩ := h
  subst hπ
  obtain ⟨cs, h⟩ := hr.readC
  exact ⟨cs, _, hl, h⟩

theorem StateReadC.deterministic {S : State} {π : Path} {cs cs' : List Nat} {v v' : Value}
    (h : StateReadC S π cs v) (h' : StateReadC S π cs' v') : cs = cs' ∧ v = v' := by
  obtain ⟨v₀, hl, hr⟩ := h
  obtain ⟨v₀', hl', hr'⟩ := h'
  rw [hl] at hl'
  cases hl'
  exact hr.deterministic hr'

theorem StateReadC.append {S : State} {π : Path} {Q : PathElems} {xs ys : List Nat}
    {w u : Value} (h : StateReadC S π xs w) (h' : ReadC w Q ys u) :
    StateReadC S (π ++ Q) (xs ++ ys) u := by
  obtain ⟨v₀, hl, hr⟩ := h
  exact ⟨v₀, hl, hr.append h'⟩

theorem StateReadC.split {S : State} {π : Path} {Q : PathElems} {cs : List Nat} {u : Value}
    (h : StateReadC S (π ++ Q) cs u) :
    ∃ xs ys w, cs = xs ++ ys ∧ StateReadC S π xs w ∧ ReadC w Q ys u := by
  obtain ⟨v₀, hl, hr⟩ := h
  obtain ⟨xs, ys, w, rfl, h₁, h₂⟩ := ReadC.split (P := π.projs) hr
  exact ⟨xs, ys, w, rfl, ⟨v₀, hl, h₁⟩, h₂⟩

theorem ReadC.build_field {s : Shape} {vs : List Value} {i : Nat} (hi : i < vs.length)
    {v₀ : Value} {P : PathElems} {k : CellKind} (h : ReadC v₀ P k.tags (s.build vs)) :
    ReadC v₀ (P ++ [PathElem.field i]) (childKind k s).tags vs[i] := by
  cases s with
  | tuple n => simpa using h.append (.fieldTuple hi .empty)
  | adt T c τs n => exact h.append (.fieldAdt hi .empty)

/-- A write keeps the constructors crossed by every read that is not strictly below it. -/
theorem _root_.BorrowCheck.PL.Write.readC_keep {D : BC.DeclCtx} {v w v' : Value} {P : PathElems}
    (h : Write D v P w v') : ∀ {Q : PathElems} {cs : List Nat} {x : Value}, ReadC v Q cs x →
      (∀ e R, Q ≠ P ++ e :: R) → ∃ x', ReadC v' Q cs x' := by
  induction h with
  | empty hP _ =>
    intro Q cs x hr hQ
    subst hP
    cases hr with
    | empty => exact ⟨_, .empty⟩
    | fieldTuple _ _ => exact absurd rfl (hQ _ _)
    | fieldAdt _ _ => exact absurd rfl (hQ _ _)
  | @fieldTuple v w v' vi' vs i Pi Q' hv hi hP hw hv' ih =>
    intro Q cs x hr hQ
    subst hv hP hv'
    cases hr with
    | empty => exact ⟨_, .empty⟩
    | @fieldTuple _ j _ _ _ hj hrj =>
      by_cases hij : j = i
      · subst hij
        obtain ⟨x', hx'⟩ := ih hrj (fun e R he => hQ e R (by rw [he]; rfl))
        exact ⟨x', .fieldTuple (by simpa using hi) (by simpa using hx')⟩
      · exact ⟨x, .fieldTuple (by simpa using hj)
          (by rwa [List.getElem_set_ne (Ne.symm hij)])⟩
  | @fieldAdt v w v' vi' T n i τs vs Pi Q' hv hi hP hw hv' ih =>
    intro Q cs x hr hQ
    subst hv hP hv'
    cases hr with
    | empty => exact ⟨_, .empty⟩
    | @fieldAdt _ _ _ _ j _ _ _ hj hrj =>
      by_cases hij : j = i
      · subst hij
        obtain ⟨x', hx'⟩ := ih hrj (fun e R he => hQ e R (by rw [he]; rfl))
        exact ⟨x', .fieldAdt (by simpa using hi) (by simpa using hx')⟩
      · exact ⟨x, .fieldAdt (by simpa using hj)
          (by rwa [List.getElem_set_ne (Ne.symm hij)])⟩

theorem _root_.BorrowCheck.PL.StateWrite.readC_keep {D : BC.DeclCtx} {S S' : State} {π q : Path} {w x : Value}
    {cs : List Nat} (h : StateWrite D S π w S') (hr : StateReadC S q cs x)
    (hq : ∀ (e : PathElem) (R : PathElems), q ≠ π ++ e :: R) : ∃ x', StateReadC S' q cs x' := by
  obtain ⟨@⟨b, P, v, v', hπ, hl, hw, hH⟩, _⟩ := h
  subst hπ
  obtain ⟨v₀, hl₀, hr₀⟩ := hr
  by_cases hb : q.id_block = b
  · rw [hb, hl] at hl₀
    cases hl₀
    obtain ⟨x', hx'⟩ := hw.readC_keep hr₀ (fun e R he => hq e R (Path.eq_of hb he))
    exact ⟨x', v', by rw [hH, hb]; exact Heap.lookup_update_self _ _ _, hx'⟩
  · exact ⟨x, v₀, by rw [hH, Heap.lookup_update_ne _ _ hb]; exact hl₀, hr₀⟩

structure CellsOk (S : State) (m : CellMap) : Prop where
  deep : ∀ π π' k v c', m[pathKey π]? = some (k, .val v) → m[pathKey π']? = some c' →
    Covers π π' → π = π'
  read : ∀ π k c, m[pathKey π]? = some (k, c) → ∃ v, StateReadC S π k.tags v ∧ c.Holds v
  heap : ∀ π k c, m[pathKey π]? = some (k, c) → k.area = .heap →
    ∀ x, EnvElem.binding x π.id_block ∉ S.env
  envDom : ∀ x id_block, EnvElem.binding x id_block ∈ S.env → id_block ∈ S.heap.dom
  bound : BoundOk S
  tok : ∀ id c, m[tokKey id]? = some c → (∃ v, S.heap.lookup id = some (.value v)) ∧
    (∀ x, EnvElem.binding x id ∉ S.env) ∧ ∀ k c', m[pathKey ⟨id, []⟩]? = some (k, c') → k.area = .tracked

/-- `m'` is `m` with one `val` cell added for each field of `π`. -/
structure Fields (m m' : CellMap) (k : CellKind) (π : Path) (vs : List Value) : Prop where
  new : ∀ i (hi : i < vs.length),
    m'[pathKey (π ++ [PathElem.field i])]? = some (k, .val vs[i])
  fresh : ∀ i, i < vs.length → m[pathKey (π ++ [PathElem.field i])]? = none
  old : ∀ π', (∀ i, i < vs.length → π' ≠ π ++ [PathElem.field i]) →
    m'[pathKey π']? = m[pathKey π']?
  tok : ∀ id, m'[tokKey id]? = m[tokKey id]?

theorem pathKey_inj {π π' : Path} (h : pathKey π = pathKey π') : π = π' := by
  obtain ⟨⟨b⟩, Pi⟩ := π
  obtain ⟨⟨b'⟩, Pi'⟩ := π'
  simp only [pathKey, List.cons.injEq] at h
  obtain ⟨hb, hPi⟩ := h
  subst hb
  have : Pi = Pi' := by
    refine List.map_injective_iff.mpr ?_ hPi
    intro x y hxy
    cases x; cases y
    simpa using hxy
  subst this
  rfl

theorem Path.field_inj {π : Path} {i j : Nat}
    (h : π ++ [PathElem.field i] = π ++ [PathElem.field j]) : i = j := by
  have hp : π.projs ++ [PathElem.field i] = π.projs ++ [PathElem.field j] :=
    congrArg Path.projs h
  simpa using hp

theorem Path.field_ne (π : Path) (i : Nat) : π ++ [PathElem.field i] ≠ π := by
  intro h
  have hp : (π.projs ++ [PathElem.field i]).length = π.projs.length :=
    congrArg (fun p => p.projs.length) h
  simp at hp

theorem CellMap.get_set (m : CellMap) (π π' : Path) (c : CellKind × Cell) :
    (m.set π c)[pathKey π']? = if π' = π then some c else m[pathKey π']? := by
  unfold CellMap.set
  by_cases h : π' = π
  · subst h
    rw [ite_eq_left rfl]
    exact Iris.Std.get?_insert_eq (M := CellMapF) rfl
  · rw [ite_eq_right h]
    exact Iris.Std.get?_insert_ne (M := CellMapF)
      (fun hk => h (pathKey_inj hk).symm)

theorem CellMap.tok_set (m : CellMap) (π : Path) (c : CellKind × Cell) (id : BlockId) :
    (m.set π c)[tokKey id]? = m[tokKey id]? :=
  Iris.Std.get?_insert_ne (M := CellMapF) (fun hk => pathKey_ne_tokKey π id hk)

theorem CellMap.tok_del (m : CellMap) (π : Path) (id : BlockId) :
    (m.del π)[tokKey id]? = m[tokKey id]? :=
  Iris.Std.get?_delete_ne (M := CellMapF) (fun hk => pathKey_ne_tokKey π id hk)

theorem CellMap.get_del (m : CellMap) (π π' : Path) :
    (m.del π)[pathKey π']? = if π' = π then none else m[pathKey π']? := by
  unfold CellMap.del
  by_cases h : π' = π
  · subst h
    rw [ite_eq_left rfl]
    exact Iris.Std.get?_delete_eq (M := CellMapF) rfl
  · rw [ite_eq_right h]
    exact Iris.Std.get?_delete_ne (M := CellMapF) (fun hk => h (pathKey_inj hk).symm)

theorem shapeOf_build {s : Shape} {vs : List Value} (h : vs.length = s.arity) :
    shapeOf (s.build vs) = some s := by
  cases s <;> simp_all [Shape.build, shapeOf, Shape.arity]

theorem shapeOf_eq_some {v : Value} {s : Shape} (h : shapeOf v = some s) :
    ∃ vs, v = s.build vs ∧ vs.length = s.arity := by
  cases v with
  | tuple vs => cases h; exact ⟨vs, rfl, rfl⟩
  | adt T c τs vs => cases h; exact ⟨vs, rfl, rfl⟩
  | _ => cases h

theorem Read.build_field {s : Shape} {vs : List Value} {i : Nat} (hi : i < vs.length) :
    Read (s.build vs) [PathElem.field i] vs[i] := by
  cases s
  · exact .fieldTuple rfl hi rfl (.empty rfl rfl)
  · exact .fieldAdt rfl hi rfl (.empty rfl rfl)

theorem Read.build_field_lt {s : Shape} {vs : List Value} {i : Nat} {Q : PathElems}
    {w : Value} (h : Read (s.build vs) (PathElem.field i :: Q) w) : i < vs.length := by
  cases s with
  | tuple n =>
    cases h with
    | empty hP _ => cases hP
    | fieldTuple hv hi hP _ => cases hv; cases hP; exact hi
    | fieldAdt hv _ _ _ => cases hv
  | adt T c τs n =>
    cases h with
    | empty hP _ => cases hP
    | fieldTuple hv _ _ _ => cases hv
    | fieldAdt hv hi hP _ => cases hv; cases hP; exact hi

theorem Read.split {v w : Value} {P Q : PathElems} (h : Read v (P ++ Q) w) :
    ∃ u, Read v P u ∧ Read u Q w := by
  induction P generalizing v with
  | nil => exact ⟨v, .empty rfl rfl, h⟩
  | cons e P ih =>
    cases h with
    | empty hP _ => cases hP
    | fieldTuple hv hi hP hr =>
      cases hP
      obtain ⟨u, hu, hq⟩ := ih hr
      exact ⟨u, .fieldTuple hv hi rfl hu, hq⟩
    | fieldAdt hv hi hP hr =>
      cases hP
      obtain ⟨u, hu, hq⟩ := ih hr
      exact ⟨u, .fieldAdt hv hi rfl hu, hq⟩

theorem StateRead.field_lt {S : State} {π : Path} {s : Shape} {us : List Value} {j : Nat}
    {Q : PathElems} {w : Value} (h : StateRead S π (s.build us))
    (h' : StateRead S (π ++ (PathElem.field j :: Q)) w) : j < us.length := by
  obtain ⟨hπ, hlook, hread⟩ := h
  obtain ⟨hπ', hlook', hread'⟩ := h'
  subst hπ
  cases hπ'
  rw [hlook] at hlook'
  cases hlook'
  obtain ⟨u, hu, hq⟩ := Read.split hread'
  have hu' := hread.deterministic u hu
  subst hu'
  exact Read.build_field_lt hq

theorem Write.shape_below {D : BC.DeclCtx} {x w x' : Value} {R : PathElems}
    (h : Write D x R w x') (hR : R ≠ []) : shapeOf x' = shapeOf x := by
  cases h with
  | empty hP _ => exact absurd hP hR
  | fieldTuple hv _ _ _ hv' => subst hv hv'; simp [shapeOf]
  | fieldAdt hv _ _ _ hv' => subst hv hv'; simp [shapeOf]

theorem CellsOk.read_valC {S : State} {m : CellMap} (hok : CellsOk S m) {π : Path}
    {k : CellKind} {v : Value} (h : m[pathKey π]? = some (k, .val v)) :
    StateReadC S π k.tags v := by
  obtain ⟨u, hu, hh⟩ := hok.read π k _ h
  have hu' : u = v := hh
  exact hu' ▸ hu

theorem CellsOk.read_val {S : State} {m : CellMap} (hok : CellsOk S m) {π : Path}
    {k : CellKind} {v : Value} (h : m[pathKey π]? = some (k, .val v)) : StateRead S π v :=
  (hok.read_valC h).read

theorem CellsOk.block_mem_dom {S : State} {m : CellMap} (hok : CellsOk S m) {π : Path}
    {c : CellKind × Cell} (h : m[pathKey π]? = some c) : π.id_block ∈ S.heap.dom := by
  obtain ⟨k, c⟩ := c
  obtain ⟨v, ⟨v₀, hlook, _⟩, _⟩ := hok.read π k c h
  exact Heap.mem_dom_of_lookup hlook

theorem CellsOk.alloc {S : State} {m : CellMap} {id_block : BlockId} {v : Value}
    {k : CellKind} {Ω' : Env} (hok : CellsOk S m) (hfresh : id_block ∉ S.heap.dom)
    (hk : k.tags = [])
    (hheap : ∀ π k c, m[pathKey π]? = some (k, c) → k.area = .heap →
      ∀ x, EnvElem.binding x π.id_block ∉ Ω')
    (hnew : k.area = .heap → ∀ x, EnvElem.binding x id_block ∉ Ω')
    (hdom : ∀ x b, EnvElem.binding x b ∈ Ω' → b = id_block ∨ b ∈ S.heap.dom)
    (hbound : BoundOk ⟨S.heap.update id_block (.value v), Ω'⟩)
    (hΩ : ∀ x b, EnvElem.binding x b ∈ Ω' → b = id_block ∨ EnvElem.binding x b ∈ S.env) :
    m[pathKey ⟨id_block, []⟩]? = none ∧
    CellsOk ⟨S.heap.update id_block (.value v), Ω'⟩ (m.set ⟨id_block, []⟩ (k, .val v)) := by
  have hnone : m[pathKey ⟨id_block, []⟩]? = none := by
    cases h : m[pathKey ⟨id_block, []⟩]? with
    | none => rfl
    | some c => exact absurd (hok.block_mem_dom h) hfresh
  have hget := fun π => CellMap.get_set m ⟨id_block, []⟩ π (k, .val v)
  have htok : ∀ id' c, (m.set ⟨id_block, []⟩ (k, .val v))[tokKey id']? = some c →
      (∃ w, (S.heap.update id_block (.value v)).lookup id' = some (.value w)) ∧
      (∀ x, EnvElem.binding x id' ∉ Ω') ∧ ∀ k' c', (m.set ⟨id_block, []⟩ (k, .val v))[pathKey ⟨id', []⟩]? = some (k', c') →
        k'.area = .tracked := by
    intro id' c h
    rw [CellMap.tok_set] at h
    obtain ⟨⟨w, hw⟩, hu, hk'⟩ := hok.tok id' c h
    have hne : id' ≠ id_block := fun e => hfresh (e ▸ Heap.mem_dom_of_lookup hw)
    refine ⟨⟨w, by rw [Heap.lookup_update_ne _ _ hne]; exact hw⟩, fun x hx => ?_, fun k' c' hc => ?_⟩
    · rcases hΩ x id' hx with e | hx
      · exact hne e
      · exact hu x hx
    · rw [CellMap.get_set, ite_eq_right (fun e => hne (congrArg Path.id_block e))] at hc
      exact hk' k' c' hc
  refine ⟨hnone, ?_, ?_, ?_, ?_, hbound, htok⟩
  · intro π π' k₁ v₁ c' h h' hcov
    rw [hget] at h h'
    by_cases hπ : π = ⟨id_block, []⟩ <;> by_cases hπ' : π' = ⟨id_block, []⟩
    · rw [hπ, hπ']
    · rw [ite_eq_right hπ'] at h'
      subst hπ
      have hb : id_block = π'.id_block := hcov.1
      exact absurd (hb ▸ hok.block_mem_dom h') hfresh
    · rw [ite_eq_right hπ] at h
      subst hπ'
      have hb : id_block = π.id_block := hcov.1.symm
      exact absurd (hb ▸ hok.block_mem_dom h) hfresh
    · rw [ite_eq_right hπ] at h
      rw [ite_eq_right hπ'] at h'
      exact hok.deep π π' k₁ v₁ c' h h' hcov
  · intro π k₁ c h
    rw [hget] at h
    by_cases hπ : π = ⟨id_block, []⟩
    · rw [ite_eq_left hπ] at h
      cases h
      subst hπ
      exact ⟨v, ⟨v, Heap.lookup_update_self _ _ _, by rw [hk]; exact .empty⟩, rfl⟩
    · rw [ite_eq_right hπ] at h
      obtain ⟨u, ⟨u₀, hlook, hread⟩, hholds⟩ := hok.read π k₁ c h
      refine ⟨u, ⟨u₀, ?_, hread⟩, hholds⟩
      rw [Heap.lookup_update_ne]
      · exact hlook
      · intro heq
        exact hfresh (heq ▸ Heap.mem_dom_of_lookup hlook)
  · intro π k₁ c h ha x
    rw [hget] at h
    by_cases hπ : π = ⟨id_block, []⟩
    · rw [ite_eq_left hπ] at h
      cases h
      subst hπ
      exact hnew ha x
    · rw [ite_eq_right hπ] at h
      exact hheap π k₁ c h ha x
  · intro x b hx
    exact Heap.mem_dom_update.mpr (hdom x b hx)

theorem Read.write_below {D : BC.DeclCtx} {v₀ v v' w : Value} {P Pi : PathElems}
    (hr : Read v₀ P v) (hw : Write D v Pi w v') :
    ∃ v₀', Write D v₀ (P ++ Pi) w v₀' ∧ Read v₀' P v' := by
  induction hr with
  | empty hP hv =>
    subst hP hv
    exact ⟨v', hw, .empty rfl rfl⟩
  | @fieldTuple v₁ w₁ vs i P₁ Q₁ hv hi hP hread ih =>
    subst hv hP
    obtain ⟨vi', hwi, hri⟩ := ih hw
    exact ⟨.tuple (vs.set i vi'), .fieldTuple rfl hi rfl hwi rfl,
      .fieldTuple rfl (by simpa using hi) rfl (by simpa using hri)⟩
  | @fieldAdt v₁ w₁ T n i τs vs P₁ Q₁ hv hi hP hread ih =>
    subst hv hP
    obtain ⟨vi', hwi, hri⟩ := ih hw
    exact ⟨.adt T n τs (vs.set i vi'), .fieldAdt rfl hi rfl hwi rfl,
      .fieldAdt rfl (by simpa using hi) rfl (by simpa using hri)⟩

theorem StateRead.write_below {D : BC.DeclCtx} {S : State} {π : Path} {v v' w : Value}
    {Pi : PathElems} (hr : StateRead S π v) (hw : Write D v Pi w v') :
    ∃ S', StateWrite D S (π ++ Pi) w S' ∧ StateRead S' π v' ∧
      S'.heap.dom = S.heap.dom := by
  obtain ⟨hπ, hlook, hread⟩ := hr
  subst hπ
  obtain ⟨v₀', hw₀, hr₀⟩ := Read.write_below hread hw
  exact ⟨⟨S.heap.update _ (.value v₀'), S.env⟩, ⟨⟨rfl, hlook, hw₀, rfl⟩, rfl⟩,
    ⟨rfl, Heap.lookup_update_self _ _ _, hr₀⟩,
    Heap.dom_update_of_mem (Heap.mem_dom_of_lookup hlook)⟩

theorem CellsOk.write {D : BC.DeclCtx} {S : State} {m : CellMap} {k : CellKind} {π : Path}
    {v v' w : Value} {Pi : PathElems} (hok : CellsOk S m)
    (hget : m[pathKey π]? = some (k, .val v)) (hw : Write D v Pi w v') :
    ∃ S', StateWrite D S (π ++ Pi) w S' ∧ CellsOk S' (m.set π (k, .val v')) := by
  obtain ⟨S', hwrite, hread', hdom⟩ := StateRead.write_below (hok.read_val hget) hw
  have henv : S'.env = S.env := hwrite.2
  have htrace : ∀ π₁ k₁ c₁ x', m[pathKey π₁]? = some (k₁, c₁) → StateRead S' π₁ x' →
      (∀ (e : PathElem) (R : PathElems), π₁ ≠ (π ++ Pi) ++ e :: R) → StateReadC S' π₁ k₁.tags x' := by
    intro π₁ k₁ c₁ x' h₁ hx' hq
    obtain ⟨y, hy, _⟩ := hok.read π₁ k₁ c₁ h₁
    obtain ⟨x'', hx''⟩ := hwrite.readC_keep hy hq
    exact StateRead.deterministic hx''.read hx' ▸ hx''
  have hold : ∀ π₁ k₁ c₁, π₁ ≠ π → m[pathKey π₁]? = some (k₁, c₁) →
      ∃ x', StateReadC S' π₁ k₁.tags x' ∧ c₁.Holds x' := by
    intro π₁ k₁ c₁ hne h₁
    obtain ⟨x, hx, hholds⟩ := hok.read π₁ k₁ c₁ h₁
    have hn : ¬ (π₁.id_block = (π ++ Pi).id_block ∧ (π ++ Pi).projs <+: π₁.projs) := by
      rintro ⟨hb, hp⟩
      exact hne (hok.deep π π₁ k v _ hget h₁
        ⟨hb.symm, (List.prefix_append π.projs Pi).trans hp⟩).symm
    obtain ⟨x', hx', hcase⟩ := hwrite.1.read_old hx.read hn
    refine ⟨x', htrace π₁ k₁ c₁ x' h₁ hx' fun e R he =>
      hn ⟨by rw [he]; rfl, ⟨e :: R, by rw [he]; rfl⟩⟩, ?_⟩
    rcases hcase with ⟨R, hR, hRne, hW⟩ | hxx
    · have hb : (π ++ Pi).id_block = (π₁ ++ R).id_block := congrArg Path.id_block hR
      have hp : (π ++ Pi).projs = (π₁ ++ R).projs := congrArg Path.projs hR
      change π.id_block = π₁.id_block at hb
      change π.projs ++ Pi = π₁.projs ++ R at hp
      cases c₁ with
      | val u₁ =>
        exfalso
        rcases List.prefix_or_prefix_of_prefix (List.prefix_append π.projs Pi)
          (hp ▸ List.prefix_append π₁.projs R) with h | h
        · exact hne (hok.deep π π₁ k v _ hget h₁ ⟨hb, h⟩).symm
        · exact hne (hok.deep π₁ π k₁ u₁ _ h₁ hget ⟨hb.symm, h⟩)
      | shape s =>
        have hs : shapeOf x = some s := hholds
        exact (Write.shape_below hW hRne).trans hs
    · exact hxx ▸ hholds
  refine ⟨S', hwrite, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro π₁ π₂ k₁ v₁ c₂ h₁ h₂ hcov
    rw [CellMap.get_set] at h₁ h₂
    by_cases e₁ : π₁ = π <;> by_cases e₂ : π₂ = π
    · rw [e₁, e₂]
    · rw [ite_eq_right e₂] at h₂
      exact hok.deep π₁ π₂ k v _ (e₁ ▸ hget) h₂ hcov
    · rw [ite_eq_right e₁] at h₁
      exact hok.deep π₁ π₂ k₁ v₁ _ h₁ (e₂ ▸ hget) hcov
    · rw [ite_eq_right e₁] at h₁
      rw [ite_eq_right e₂] at h₂
      exact hok.deep π₁ π₂ k₁ v₁ _ h₁ h₂ hcov
  · intro π₁ k₁ c₁ h₁
    rw [CellMap.get_set] at h₁
    by_cases e : π₁ = π
    · rw [ite_eq_left e] at h₁
      cases h₁
      rw [e]
      refine ⟨v', htrace _ _ _ v' hget hread' fun e R he => ?_, rfl⟩
      have hl := congrArg (fun q : Path => q.projs.length) he
      change π.projs.length = (π.projs ++ Pi ++ e :: R).length at hl
      simp at hl
    · rw [ite_eq_right e] at h₁
      exact hold π₁ k₁ c₁ e h₁
  · intro π₁ k₁ c₁ h₁ ha x
    rw [CellMap.get_set] at h₁
    rw [henv]
    by_cases e : π₁ = π
    · rw [ite_eq_left e] at h₁
      cases h₁
      exact e ▸ hok.heap π _ _ hget ha x
    · rw [ite_eq_right e] at h₁
      exact hok.heap π₁ k₁ c₁ h₁ ha x
  · intro x b hx
    rw [henv] at hx
    rw [hdom]
    exact hok.envDom x b hx
  · exact hok.bound.keeps (stateWrite_keeps hwrite).1 (stateWrite_keeps hwrite).2
  · intro id' c h
    rw [CellMap.tok_set] at h
    obtain ⟨⟨w, hw⟩, hu, hk'⟩ := hok.tok id' c h
    refine ⟨(stateWrite_keeps hwrite).1 id' w hw, fun x hx => hu x (henv ▸ hx), fun k' c' hc => ?_⟩
    rw [CellMap.get_set] at hc
    by_cases e : (⟨id', []⟩ : Path) = π
    · rw [ite_eq_left e] at hc
      cases hc
      exact hk' k _ (e ▸ hget)
    · rw [ite_eq_right e] at hc
      exact hk' k' c' hc

theorem CellsOk.of_paths {S : State} {m m' : CellMap} (hok : CellsOk S m)
    (hp : ∀ π, m'[pathKey π]? = m[pathKey π]?)
    (ht : ∀ id c, m'[tokKey id]? = some c → (∃ v, S.heap.lookup id = some (.value v)) ∧
      (∀ x, EnvElem.binding x id ∉ S.env) ∧ ∀ k c', m[pathKey ⟨id, []⟩]? = some (k, c') → k.area = .tracked) :
    CellsOk S m' := by
  refine ⟨fun π π' k v c' h h' => ?_, fun π k c h => ?_, fun π k c h => ?_, hok.envDom, hok.bound,
    fun id c h => ?_⟩
  · rw [hp] at h h'; exact hok.deep π π' k v c' h h'
  · rw [hp] at h; exact hok.read π k c h
  · rw [hp] at h; exact hok.heap π k c h
  · obtain ⟨h₁, h₂, h₃⟩ := ht id c h
    exact ⟨h₁, h₂, fun k c' hc => h₃ k c' (by rw [← hp]; exact hc)⟩

theorem CellsOk.free {S : State} {m : CellMap} {id_block : BlockId} {k : CellKind}
    {v : Value} (hok : CellsOk S m)
    (hget : m[pathKey ⟨id_block, []⟩]? = some (k, .val v)) (hnb : ∀ x, EnvElem.binding x id_block ∉ S.env)
    (hnt : m[tokKey id_block]? = none) :
    CellsOk ⟨S.heap.update id_block .freed, S.env⟩ (m.del ⟨id_block, []⟩) := by
  have hne : ∀ π c', (m.del ⟨id_block, []⟩)[pathKey π]? = some c' →
      m[pathKey π]? = some c' ∧ π.id_block ≠ id_block := by
    intro π c' h
    rw [CellMap.get_del] at h
    by_cases hπ : π = ⟨id_block, []⟩
    · rw [ite_eq_left hπ] at h; cases h
    · rw [ite_eq_right hπ] at h
      refine ⟨h, fun hb => hπ ?_⟩
      exact (hok.deep ⟨id_block, []⟩ π k v _ hget h ⟨hb.symm, List.nil_prefix⟩).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro π π' k₁ v₁ c₂ h₁ h₂ hcov
    exact hok.deep π π' k₁ v₁ c₂ (hne π _ h₁).1 (hne π' c₂ h₂).1 hcov
  · intro π k₁ c h
    obtain ⟨hm, hb⟩ := hne π (k₁, c) h
    obtain ⟨u, ⟨u₀, hlook, hread⟩, hholds⟩ := hok.read π k₁ c hm
    exact ⟨u, ⟨u₀, (Heap.lookup_update_ne _ _ hb).trans hlook, hread⟩, hholds⟩
  · intro π k₁ c h ha x
    exact hok.heap π k₁ c (hne π _ h).1 ha x
  · intro x b hx
    exact Heap.dom_subset_dom_update _ _ _ (hok.envDom x b hx)
  · refine ⟨fun x j hx => ?_, hok.bound.2⟩
    have hj : j ≠ id_block := by rintro rfl; exact hnb x hx
    obtain ⟨w, hw⟩ := hok.bound.1 x j hx
    exact ⟨w, by rw [Heap.lookup_update_ne _ _ hj]; exact hw⟩
  · intro id' c h
    rw [CellMap.tok_del] at h
    have hne : id' ≠ id_block := by rintro rfl; rw [hnt] at h; cases h
    obtain ⟨⟨w, hw⟩, hu, hk'⟩ := hok.tok id' c h
    refine ⟨⟨w, by rw [Heap.lookup_update_ne _ _ hne]; exact hw⟩, hu, fun k' c' hc => ?_⟩
    rw [CellMap.get_del, ite_eq_right (fun e => hne (congrArg Path.id_block e))] at hc
    exact hk' k' c' hc

theorem Fields.nil {m : CellMap} {k : CellKind} {π : Path} : Fields m m k π [] :=
  ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i),
    fun _ _ => rfl, fun _ => rfl⟩

theorem Fields.snoc_set {m m₁ : CellMap} {k : CellKind} {π : Path} {vs : List Value}
    {v : Value} (hf : Fields m m₁ k π vs)
    (hfresh : m[pathKey (π ++ [PathElem.field vs.length])]? = none) :
    Fields m (m₁.set (π ++ [PathElem.field vs.length]) (k, .val v)) k π (vs ++ [v]) := by
  refine ⟨?_, ?_, ?_, fun id => (CellMap.tok_set _ _ _ id).trans (hf.tok id)⟩
  · intro i hi
    rw [CellMap.get_set]
    by_cases h : i = vs.length
    · subst h
      simp
    · have hi' : i < vs.length := by
        simp only [List.length_append, List.length_singleton] at hi
        omega
      rw [ite_eq_right (fun e => h (Path.field_inj e)), List.getElem_append_left hi']
      exact hf.new i hi'
  · intro i hi
    by_cases h : i = vs.length
    · subst h
      exact hfresh
    · refine hf.fresh i ?_
      simp only [List.length_append, List.length_singleton] at hi
      omega
  · intro π' hπ'
    rw [CellMap.get_set, ite_eq_right (hπ' vs.length (by simp))]
    exact hf.old π' (fun i hi => hπ' i (by simp; omega))

theorem Fields.snoc_del {m₁ m' : CellMap} {k : CellKind} {π : Path} {vs : List Value}
    {v : Value} (hf : Fields m₁ m' k π vs)
    (hget : m'[pathKey (π ++ [PathElem.field vs.length])]? = some (k, .val v)) :
    Fields (m₁.del (π ++ [PathElem.field vs.length])) m' k π (vs ++ [v]) := by
  refine ⟨?_, ?_, ?_, fun id => (hf.tok id).trans (CellMap.tok_del _ _ id).symm⟩
  · intro i hi
    by_cases h : i = vs.length
    · subst h
      simpa using hget
    · have hi' : i < vs.length := by
        simp only [List.length_append, List.length_singleton] at hi
        omega
      rw [List.getElem_append_left hi']
      exact hf.new i hi'
  · intro i hi
    rw [CellMap.get_del]
    by_cases h : i = vs.length
    · subst h
      simp
    · rw [ite_eq_right (fun e => h (Path.field_inj e))]
      refine hf.fresh i ?_
      simp only [List.length_append, List.length_singleton] at hi
      omega
  · intro π' hπ'
    rw [CellMap.get_del, ite_eq_right (hπ' vs.length (by simp))]
    exact hf.old π' (fun i hi => hπ' i (by simp; omega))

theorem CellsOk.fields_fresh {S : State} {m : CellMap} {k : CellKind} {π : Path}
    {v : Value} (hok : CellsOk S m) (hget : m[pathKey π]? = some (k, .val v))
    (c : CellKind × Cell) (i : Nat) :
    (m.set π c)[pathKey (π ++ [PathElem.field i])]? = none := by
  rw [CellMap.get_set, ite_eq_right (Path.field_ne π i)]
  cases h : m[pathKey (π ++ [PathElem.field i])]? with
  | none => rfl
  | some c' =>
    exact absurd (hok.deep π _ k v c' hget h ⟨rfl, List.prefix_append _ _⟩).symm
      (Path.field_ne π i)

theorem CellsOk.split {S : State} {m m' : CellMap} {k : CellKind} {π : Path} {s : Shape}
    {vs : List Value} (hok : CellsOk S m)
    (hget : m[pathKey π]? = some (k, .val (s.build vs))) (hlen : vs.length = s.arity)
    (hf : Fields (m.set π (k, .shape s)) m' (childKind k s) π vs) : CellsOk S m' := by
  have hu := hok.read_valC hget
  have hcell : ∀ π' c, m'[pathKey π']? = some c →
      (∃ i, ∃ hi : i < vs.length, π' = π ++ [PathElem.field i] ∧
        c = (childKind k s, .val vs[i])) ∨
      (π' = π ∧ c = (k, .shape s)) ∨
      ((∀ i, i < vs.length → π' ≠ π ++ [PathElem.field i]) ∧ π' ≠ π ∧
        m[pathKey π']? = some c) := by
    intro π' c h
    by_cases hch : ∃ i, i < vs.length ∧ π' = π ++ [PathElem.field i]
    · obtain ⟨i, hi, e⟩ := hch
      rw [e, hf.new i hi] at h
      exact .inl ⟨i, hi, e, (Option.some.inj h).symm⟩
    · have hn : ∀ i, i < vs.length → π' ≠ π ++ [PathElem.field i] :=
        fun i hi e => hch ⟨i, hi, e⟩
      rw [hf.old π' hn, CellMap.get_set] at h
      by_cases e : π' = π
      · rw [ite_eq_left e] at h
        exact .inr (.inl ⟨e, (Option.some.inj h).symm⟩)
      · rw [ite_eq_right e] at h
        exact .inr (.inr ⟨hn, e, h⟩)
  have htok : ∀ id' c, m'[tokKey id']? = some c → (∃ v, S.heap.lookup id' = some (.value v)) ∧
      (∀ x, EnvElem.binding x id' ∉ S.env) ∧ ∀ k' c', m'[pathKey ⟨id', []⟩]? = some (k', c') → k'.area = .tracked :=
    fun id' c h => by
    rw [hf.tok, CellMap.tok_set] at h
    obtain ⟨hw, hu, hk'⟩ := hok.tok id' c h
    refine ⟨hw, hu, fun k' c' hc => ?_⟩
    rcases hcell _ _ hc with ⟨i, _, e, _⟩ | ⟨e, hc'⟩ | ⟨_, _, hm⟩
    · have : ([] : PathElems).length = (π.projs ++ [PathElem.field i]).length :=
        congrArg (fun q : Path => q.projs.length) e
      simp at this
    · cases hc'
      exact hk' k _ (e ▸ hget)
    · exact hk' k' c' hm
  refine ⟨?_, ?_, ?_, hok.envDom, hok.bound, htok⟩
  · intro π₁ π₂ k₁ v₁ c₂ h₁ h₂ hcov
    rcases hcell π₁ _ h₁ with ⟨i, hi, e₁, _⟩ | ⟨_, hc⟩ | ⟨hn₁, e₁, hm₁⟩
    · rw [e₁] at hcov ⊢
      rcases hcell π₂ _ h₂ with ⟨j, hj, e₂, _⟩ | ⟨e₂, _⟩ | ⟨hn₂, e₂, hm₂⟩
      · rw [e₂] at hcov ⊢
        have hp : [PathElem.field i] <+: [PathElem.field j] :=
          (List.prefix_append_right_inj π.projs).mp hcov.2
        have hij : i = j := by simpa using hp
        rw [hij]
      · rw [e₂] at hcov
        have hle : (π.projs ++ [PathElem.field i]).length ≤ π.projs.length :=
          hcov.2.length_le
        simp only [List.length_append, List.length_singleton] at hle
        omega
      · exact absurd (hok.deep π π₂ k _ _ hget hm₂
          ⟨hcov.1, (List.prefix_append π.projs [PathElem.field i]).trans hcov.2⟩).symm e₂
    · cases hc
    · rcases hcell π₂ _ h₂ with ⟨j, hj, e₂, _⟩ | ⟨e₂, _⟩ | ⟨hn₂, e₂, hm₂⟩
      · rw [e₂] at hcov
        have hp : π₁.projs <+: π.projs ++ [PathElem.field j] := hcov.2
        rcases List.prefix_concat_iff.mp hp with h | h
        · exact absurd (Path.eq_of hcov.1 h) (hn₁ j hj)
        · exact absurd (hok.deep π₁ π k₁ v₁ _ hm₁ hget ⟨hcov.1, h⟩) e₁
      · rw [e₂] at hcov
        exact absurd (hok.deep π₁ π k₁ v₁ _ hm₁ hget hcov) e₁
      · exact hok.deep π₁ π₂ k₁ v₁ _ hm₁ hm₂ hcov
  · intro π₁ k₁ c₁ h₁
    rcases hcell π₁ _ h₁ with ⟨i, hi, e₁, hc⟩ | ⟨e₁, hc⟩ | ⟨_, _, hm₁⟩
    · cases hc
      rw [e₁]
      obtain ⟨v₀, hl, hr⟩ := hu
      exact ⟨vs[i], ⟨v₀, hl, ReadC.build_field hi hr⟩, rfl⟩
    · cases hc
      rw [e₁]
      exact ⟨s.build vs, hu, shapeOf_build hlen⟩
    · exact hok.read π₁ k₁ c₁ hm₁
  · intro π₁ k₁ c₁ h₁ ha x
    rcases hcell π₁ _ h₁ with ⟨i, hi, e₁, hc⟩ | ⟨e₁, hc⟩ | ⟨_, _, hm₁⟩
    · cases hc
      rw [e₁]
      exact hok.heap π _ _ hget (by rwa [childKind_area] at ha) x
    · cases hc
      rw [e₁]
      exact hok.heap π _ _ hget ha x
    · exact hok.heap π₁ k₁ c₁ hm₁ ha x

theorem CellsOk.merge {S : State} {m m' : CellMap} {k : CellKind} {π : Path} {s : Shape}
    {vs : List Value} (hok : CellsOk S m') (hget : m'[pathKey π]? = some (k, .shape s))
    (hlen : vs.length = s.arity) (hf : Fields m m' (childKind k s) π vs) :
    CellsOk S (m.set π (k, .val (s.build vs))) := by
  obtain ⟨u, huC, hholds⟩ := hok.read π k _ hget
  have hu := huC.read
  obtain ⟨us, hus, hlen'⟩ := shapeOf_eq_some hholds
  subst hus
  have hvs : us = vs := by
    refine List.ext_getElem (hlen'.trans hlen.symm) ?_
    intro i h₁ h₂
    exact StateRead.deterministic (HeapRead.append hu (Read.build_field h₁))
      (hok.read_val (hf.new i h₂))
  subst hvs
  have hold : ∀ π' c, m[pathKey π']? = some c →
      (∀ i, i < us.length → π' ≠ π ++ [PathElem.field i]) ∧ m'[pathKey π']? = some c := by
    intro π' c h
    have hn : ∀ i, i < us.length → π' ≠ π ++ [PathElem.field i] := by
      intro i hi e
      rw [e, hf.fresh i hi] at h
      cases h
    exact ⟨hn, (hf.old π' hn).trans h⟩
  have htok : ∀ id' c, (m.set π (k, .val (s.build us)))[tokKey id']? = some c → (∃ v, S.heap.lookup id' = some (.value v)) ∧
      (∀ x, EnvElem.binding x id' ∉ S.env) ∧ ∀ k' c', (m.set π (k, .val (s.build us)))[pathKey ⟨id', []⟩]? = some (k', c') → k'.area = .tracked :=
    fun id' c h => by
    rw [CellMap.tok_set, ← hf.tok] at h
    obtain ⟨hw, hu, hk'⟩ := hok.tok id' c h
    refine ⟨hw, hu, fun k' c' hc => ?_⟩
    rw [CellMap.get_set] at hc
    by_cases e : (⟨id', []⟩ : Path) = π
    · rw [ite_eq_left e] at hc
      cases hc
      exact hk' k _ (e ▸ hget)
    · rw [ite_eq_right e] at hc
      exact hk' k' c' (hold _ _ hc).2
  refine ⟨?_, ?_, ?_, hok.envDom, hok.bound, htok⟩
  · intro π₁ π₂ k₁ v₁ c₂ h₁ h₂ hcov
    rw [CellMap.get_set] at h₁ h₂
    by_cases e₁ : π₁ = π <;> by_cases e₂ : π₂ = π
    · rw [e₁, e₂]
    · rw [ite_eq_right e₂] at h₂
      obtain ⟨hn₂, hm₂⟩ := hold π₂ c₂ h₂
      exfalso
      rw [e₁] at hcov
      obtain ⟨Q, hQ⟩ := hcov.2
      cases Q with
      | nil => exact e₂ (Path.eq_of hcov.1.symm (by simpa using hQ.symm))
      | cons e Q =>
        obtain ⟨j⟩ := e
        have hπ₂ : π₂ = π ++ (PathElem.field j :: Q) := Path.eq_of hcov.1.symm hQ.symm
        obtain ⟨w, hw, _⟩ := hok.read π₂ c₂.1 c₂.2 hm₂
        have hj : j < us.length := StateRead.field_lt hu (hπ₂ ▸ hw.read)
        have hcov' : Covers (π ++ [PathElem.field j]) π₂ := by
          rw [hπ₂]
          refine ⟨rfl, Q, ?_⟩
          show π.projs ++ [PathElem.field j] ++ Q = π.projs ++ (PathElem.field j :: Q)
          simp
        exact hn₂ j hj (hok.deep _ π₂ _ _ c₂ (hf.new j hj) hm₂ hcov').symm
    · rw [ite_eq_right e₁] at h₁
      exact absurd (hok.deep π₁ π k₁ v₁ _ (hold π₁ _ h₁).2 hget (e₂ ▸ hcov)) e₁
    · rw [ite_eq_right e₁] at h₁
      rw [ite_eq_right e₂] at h₂
      exact hok.deep π₁ π₂ k₁ v₁ c₂ (hold π₁ _ h₁).2 (hold π₂ _ h₂).2 hcov
  · intro π₁ k₁ c₁ h₁
    rw [CellMap.get_set] at h₁
    by_cases e : π₁ = π
    · rw [ite_eq_left e] at h₁
      cases h₁
      exact ⟨s.build us, e ▸ huC, rfl⟩
    · rw [ite_eq_right e] at h₁
      exact hok.read π₁ k₁ c₁ (hold π₁ _ h₁).2
  · intro π₁ k₁ c₁ h₁ ha x
    rw [CellMap.get_set] at h₁
    by_cases e : π₁ = π
    · rw [ite_eq_left e] at h₁
      cases h₁
      exact e ▸ hok.heap π _ _ hget ha x
    · rw [ite_eq_right e] at h₁
      exact hok.heap π₁ k₁ c₁ (hold π₁ _ h₁).2 ha x


theorem _root_.BorrowCheck.PL.Value.layout_mapM_set {D : BC.DeclCtx} {vs : List Value}
    {τs : List BC.Ty} {u : Value} {τu : BC.Ty} (h : vs.mapM (Value.layout D) = some τs) (hu : u.layout D = some τu) (i : Nat) :
    (vs.set i u).mapM (Value.layout D) = some (τs.set i τu) := by
  induction vs generalizing τs i with
  | nil => simp at h; subst h; simp
  | cons x vs ih =>
    cases hx : x.layout D with
    | none => simp [List.mapM_cons, hx] at h
    | some a =>
      cases hm : vs.mapM (Value.layout D) with
      | none => simp [List.mapM_cons, hx, hm] at h
      | some τs₀ =>
        simp only [List.mapM_cons, hx, hm, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.some.injEq] at h
        subst h
        cases i with
        | zero => simp [List.mapM_cons, hu, hm]
        | succ i => simp [List.mapM_cons, hx, ih hm i]

theorem _root_.BorrowCheck.PL.Value.layout_mapM_get {D : BC.DeclCtx} {vs : List Value} {τs : List BC.Ty}
    (h : vs.mapM (Value.layout D) = some τs) {i : Nat} (hi : i < vs.length) :
    ∃ hi' : i < τs.length, vs[i].layout D = some τs[i] := by
  induction vs generalizing τs i with
  | nil => simp at hi
  | cons x vs ih =>
    cases hx : x.layout D with
    | none => simp [List.mapM_cons, hx] at h
    | some a =>
      cases hm : vs.mapM (Value.layout D) with
      | none => simp [List.mapM_cons, hx, hm] at h
      | some τs₀ =>
        simp only [List.mapM_cons, hx, hm, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.some.injEq] at h
        subst h
        cases i with
        | zero => exact ⟨by simp, by simpa using hx⟩
        | succ i =>
          obtain ⟨hi', hl⟩ := ih hm (i := i) (by simpa using hi)
          exact ⟨by simpa using hi', by simpa using hl⟩

theorem _root_.BorrowCheck.PL.Write.compatible {D : BC.DeclCtx} {v v' w w₀ : Value}
    {Q : PathElems} {τ : BC.Ty}
    (hr : Read v Q w₀) (hw : Write D v Q w v') (hc : ValuesCompatible D w w₀)
    (hv : v.Compatible D τ) : v'.Compatible D τ := by
  induction hw generalizing w₀ τ with
  | @empty v₁ w₁ v₁' Pi hP hv' =>
    subst hP hv'
    have hw₀ : w₀ = v₁ := by
      cases hr with
      | empty _ h => exact h
      | fieldTuple _ _ hP _ => cases hP
      | fieldAdt _ _ hP _ => cases hP
    subst hw₀
    obtain ⟨τ', hl, hc'⟩ := hv
    obtain ⟨τw, τw₀, hlw, hlw₀, hcw⟩ := hc
    have : τw₀ = τ' := Option.some.inj (hlw₀.symm.trans hl)
    subst this
    exact ⟨τw, hlw, .trans hcw hc'⟩
  | @fieldTuple v w v' vi' vs i Pi Q hv₀ hi hP hwi hv' ih =>
    subst hv₀ hP hv'
    have hri : Read vs[i] Q w₀ := by
      cases hr with
      | empty hP _ => cases hP
      | fieldTuple hv hi' hP hr' => cases hv; cases hP; exact hr'
      | fieldAdt hv _ _ _ => cases hv
    obtain ⟨τ', hl, hc'⟩ := hv
    unfold Value.HasLayout at hl
    simp only [Value.layout, Option.bind_eq_bind, Option.pure_def] at hl
    cases hm : vs.mapM (Value.layout D) with
    | none => simp [hm] at hl
    | some τs =>
      simp only [hm, Option.bind_some, Option.some.injEq] at hl
      subst hl
      obtain ⟨hi', hli⟩ := Value.layout_mapM_get hm hi
      obtain ⟨τi', hli', hci⟩ := ih hri hc (τ := τs[i]) ⟨τs[i], hli, .refl⟩
      refine ⟨.tuple (τs.set i τi'), ?_, .trans ?_ hc'⟩
      · unfold Value.HasLayout
        simp [Value.layout, Value.layout_mapM_set hm hli' i]
      · refine .tuple rfl rfl (by simp) ?_
        intro j hj
        by_cases hji : j = i
        · subst hji
          simpa using hci
        · simp only [List.getElem_set_ne (Ne.symm hji)]
          exact .refl
  | @fieldAdt v w v' vi' T n i τs vs Pi Q hv₀ hi hP hwi hv' ih =>
    subst hv₀ hP hv'
    obtain ⟨τ', hl, hc'⟩ := hv
    refine ⟨τ', ?_, hc'⟩
    unfold Value.HasLayout at hl ⊢
    simpa [Value.layout] using hl

/-- Every ADT node of the value has the fields that `Op-Cons` checks. -/
inductive _root_.BorrowCheck.PL.Value.Laid (D : BC.DeclCtx) : Value → Prop where
  | lit (lv : Literal) : Value.Laid D (.lit lv)
  | bot (τ : BC.Ty) : Value.Laid D (.bot τ)
  | ptr (π : Path) (τ : BC.Ty) : Value.Laid D (.ptr π τ)
  | fnPtr (f : String) (τs : List BC.Ty) : Value.Laid D (.fnPtr f τs)
  | tuple {vs : List Value} : (∀ v ∈ vs, Value.Laid D v) → Value.Laid D (.tuple vs)
  | adt {T : String} {n : Nat} {τs : List BC.Ty} {vs : List Value} {T_d : BC.TypeDecl} :
      D.HasTypeDecl T T_d → n < T_d.constructors.length → τs.length = T_d.typeVars.length →
      (hfields : vs.length = (T_d.ctor n).fields.length) →
      (∀ k (hk : k < vs.length), vs[k].Compatible D
        (BC.Ty.subst (T_d.substParams T_d.emptyLftArgs τs) (T_d.ctor n).fields[k])) →
      (∀ v ∈ vs, Value.Laid D v) → Value.Laid D (.adt T n τs vs)

/-- Every value block of the state is laid. -/
def StateLaid (D : BC.DeclCtx) (S : State) : Prop :=
  ∀ id v, S.heap.lookup id = some (.value v) → v.Laid D

theorem _root_.BorrowCheck.PL.Value.Laid.read {D : BC.DeclCtx} {v w : Value} {P : PathElems}
    (hl : v.Laid D) (hr : Read v P w) : w.Laid D := by
  induction hr with
  | empty _ hw => subst hw; exact hl
  | fieldTuple hv hi _ _ ih =>
    subst hv
    cases hl with
    | tuple h => exact ih (h _ (List.getElem_mem hi))
  | fieldAdt hv hi _ _ ih =>
    subst hv
    cases hl with
    | adt _ _ _ _ _ h => exact ih (h _ (List.getElem_mem hi))

theorem _root_.BorrowCheck.PL.Value.Laid.write {D : BC.DeclCtx} {v v' w old : Value}
    {P : PathElems} (hl : v.Laid D) (hr : Read v P old) (hw : Write D v P w v')
    (hc : ValuesCompatible D w old) (hwl : w.Laid D) : v'.Laid D := by
  induction hw generalizing old with
  | empty _ hv' => subst hv'; exact hwl
  | @fieldTuple v w v' vi' vs i Pi Q hv hi hP hwi hv' ih =>
    subst hv hP hv'
    have hri : Read vs[i] Q old := by
      cases hr with
      | empty hP _ => cases hP
      | fieldTuple hv hi' hP hr' => cases hv; cases hP; exact hr'
      | fieldAdt hv _ _ _ => cases hv
    cases hl with
    | tuple h =>
      have hi' := ih (h _ (List.getElem_mem hi)) hri hc hwl
      refine .tuple fun u hu => ?_
      rcases List.mem_or_eq_of_mem_set hu with hu | rfl
      · exact h u hu
      · exact hi'
  | @fieldAdt v w v' vi' T n i τs vs Pi Q hv hi hP hwi hv' ih =>
    subst hv hP hv'
    have hri : Read vs[i] Q old := by
      cases hr with
      | empty hP _ => cases hP
      | fieldTuple hv _ _ _ => cases hv
      | fieldAdt hv hi' hP hr' => cases hv; cases hP; exact hr'
    cases hl with
    | adt hT hn hτ hf hcs h =>
      have hi' := ih (h _ (List.getElem_mem hi)) hri hc hwl
      refine .adt hT hn hτ (by simpa using hf) (fun k hk => ?_) fun u hu => ?_
      · by_cases hki : k = i
        · subst hki
          simp only [List.getElem_set_self]
          exact Write.compatible hri hwi hc (hcs k hi)
        · simp only [List.getElem_set_ne (Ne.symm hki)]
          exact hcs k (by simpa using hk)
      · rcases List.mem_or_eq_of_mem_set hu with hu | rfl
        · exact h u hu
        · exact hi'

theorem StateLaid.read {D : BC.DeclCtx} {S : State} {π : Path} {v : Value}
    (hS : StateLaid D S) (h : StateRead S π v) : v.Laid D := by
  obtain ⟨_, hl, hr⟩ := h
  exact (hS _ _ hl).read hr

theorem StateLaid.update {D : BC.DeclCtx} {S : State} {v : Value} {b : BlockId} {Ω : Env}
    (hS : StateLaid D S) (hv : v.Laid D) : StateLaid D ⟨S.heap.update b (.value v), Ω⟩ := by
  intro id u h
  by_cases he : id = b
  · subst he
    simp only [Heap.lookup_update_self, Option.some.injEq, Block.value.injEq] at h
    exact h ▸ hv
  · exact hS id u ((Heap.lookup_update_ne _ _ he).symm.trans h)

theorem StateLaid.free {D : BC.DeclCtx} {S : State} {b : BlockId} {Ω : Env}
    (hS : StateLaid D S) : StateLaid D ⟨S.heap.update b .freed, Ω⟩ := by
  intro id u h
  by_cases he : id = b
  · subst he
    simp at h
  · exact hS id u ((Heap.lookup_update_ne _ _ he).symm.trans h)

theorem StateLaid.placeEval {D : BC.DeclCtx} {S : State} {π π' : Path} {v w : Value}
    {P : BC.Projs} (hS : StateLaid D S) (h : PlaceEval D S π v P w π') (hv : v.Laid D) :
    w.Laid D := by
  induction h with
  | base _ hw _ => subst hw; exact hv
  | deref _ _ hb _ _ _ ih => exact ih (hS.read hb)
  | fieldTuple hv' hi _ _ ih =>
    subst hv'
    cases hv with
    | tuple h => exact ih (h _ (List.getElem_mem hi))
  | fieldAdt hv' hi _ _ ih =>
    subst hv'
    cases hv with
    | adt _ _ _ _ _ h => exact ih (h _ (List.getElem_mem hi))

theorem StateLaid.place {D : BC.DeclCtx} {S : State} {p : BC.Place} {w : Value} {π : Path}
    (hS : StateLaid D S) (h : Place D S p w π) : w.Laid D := by
  obtain ⟨_, _, hr, he⟩ := h
  exact hS.placeEval he (hS.read hr)

theorem StateLaid.evalOp {D : BC.DeclCtx} {S : State} {op : BC.Operand} {v : Value}
    (hS : StateLaid D S) (h : EvalOp D S op v) : v.Laid D := by
  induction h with
  | literal _ hv => subst hv; exact .lit _
  | move _ hp => exact hS.place hp
  | copy _ hp => exact hS.place hp
  | tuple _ hv hm hlen _ ih =>
    subst hv
    refine .tuple fun u hu => ?_
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
    exact ih k (by omega)
  | cons _ hT hn hτ hm hops hf _ hσ hc hv ih =>
    subst hv hσ
    refine .adt hT hn hτ hf (fun k hk => hc k (by omega)) fun u hu => ?_
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
    exact ih k (by omega)

theorem StateLaid.evalRv {D : BC.DeclCtx} {S S' : State} {rv : BC.Rvalue} {v : Value}
    (hS : StateLaid D S) (h : EvalRv D S rv v S') : v.Laid D ∧ StateLaid D S' := by
  cases h with
  | operand _ hop _ => subst_vars; exact ⟨hS.evalOp hop, hS⟩
  | new _ hop _ _ _ _ _ _ => subst_vars; exact ⟨.ptr _ _, hS.update (hS.evalOp hop)⟩
  | _ => subst_vars; exact ⟨by constructor, hS⟩

abbrev BlockMapF := fun V => ExtTreeMap Nat V compare

/-- Every allocated block has a well-formed layout, and its value, while it has one, is
    compatible with it and laid. -/
structure LayoutsOk (D : BC.DeclCtx) (S : State) (lay : BlockMapF BC.Ty) : Prop where
  wf : ∀ (i : Nat) (τ : BC.Ty), lay[i]? = some τ → τ.WellFormed D .empty
  compat : ∀ (id : BlockId) (τ : BC.Ty) (v : Value), lay[id.id]? = some τ → S.heap.lookup id = some (.value v) →
    v.Compatible D τ
  total : ∀ id : BlockId, id ∈ S.heap.dom → ∃ τ : BC.Ty, lay[id.id]? = some τ
  dom : ∀ (id : BlockId) (τ : BC.Ty), lay[id.id]? = some τ → id ∈ S.heap.dom
  laid : StateLaid D S

theorem BlockId.eq_of_id {a b : BlockId} (h : a.id = b.id) : a = b := by
  cases a; cases b; cases h; rfl

theorem LayoutsOk.congr {D : BC.DeclCtx} {S S' : State} {lay : BlockMapF BC.Ty}
    (hok : LayoutsOk D S lay) (h : S.heap = S'.heap) : LayoutsOk D S' lay := by
  obtain ⟨hwf, hc, ht, hd, hl⟩ := hok
  refine ⟨hwf, ?_, ?_, ?_, fun id v hv => hl id v (h ▸ hv)⟩ <;> rw [← h] <;> assumption

theorem LayoutsOk.write {D : BC.DeclCtx} {S S' : State} {lay : BlockMapF BC.Ty} {π : Path}
    {w w₀ : Value} (hok : LayoutsOk D S lay) (hw : StateWrite D S π w S')
    (hr : StateRead S π w₀) (hc : ValuesCompatible D w w₀) (hwl : w.Laid D) :
    LayoutsOk D S' lay := by
  obtain ⟨@⟨b, Pi, v₀, v₀', hπ, hlook, hW, hH'⟩, _⟩ := hw
  obtain ⟨hπ', hlook', hR⟩ := hr
  subst hπ
  cases hπ'
  rw [hlook] at hlook'
  cases hlook'
  have hdom : S'.heap.dom = S.heap.dom :=
    hH' ▸ Heap.dom_update_of_mem (Heap.mem_dom_of_lookup hlook)
  refine ⟨hok.wf, ?_, ?_, ?_, ?_⟩
  · intro id τ v hl hv
    rw [hH'] at hv
    by_cases he : id = b
    · subst he
      rw [Heap.lookup_update_self] at hv
      cases hv
      exact Write.compatible hR hW hc (hok.compat _ τ _ hl hlook)
    · rw [Heap.lookup_update_ne _ _ he] at hv
      exact hok.compat id τ v hl hv
  · intro id h
    exact hok.total id (hdom ▸ h)
  · intro id τ h
    exact hdom ▸ hok.dom id τ h
  · intro id v hv
    rw [hH'] at hv
    by_cases he : id = b
    · subst he
      rw [Heap.lookup_update_self] at hv
      cases hv
      exact (hok.laid _ _ hlook).write hR hW hc hwl
    · rw [Heap.lookup_update_ne _ _ he] at hv
      exact hok.laid id v hv

theorem LayoutsOk.free {D : BC.DeclCtx} {S : State} {lay : BlockMapF BC.Ty}
    {id_block : BlockId} {Ω : Env} (hok : LayoutsOk D S lay) (hmem : id_block ∈ S.heap.dom) :
    LayoutsOk D ⟨S.heap.update id_block .freed, Ω⟩ lay := by
  have hdom : (S.heap.update id_block .freed).dom = S.heap.dom := Heap.dom_update_of_mem hmem
  refine ⟨hok.wf, ?_, ?_, ?_, ?_⟩
  · intro id τ v hl hv
    by_cases he : id = id_block
    · subst he
      simp at hv
    · rw [Heap.lookup_update_ne _ _ he] at hv
      exact hok.compat id τ v hl hv
  · intro id h
    exact hok.total id (by rw [hdom] at h; exact h)
  · intro id τ h
    show id ∈ (S.heap.update id_block .freed).dom
    rw [hdom]
    exact hok.dom id τ h
  · exact hok.laid.free

theorem LayoutsOk.alloc {D : BC.DeclCtx} {S : State} {lay : BlockMapF BC.Ty}
    {id_block : BlockId} {v : Value} {τ : BC.Ty} {Ω : Env} (hok : LayoutsOk D S lay)
    (hfresh : id_block ∉ S.heap.dom) (hlay : v.HasLayout D τ)
    (hwf : τ.WellFormed D .empty) (hvl : v.Laid D) :
    lay[id_block.id]? = none ∧ LayoutsOk D ⟨S.heap.update id_block (.value v), Ω⟩
      (Iris.Std.insert (M := BlockMapF) lay id_block.id τ) := by
  have hnone : lay[id_block.id]? = none := by
    cases h : lay[id_block.id]? with
    | none => rfl
    | some τ' => exact absurd (hok.dom _ _ h) hfresh
  have hget : ∀ i, (Iris.Std.insert (M := BlockMapF) lay id_block.id τ)[i]? =
      if i = id_block.id then some τ else lay[i]? := by
    intro i
    by_cases h : i = id_block.id
    · rw [ite_eq_left h]
      exact Iris.Std.get?_insert_eq (M := BlockMapF) h.symm
    · rw [ite_eq_right h]
      exact Iris.Std.get?_insert_ne (M := BlockMapF) (Ne.symm h)
  refine ⟨hnone, ?_, ?_, ?_, ?_, hok.laid.update hvl⟩
  · intro i τ' h
    rw [hget] at h
    by_cases hi : i = id_block.id
    · rw [ite_eq_left hi] at h
      cases h
      exact hwf
    · rw [ite_eq_right hi] at h
      exact hok.wf i τ' h
  · intro id τ' v' h hv
    rw [hget] at h
    by_cases he : id = id_block
    · subst he
      rw [ite_eq_left rfl] at h
      cases h
      simp only [Heap.lookup_update_self, Option.some.injEq, Block.value.injEq] at hv
      subst hv
      exact ⟨τ, hlay, .refl⟩
    · rw [ite_eq_right (fun h' => he (BlockId.eq_of_id h'))] at h
      rw [Heap.lookup_update_ne _ _ he] at hv
      exact hok.compat id τ' v' h hv
  · intro id h
    rw [hget]
    by_cases he : id = id_block
    · subst he
      exact ⟨τ, ite_eq_left rfl⟩
    · rw [ite_eq_right (fun h' => he (BlockId.eq_of_id h'))]
      exact hok.total id ((Heap.mem_dom_update.mp h).resolve_left he)
  · intro id τ' h
    rw [hget] at h
    refine Heap.mem_dom_update.mpr ?_
    by_cases he : id = id_block
    · exact .inl he
    · rw [ite_eq_right (fun h' => he (BlockId.eq_of_id h'))] at h
      exact .inr (hok.dom id τ' h)

theorem exists_fresh_block (S : State) : ∃ id_block : BlockId, id_block ∉ S.heap.dom := by
  have : Infinite BlockId :=
    Infinite.of_injective (fun n : Nat => (⟨n⟩ : BlockId)) (by intro a b h; cases h; rfl)
  exact Infinite.exists_notMem_finset S.heap.dom

class PLHeapGS (GF : BundledGFunctors) where
  [cellsG : GhostMapG GF (List Nat) (CellKind × Cell) CellMapF]
  [envG : GhostVarG GF Env]
  [layG : GhostMapG GF Nat BC.Ty BlockMapF]
  cellsName : GName
  envName : GName
  layName : GName

attribute [reducible, instance] PLHeapGS.cellsG PLHeapGS.envG PLHeapGS.layG

section

variable {GF : BundledGFunctors} [PLHeapGS GF]

abbrev cellsAuth (m : CellMap) : IProp GF :=
  ghost_map_auth (K := List Nat) (V := CellKind × Cell)
    (H := CellMapF) (PLHeapGS.cellsName GF) (DFrac.own 1) m

abbrev cellAt (k : CellKind) (π : Path) (c : Cell) : IProp GF :=
  ghost_map_elem (K := List Nat) (V := CellKind × Cell)
    (H := CellMapF) (PLHeapGS.cellsName GF) (DFrac.own 1)
    (pathKey π) (k, c)

def pointsTo (k : CellKind) (π : Path) (v : Value) : IProp GF :=
  cellAt k π (.val v)

def shapeAt (k : CellKind) (π : Path) (s : Shape) : IProp GF :=
  cellAt k π (.shape s)

/-- The variables of the current frame. -/
def curEnv (E : Env) : IProp GF :=
  ghost_var (PLHeapGS.envName GF) (DFrac.own (1 : Qp).half) E

/-- The block has the layout `τ`, up to compatibility, since it was allocated. -/
def blockLayout (id : BlockId) (τ : BC.Ty) : IProp GF :=
  ghost_map_elem (K := Nat) (V := BC.Ty) (H := BlockMapF) (PLHeapGS.layName GF)
    DFrac.discard id.id τ

instance (id : BlockId) (τ : BC.Ty) : Persistent (blockLayout (GF := GF) id τ) := by
  unfold blockLayout
  infer_instance

theorem blockLayout_of_elem {id : BlockId} {τ : BC.Ty} :
    ghost_map_elem (K := Nat) (V := BC.Ty) (H := BlockMapF) (PLHeapGS.layName GF)
      DFrac.discard id.id τ ⊢ blockLayout (GF := GF) id τ := .rfl

abbrev layAuth (lay : BlockMapF BC.Ty) : IProp GF :=
  ghost_map_auth (K := Nat) (V := BC.Ty) (H := BlockMapF) (PLHeapGS.layName GF)
    (DFrac.own 1) lay

def layoutInterp (D : BC.DeclCtx) (S : State) : IProp GF :=
  iprop(∃ lay : BlockMapF BC.Ty, layAuth lay ∗
    ([∗map] i ↦ τ ∈ lay, blockLayout ⟨i⟩ τ) ∗ ⌜LayoutsOk D S lay⌝)

def heapInterp (D : BC.DeclCtx) (S : State) : IProp GF :=
  iprop(∃ m : CellMap, cellsAuth m ∗ ⌜CellsOk S m⌝ ∗
    ghost_var (PLHeapGS.envName GF) (DFrac.own (1 : Qp).half) S.env ∗ layoutInterp D S)

instance : PLGS GF where
  stateInterp := heapInterp

theorem stateInterp_eq {D : BC.DeclCtx} {S : State} :
    (stateInterp D S : IProp GF) = heapInterp D S := rfl

theorem layoutInterp_congr {D : BC.DeclCtx} {S S' : State} (h : S.heap = S'.heap) :
    layoutInterp D S ⊢@{IProp GF} layoutInterp D S' := by
  unfold layoutInterp
  iintro ⟨%lay, Ha, Hm, %hok⟩
  iexists lay
  iframe Ha Hm
  ipureintro
  exact hok.congr h

theorem layoutInterp_write {D : BC.DeclCtx} {S S' : State} {π : Path} {w w₀ : Value}
    (hw : StateWrite D S π w S') (hr : StateRead S π w₀) (hc : ValuesCompatible D w w₀)
    (hwl : w.Laid D) : layoutInterp D S ⊢@{IProp GF} layoutInterp D S' := by
  unfold layoutInterp
  iintro ⟨%lay, Ha, Hm, %hok⟩
  iexists lay
  iframe Ha Hm
  ipureintro
  exact hok.write hw hr hc hwl

theorem layoutInterp_free {D : BC.DeclCtx} {S : State} {id_block : BlockId} {Ω : Env}
    (hmem : id_block ∈ S.heap.dom) :
    layoutInterp D S ⊢@{IProp GF} layoutInterp D ⟨S.heap.update id_block .freed, Ω⟩ := by
  unfold layoutInterp
  iintro ⟨%lay, Ha, Hm, %hok⟩
  iexists lay
  iframe Ha Hm
  ipureintro
  exact hok.free hmem

theorem layoutInterp_alloc {D : BC.DeclCtx} {S : State} {id_block : BlockId} {v : Value}
    {τ : BC.Ty} {Ω : Env} (hfresh : id_block ∉ S.heap.dom) (hlay : v.HasLayout D τ)
    (hwf : τ.WellFormed D .empty) (hvl : v.Laid D) :
    ⊢@{IProp GF} layoutInterp D S ==∗
      layoutInterp D ⟨S.heap.update id_block (.value v), Ω⟩ ∗ blockLayout id_block τ := by
  unfold layoutInterp
  iintro ⟨%lay, Ha, Hm, %hok⟩
  obtain ⟨hnone, hok'⟩ := hok.alloc (Ω := Ω) hfresh hlay hwf hvl
  imod ghost_map_insert_persist id_block.id τ hnone $$ Ha with ⟨Ha, #Hl⟩
  imodintro
  isplitl
  · iexists _
    iframe Ha
    isplitl
    · iapply (bigSepM_insert (Φ := fun i τ => blockLayout (GF := GF) ⟨i⟩ τ) (m := lay)
        hnone).2
      isplitr [Hm]
      · iapply blockLayout_of_elem
        iexact Hl
      · iexact Hm
    · ipureintro
      exact hok'
  · iapply blockLayout_of_elem
    iexact Hl

theorem blockLayout_get {D : BC.DeclCtx} {S : State} {id : BlockId} (h : id ∈ S.heap.dom) :
    stateInterp D S ⊢@{IProp GF} ∃ τ, blockLayout id τ := by
  rw [stateInterp_eq]
  unfold heapInterp layoutInterp
  iintro ⟨%m, _, _, _, %lay, _, Hm, %hok⟩
  obtain ⟨τ, hτ⟩ := hok.total id h
  iexists τ
  iapply (bigSepM_lookup (Φ := fun i τ => blockLayout (GF := GF) ⟨i⟩ τ) (m := lay) hτ)
  iexact Hm

theorem blockLayout_compat {D : BC.DeclCtx} {S : State} {id : BlockId} {τ : BC.Ty} {v : Value}
    (h : S.heap.lookup id = some (.value v)) :
    stateInterp D S ∗ blockLayout id τ ⊢@{IProp GF} ⌜τ.WellFormed D .empty ∧ v.Compatible D τ⌝ := by
  rw [stateInterp_eq]
  unfold heapInterp layoutInterp blockLayout
  iintro ⟨⟨%m, _, _, _, %lay, Ha, _, %hok⟩, Hl⟩
  icases ghost_map_lookup $$ Ha Hl with %hget
  ipureintro
  exact ⟨hok.wf _ _ hget, hok.compat id τ v hget h⟩

/-- Every value block of the state is laid. -/
theorem stateInterp_laid {D : BC.DeclCtx} {S : State} :
    ⊢@{IProp GF} stateInterp D S -∗ ⌜StateLaid D S⌝ := by
  rw [stateInterp_eq]
  unfold heapInterp layoutInterp
  iintro ⟨%m, _, _, _, %lay, _, _, %hok⟩
  ipureintro
  exact hok.laid

/-- A constructor value read from the state has the fields that `Op-Cons` checks. -/
theorem layout_read_field {D : BC.DeclCtx} {S : State} {π : Path} {T : String} {n : Nat}
    {τs : List BC.Ty} {vs : List Value} (h : StateRead S π (.adt T n τs vs)) :
    ⊢@{IProp GF} stateInterp D S -∗ ⌜∃ T_d, D.HasTypeDecl T T_d ∧
      n < T_d.constructors.length ∧ τs.length = T_d.typeVars.length ∧
      ∃ hfields : vs.length = (T_d.ctor n).fields.length, ∀ i (hi : i < vs.length),
        vs[i].Compatible D
          (BC.Ty.subst (T_d.substParams T_d.emptyLftArgs τs) (T_d.ctor n).fields[i])⌝ := by
  iintro HS
  icases stateInterp_laid $$ HS with %hS
  ipureintro
  cases hS.read h with
  | adt hT hn hτ hf hc _ => exact ⟨_, hT, hn, hτ, hf, hc⟩

/-- The shape cell reads the state with the constructors of its kind. -/
theorem shapeAt_readC {D : BC.DeclCtx} {S : State} {k : CellKind} {π : Path} {s : Shape} :
    ⊢@{IProp GF} stateInterp D S -∗ shapeAt k π s -∗
      ⌜∃ v, StateReadC S π k.tags v ∧ shapeOf v = some s⌝ := by
  rw [stateInterp_eq]
  unfold heapInterp shapeAt cellAt cellsAuth
  iintro ⟨%m, Hauth, %hok, Henv, HL⟩ Hs
  icases ghost_map_lookup $$ Hauth Hs with %hget
  ipureintro
  exact hok.read π k _ hget

theorem shapeAt_read {D : BC.DeclCtx} {S : State} {k : CellKind} {π : Path} {s : Shape} :
    ⊢@{IProp GF} stateInterp D S -∗ shapeAt k π s -∗
      ⌜∃ v, StateRead S π v ∧ shapeOf v = some s⌝ := by
  iintro HS Hs
  icases shapeAt_readC $$ HS Hs with %h
  ipureintro
  obtain ⟨v, hv, hs⟩ := h
  exact ⟨v, hv.read, hs⟩

/-- The cell reads the state with the constructors of its kind. -/
theorem pointsTo_readC {D : BC.DeclCtx} {S : State} {k : CellKind} {π : Path} {v : Value} :
    ⊢@{IProp GF} stateInterp D S -∗ pointsTo k π v -∗ ⌜StateReadC S π k.tags v⌝ := by
  rw [stateInterp_eq]
  unfold heapInterp pointsTo cellAt cellsAuth
  iintro ⟨%m, Hauth, %hok, Henv, HL⟩ Hpt
  icases ghost_map_lookup $$ Hauth Hpt with %hget
  ipureintro
  exact hok.read_valC hget

theorem pointsTo_read {D : BC.DeclCtx} {S : State} {k : CellKind} {π : Path} {v : Value} :
    ⊢@{IProp GF} stateInterp D S -∗ pointsTo k π v -∗ ⌜StateRead S π v⌝ := by
  iintro HS Hpt
  icases pointsTo_readC $$ HS Hpt with %h
  ipureintro
  exact h.read

theorem pointsTo_write {D : BC.DeclCtx} {S : State} {k : CellKind} {π : Path}
    {v v' w w₀ : Value} {Pi : PathElems} (hwrite : Write D v Pi w v') (hold : Read v Pi w₀)
    (hcompat : ValuesCompatible D w w₀) (hwl : w.Laid D) :
    ⊢@{IProp GF} stateInterp D S -∗ pointsTo k π v ==∗
      ∃ S', ⌜StateWrite D S (π ++ Pi) w S'⌝ ∗ stateInterp D S' ∗ pointsTo k π v' := by
  simp only [stateInterp_eq]
  unfold heapInterp pointsTo cellAt cellsAuth
  iintro ⟨%m, Hauth, %hok, Henv, HL⟩ Hpt
  icases +keep ghost_map_lookup $$ Hauth Hpt with %hget
  have hr : StateRead S (π ++ Pi) w₀ := HeapRead.append (hok.read_val hget) hold
  obtain ⟨S', hwrite, hok'⟩ := hok.write hget hwrite
  imod ghost_map_update (k, Cell.val v') $$ Hauth Hpt with ⟨Hauth, Hpt⟩
  imodintro
  iexists S'
  iframe Hpt
  isplitr
  · ipureintro; exact hwrite
  · iexists _
    rw [hwrite.2]
    iframe Hauth Henv
    isplitr [HL]
    · ipureintro
      exact hok'
    · iapply layoutInterp_write hwrite hr hcompat hwl $$ HL

/-- The block of a heap allocation is allocated: an exclusive token, created by `pointsTo_alloc`, consumed
    by `pointsTo_free_tracked`. -/
def allocTok (id : BlockId) : IProp GF :=
  ghost_map_elem (K := List Nat) (V := CellKind × Cell) (H := CellMapF) (PLHeapGS.cellsName GF) (DFrac.own 1)
    (tokKey id) (CellKind.heap, .shape (.tuple 0))

theorem pointsTo_alloc {D : BC.DeclCtx} {S : State} {id_block : BlockId} {v : Value} {τ : BC.Ty}
    (hfresh : id_block ∉ S.heap.dom) (hlay : v.HasLayout D τ) (hwf : τ.WellFormed D .empty)
    (hvl : v.Laid D) :
    ⊢@{IProp GF} stateInterp D S ==∗
      stateInterp D ⟨S.heap.update id_block (.value v), S.env⟩ ∗
      pointsTo .heap ⟨id_block, []⟩ v ∗ blockLayout id_block τ := by
  rw [stateInterp_eq, stateInterp_eq]
  unfold heapInterp pointsTo cellAt cellsAuth
  iintro ⟨%m, Hauth, %hok, Henv, HL⟩
  obtain ⟨hnone, hok'⟩ := hok.alloc (v := v) (k := .heap) (Ω' := S.env) hfresh rfl hok.heap
    (fun _ x hx => hfresh (hok.envDom x _ hx)) (fun x b hx => Or.inr (hok.envDom x b hx))
    (hok.bound.keeps (HeapKeeps.update_value _ _ _) rfl) (fun _ _ hx => .inr hx)
  imod ghost_map_insert (pathKey ⟨id_block, []⟩) (CellKind.heap, Cell.val v) hnone $$ Hauth
    with ⟨Hauth, Hpt⟩
  imod layoutInterp_alloc (Ω := S.env) hfresh hlay hwf hvl $$ HL with ⟨HL, Hl⟩
  imodintro
  iframe Hpt Hl
  iexists _
  iframe Hauth Henv HL
  ipureintro
  exact hok'

theorem pointsTo_alloc_tracked {D : BC.DeclCtx} {S : State} {id_block : BlockId} {v : Value} {τ : BC.Ty}
    (hfresh : id_block ∉ S.heap.dom) (hlay : v.HasLayout D τ) (hwf : τ.WellFormed D .empty)
    (hvl : v.Laid D) :
    ⊢@{IProp GF} stateInterp D S ==∗
      stateInterp D ⟨S.heap.update id_block (.value v), S.env⟩ ∗
      pointsTo .tracked ⟨id_block, []⟩ v ∗ blockLayout id_block τ ∗ allocTok id_block := by
  rw [stateInterp_eq, stateInterp_eq]
  unfold heapInterp pointsTo cellAt cellsAuth allocTok
  iintro ⟨%m, Hauth, %hok, Henv, HL⟩
  obtain ⟨hnone, hok'⟩ := hok.alloc (v := v) (k := .tracked) (Ω' := S.env) hfresh rfl hok.heap
    (fun h => by cases h) (fun x b hx => Or.inr (hok.envDom x b hx))
    (hok.bound.keeps (HeapKeeps.update_value _ _ _) rfl) (fun _ _ hx => .inr hx)
  have hnt : (m.set ⟨id_block, []⟩ (CellKind.tracked, Cell.val v))[tokKey id_block]? = none := by
    rw [CellMap.tok_set]
    cases h : m[tokKey id_block]? with
    | none => rfl
    | some c => obtain ⟨⟨w, hw⟩, -⟩ := hok.tok id_block c h; exact absurd (Heap.mem_dom_of_lookup hw) hfresh
  imod ghost_map_insert (pathKey ⟨id_block, []⟩) (CellKind.tracked, Cell.val v) hnone $$ Hauth
    with ⟨Hauth, Hpt⟩
  imod ghost_map_insert (tokKey id_block) (CellKind.heap, Cell.shape (.tuple 0)) hnt $$ Hauth
    with ⟨Hauth, Htk⟩
  imod layoutInterp_alloc (Ω := S.env) hfresh hlay hwf hvl $$ HL with ⟨HL, Hl⟩
  imodintro
  iframe Hpt Hl Htk
  iexists _
  iframe Hauth Henv HL
  ipureintro
  refine hok'.of_paths (fun π => Iris.Std.get?_insert_ne (M := CellMapF) (fun h => pathKey_ne_tokKey π _ h.symm))
    fun id' c h => ?_
  by_cases e : id' = id_block
  · subst e
    refine ⟨⟨v, Heap.lookup_update_self _ _ _⟩, fun x hx => hfresh (hok.envDom x _ hx), fun k' c' hc => ?_⟩
    rw [CellMap.get_set, ite_eq_left rfl] at hc
    cases hc; rfl
  · have hne : tokKey id_block ≠ tokKey id' := fun h => e (tokKey_inj h).symm
    exact hok'.tok id' c ((Iris.Std.get?_insert_ne (M := CellMapF) hne).symm.trans h)

theorem allocTok_read {D : BC.DeclCtx} {S : State} {id : BlockId} :
    ⊢@{IProp GF} stateInterp D S -∗ allocTok id -∗ ⌜∃ v, S.heap.lookup id = some (.value v)⌝ := by
  rw [stateInterp_eq]
  unfold heapInterp allocTok cellsAuth
  iintro ⟨%m, Hauth, %hok, Henv, HL⟩ Ht
  icases ghost_map_lookup $$ Hauth Ht with %hget
  ipureintro
  exact (hok.tok id _ hget).1

theorem allocTok_unbound {D : BC.DeclCtx} {S : State} {id : BlockId} :
    ⊢@{IProp GF} stateInterp D S -∗ allocTok id -∗ ⌜∀ x, EnvElem.binding x id ∉ S.env⌝ := by
  rw [stateInterp_eq]
  unfold heapInterp allocTok cellsAuth
  iintro ⟨%m, Hauth, %hok, Henv, HL⟩ Ht
  icases ghost_map_lookup $$ Hauth Ht with %hget
  ipureintro
  exact (hok.tok id _ hget).2.1

theorem pointsTo_free_tracked {D : BC.DeclCtx} {S : State} {id_block : BlockId} {v : Value} :
    ⊢@{IProp GF} stateInterp D S -∗ pointsTo .tracked ⟨id_block, []⟩ v -∗ allocTok id_block ==∗
      stateInterp D ⟨S.heap.update id_block .freed, S.env⟩ := by
  rw [stateInterp_eq, stateInterp_eq]
  unfold heapInterp pointsTo cellAt cellsAuth allocTok
  iintro ⟨%m, Hauth, %hok, Henv, HL⟩ Hpt Htk
  icases +keep ghost_map_lookup $$ Hauth Hpt with %hget
  icases +keep ghost_map_lookup $$ Hauth Htk with %htk
  have hnb := (hok.tok id_block _ htk).2.1
  imod ghost_map_delete (tokKey id_block) (CellKind.heap, Cell.shape (.tuple 0)) $$ Hauth Htk with Hauth
  imod ghost_map_delete (pathKey ⟨id_block, []⟩) (CellKind.tracked, Cell.val v) $$ Hauth Hpt with Hauth
  imodintro
  iexists _
  iframe Hauth Henv
  isplitr [HL]
  · ipureintro
    have hok₁ : CellsOk S (Iris.Std.delete (M := CellMapF) m (tokKey id_block)) :=
      hok.of_paths (fun π => Iris.Std.get?_delete_ne (M := CellMapF) (fun h => pathKey_ne_tokKey π _ h.symm))
        fun id' c h => by
          have e : id' ≠ id_block := by
            rintro rfl
            have h0 := (Iris.Std.get?_delete_eq (M := CellMapF) (m := m) rfl).symm.trans h
            cases h0
          have hne : tokKey id_block ≠ tokKey id' := fun h => e (tokKey_inj h).symm
          exact hok.tok id' c ((Iris.Std.get?_delete_ne (M := CellMapF) hne).symm.trans h)
    have hget₁ : (Iris.Std.delete (M := CellMapF) m (tokKey id_block))[pathKey ⟨id_block, []⟩]? =
        some (CellKind.tracked, Cell.val v) := by
      exact (Iris.Std.get?_delete_ne (M := CellMapF) (fun h => pathKey_ne_tokKey _ _ h.symm)).trans hget
    exact hok₁.free hget₁ hnb (Iris.Std.get?_delete_eq (M := CellMapF) rfl)
  · iapply layoutInterp_free (hok.block_mem_dom hget) $$ HL

theorem pointsTo_free {D : BC.DeclCtx} {S : State} {k : CellKind} {id_block : BlockId}
    {v : Value} (hnb : ∀ x, EnvElem.binding x id_block ∉ S.env) (hk : k.area ≠ .tracked) :
    ⊢@{IProp GF} stateInterp D S -∗ pointsTo k ⟨id_block, []⟩ v ==∗
      stateInterp D ⟨S.heap.update id_block .freed, S.env⟩ := by
  rw [stateInterp_eq, stateInterp_eq]
  unfold heapInterp pointsTo cellAt cellsAuth
  iintro ⟨%m, Hauth, %hok, Henv, HL⟩ Hpt
  icases +keep ghost_map_lookup $$ Hauth Hpt with %hget
  have hnt : m[tokKey id_block]? = none := by
    cases h : m[tokKey id_block]? with
    | none => rfl
    | some c => exact absurd ((hok.tok id_block c h).2.2 k _ hget) hk
  imod ghost_map_delete (pathKey ⟨id_block, []⟩) (k, Cell.val v) $$ Hauth Hpt with Hauth
  imodintro
  iexists _
  iframe Hauth Henv
  isplitr [HL]
  · ipureintro
    exact hok.free hget hnb hnt
  · iapply layoutInterp_free (hok.block_mem_dom hget) $$ HL

theorem pointsTo_heap_unbound {D : BC.DeclCtx} {S : State} {k : CellKind} {π : Path}
    {v : Value} (hk : k.area = .heap) :
    ⊢@{IProp GF} stateInterp D S -∗ pointsTo k π v -∗
      ⌜∀ x, EnvElem.binding x π.id_block ∉ S.env⌝ := by
  rw [stateInterp_eq]
  unfold heapInterp pointsTo cellAt cellsAuth
  iintro ⟨%m, Hauth, %hok, Henv, HL⟩ Hpt
  icases ghost_map_lookup $$ Hauth Hpt with %hget
  ipureintro
  exact hok.heap π _ _ hget hk

theorem curEnv_agree {D : BC.DeclCtx} {S : State} {E : Env} :
    ⊢@{IProp GF} stateInterp D S -∗ curEnv E -∗ ⌜S.env = E⌝ := by
  rw [stateInterp_eq]
  unfold heapInterp curEnv
  iintro ⟨%m, Hauth, %hok, Henv, HL⟩ Hcur
  iapply ghost_var_agree $$ Henv Hcur

/-- Every bound block holds a value, and no block is bound twice. -/
theorem stateInterp_boundOk {D : BC.DeclCtx} {S : State} :
    ⊢@{IProp GF} stateInterp D S -∗ ⌜BoundOk S⌝ := by
  rw [stateInterp_eq]
  unfold heapInterp
  iintro ⟨%m, Hauth, %hok, Henv, HL⟩
  ipureintro
  exact hok.bound

/-- The root of a variable of the current environment can be read. -/
theorem stateInterp_var_read {D : BC.DeclCtx} {S : State} {E : Env} {x : String} {b : BlockId}
    (hx : E.lookup x = some b) :
    ⊢@{IProp GF} stateInterp D S -∗ curEnv E -∗ ⌜∃ v, S.heap.lookup b = some (.value v)⌝ := by
  iintro HS Hcur
  icases +keep stateInterp_boundOk $$ HS with %hb
  icases curEnv_agree $$ HS Hcur with %he
  ipureintro
  subst he
  exact hb.1 x b (Env.mem_of_lookup hx)

theorem cells_add_fields {m : CellMap} (k : CellKind) (π : Path) (vs : List Value)
    (hfresh : ∀ i, i < vs.length → m[pathKey (π ++ [PathElem.field i])]? = none) :
    ⊢@{IProp GF} cellsAuth m ==∗ ∃ m' : CellMap, ⌜Fields m m' k π vs⌝ ∗ cellsAuth m' ∗
      [∗list] i ↦ v ∈ vs, cellAt k (π ++ [PathElem.field i]) (.val v) := by
  unfold cellsAuth cellAt
  induction vs using List.reverseRecOn with
  | nil =>
    iintro Hauth
    imodintro
    iexists m
    iframe Hauth
    isplitr
    · ipureintro; exact Fields.nil
    · iapply bigSepL_nil.2
      iempintro
  | append_singleton vs v ih =>
    iintro Hauth
    imod ih (fun i hi => hfresh i (by simp; omega)) $$ Hauth with ⟨%m₁, %hf, Hauth, Hfields⟩
    have hlast : m[pathKey (π ++ [PathElem.field vs.length])]? = none :=
      hfresh vs.length (by simp)
    have hnone : m₁[pathKey (π ++ [PathElem.field vs.length])]? = none := by
      rw [hf.old _ (fun i hi e => absurd (Path.field_inj e) (by omega))]
      exact hlast
    imod ghost_map_insert (pathKey (π ++ [PathElem.field vs.length])) (k, Cell.val v) hnone
      $$ Hauth with ⟨Hauth, Hpt⟩
    imodintro
    iexists _
    iframe Hauth
    isplitr
    · ipureintro; exact hf.snoc_set hlast
    · iapply bigSepL_snoc.2
      iframe Hfields Hpt

theorem cells_remove_fields {m' : CellMap} (k : CellKind) (π : Path) (vs : List Value) :
    ⊢@{IProp GF} cellsAuth m' -∗
      ([∗list] i ↦ v ∈ vs, cellAt k (π ++ [PathElem.field i]) (.val v)) ==∗
      ∃ m : CellMap, ⌜Fields m m' k π vs⌝ ∗ cellsAuth m := by
  unfold cellsAuth cellAt
  induction vs using List.reverseRecOn with
  | nil =>
    iintro Hauth _
    imodintro
    iexists m'
    iframe Hauth
    ipureintro
    exact Fields.nil
  | append_singleton vs v ih =>
    iintro Hauth Hfields
    icases bigSepL_snoc.1 $$ Hfields with ⟨Hfields, Hpt⟩
    icases +keep ghost_map_lookup $$ Hauth Hpt with %hget
    imod ih $$ Hauth Hfields with ⟨%m₁, %hf, Hauth⟩
    imod ghost_map_delete (pathKey (π ++ [PathElem.field vs.length])) (k, Cell.val v)
      $$ Hauth Hpt with Hauth
    imodintro
    iexists _
    iframe Hauth
    ipureintro
    exact hf.snoc_del hget

theorem pointsTo_split {D : BC.DeclCtx} {S : State} {k : CellKind} {π : Path} {s : Shape} {vs : List Value}
    (hlen : vs.length = s.arity) :
    ⊢@{IProp GF} stateInterp D S -∗ pointsTo k π (s.build vs) ==∗
      stateInterp D S ∗ shapeAt k π s ∗
      [∗list] i ↦ v ∈ vs, pointsTo (childKind k s) (π ++ [PathElem.field i]) v := by
  rw [stateInterp_eq]
  unfold heapInterp pointsTo shapeAt
  iintro ⟨%m, Hauth, %hok, Henv, HL⟩ Hpt
  unfold cellAt cellsAuth
  icases +keep ghost_map_lookup $$ Hauth Hpt with %hget
  imod ghost_map_update (k, Cell.shape s) $$ Hauth Hpt with ⟨Hauth, Hsh⟩
  imod cells_add_fields (m := Iris.Std.insert (M := CellMapF) m (pathKey π) (k, .shape s))
    (childKind k s) π vs
    (fun i _ => hok.fields_fresh hget _ i) $$ Hauth with ⟨%m', %hf, Hauth, Hfields⟩
  imodintro
  iframe Hsh Hfields
  iexists m'
  iframe Hauth Henv HL
  ipureintro
  exact hok.split hget hlen hf

theorem pointsTo_merge {D : BC.DeclCtx} {S : State} {k : CellKind} {π : Path} {s : Shape} {vs : List Value}
    (hlen : vs.length = s.arity) :
    ⊢@{IProp GF} stateInterp D S -∗ shapeAt k π s -∗
      ([∗list] i ↦ v ∈ vs, pointsTo (childKind k s) (π ++ [PathElem.field i]) v) ==∗
      stateInterp D S ∗ pointsTo k π (s.build vs) := by
  rw [stateInterp_eq]
  unfold heapInterp pointsTo shapeAt
  iintro ⟨%m', Hauth, %hok, Henv, HL⟩ Hsh Hfields
  unfold cellAt cellsAuth
  icases +keep ghost_map_lookup $$ Hauth Hsh with %hget
  imod cells_remove_fields (childKind k s) π vs $$ Hauth Hfields with ⟨%m, %hf, Hauth⟩
  imod ghost_map_update (k, Cell.val (s.build vs)) $$ Hauth Hsh with ⟨Hauth, Hpt⟩
  imodintro
  iframe Hpt
  iexists _
  iframe Hauth Henv HL
  ipureintro
  exact hok.merge hget hlen hf

end

end BorrowCheck.PL.Logic

end
