module

public import BorrowCheck.PL.EvalStatement
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

namespace BorrowCheck.PL

/-! Block renamings and closed states, used by the determinism and simulation
proofs. -/

abbrev BlockRenaming := Equiv.Perm BlockId

abbrev BlockSubst := BlockId ↪ BlockId

mutual
def Value.ids : Value → Finset BlockId
  | .lit _ | .bot _ | .fnPtr .. => ∅
  | .ptr π _ => {π.id_block}
  | .tuple vs | .adt _ _ _ vs => Values.ids vs

def Values.ids : List Value → Finset BlockId
  | [] => ∅
  | v :: vs => v.ids ∪ Values.ids vs
end

/-- References may target freed blocks, but not absent heap entries. -/
def State.Closed (S : State) : Prop :=
  (∀ x id_block, EnvElem.binding x id_block ∈ S.env → id_block ∈ S.heap.dom) ∧
  (∀ id_block v, S.heap.lookup id_block = some (.value v) → v.ids ⊆ S.heap.dom)

def Path.rename (σ : BlockSubst) (π : Path) : Path :=
  ⟨σ π.id_block, π.projs⟩

def Value.rename (σ : BlockSubst) : Value → Value
  | .lit lv => .lit lv
  | .tuple vs => .tuple (vs.map (Value.rename σ))
  | .adt T n τs vs => .adt T n τs (vs.map (Value.rename σ))
  | .bot τ => .bot τ
  | .ptr π τ => .ptr (π.rename σ) τ
  | .fnPtr f τs => .fnPtr f τs

def Block.rename (σ : BlockSubst) : Block → Block
  | .value v => .value (v.rename σ)
  | .freed => .freed

def Heap.rename (σ : BlockSubst) (H : Heap) : Heap :=
  ⟨H.entries.map (fun e => ⟨σ e.1, e.2.rename σ⟩), by
    apply Multiset.nodup_keys.mp
    have h := H.nodupKeys.nodup_keys.map σ.injective
    simpa only [Multiset.keys, Multiset.map_map, Function.comp_def] using h⟩

def EnvElem.rename (σ : BlockSubst) : EnvElem → EnvElem
  | .binding x id_block => .binding x (σ id_block)
  | .frame => .frame

def Env.rename (σ : BlockSubst) (Ω : Env) : Env :=
  Ω.map (EnvElem.rename σ)

def State.rename (σ : BlockSubst) (S : State) : State :=
  ⟨S.heap.rename σ, S.env.rename σ⟩

def Outcome.rename (σ : BlockSubst) : Outcome → Outcome
  | .abort => .abort
  | .outOfFuel => .outOfFuel
  | .state r S => .state r (S.rename σ)

end BorrowCheck.PL

end
