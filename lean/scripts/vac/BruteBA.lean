import BorrowCheck.BL.Spec.VacFuel
import BorrowCheck.BL.Spec.Examples
open BorrowCheck.BL BorrowCheck.BL.Vac BorrowCheck.BL.Examples Share Kill
abbrev S := Share TwoBA Unit Unit
instance : Inhabited S := ⟨.val ()⟩
def at2 : List TwoBA := [(0 : Fin 2), (1 : Fin 2)]
def ops : List (S → S) := at2.flatMap fun x =>
  [fun s => .life .none x s, fun s => .life .show x s, fun s => .life (.edit u u) x s,
   fun s => .life (.read u) x s]
def base : List S := [u, .none ℓ, .empty ℓ]
def lvl1 : List S := base ++ ops.flatMap fun f => base.map f
def lvl2 : List S := lvl1 ++ ops.flatMap fun f => lvl1.map f

def lay : Layout Unit → String
  | .base _ => "ℓ"
  | .ptr _ L => "*" ++ lay L
  | .tuple _ => "tup"
partial def pp : S → String
  | .val _ => "u"
  | .none L => "n" ++ (if L == ℓ then "" else lay L)
  | .empty L => "e" ++ (if L == ℓ then "" else lay L)
  | .ptr _ s => "box(" ++ pp s ++ ")"
  | .pin x s => s!"pin{x}(" ++ pp s ++ ")"
  | .life .none x s => s!"loan{(x : Fin 2).val}(" ++ pp s ++ ")"
  | .life .show x s => s!"lend{(x : Fin 2).val}(" ++ pp s ++ ")"
  | .life (.edit C P) x s => s!"E[{pp C},{pp P}]{(x : Fin 2).val}(" ++ pp s ++ ")"
  | .life (.read T) x s => s!"rd[{pp T}]{(x : Fin 2).val}(" ++ pp s ++ ")"
  | _ => "?"
def worlds : List (Down TwoBA) := let z : Down TwoBA := ⊥; [z, kill z (0 : Fin 2), kill z (1 : Fin 2), kill (kill z (0 : Fin 2)) (1 : Fin 2)]
def check (xs : List S) : IO Unit := do
  let n := xs.length
  let arr := xs.toArray
  IO.println s!"{n} shares, {worlds.length} worlds"
  for (w, wi) in worlds.zip [0,1,2,3] do
    let d := Worlds.dead w
    let le : Array (Array Bool) := arr.map fun x => arr.map fun y => decide (LeF w x y)
    let lr : Array (Array Bool) := arr.map fun x => arr.map fun y => decide (LeRF w x y)
    let lo : Array (Array Bool) := arr.map fun x => arr.map fun y => decide (LeOld w x y)
    let lro : Array (Array Bool) := arr.map fun x => arr.map fun y => decide (LeROld w x y)
    let mut bad := 0
    let mut diff := 0
    let mut diffR := 0
    let mut samples : Array String := #[]
    for i in [0:n] do
      if !le[i]![i]! || !lr[i]![i]! then bad := bad + 1; IO.println s!"refl fails {pp arr[i]!}"
      for j in [0:n] do
        if le[i]![j]! && !lr[i]![j]! then IO.println s!"le not leR {pp arr[i]!} {pp arr[j]!}"
        if le[i]![j]! then
          if vac d .own arr[i]! && !vac d .own arr[j]! then IO.println s!"O not kept {pp arr[i]!} {pp arr[j]!}"
          if vac d .rdr arr[i]! && !vac d .rdr arr[j]! then IO.println s!"R not kept {pp arr[i]!} {pp arr[j]!}"
        if lr[i]![j]! && vac d .rdr arr[i]! && !vac d .rdr arr[j]! then IO.println s!"R not kept by ≤ʳ {pp arr[i]!} {pp arr[j]!}"
        if le[i]![j]! != lo[i]![j]! then
          diff := diff + 1
          samples := samples.push s!"≤ old {lo[i]![j]!} new {le[i]![j]!}: {pp arr[i]!}  vs  {pp arr[j]!}"
        if lr[i]![j]! != lro[i]![j]! then
          diffR := diffR + 1
          samples := samples.push s!"≤ʳ old {lro[i]![j]!} new {lr[i]![j]!}: {pp arr[i]!}  vs  {pp arr[j]!}"
        if le[i]![j]! then
          for k in [0:n] do
            if le[j]![k]! && !le[i]![k]! then
              bad := bad + 1
              if bad < 10 then IO.println s!"TRANS ≤ fails {pp arr[i]!} | {pp arr[j]!} | {pp arr[k]!}"
        if lr[i]![j]! then
          for k in [0:n] do
            if lr[j]![k]! && !lr[i]![k]! then
              bad := bad + 1
              if bad < 10 then IO.println s!"TRANS ≤ʳ fails {pp arr[i]!} | {pp arr[j]!} | {pp arr[k]!}"
    IO.println s!"world {wi}: bad {bad}, diff ≤ {diff}, diff ≤ʳ {diffR}"
    for s in samples do IO.println s

def pbase : List S := [.empty (.ptr () ℓ), .none (.ptr () ℓ)] ++ lvl1.map (.ptr ()) ++
  [.ptr () (.pin 0 u), .ptr () (.pin 0 (.none ℓ)), .ptr () (.pin 1 (.none ℓ)), .ptr () (.pin 0 (.life .show (0 : Fin 2) (.none ℓ)))] ++
  at2.flatMap fun x => [.ptr () (.life (.edit u u) x (.none ℓ)), .ptr () (.life (.edit u (.empty ℓ)) x (.none ℓ)),
    .ptr () (.life (.edit (.empty ℓ) u) x (.none ℓ)), .ptr () (.life (.read u) x (.none ℓ)), .ptr () (.life (.read (.none ℓ)) x (.none ℓ))]
def plvl : List S := pbase ++ ops.flatMap fun f => pbase.map f
def pp2 : List S := [.empty (.ptr () (.ptr () ℓ)), .none (.ptr () (.ptr () ℓ))] ++ pbase.map (.ptr ())
def main1 : IO Unit := do
  check lvl2
  check plvl
  check pp2

#eval main1
