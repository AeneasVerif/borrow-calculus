/-
  Tests of the existential lifetimes of constructors in the concrete syntax of BC
  crates (`exists 'a, …,` before the fields): elaboration, `#bc_print`, round
  trip, and the errors of the elaborator.
-/
import BorrowCheck.BC.Syntax.Delab

namespace ExistsTests

open BorrowCheck.BC

crate X begin
  struct Buf has Move { x: u32 }

  struct S has Move { exists 'a, alloc: Box<mut_loan 'a u32>, s1: &'a mut u32, s2: &'a mut u32 }

  struct P<+'b>(exists 'c, 'd, &'c mut u32, &'d mut (u32 | mut_loan 'b u32));

  enum Fut has Move {
    Running { exists 'g, buf: Box<mut_loan 'g Buf>, cur: &'g mut Buf },
    Tagged(exists 'g, &'g mut u32),
    Idle(Buf),
  }

  struct E { exists 'a, }
end

example : (X.Ty.S.constructors.map (·.exists)) = [[⟨"a"⟩]] := rfl
example : (X.Ty.P.constructors.map (·.exists)) = [[⟨"c"⟩, ⟨"d"⟩]] := rfl
example : (X.Ty.Fut.constructors.map (·.exists)) = [[⟨"g"⟩], [⟨"g"⟩], []] := rfl

-- the existential lifetime of `S` is instantiated in its field types
/-- info: [Box (⌊'z mut u32⌋), &'z mut (u32 | u32), &'z mut (u32 | u32)] -/
#guard_msgs in #eval X.Ty.S.fieldTypesExists 0 [] [] [some ⟨"z"⟩]

/--
info: struct Buf has Move {
  x: u32,
}

struct S has Move {
  exists 'a,
  alloc: Box<mut_loan 'a u32>,
  s1: &'a mut u32,
  s2: &'a mut u32,
}

struct P<+'b>(exists 'c, 'd, &'c mut u32, &'d mut (u32 | mut_loan 'b u32));

enum Fut has Move {
  Running { exists 'g, buf: Box<mut_loan 'g Buf>, cur: &'g mut Buf },
  Tagged(exists 'g, &'g mut u32),
  Idle(Buf),
}

struct E {
  exists 'a,
}
-/
#guard_msgs in #bc_print X

crate Y begin
  struct Buf has Move {
    x: u32,
  }

  struct S has Move {
    exists 'a,
    alloc: Box<mut_loan 'a u32>,
    s1: &'a mut u32,
    s2: &'a mut u32,
  }

  struct P<+'b>(exists 'c, 'd, &'c mut u32, &'d mut (u32 | mut_loan 'b u32));

  enum Fut has Move {
    Running { exists 'g, buf: Box<mut_loan 'g Buf>, cur: &'g mut Buf },
    Tagged(exists 'g, &'g mut u32),
    Idle(Buf),
  }

  struct E {
    exists 'a,
  }
end

example : X.decls = Y.decls := rfl

/-! ### Errors -/

/-- error: duplicate existential lifetime 'a' -/
#guard_msgs in
crate E1 begin
  struct S { exists 'a, 'a, x: &'a mut u32 }
end

/-- error: the existential lifetime 'a is a lifetime parameter of 'S' -/
#guard_msgs in
crate E2 begin
  struct S<+'a> { exists 'a, x: &'a mut u32 }
end

/-- error: undeclared lifetime 'g -/
#guard_msgs in
crate E3 begin
  enum F { A { exists 'g, x: &'g mut u32 }, B(&'g mut u32) }
end

/-- error: undeclared lifetime 'g -/
#guard_msgs in
crate E4 begin
  struct S where 'g <= 'g { exists 'g, x: &'g mut u32 }
end

end ExistsTests
