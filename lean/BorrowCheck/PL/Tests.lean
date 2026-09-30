import BorrowCheck.PL.Defs

namespace BorrowCheck.PL.Tests

private def bid₀ : BlockId := ⟨0⟩
private def bid₁ : BlockId := ⟨1⟩
private def H : Heap := (∅ : Heap).update bid₀ (.value (.lit (.bool true)))
private def S : State := ⟨H, [.binding "x" bid₀, .frame]⟩

#guard Env.lookup [.binding "x" bid₀, .binding "x" bid₁] "x" = some bid₀
#guard Env.lookup [.binding "y" bid₀, .binding "x" bid₁] "x" = some bid₁
#guard Env.lookup [.binding "y" bid₀, .frame, .binding "x" bid₁] "x" = none
#guard Env.lookup [] "x" = none
#guard bid₀ ∈ H.dom
#guard bid₁ ∉ H.dom
#guard bid₀ ∈ (H.update bid₀ .freed).dom
#guard (H.update bid₀ .freed).dom.card = 1
#guard match (H.update bid₀ .freed).lookup bid₀ with
  | some .freed => true
  | _ => false
#guard match (H.update bid₁ .freed).lookup bid₀ with
  | some (.value (.lit (.bool true))) => true
  | _ => false
#guard ((⟨bid₀, [.field 0]⟩ : Path) ++ [PathElem.field 1]) =
  ⟨bid₀, [.field 0, .field 1]⟩

#guard (Value.adt "Missing" 0 [] []).layout BC.DeclCtx.empty |>.isNone
#guard (Value.tuple [.lit (.bool true), .adt "Missing" 0 [] []]).layout
  BC.DeclCtx.empty |>.isNone
#guard match (Value.tuple [.lit (.bool true), .bot (.lit .u32)]).layout
    BC.DeclCtx.empty with
  | some (.tuple [.lit .bool, .lit .u32]) => true
  | _ => false
#guard match (Value.ptr ⟨bid₀, []⟩ (.box (.lit .u32))).layout BC.DeclCtx.empty with
  | some (.box (.lit .u32)) => true
  | _ => false

private def D : BC.DeclCtx :=
  { BC.DeclCtx.empty with
    types := fun T =>
      if T = "T" then some { BC.TypeDecl.default with
        lifetimes := [⟨⟨"a"⟩, .invariant⟩, ⟨⟨"b"⟩, .covariant⟩] }
      else none }

#guard match (Value.adt "T" 0 [.lit .u32] []).layout D with
  | some (.adt "T" [none, none] [.lit .u32]) => true
  | _ => false
#guard (Outcome.state .unit S).lift.isNone
#guard (Outcome.state (.continue 0) S).lift.isNone
#guard match (Outcome.state (.break 0) S).lift with
  | some (.state .unit _) => true
  | _ => false
#guard match (Outcome.state (.continue 2) S).lift with
  | some (.state (.continue 1) _) => true
  | _ => false
#guard match Outcome.outOfFuel.lift with
  | some .outOfFuel => true
  | _ => false
#guard match Outcome.abort.lift with
  | some .abort => true
  | _ => false

private def σ : BC.Subst :=
  BC.Subst.ofParams [⟨"a"⟩] ["a"] [⟨"b"⟩] [.lit .u32]

#guard σ.lft ⟨"a"⟩ = ⟨"b"⟩
#guard σ.lft ⟨"c"⟩ = ⟨"c"⟩
#guard match (BC.Value.mutBorrow (some ⟨"a"⟩) (.var "a") (.var "b")).subst σ with
  | .mutBorrow (some ⟨"b"⟩) (.lit .u32) (.var "b") => true
  | _ => false

end BorrowCheck.PL.Tests
