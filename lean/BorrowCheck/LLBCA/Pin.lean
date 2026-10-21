module

public import BorrowCheck.BC.Callable
public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.Substitution
public import BorrowCheck.LLBCA.LftCtx
public import BorrowCheck.LLBCA.Polarity
public import BorrowCheck.LLBCA.SharedSubtypeMixed
public import BorrowCheck.LLBCA.TypeVariable
public import BorrowCheck.DocGen.Attr

@[expose] public section

/-!
# Pin of a function pointer

`doc/Proofs/llbca.typ`, § Well-formedness, *Definition (pin of a function pointer)*.
-/

namespace BorrowCheck.LLBCA

/-- `reinst(Γ, τ, τ')`: `τ'` is `τ` in which occurrences of optional free lifetimes dead in
    `kill(Γ, Γ.ghosts)` (in particular `∅`) are replaced by `∅` or a ghost, independently at
    each occurrence (`doc/Proofs/llbca.typ`, *Definition (re-instantiation of the dead
    lifetimes)*). -/
@[typst "preinst" [true, true, true] false]
def ReinstDead (Γ : LftCtx) (τ τ' : BC.Value) : Prop :=
  BC.Value.LftRel (fun x x' => x' = x ∨
    (¬ BC.LftLiveNonempty (Γ.toLftCtx.killSet Γ.ghosts) x ∧
      x' ∈ ({none} : Finset (Option BC.Lifetime)) ∪ Γ.ghosts.image some)) τ τ'

/-- `pin(𝒟, Δ, Γ, f, τ⃗_j, τ, allowDead)`: a function pointer to `f` at the type arguments
    `τ⃗_j` is pinned at `τ` when some re-instantiation of the signature of `f` is a polarized
    shared subtype of `τ`, at the polarity `±` (RC-19: a pin is then preserved by
    the links, which a pin at `+` is not). A re-instantiation consists of fresh names
    `β⃗` for the binders of `τ`, one optional lifetime `κ^?_i` per lifetime parameter of `f`,
    and type arguments `τ⃗'_j` re-instantiating the dead lifetimes of `τ⃗_j` (`ReinstDead`,
    per occurrence). `τ⃗'_j'` (defined in the prose of the reference) is `τ⃗'_j` in which the
    dead lifetimes are ended outside the layout annotations (`BC.Value.endDeadLifetimes`) when
    `allowDead` holds, and the callability is checked at the lifetime arguments ended
    likewise, reading `∅` as live. RC-21: the pin carries the forget clause of the `γ`-clause
    of the function-pointer well-formedness at its own signature instance (the constraints
    `C_κ` of `sig(f)[β⃗, κ⃗, τ⃗'_j]`, opened at `β⃗'` fresh for `τ_j` too), for the stored type
    arguments `τ⃗_j` (the collapse ends their dead lifetimes, so the clause does not depend on
    `allowDead`).

    `pin_{Γ_b}(𝒟, Δ, Γ, f, τ⃗_j, τ, allowDead)` (RC-10): the pin is read in `Γ` and protected
    in `Γ_b`: the binders `β⃗` are fresh for `Γ_b` too, the dead lifetimes re-instantiated
    are those of `Γ_b` (`reinst(Γ_b, …)`) and the polarity is `±Γ_b`. -/
@[typst "ppin_prot" [true, true, true, true, true, true, true, true] false]
def PinProt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γ_b : LftCtx) (f : String) (τs : List BC.Value)
    (τ : BC.Value) (allowDead : Bool) : Prop :=
  ∃ (f_d : BC.FunDecl) (n : Nat) (C : List BC.LftVarConstraint) (τs_k : List BC.Value)
    (τ_o : BC.Value) (βs : List BC.Lifetime) (κs : List (Option BC.Lifetime))
    (τs' : List BC.Value),
    D.HasFunDecl f f_d ∧ τ = .fnPtr n C τs_k τ_o ∧
    BC.Fresh n βs (Γ.lifetimes ∪ Γ_b.lifetimes ∪ BC.Values.allLifetimes τs) ∧
    κs.length = f_d.lifetimes.length ∧
    ∃ hlen : τs'.length = τs.length, (∀ j (hj : j < τs.length),
      ReinstDead Γ_b τs[j] (τs'[j]'(hlen ▸ hj))) ∧
    SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) (f_d.sig βs κs τs') τ ∧
    (f_d.sig βs (if allowDead then κs.map Γ.endLft else κs)
      (if allowDead then τs'.map (BC.Value.endDeadLifetimes Γ) else τs')).CallableAt
        (live := BC.LftLiveOpt) D Δ.toBC Γ ∧
    -- RC-21: the forget clause of the `γ`-clause at the pin's own signature instance
    (∀ γ, Γ.fresh γ → ∀ j τ_j, τs[j]? = some τ_j → f_d.forgetClause j = true →
      ∃ (C_κ : List BC.LftVarConstraint) (τs_s : List BC.Value) (τ_s : BC.Value)
        (βs' : List BC.Lifetime),
        f_d.sig βs κs τs' = .fnPtr n C_κ τs_s τ_s ∧
        let Γ' := Γ.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C_κ)
        let τ'_j := Value.collapse Γ' γ τ_j
        BC.Value.WellFormed D Δ.toBC τ_j ∧
        BC.Fresh n βs'
          (Γ.lifetimes ∪ {γ} ∪ (f_d.sig βs κs τs').allLifetimes ∪ τ_j.allLifetimes) ∧
        BC.Forgettable D Δ.toBC (Γ'.freshBelow γ) ∅ false τ'_j)

/-- `pin(𝒟, Δ, Γ, f, τ⃗_j, τ, allowDead)`: the pin protected in its reading context
    (`Γ_b = Γ`). -/
@[typst "ppin" [true, true, true, true, true, true, true] false]
abbrev Pin (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (f : String) (τs : List BC.Value)
    (τ : BC.Value) (allowDead : Bool) : Prop :=
  PinProt D Δ Γ Γ f τs τ allowDead

end BorrowCheck.LLBCA

end
