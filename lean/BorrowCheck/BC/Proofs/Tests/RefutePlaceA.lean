module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.Proofs.MoveTransport
public import BorrowCheck.BC.Proofs.ForgetInversion
public import BorrowCheck.BC.Proofs.Lifetime
public import BorrowCheck.BC.Proofs.TransFree

@[expose] public section

/-! Scratch (never imported, never committed): `reports/refute-place-reorg.md`.
Completeness gap of `reports/place-reorg-proposal.md`: an accessor returning the shared-borrow
field of a self-referential structure through `&'b mut`. -/

namespace BorrowCheck.BC.Tests.RefutePlace

/-- **Fold-Cons** (proposed), as in `PlaceReorgA.lean`. -/
inductive Fold (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (γs : List Lifetime)
    (v₀ v₁ : Value) : Prop where
  | consAdt {T : String} {T_d : TypeDecl} {n : Nat} {αs' : List (Option Lifetime)}
      {τs τs' υs τf : List Value} :
      v₀ = .cons T n τs υs →
      v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      n < T_d.constructors.length →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      γs.length = (T_d.ctorExists n).length →
      γs.Nodup →
      T_d.fieldTypes n αs' τs' (γs.map some) = τf →
      (hlenυ : υs.length = τf.length) →
      (∀ k (hk : k < υs.length), Subtype D Δ Γ ∅ υs[k] τf[k]) →
      Fold D Δ Γ γs v₀ v₁

def u32 : Value := .lit (.int .u32)

/-! `struct P { ∃x. src : Box<shr_loan x u32>, cur : &x u32 }` (parser cursor, boxed so that the
declaration is forgettable), and
`fn cur<'b>(p : &'b mut P) -> &'b u32 { unfold *p (fresh g); @out = copy (*p).cur; … }`. -/

def lx : Lifetime := ⟨"x"⟩

def P_d : TypeDecl where
  name := "P"
  lifetimes := []
  typeVars := []
  constructors :=
    [{ name := none, «exists» := [lx],
       fields := [{ name := none, type := .box (.shrLoan (some (LftVar.free lx)) u32) },
                  { name := none, type := .shrBorrow (some (LftVar.free lx)) u32 }] }]
  move := none
  copy := none
  forget := []
  call := []
  lifetimeConstraints := ∅

def D : DeclCtx := ⟨[P_d], []⟩

theorem hasTypeDecl_P : D.HasTypeDecl "P" P_d := by
  simp [DeclCtx.HasTypeDecl, D, P_d]

theorem fieldTypes_P (γ : Lifetime) :
    P_d.fieldTypes 0 [] [] [some γ] =
      [.box (.shrLoan (some γ) u32), .shrBorrow (some γ) u32] := by
  simp [TypeDecl.fieldTypes, TypeDecl.ctor, TypeDecl.ctorBinders, TypeDecl.ctorExists,
    Constructor.types, Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg, u32, P_d]

def lb : Lifetime := ⟨"b"⟩
def lg : Lifetime := ⟨"g"⟩

/-- `Γ` after the unfold: `'b` frozen, `g` revealed; no constraint. -/
def Γc : LftCtx where
  live := {lb, lg}
  frozen := {lb}
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

theorem lb_ne_lg : lb ≠ lg := by simp [lb, lg]

/-- **The copy cannot be returned without a constraint**: in `Γc`, `&g u32 ≰ &'b u32`
    (Subtype-SharedBorrow needs `Γ ⊢ g ≥ 'b`, and nothing relates `'b` to `g`). So the program
    must add `'b ≤ g` (Reorg-AddConstraint), or use Rv-SharedBorrow-Borrow, whose premise
    `Γ ⊢ g ≥ 'b` is the same constraint. -/
theorem cur_needs_constraint (hD : D.WellFormed) (Δ : TyVarCtx) :
    ¬ Subtype D Δ Γc ∅ (.shrBorrow (some lg) u32) (.shrBorrow (some lb) u32) := by
  intro h
  have hw : (Value.shrBorrow (some lg) u32).WellFormed D Δ := .shrBorrow (α := some lg) rfl (.lit rfl)
  have htf := h.toTransFree hD hw
  cases htf with
  | refl heq => simp [lb, lg] at heq
  | @shrBorrow _ _ _ _ α β _ _ h₀ h₁ hge _ =>
      have hα : α = some lg := by
        rcases α with _ | α
        · simp at h₀
        · simp at h₀; rw [h₀.1]
      have hβ : β = some lb := by
        rcases β with _ | β
        · simp at h₁
        · simp at h₁; rw [h₁.1]
      subst hα hβ
      have := LftLe.eq_of_no_outgoing (Γ := Γc) (α := lb) (by simp [LftLive, Γc])
        (by simp [Γc]) hge rfl
      simp [lb, lg] at this
  | bot _ h₁ => cases h₁
  | mutLoanRight _ h₁ => cases h₁
  | mutLoanSame _ h₁ => cases h₁
  | resBorrowRight h₁ => cases h₁
  | resLoanRight h₁ => cases h₁
  | _ => contradiction

/-- `Γ ∪ {'b ≤ g}`: the context once the program has added the constraint. -/
def Γc' : LftCtx where
  live := {lb, lg}
  frozen := {lb}
  constraints := {⟨lb, lg⟩}
  frozenLive := by simp
  liveValid := by simp

/-- With the constraint, the copy is returned at `'b`. -/
theorem cur_out (Δ : TyVarCtx) :
    Subtype D Δ Γc' ∅ (.shrBorrow (some lg) u32) (.shrBorrow (some lb) u32) :=
  .shrBorrow rfl rfl (.assum (by simp [Γc'])) (.refl rfl)

/-- The current of `p` at the forget: `P::C{ Box<shr_loan g u32>, &g u32 }`. -/
def pC : Value := .cons "P" 0 [] [.box (.shrLoan (some lg) u32), .shrBorrow (some lg) u32]
def tP : Value := .adt "P" [] []

/-- Rule 3, fold premise (in `kill(Γ, 'b)`): holds. -/
theorem cur_fold (Δ : TyVarCtx) : Fold D Δ (Γc'.kill (some lb)) [lg] pC tP := by
  refine .consAdt (T_d := P_d) (n := 0) (αs' := []) (τs := []) (τs' := [])
    (υs := [.box (.shrLoan (some lg) u32), .shrBorrow (some lg) u32])
    rfl rfl hasTypeDecl_P (by simp [P_d]) rfl rfl (fun _ hj => by simp at hj)
    (by simp [TypeDecl.ctorExists, TypeDecl.ctor, P_d]) (by simp) (fieldTypes_P lg) rfl ?_
  intro k hk
  match k, hk with
  | 0, _ => exact .refl rfl
  | 1, _ => exact .refl rfl

/-- Rule 3, kill-step premise: `kill(Γ, 'b) ⊢ P ≤ P`. -/
theorem cur_killStep (Δ : TyVarCtx) : Subtype D Δ (Γc'.kill (some lb)) ∅ tP tP := .refl rfl

/-- Rule 3, content premise: `Γ ∪ {'b ≤ g} ⊢_true P::C{…} ≤ ⊥` (here `Γ ∪ {'b ≤ g} = Γc'`). -/
theorem cur_content (Δ : TyVarCtx) : Forgettable D Δ Γc' ∅ true pC := by
  refine .cons rfl hasTypeDecl_P (by simp [P_d]) (by simp [P_d])
    (by simp [P_d, TypeDecl.ctor]) ?_
  intro k hk
  match k, hk with
  | 0, _ => exact .box rfl (.shrLoan (β := some lg) rfl (.lit rfl) (Or.inl rfl))
  | 1, _ => exact .shrBorrow (β := some lg) rfl

/-- **The only failing premise of rule 3**: `g ∈ H` is constrained (`'b ≤ g`, `'b ≠ g`). The
    constraint is implied by the content premise's own assumption `'b ≤ g` (`'b = β`). -/
theorem cur_constraint_premise_fails :
    ∃ c ∈ Γc'.constraints, c.shorter ≠ c.longer ∧ (c.shorter = lg ∨ c.longer = lg) :=
  ⟨⟨lb, lg⟩, by simp [Γc'], by simp [lb, lg], Or.inr rfl⟩

#print axioms cur_needs_constraint
#print axioms cur_out
#print axioms cur_fold
#print axioms cur_content
#print axioms cur_constraint_premise_fails

/-! ## A true self-cycle under rule 3 (simulation section of the report)

`enum Node { ∃x. Linked(Box<mut_loan x Node>), Leaf }`;
`x = Box::new(Leaf); l = &'b mut *x; *l = Linked(move x)`:
`l : &'b mut (Node | Node::Linked{ Box<mut_loan 'b Node> })` holds its own loan. Rule 3 forgets `l`
with a fresh, otherwise unused `η` (the fold rebinds the dead loan, Lft-Dead-Le). -/

def tNode : Value := .adt "Node" [] []

def Node_d : TypeDecl where
  name := "Node"
  lifetimes := []
  typeVars := []
  constructors :=
    [{ name := some "Linked", «exists» := [lx],
       fields := [{ name := none, type := .box (.mutLoan (some (LftVar.free lx)) tNode) }] },
     { name := some "Leaf", «exists» := [], fields := [] }]
  move := none
  copy := none
  forget := []
  call := []
  lifetimeConstraints := ∅

def DN : DeclCtx := ⟨[Node_d], []⟩

theorem hasTypeDecl_Node : DN.HasTypeDecl "Node" Node_d := by
  simp [DeclCtx.HasTypeDecl, DN, Node_d]

theorem fieldTypes_Node (γ : Lifetime) :
    Node_d.fieldTypes 0 [] [] [some γ] = [.box (.mutLoan (some γ) tNode)] := by
  simp [TypeDecl.fieldTypes, TypeDecl.ctor, TypeDecl.ctorBinders, TypeDecl.ctorExists,
    Constructor.types, Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg, tNode, Node_d]

def leta : Lifetime := ⟨"eta"⟩

def Γn : LftCtx where
  live := {lb, leta}
  frozen := ∅
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

def linked : Value := .cons "Node" 0 [] [.box (.mutLoan (some lb) tNode)]

theorem lb_dead_kill_n : LftDead (Γn.kill (some lb)) (some lb) := by
  refine .mem ?_
  simp only [LftCtx.kill, LftCtx.killSet, Finset.mem_filter, not_and, not_not]
  intro _
  exact ⟨lb, by simp, .refl rfl⟩

/-- Rule 3's fold premise for the self-cycle, in `kill(Γ, 'b)`. -/
theorem cycle_fold (Δ : TyVarCtx) : Fold DN Δ (Γn.kill (some lb)) [leta] linked tNode := by
  refine .consAdt (T_d := Node_d) (n := 0) (αs' := []) (τs := []) (τs' := [])
    (υs := [.box (.mutLoan (some lb) tNode)])
    rfl rfl hasTypeDecl_Node (by simp [Node_d]) rfl rfl (fun _ hj => by simp at hj)
    (by simp [TypeDecl.ctorExists, TypeDecl.ctor, Node_d]) (by simp) (fieldTypes_Node leta) rfl ?_
  intro k hk
  match k, hk with
  | 0, _ => exact .box rfl rfl (.mutLoan (α := some lb) (β := some leta) rfl rfl (.deadLe lb_dead_kill_n) (.refl rfl))

/-- Rule 3's content premise for the self-cycle, in `Γ ∪ {'b ≤ η}`. -/
theorem cycle_content (Δ : TyVarCtx) (Γ : LftCtx) : Forgettable DN Δ Γ ∅ true linked := by
  refine .cons rfl hasTypeDecl_Node (by simp [Node_d]) (by simp [Node_d])
    (by simp [Node_d, TypeDecl.ctor]) ?_
  intro k hk
  match k, hk with
  | 0, _ =>
      exact .box rfl (.mutLoan (β := some lb) rfl
        (.adt (αs := []) (τs := []) rfl hasTypeDecl_Node (by simp [Node_d]) (by simp [Node_d])
          ⟨Node_d, hasTypeDecl_Node, by simp [Node_d]⟩ (fun _ hj => by simp at hj)) (Or.inl rfl))

#print axioms cycle_fold
#print axioms cycle_content

end BorrowCheck.BC.Tests.RefutePlace

end
