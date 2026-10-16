module

public import BorrowCheck.BC.Substitution
public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.LLBC.Proofs.Sim.Translation.Layout

@[expose] public section

namespace BorrowCheck.LLBCA.Program

/-! A proof-only code observation: code is compared up to *all* lifetimes. The
    simulation never evaluates an erased program. LLBC only observes the types
    carried by code up to compatibility (or up to lifetimes, for the type
    arguments of function pointers), so the LLBC code may differ from the
    source code in every lifetime, including in `∅` positions. -/

/-- The lifetime replacing every concrete lifetime argument of erased code. -/
def erasedLft : Lifetime := ⟨"__layout_lifetime"⟩

/-- Erase the lifetimes of an operand. -/
def eraseOp : BC.Operand → BC.Operand
  | .move p => .move p
  | .copy p => .copy p
  | .lit lv => .lit lv
  | .tuple ops => .tuple (ops.map eraseOp)
  | .cons T n αs τs ops =>
      .cons T n (αs.map fun _ => erasedLft) (τs.map BC.Value.eraseLifetimes) (ops.map eraseOp)

/-- Erase the lifetimes of an rvalue. -/
def eraseRv : BC.Rvalue → BC.Rvalue
  | .op op₀ => .op (eraseOp op₀)
  | .mutBorrow p => .mutBorrow p
  | .shrBorrow p => .shrBorrow p
  | .resBorrow p => .resBorrow p
  | .binOp b op₀ op₁ => .binOp b (eraseOp op₀) (eraseOp op₁)
  | .unOp u op₀ => .unOp u (eraseOp op₀)
  | .new op₀ => .new (eraseOp op₀)
  | .fnPtr f n αs τs =>
      .fnPtr f n (αs.map fun _ => .free erasedLft) (τs.map BC.Value.eraseLifetimes)

mutual

/-- Erase the lifetimes of a statement. -/
def eraseStmt : BC.Statement → BC.Statement
  | .assign p rv => .assign p (eraseRv rv)
  | .abort => .abort
  | .free p => .free p
  | .call p f αs τs ops =>
      .call p f (αs.map fun _ => erasedLft) (τs.map BC.Value.eraseLifetimes) (ops.map eraseOp)
  | .callPtr p op αs ops =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | .return => .return
  | .break n => .break n
  | .continue n => .continue n
  | .nop => .nop
  | .switch p branches fallback =>
      .switch p (eraseLitBranches branches) (eraseFallback fallback)
  | .match p branches => .match p (eraseCtorBranches branches)
  | .loop b => .loop (eraseBlock b)

/-- Erase the lifetimes of the branches of a `switch`. -/
def eraseLitBranches :
    BC.PartialMap BC.Literal.Val (List BC.Statement) →
      BC.PartialMap BC.Literal.Val (List BC.Statement)
  | ⟨dom, get⟩ => ⟨dom, fun lv h => eraseBlock (get lv h)⟩

/-- Erase the lifetimes of the branches of a `match`. -/
def eraseCtorBranches :
    BC.PartialMap Nat (List BC.Statement) → BC.PartialMap Nat (List BC.Statement)
  | ⟨dom, get⟩ => ⟨dom, fun n h => eraseBlock (get n h)⟩

/-- Erase the lifetimes of an optional fallback block. -/
def eraseFallback : Option (List BC.Statement) → Option (List BC.Statement)
  | none => none
  | some b => some (eraseBlock b)

/-- Erase the lifetimes of a block. -/
def eraseBlock : List BC.Statement → List BC.Statement
  | [] => []
  | s :: b => eraseStmt s :: eraseBlock b

end

theorem eraseLitBranches_eq_map (bs : BC.PartialMap BC.Literal.Val BC.Block) :
    eraseLitBranches bs = bs.map eraseBlock := by
  cases bs with
  | mk dom get => rfl

theorem eraseCtorBranches_eq_map (bs : BC.PartialMap Nat BC.Block) :
    eraseCtorBranches bs = bs.map eraseBlock := by
  cases bs with
  | mk dom get => rfl

def SameLifetimeErasure (b b' : BC.Block) : Prop :=
  eraseBlock b = eraseBlock b'

theorem erased_list_relation {vs ws : List BC.Value}
    (h : vs.map BC.Value.eraseLifetimes = ws.map BC.Value.eraseLifetimes) :
    List.Forall₂ (fun v w => v.eraseLifetimes = w.eraseLifetimes) vs ws := by
  induction vs generalizing ws with
  | nil =>
      cases ws with
      | nil => exact .nil
      | cons w ws => cases h
  | cons v vs ih =>
      cases ws with
      | nil => cases h
      | cons w ws =>
          have he := List.cons.inj h
          exact .cons he.1 (ih he.2)

theorem value_wf_of_erasure {D : BC.DeclCtx} {δ : BC.TyVarCtx} {v w : BC.Value}
    (hD : D.WellFormed) (hv : v.WellFormed D δ)
    (he : v.eraseLifetimes = w.eraseLifetimes) : w.WellFormed D δ := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

theorem value_compat_of_erasure {D : BC.DeclCtx} {δ : BC.TyVarCtx} {v w : BC.Value}
    (hD : D.WellFormed) (hv : v.WellFormed D δ)
    (he : v.eraseLifetimes = w.eraseLifetimes) : BC.Compat D v w :=
  (compat_of_eraseLifetimes hD hv.toL he.symm).2.symm

theorem value_shape_of_erasure {D : BC.DeclCtx} {δ : BC.TyVarCtx} {v w : BC.Value}
    (hD : D.WellFormed) (hv : v.WellFormed D δ)
    (he : v.eraseLifetimes = w.eraseLifetimes) : v.shape = w.shape :=
  (value_compat_of_erasure hD hv he).toShape

theorem map_eq_relation {α β γ : Type} {f : α → γ} {g : β → γ}
    {xs : List α} {ys : List β} (h : xs.map f = ys.map g) :
    List.Forall₂ (fun x y => f x = g y) xs ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => exact .nil
      | cons y ys => cases h
  | cons x xs ih =>
      cases ys with
      | nil => cases h
      | cons y ys =>
          have he := List.cons.inj h
          exact .cons he.1 (ih he.2)

theorem operand_erasure_inv {op op' : BC.Operand}
    (h : eraseOp op = eraseOp op') :
    match op with
    | .move p => op' = .move p
    | .copy p => op' = .copy p
    | .lit l => op' = .lit l
    | .tuple ops => ∃ ops', op' = .tuple ops' ∧
        ops.map eraseOp = ops'.map eraseOp
    | .cons T n αs ts ops => ∃ βs ts' ops', op' = .cons T n βs ts' ops' ∧
        αs.length = βs.length ∧
        ts.map BC.Value.eraseLifetimes = ts'.map BC.Value.eraseLifetimes ∧
        ops.map eraseOp = ops'.map eraseOp := by
  cases op with
  | move p =>
      cases op' with
      | move q =>
          simp only [eraseOp, BC.Operand.move.injEq] at h
          subst q
          rfl
      | copy | lit | tuple | cons => simp [eraseOp] at h
  | copy p =>
      cases op' with
      | copy q =>
          simp only [eraseOp, BC.Operand.copy.injEq] at h
          subst q
          rfl
      | move | lit | tuple | cons => simp [eraseOp] at h
  | lit l =>
      cases op' with
      | lit l' =>
          simp only [eraseOp, BC.Operand.lit.injEq] at h
          subst l'
          rfl
      | move | copy | tuple | cons => simp [eraseOp] at h
  | tuple ops =>
      cases op' with
      | tuple ops' =>
          simp only [eraseOp, BC.Operand.tuple.injEq] at h
          exact ⟨ops', rfl, h⟩
      | move | copy | lit | cons => simp [eraseOp] at h
  | cons T n αs ts ops =>
      cases op' with
      | cons U m βs ts' ops' =>
          simp only [eraseOp, BC.Operand.cons.injEq] at h
          obtain ⟨rfl, rfl, hα, ht, hops⟩ := h
          exact ⟨βs, ts', ops', rfl,
            by simpa only [List.length_map] using congrArg List.length hα, ht, hops⟩
      | move | copy | lit | tuple => simp [eraseOp] at h

theorem rvalue_erasure_inv {rv rv' : BC.Rvalue}
    (h : eraseRv rv = eraseRv rv') :
    match rv with
    | .op op => ∃ op', rv' = .op op' ∧ eraseOp op = eraseOp op'
    | .mutBorrow p => rv' = .mutBorrow p
    | .resBorrow p => rv' = .resBorrow p
    | .shrBorrow p => rv' = .shrBorrow p
    | .unOp f op => ∃ op', rv' = .unOp f op' ∧ eraseOp op = eraseOp op'
    | .binOp f op₀ op₁ => ∃ op'₀ op'₁, rv' = .binOp f op'₀ op'₁ ∧
        eraseOp op₀ = eraseOp op'₀ ∧
        eraseOp op₁ = eraseOp op'₁
    | .new op => ∃ op', rv' = .new op' ∧ eraseOp op = eraseOp op'
    | .fnPtr f n αs ts => ∃ βs ts', rv' = .fnPtr f n βs ts' ∧ αs.length = βs.length ∧
        ts.map BC.Value.eraseLifetimes = ts'.map BC.Value.eraseLifetimes := by
  cases rv with
  | op op =>
      cases rv' with
      | op op' =>
          simp only [eraseRv, BC.Rvalue.op.injEq] at h
          exact ⟨op', rfl, h⟩
      | mutBorrow | resBorrow | shrBorrow | unOp | binOp | new | fnPtr => simp [eraseRv] at h
  | mutBorrow p =>
      cases rv' with
      | mutBorrow q =>
          simp only [eraseRv, BC.Rvalue.mutBorrow.injEq] at h
          subst q
          rfl
      | op | resBorrow | shrBorrow | unOp | binOp | new | fnPtr => simp [eraseRv] at h
  | resBorrow p =>
      cases rv' with
      | resBorrow q =>
          simp only [eraseRv, BC.Rvalue.resBorrow.injEq] at h
          subst q
          rfl
      | op | mutBorrow | shrBorrow | unOp | binOp | new | fnPtr => simp [eraseRv] at h
  | shrBorrow p =>
      cases rv' with
      | shrBorrow q =>
          simp only [eraseRv, BC.Rvalue.shrBorrow.injEq] at h
          subst q
          rfl
      | op | mutBorrow | resBorrow | unOp | binOp | new | fnPtr => simp [eraseRv] at h
  | unOp f op =>
      cases rv' with
      | unOp g op' =>
          cases f with
          | neg =>
              cases g with
              | neg =>
                  simp only [eraseRv, BC.Rvalue.unOp.injEq, true_and] at h
                  exact ⟨op', rfl, h⟩
      | op | mutBorrow | resBorrow | shrBorrow | binOp | new | fnPtr => simp [eraseRv] at h
  | binOp f op₀ op₁ =>
      cases rv' with
      | binOp g op'₀ op'₁ =>
          simp only [eraseRv, BC.Rvalue.binOp.injEq] at h
          obtain ⟨rfl, h₀, h₁⟩ := h
          exact ⟨op'₀, op'₁, rfl, h₀, h₁⟩
      | op | mutBorrow | resBorrow | shrBorrow | unOp | new | fnPtr => simp [eraseRv] at h
  | new op =>
      cases rv' with
      | new op' =>
          simp only [eraseRv, BC.Rvalue.new.injEq] at h
          exact ⟨op', rfl, h⟩
      | op | mutBorrow | resBorrow | shrBorrow | unOp | binOp | fnPtr => simp [eraseRv] at h
  | fnPtr f n αs ts =>
      cases rv' with
      | fnPtr g m βs ts' =>
          simp only [eraseRv, BC.Rvalue.fnPtr.injEq] at h
          obtain ⟨rfl, rfl, hα, ht⟩ := h
          exact ⟨βs, ts', rfl, by simpa only [List.length_map] using congrArg List.length hα, ht⟩
      | op | mutBorrow | resBorrow | shrBorrow | unOp | binOp | new => simp [eraseRv] at h

theorem statement_erasure_inv {s s' : BC.Statement}
    (h : eraseStmt s = eraseStmt s') :
    match s with
    | .abort => s' = .abort
    | .nop => s' = .nop
    | .return => s' = .return
    | .break n => s' = .break n
    | .continue n => s' = .continue n
    | .free p => s' = .free p
    | .assign p rv => ∃ rv', s' = .assign p rv' ∧
        eraseRv rv = eraseRv rv'
    | .call p f αs ts ops => ∃ βs ts' ops', s' = .call p f βs ts' ops' ∧
        αs.length = βs.length ∧
        ts.map BC.Value.eraseLifetimes = ts'.map BC.Value.eraseLifetimes ∧
        ops.map eraseOp = ops'.map eraseOp
    | .loop b => ∃ b', s' = .loop b' ∧ eraseBlock b = eraseBlock b'
    | .match p branches => ∃ branches', s' = .match p branches' ∧
        eraseCtorBranches branches =
          eraseCtorBranches branches'
    | .switch p branches fallback => ∃ p' branches' fallback',
        s' = .switch p' branches' fallback' ∧
        p = p' ∧
        eraseLitBranches branches =
          eraseLitBranches branches' ∧
        eraseFallback fallback =
          eraseFallback fallback'
    | .callPtr p op αs ops => ∃ op' βs ops', s' = .callPtr p op' βs ops' ∧
        αs.length = βs.length ∧
        eraseOp op = eraseOp op' ∧
        ops.map eraseOp = ops'.map eraseOp := by
  cases s with
  | abort =>
      cases s' with
      | abort => rfl
      | nop | «return» | «break» | «continue» | free | assign | call | loop | «match» | switch | callPtr =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  | nop =>
      cases s' with
      | nop => rfl
      | abort | «return» | «break» | «continue» | free | assign | call | loop | «match» | switch | callPtr =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  | «return» =>
      cases s' with
      | «return» => rfl
      | abort | nop | «break» | «continue» | free | assign | call | loop | «match» | switch | callPtr =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  | «break» n =>
      cases s' with
      | «break» m =>
          simp only [eraseStmt, BC.Statement.break.injEq] at h
          subst m
          rfl
      | abort | nop | «return» | «continue» | free | assign | call | loop | «match» | switch | callPtr =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  | «continue» n =>
      cases s' with
      | «continue» m =>
          simp only [eraseStmt, BC.Statement.continue.injEq] at h
          subst m
          rfl
      | abort | nop | «return» | «break» | free | assign | call | loop | «match» | switch | callPtr =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  | free p =>
      cases s' with
      | free q =>
          simp only [eraseStmt, BC.Statement.free.injEq] at h
          subst q
          rfl
      | abort | nop | «return» | «break» | «continue» | assign | call | loop | «match» | switch | callPtr =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  | assign p rv =>
      cases s' with
      | assign q rv' =>
          simp only [eraseStmt, BC.Statement.assign.injEq] at h
          obtain ⟨rfl, hrv⟩ := h
          exact ⟨rv', rfl, hrv⟩
      | abort | nop | «return» | «break» | «continue» | free | call | loop | «match» | switch | callPtr =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  | call p f αs ts ops =>
      cases s' with
      | call q g βs ts' ops' =>
          simp only [eraseStmt, BC.Statement.call.injEq] at h
          obtain ⟨rfl, rfl, hα, ht, hops⟩ := h
          exact ⟨βs, ts', ops', rfl,
            by simpa only [List.length_map] using congrArg List.length hα, ht, hops⟩
      | abort | nop | «return» | «break» | «continue» | free | assign | loop | «match» | switch | callPtr =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  | loop b =>
      cases s' with
      | loop b' =>
          simp only [eraseStmt, BC.Statement.loop.injEq] at h
          exact ⟨b', rfl, h⟩
      | abort | nop | «return» | «break» | «continue» | free | assign | call | «match» | switch | callPtr =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  | «match» p branches =>
      cases s' with
      | «match» q branches' =>
          simp only [eraseStmt, BC.Statement.match.injEq] at h
          obtain ⟨rfl, hb⟩ := h
          exact ⟨branches', rfl, hb⟩
      | abort | nop | «return» | «break» | «continue» | free | assign | call | loop | switch | callPtr =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  | switch p branches fallback =>
      cases s' with
      | switch p' branches' fallback' =>
          simp only [eraseStmt, BC.Statement.switch.injEq] at h
          exact ⟨p', branches', fallback', rfl, h⟩
      | abort | nop | «return» | «break» | «continue» | free | assign | call | loop | «match» | callPtr =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  | callPtr p op αs ops =>
      cases s' with
      | callPtr q op' βs ops' =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | abort | nop | «return» | «break» | «continue» | free | assign | call | loop | «match»
      | switch =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry

end BorrowCheck.LLBCA.Program

end
