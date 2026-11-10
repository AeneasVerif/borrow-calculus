module

public import BorrowCheck.BC.Proofs.ReplaceBot
public import BorrowCheck.BC.Proofs.ForgetInversion

@[expose] public section

namespace BorrowCheck.BC

/-! # The kill-step of a mutable borrow at a `⊥` region (proof lemma)

`reports/bc3-hcs-design-v17.md` §3.1 step 3 (D1) and `reports/bc3-refute-rnf.md` §3 case (a). If
`σ ≤ τ` and `τ` has a `⊥` at a structural path `Q` of both sides, the node of `σ` there is
forgettable (Subtype-Bot); forgettability descends along structural paths (Forgettable-Box,
-Tuple, constructor fields, and the current of Forgettable-MutableBorrow), and at a mutable borrow
it gives the kill-step `kill(Γ, β) ⊢ τ_c ≤ τ_p`. This is the pin premise of a dead mutable borrow
(`β = ∅`, `kill(Γ, ∅) = Γ`) at a `⊥` region. -/

/-- The head of a node on a structural path: a box, a tuple, a constructor value or a mutable
    borrow. -/
def Value.StructHead : Value → Prop
  | .box _ | .tuple _ | .cons .. | .mutBorrow .. => True
  | _ => False

/-- A node with a structural path below it, or a mutable borrow, has a structural head. -/
theorem Value.StructAt.structHead {u m : Value} {R : PathElems} (h : Value.StructAt u R m)
    (hm : m.StructHead) : u.StructHead := by
  cases h <;> first | exact hm | trivial

/-- Well-formedness descends along structural paths. -/
theorem Value.StructAt.wellFormed {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {u R m}, Value.StructAt u R m → u.WellFormed D Δ → m.WellFormed D Δ := by
  intro u R m h
  induction h with
  | nil => exact id
  | box _ ih => exact fun hw => ih (Value.WellFormed.box_iff.mp hw)
  | tuple hget _ ih =>
      exact fun hw => ih (Value.WellFormed.tuple_iff.mp hw _ (List.mem_of_getElem? hget))
  | cons hget _ ih =>
      exact fun hw => ih ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.mem_of_getElem? hget))
  | mutBorrow _ ih => exact fun hw => ih (Value.WellFormed.mutBorrow_iff.mp hw).2.2.1

/-- **Forgettability descends to a mutable borrow along a structural path**, and gives its
    kill-step. -/
theorem Forgettable.structAt_kill {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    ∀ {u R m}, Value.StructAt u R m → ∀ {β : Option LftVar} {p c : Value},
      m = .mutBorrow β p c → ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool},
      u.WellFormed D Δ → Forgettable D Δ Γ Α inside u →
      Subtype D Δ (Γ.kill (LftVar.toFree? β)) ∅ c p := by
  intro u R m h
  induction h with
  | nil =>
      intro β p c hm Γ Α inside hw hf
      subst hm
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact hh.1
  | box _ ih =>
      intro β p c hm Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih hm (Value.WellFormed.box_iff.mp hw) hh
  | tuple hget _ ih =>
      intro β p c hm Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      have hmem := List.mem_of_getElem? hget
      exact ih hm (Value.WellFormed.tuple_iff.mp hw _ hmem) (hh _ hmem)
  | cons hget _ ih =>
      intro β p c hm Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      have hmem := List.mem_of_getElem? hget
      exact ih hm ((Value.WellFormed.cons_iff.mp hw).2.2 _ hmem) (hh _ hmem)
  | mutBorrow _ ih =>
      intro β p c hm Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih hm (Value.WellFormed.mutBorrow_iff.mp hw).2.2.1 hh.2

/-- `m` is reached from `u` along the recursion of `Forgettable` (deep D1,
    `reports/bc3-assess-g18.md` §4.1): structural steps and the contents of mutable and shared
    loans. -/
inductive Value.ForgetAt : Value → Value → Prop
  | nil {u : Value} : Value.ForgetAt u u
  | box {τ m : Value} : Value.ForgetAt τ m → Value.ForgetAt (.box τ) m
  | tuple {τs : List Value} {τ m : Value} : τ ∈ τs → Value.ForgetAt τ m →
      Value.ForgetAt (.tuple τs) m
  | cons {T : String} {n : Nat} {τs υs : List Value} {υ m : Value} : υ ∈ υs →
      Value.ForgetAt υ m → Value.ForgetAt (.cons T n τs υs) m
  | mutBorrow {α : Option LftVar} {τ_p τ_c m : Value} :
      Value.ForgetAt τ_c m → Value.ForgetAt (.mutBorrow α τ_p τ_c) m
  | mutLoan {β : Option LftVar} {τ m : Value} :
      Value.ForgetAt τ m → Value.ForgetAt (.mutLoan β τ) m
  | shrLoan {β : Option LftVar} {τ m : Value} :
      Value.ForgetAt τ m → Value.ForgetAt (.shrLoan β τ) m

theorem Value.StructAt.forgetAt {u m : Value} {P : PathElems} (h : Value.StructAt u P m) :
    Value.ForgetAt u m := by
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | tuple hget _ ih => exact .tuple (List.mem_of_getElem? hget) ih
  | cons hget _ ih => exact .cons (List.mem_of_getElem? hget) ih
  | mutBorrow _ ih => exact .mutBorrow ih

/-- **Forgettability descends to a mutable borrow along the recursion of `Forgettable`**, through
    loans, and gives its kill-step (deep D1). -/
theorem Forgettable.forgetAt_kill {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    ∀ {u m}, Value.ForgetAt u m → ∀ {β : Option LftVar} {p c : Value},
      m = .mutBorrow β p c → ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool},
      u.WellFormed D Δ → Forgettable D Δ Γ Α inside u →
      Subtype D Δ (Γ.kill (LftVar.toFree? β)) ∅ c p := by
  intro u m h
  induction h with
  | nil =>
      intro β p c hm Γ Α inside hw hf
      subst hm
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact hh.1
  | box _ ih =>
      intro β p c hm Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih hm (Value.WellFormed.box_iff.mp hw) hh
  | tuple hmem _ ih =>
      intro β p c hm Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih hm (Value.WellFormed.tuple_iff.mp hw _ hmem) (hh _ hmem)
  | cons hmem _ ih =>
      intro β p c hm Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih hm ((Value.WellFormed.cons_iff.mp hw).2.2 _ hmem) (hh _ hmem)
  | mutBorrow _ ih =>
      intro β p c hm Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih hm (Value.WellFormed.mutBorrow_iff.mp hw).2.2.1 hh.2
  | mutLoan _ ih =>
      intro β p c hm Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih hm (Value.WellFormed.mutLoan_iff.mp hw).1 hh.2.1
  | shrLoan _ ih =>
      intro β p c hm Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih hm (Value.WellFormed.shrLoan_iff.mp hw).1 hh.2.1

/-- **Inversion of a trans-free `⊥` on the right** (deep D1): the source is forgettable
    (Subtype-Bot), is `⊥` itself (Refl), is a dead or subsumed mutable/shared loan whose content is
    below the same `⊥`, or is one of the focused symbolic / reserved forms. -/
theorem SubtypeTF.bot_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v w A : Value} (h : SubtypeTF D Δ Γ Α v w) (hw : w = .bot A) :
    Forgettable D Δ Γ Α false v ∨ v = w ∨
      (∃ β τ, v = .mutLoan β τ ∧ SubtypeTF D Δ Γ Α τ w) ∨
      (∃ β τ, v = .shrLoan β τ ∧ SubtypeTF D Δ Γ Α τ w) ∨
      (∃ s t, v = .symbolic s t) ∨ (∃ a p c b f, v = .resLoan a p c b f) ∨
      (∃ a p b f, v = .resBorrow a p b f) := by
  cases h with
  | refl e => exact .inr (.inl e)
  | literalValue _ h1 =>
      rw [hw] at h1
      rename_i l
      cases l with
      | _ => simp [Literal.Val.toType] at h1
  | symbolicElim _ h1 => simp only [hw, reduceCtorEq] at h1
  | symbolicSubtype _ h1 => simp only [hw, reduceCtorEq] at h1
  | ifThenElse _ h1 => simp only [hw, reduceCtorEq] at h1
  | symbolicLeft h0 => exact .inr (.inr (.inr (.inr (.inl ⟨_, _, h0⟩))))
  | mutBorrow _ h1 => simp only [hw, reduceCtorEq] at h1
  | shrBorrow _ h1 => simp only [hw, reduceCtorEq] at h1
  | mutLoan _ h1 => simp only [hw, reduceCtorEq] at h1
  | shrLoan _ h1 => simp only [hw, reduceCtorEq] at h1
  | resLoan _ h1 => simp only [hw, reduceCtorEq] at h1
  | resBorrow _ h1 => simp only [hw, reduceCtorEq] at h1
  | resLoanLeft h0 => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, h0⟩)))))
  | resBorrowLeft h0 => exact .inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, _, h0⟩)))))
  | resLoanRight h1 => simp only [hw, reduceCtorEq] at h1
  | resBorrowRight h1 => simp only [hw, reduceCtorEq] at h1
  | shrLoanSubsumed h0 h1 _ _ hi =>
      subst h1
      exact .inr (.inr (.inr (.inl ⟨_, _, h0, hi⟩)))
  | box _ h1 => simp only [hw, reduceCtorEq] at h1
  | tuple _ h1 => simp only [hw, reduceCtorEq] at h1
  | bot h0 _ hf => subst h0; exact .inl hf
  | mutLoanDeadLeft h0 h1 _ hi =>
      subst h1
      exact .inr (.inr (.inl ⟨_, _, h0, hi⟩))
  | shrLoanDeadLeft h0 h1 _ hi =>
      subst h1
      exact .inr (.inr (.inr (.inl ⟨_, _, h0, hi⟩)))
  | mutLoanRightForget _ h1 => simp only [hw, reduceCtorEq] at h1
  | mutLoanRight _ h1 => simp only [hw, reduceCtorEq] at h1
  | shrLoanRight _ h1 => simp only [hw, reduceCtorEq] at h1
  | adt _ h1 => simp only [hw, reduceCtorEq] at h1
  | cons _ h1 => simp only [hw, reduceCtorEq] at h1
  | consAdt _ h1 => simp only [hw, reduceCtorEq] at h1
  | adtStruct _ h1 => simp only [hw, reduceCtorEq] at h1
  | adtStructAdt _ h1 => simp only [hw, reduceCtorEq] at h1
  | fnPtr _ h1 => simp only [hw, reduceCtorEq] at h1

/-- `SubtypeTF.bot_inv` keeping the side conditions of the loan rules (Dead-Left, Subsumed). -/
theorem SubtypeTF.bot_inv_side {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v w A : Value} (h : SubtypeTF D Δ Γ Α v w) (hw : w = .bot A) :
    Forgettable D Δ Γ Α false v ∨ v = w ∨
      (∃ (β : Option Lifetime) (τ : Value), v = .mutLoan β τ ∧ LftDead Γ β ∧
        SubtypeTF D Δ Γ Α τ w) ∨
      (∃ (β : Option Lifetime) (τ : Value), v = .shrLoan β τ ∧
        (LftDead Γ β ∨ ∃ γ ∈ Α, LftLe Γ β γ) ∧ SubtypeTF D Δ Γ Α τ w) ∨
      (∃ s t, v = .symbolic s t) ∨ (∃ a p c b f, v = .resLoan a p c b f) ∨
      (∃ a p b f, v = .resBorrow a p b f) := by
  cases h with
  | refl e => exact .inr (.inl e)
  | literalValue _ h1 =>
      rw [hw] at h1
      rename_i l
      cases l with
      | _ => simp [Literal.Val.toType] at h1
  | symbolicElim _ h1 => simp only [hw, reduceCtorEq] at h1
  | symbolicSubtype _ h1 => simp only [hw, reduceCtorEq] at h1
  | ifThenElse _ h1 => simp only [hw, reduceCtorEq] at h1
  | symbolicLeft h0 => exact .inr (.inr (.inr (.inr (.inl ⟨_, _, h0⟩))))
  | mutBorrow _ h1 => simp only [hw, reduceCtorEq] at h1
  | shrBorrow _ h1 => simp only [hw, reduceCtorEq] at h1
  | mutLoan _ h1 => simp only [hw, reduceCtorEq] at h1
  | shrLoan _ h1 => simp only [hw, reduceCtorEq] at h1
  | resLoan _ h1 => simp only [hw, reduceCtorEq] at h1
  | resBorrow _ h1 => simp only [hw, reduceCtorEq] at h1
  | resLoanLeft h0 => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, h0⟩)))))
  | resBorrowLeft h0 => exact .inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, _, h0⟩)))))
  | resLoanRight h1 => simp only [hw, reduceCtorEq] at h1
  | resBorrowRight h1 => simp only [hw, reduceCtorEq] at h1
  | shrLoanSubsumed h0 h1 hβ hle hi =>
      subst h1
      exact .inr (.inr (.inr (.inl ⟨_, _, h0, .inr ⟨_, hβ, hle⟩, hi⟩)))
  | box _ h1 => simp only [hw, reduceCtorEq] at h1
  | tuple _ h1 => simp only [hw, reduceCtorEq] at h1
  | bot h0 _ hf => subst h0; exact .inl hf
  | mutLoanDeadLeft h0 h1 hd hi =>
      subst h1
      exact .inr (.inr (.inl ⟨_, _, h0, hd, hi⟩))
  | shrLoanDeadLeft h0 h1 hd hi =>
      subst h1
      exact .inr (.inr (.inr (.inl ⟨_, _, h0, .inl hd, hi⟩)))
  | mutLoanRightForget _ h1 => simp only [hw, reduceCtorEq] at h1
  | mutLoanRight _ h1 => simp only [hw, reduceCtorEq] at h1
  | shrLoanRight _ h1 => simp only [hw, reduceCtorEq] at h1
  | adt _ h1 => simp only [hw, reduceCtorEq] at h1
  | cons _ h1 => simp only [hw, reduceCtorEq] at h1
  | consAdt _ h1 => simp only [hw, reduceCtorEq] at h1
  | adtStruct _ h1 => simp only [hw, reduceCtorEq] at h1
  | adtStructAdt _ h1 => simp only [hw, reduceCtorEq] at h1
  | fnPtr _ h1 => simp only [hw, reduceCtorEq] at h1

/-- **A node reaching a mutable borrow along `ForgetAt` below a `⊥` is forgettable** (deep D1):
    the dead or subsumed loans crossed on the way are forgettable by their side conditions. -/
theorem SubtypeTF.forgettable_of_forgetAt {D : DeclCtx} {Δ : TyVarCtx} {σ m : Value}
    (hσ : Value.ForgetAt σ m) (hmb : ∃ β p c, m = .mutBorrow β p c) :
    ∀ {Γ : LftCtx} {Α : LftSet} {A : Value}, SubtypeTF D Δ Γ Α σ (.bot A) →
      Forgettable D Δ Γ Α false σ := by
  induction hσ with
  | nil =>
      intro Γ Α A h
      obtain ⟨β, p, c, rfl⟩ := hmb
      rcases SubtypeTF.bot_inv_side h rfl with hf | he | ⟨_, _, he, -⟩ | ⟨_, _, he, -⟩ |
          ⟨_, _, he⟩ | ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩
      · exact hf
      · cases he
      · cases he
      · cases he
      · cases he
      · cases he
      · cases he
  | box _ _ =>
      intro Γ Α A h
      rcases SubtypeTF.bot_inv_side h rfl with hf | he | ⟨_, _, he, -⟩ | ⟨_, _, he, -⟩ |
          ⟨_, _, he⟩ | ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩
      · exact hf
      · cases he
      · cases he
      · cases he
      · cases he
      · cases he
      · cases he
  | tuple _ _ _ =>
      intro Γ Α A h
      rcases SubtypeTF.bot_inv_side h rfl with hf | he | ⟨_, _, he, -⟩ | ⟨_, _, he, -⟩ |
          ⟨_, _, he⟩ | ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩
      · exact hf
      · cases he
      · cases he
      · cases he
      · cases he
      · cases he
      · cases he
  | cons _ _ _ =>
      intro Γ Α A h
      rcases SubtypeTF.bot_inv_side h rfl with hf | he | ⟨_, _, he, -⟩ | ⟨_, _, he, -⟩ |
          ⟨_, _, he⟩ | ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩
      · exact hf
      · cases he
      · cases he
      · cases he
      · cases he
      · cases he
      · cases he
  | mutBorrow _ _ =>
      intro Γ Α A h
      rcases SubtypeTF.bot_inv_side h rfl with hf | he | ⟨_, _, he, -⟩ | ⟨_, _, he, -⟩ |
          ⟨_, _, he⟩ | ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩
      · exact hf
      · cases he
      · cases he
      · cases he
      · cases he
      · cases he
      · cases he
  | mutLoan _ ih =>
      intro Γ Α A h
      rcases SubtypeTF.bot_inv_side h rfl with hf | he | ⟨_, _, he, hd, hτ⟩ | ⟨_, _, he, -⟩ |
          ⟨_, _, he⟩ | ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩
      · exact hf
      · cases he
      · cases he
        exact .mutLoan rfl (ih hmb hτ) (.inr hd)
      · cases he
      · cases he
      · cases he
      · cases he
  | shrLoan _ ih =>
      intro Γ Α A h
      rcases SubtypeTF.bot_inv_side h rfl with hf | he | ⟨_, _, he, -⟩ | ⟨_, _, he, hs, hτ⟩ |
          ⟨_, _, he⟩ | ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩
      · exact hf
      · cases he
      · cases he
      · cases he
        refine .shrLoan rfl ((ih hmb hτ).retargetOr (.inr (LftSet.Retarget.of_mem_or_dead
          fun γ hγ => .inl (Finset.mem_insert_of_mem hγ)))) (.inr hs)
      · cases he
      · cases he
      · cases he

/-- The heads crossed by `ForgetAt`: boxes, tuples, constructor values, mutable borrows, mutable
    and shared loans. -/
def Value.ForgetShape : Value → Prop
  | .box _ | .tuple _ | .cons .. | .mutBorrow .. | .mutLoan .. | .shrLoan .. => True
  | _ => False

/-- `SubtypeTF.bot_inv` at a `ForgetShape` source. -/
theorem SubtypeTF.bot_inv_shape {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v A : Value} (h : SubtypeTF D Δ Γ Α v (.bot A)) (hv : v.ForgetShape) :
    Forgettable D Δ Γ Α false v ∨
      ∃ β τ, (v = .mutLoan β τ ∨ v = .shrLoan β τ) ∧ SubtypeTF D Δ Γ Α τ (.bot A) := by
  rcases SubtypeTF.bot_inv h rfl with hf | he | ⟨β, τ, he, hτ⟩ | ⟨β, τ, he, hτ⟩ | ⟨_, _, he⟩ |
      ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩
  · exact .inl hf
  · subst he; simp [Value.ForgetShape] at hv
  · exact .inr ⟨β, τ, .inl he, hτ⟩
  · exact .inr ⟨β, τ, .inr he, hτ⟩
  · subst he; simp [Value.ForgetShape] at hv
  · subst he; simp [Value.ForgetShape] at hv
  · subst he; simp [Value.ForgetShape] at hv

/-- **The node at a `⊥` of the target, or one below its dead or subsumed loans, is forgettable**
    (deep D1): if `σ ≤ ⊥ A` (trans-free), every mutable borrow `m` reached from `σ` along
    `ForgetAt` is reached from a forgettable node reached from `σ`. -/
theorem SubtypeTF.forgettable_at_bot_deep {D : DeclCtx} {Δ : TyVarCtx} {σ m : Value}
    (hσ : Value.ForgetAt σ m) (hmb : ∃ β p c, m = .mutBorrow β p c) :
    ∀ {Γ : LftCtx} {Α : LftSet} {A : Value}, SubtypeTF D Δ Γ Α σ (.bot A) →
      ∃ u Α', Value.ForgetAt σ u ∧ Value.ForgetAt u m ∧ Forgettable D Δ Γ Α' false u := by
  induction hσ with
  | nil =>
      intro Γ Α A h
      obtain ⟨β, p, c, rfl⟩ := hmb
      rcases SubtypeTF.bot_inv_shape h trivial with hf | ⟨_, _, he | he, _⟩
      · exact ⟨_, _, .nil, .nil, hf⟩
      · simp only [reduceCtorEq] at he
      · simp only [reduceCtorEq] at he
  | box hτ ih =>
      intro Γ Α A h
      rcases SubtypeTF.bot_inv_shape h trivial with hf | ⟨_, _, he | he, _⟩
      · exact ⟨_, _, .nil, .box hτ, hf⟩
      · simp only [reduceCtorEq] at he
      · simp only [reduceCtorEq] at he
  | tuple hmem hτ ih =>
      intro Γ Α A h
      rcases SubtypeTF.bot_inv_shape h trivial with hf | ⟨_, _, he | he, _⟩
      · exact ⟨_, _, .nil, .tuple hmem hτ, hf⟩
      · simp only [reduceCtorEq] at he
      · simp only [reduceCtorEq] at he
  | cons hmem hτ ih =>
      intro Γ Α A h
      rcases SubtypeTF.bot_inv_shape h trivial with hf | ⟨_, _, he | he, _⟩
      · exact ⟨_, _, .nil, .cons hmem hτ, hf⟩
      · simp only [reduceCtorEq] at he
      · simp only [reduceCtorEq] at he
  | mutBorrow hτ ih =>
      intro Γ Α A h
      rcases SubtypeTF.bot_inv_shape h trivial with hf | ⟨_, _, he | he, _⟩
      · exact ⟨_, _, .nil, .mutBorrow hτ, hf⟩
      · simp only [reduceCtorEq] at he
      · simp only [reduceCtorEq] at he
  | mutLoan hτ ih =>
      intro Γ Α A h
      rcases SubtypeTF.bot_inv_shape h trivial with hf | ⟨_, _, he | he, hi⟩
      · exact ⟨_, _, .nil, .mutLoan hτ, hf⟩
      · cases he
        obtain ⟨u, Α', h1, h2, h3⟩ := ih hmb hi
        exact ⟨u, Α', .mutLoan h1, h2, h3⟩
      · simp only [reduceCtorEq] at he
  | shrLoan hτ ih =>
      intro Γ Α A h
      rcases SubtypeTF.bot_inv_shape h trivial with hf | ⟨_, _, he | he, hi⟩
      · exact ⟨_, _, .nil, .shrLoan hτ, hf⟩
      · simp only [reduceCtorEq] at he
      · cases he
        obtain ⟨u, Α', h1, h2, h3⟩ := ih hmb hi
        exact ⟨u, Α', .shrLoan h1, h2, h3⟩

/-- Well-formedness descends along `ForgetAt`. -/
theorem Value.ForgetAt.wellFormed {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {u m}, Value.ForgetAt u m → u.WellFormed D Δ → m.WellFormed D Δ := by
  intro u m h
  induction h with
  | nil => exact id
  | box _ ih => exact fun hw => ih (Value.WellFormed.box_iff.mp hw)
  | tuple hmem _ ih => exact fun hw => ih (Value.WellFormed.tuple_iff.mp hw _ hmem)
  | cons hmem _ ih => exact fun hw => ih ((Value.WellFormed.cons_iff.mp hw).2.2 _ hmem)
  | mutBorrow _ ih => exact fun hw => ih (Value.WellFormed.mutBorrow_iff.mp hw).2.2.1
  | mutLoan _ ih => exact fun hw => ih (Value.WellFormed.mutLoan_iff.mp hw).1
  | shrLoan _ ih => exact fun hw => ih (Value.WellFormed.shrLoan_iff.mp hw).1

/-- The enclosing-shared-loan index reached along a structural path of a BC value (filtered at each
    mutable borrow, as in Subtype-MutableBorrow). -/
noncomputable def Value.alphaS (Γ : LftCtx) : LftSet → Value → PathElems → LftSet
  | Α, .box τ, .deref :: P => Value.alphaS Γ Α τ P
  | Α, .mutBorrow α _ τ_c, .deref :: P => Value.alphaS Γ (LftSet.filterLe Γ (LftVar.toFree? α) Α) τ_c P
  | Α, .tuple τs, .field i :: P =>
      match τs[i]? with
      | some τ => Value.alphaS Γ Α τ P
      | none => Α
  | Α, .cons _ _ _ υs, .field k :: P =>
      match υs[k]? with
      | some υ => Value.alphaS Γ Α υ P
      | none => Α
  | Α, _, _ => Α

/-- **`SubtypeTF.at_bot` at the tracked index**: the source node at a `⊥` of the target is below
    that `⊥` at the index reached along the structural path (`Value.alphaS`). -/
theorem SubtypeTF.at_bot_alpha {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {σ Q u}, Value.StructAt σ Q u →
      ∀ {Γ : LftCtx} {Α : LftSet} {τ A : Value}, SubtypeTF D Δ Γ Α σ τ →
        Value.StructAt τ Q (.bot A) → SubtypeTF D Δ Γ (Value.alphaS Γ Α σ Q) u (.bot A) := by
  intro σ Q u hσ
  induction hσ with
  | nil =>
      intro Γ Α τ A h hτ
      cases hτ
      simpa only [Value.alphaS] using h
  | @box τ₀ u P _ ih =>
      intro Γ Α τ A h hτ
      simp only [Value.alphaS]
      cases hτ with
      | box hτ₁ =>
          cases h with
          | refl he => cases he; exact ih (.refl rfl) hτ₁
          | box h0 h1 hc => cases h0; cases h1; exact ih hc hτ₁
          | _ => simp only [reduceCtorEq] at *
      | mutBorrow =>
          cases h with
          | _ => simp only [reduceCtorEq] at *
  | @mutBorrow α τ_p τ_c u P _ ih =>
      intro Γ Α τ A h hτ
      simp only [Value.alphaS]
      cases hτ with
      | mutBorrow hτ₁ =>
          cases h with
          | refl he =>
              injection he with e1 e2 e3
              subst e1 e2 e3
              exact ih (.refl rfl) hτ₁
          | mutBorrow h0 h1 _ _ hcur _ =>
              simp only [Value.mutBorrow.injEq] at h0 h1
              obtain ⟨rfl, rfl, rfl⟩ := h0
              obtain ⟨e2, rfl, rfl⟩ := h1
              rw [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt]
              exact ih hcur hτ₁
          | _ => simp only [reduceCtorEq] at *
      | box =>
          cases h with
          | _ => simp only [reduceCtorEq] at *
  | @tuple τs i τ₀ u P hget _ ih =>
      intro Γ Α τ A h hτ
      simp only [Value.alphaS, hget]
      cases hτ with
      | @tuple τs' _ τ₁ _ _ hget' hτ₁ =>
          cases h with
          | refl he =>
              cases he
              rw [hget] at hget'; cases hget'
              exact ih (.refl rfl) hτ₁
          | tuple h0 h1 hlen hall =>
              cases h0; cases h1
              have hi : i < τs.length := (List.getElem?_eq_some_iff.mp hget).1
              have e₀ : τs[i] = τ₀ := (List.getElem?_eq_some_iff.mp hget).2
              have e₁ : τs'[i]'(hlen ▸ hi) = τ₁ := (List.getElem?_eq_some_iff.mp hget').2
              have h₁ := hall i hi
              rw [e₀, e₁] at h₁
              exact ih h₁ hτ₁
          | _ => simp only [reduceCtorEq] at *
      | cons =>
          cases h with
          | _ => simp only [reduceCtorEq] at *
  | @cons T n τs υs k υ u P hget _ ih =>
      intro Γ Α τ A h hτ
      simp only [Value.alphaS, hget]
      cases hτ with
      | @cons _ _ τs' υs' _ υ₁ _ _ hget' hτ₁ =>
          cases h with
          | refl he =>
              cases he
              rw [hget] at hget'; cases hget'
              exact ih (.refl rfl) hτ₁
          | cons h0 h1 _ _ hlen hall _ =>
              cases h0; cases h1
              have hk : k < υs.length := (List.getElem?_eq_some_iff.mp hget).1
              have e₀ : υs[k] = υ := (List.getElem?_eq_some_iff.mp hget).2
              have e₁ : υs'[k]'(hlen ▸ hk) = υ₁ := (List.getElem?_eq_some_iff.mp hget').2
              have h₁ := hall k hk
              rw [e₀, e₁] at h₁
              exact ih h₁ hτ₁
          | _ => simp only [reduceCtorEq] at *
      | tuple =>
          cases h with
          | _ => simp only [reduceCtorEq] at *

/-- **The source node at a `⊥` of the target is below that `⊥`** along a structural path of both
    sides (trans-free form, at some index). -/
theorem SubtypeTF.at_bot {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {σ Q u}, Value.StructAt σ Q u →
      ∀ {Γ : LftCtx} {Α : LftSet} {τ A : Value}, SubtypeTF D Δ Γ Α σ τ →
        Value.StructAt τ Q (.bot A) → ∃ Α', SubtypeTF D Δ Γ Α' u (.bot A) := by
  intro σ Q u hσ
  induction hσ with
  | nil =>
      intro Γ Α τ A h hτ
      cases hτ
      exact ⟨Α, h⟩
  | @box τ₀ u P _ ih =>
      intro Γ Α τ A h hτ
      cases hτ with
      | box hτ₁ =>
          cases h with
          | refl he => cases he; exact ih (Α := Α) (.refl rfl) hτ₁
          | box h0 h1 hc => cases h0; cases h1; exact ih hc hτ₁
          | _ => simp only [reduceCtorEq] at *
      | mutBorrow => cases h <;> simp only [reduceCtorEq] at *
  | @mutBorrow α τ_p τ_c u P _ ih =>
      intro Γ Α τ A h hτ
      cases hτ with
      | mutBorrow hτ₁ =>
          cases h with
          | refl he =>
              injection he with e1 e2 e3
              subst e1 e2 e3
              exact ih (Α := Α) (.refl rfl) hτ₁
          | mutBorrow h0 h1 _ _ hcur _ =>
              simp only [Value.mutBorrow.injEq] at h0 h1
              obtain ⟨e1, rfl, rfl⟩ := h0
              obtain ⟨e2, rfl, rfl⟩ := h1
              exact ih hcur hτ₁
          | _ => simp only [reduceCtorEq] at *
      | box => cases h <;> simp only [reduceCtorEq] at *
  | @tuple τs i τ₀ u P hget _ ih =>
      intro Γ Α τ A h hτ
      cases hτ with
      | @tuple τs' _ τ₁ _ _ hget' hτ₁ =>
          cases h with
          | refl he =>
              cases he
              rw [hget] at hget'; cases hget'
              exact ih (Α := Α) (.refl rfl) hτ₁
          | tuple h0 h1 hlen hall =>
              cases h0; cases h1
              have hi : i < τs.length := (List.getElem?_eq_some_iff.mp hget).1
              have e₀ : τs[i] = τ₀ := (List.getElem?_eq_some_iff.mp hget).2
              have e₁ : τs'[i]'(hlen ▸ hi) = τ₁ := (List.getElem?_eq_some_iff.mp hget').2
              have h₁ := hall i hi
              rw [e₀, e₁] at h₁
              exact ih h₁ hτ₁
          | _ => simp only [reduceCtorEq] at *
      | cons => cases h <;> simp only [reduceCtorEq] at *
  | @cons T n τs υs k υ u P hget _ ih =>
      intro Γ Α τ A h hτ
      cases hτ with
      | @cons _ _ τs' υs' _ υ₁ _ _ hget' hτ₁ =>
          cases h with
          | refl he =>
              cases he
              rw [hget] at hget'; cases hget'
              exact ih (Α := Α) (.refl rfl) hτ₁
          | cons h0 h1 _ _ hlen hall _ =>
              cases h0; cases h1
              have hk : k < υs.length := (List.getElem?_eq_some_iff.mp hget).1
              have e₀ : υs[k] = υ := (List.getElem?_eq_some_iff.mp hget).2
              have e₁ : υs'[k]'(hlen ▸ hk) = υ₁ := (List.getElem?_eq_some_iff.mp hget').2
              have h₁ := hall k hk
              rw [e₀, e₁] at h₁
              exact ih h₁ hτ₁
          | _ => simp only [reduceCtorEq] at *
      | tuple => cases h <;> simp only [reduceCtorEq] at *

/-- **The pin premise at a `⊥` region, deep form** (D1, `reports/bc3-assess-g18.md` §4.1): if
    `σ ≤ τ`, `τ` has a `⊥` at the structural path `Q`, and the node `u` of `σ` there reaches a
    mutable borrow `&β mut (τ_p | τ_c)` along `ForgetAt` (structural steps and the contents of
    mutable and shared loans), then `kill(Γ, β) ⊢ τ_c ≤ τ_p`. -/
theorem Subtype.pinPremise_of_botRegion_deep {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {σ τ u A τ_p τ_c : Value} {β : Option LftVar} {Q : PathElems}
    (h : Subtype D Δ Γ Α σ τ) (hwf : σ.WellFormed D Δ)
    (hσQ : Value.StructAt σ Q u) (hτQ : Value.StructAt τ Q (.bot A))
    (huR : Value.ForgetAt u (.mutBorrow β τ_p τ_c)) :
    Subtype D Δ (Γ.kill (LftVar.toFree? β)) ∅ τ_c τ_p := by
  obtain ⟨Α', hu⟩ := SubtypeTF.at_bot hσQ (h.toTransFree hD hwf) hτQ
  obtain ⟨v, Α'', h1, h2, hf⟩ := SubtypeTF.forgettable_at_bot_deep huR ⟨_, _, _, rfl⟩ hu
  exact Forgettable.forgetAt_kill hD h2 rfl (h1.wellFormed (hσQ.wellFormed hwf)) hf

/-- **The source node at a `⊥` of the target is forgettable** (Subtype-Bot), along a structural
    path of both sides (trans-free form). -/
theorem SubtypeTF.forgettable_at_bot {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {σ Q u}, Value.StructAt σ Q u → u.StructHead →
      ∀ {Γ : LftCtx} {Α : LftSet} {τ A : Value}, SubtypeTF D Δ Γ Α σ τ →
        Value.StructAt τ Q (.bot A) → ∃ Α', Forgettable D Δ Γ Α' false u := by
  intro σ Q u hσ hu Γ Α τ A h hτ
  obtain ⟨Α', h'⟩ := SubtypeTF.at_bot hσ h hτ
  have hs : u.ForgetShape := by
    cases u with
    | box => trivial
    | tuple => trivial
    | cons => trivial
    | mutBorrow => trivial
    | _ => simp [Value.StructHead] at hu
  rcases SubtypeTF.bot_inv_shape h' hs with hf | ⟨_, _, he | he, _⟩
  · exact ⟨_, hf⟩
  · subst he; simp [Value.StructHead] at hu
  · subst he; simp [Value.StructHead] at hu

/-- **The pin premise at a `⊥` region** (D1): if `σ ≤ τ`, `τ` has a `⊥` at the structural path
    `Q` and `σ` has a mutable borrow `&β mut (τ_p | τ_c)` at the structural path `Q ++ R`, then
    `kill(Γ, β) ⊢ τ_c ≤ τ_p`. For a dead borrow (`β = ∅`) this is `Γ ⊢ τ_c ≤ τ_p`. -/
theorem Subtype.pinPremise_of_botRegion {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {σ τ u A τ_p τ_c : Value} {β : Option LftVar} {Q R : PathElems}
    (h : Subtype D Δ Γ Α σ τ) (hwf : σ.WellFormed D Δ)
    (hσQ : Value.StructAt σ Q u) (hτQ : Value.StructAt τ Q (.bot A))
    (huR : Value.StructAt u R (.mutBorrow β τ_p τ_c)) :
    Subtype D Δ (Γ.kill (LftVar.toFree? β)) ∅ τ_c τ_p := by
  obtain ⟨Α', hf⟩ := SubtypeTF.forgettable_at_bot hσQ
    (huR.structHead (by simp [Value.StructHead])) (h.toTransFree hD hwf) hτQ
  exact Forgettable.structAt_kill hD huR rfl (hσQ.wellFormed hwf) hf

end BorrowCheck.BC

end
