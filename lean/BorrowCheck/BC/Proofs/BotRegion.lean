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
def Ty.StructHead : Ty → Prop
  | .box _ | .tuple _ | .cons .. | .mutBorrow .. => True
  | _ => False

/-- A node with a structural path below it, or a mutable borrow, has a structural head. -/
theorem Ty.StructAt.structHead {u m : Ty} {R : PathElems} (h : Ty.StructAt u R m)
    (hm : m.StructHead) : u.StructHead := by
  cases h <;> first | exact hm | trivial

/-- Well-formedness descends along structural paths. -/
theorem Ty.StructAt.wellFormed {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {u R m}, Ty.StructAt u R m → u.WellFormed D Δ → m.WellFormed D Δ := by
  intro u R m h
  induction h with
  | nil => exact id
  | box _ ih => exact fun hw => ih (Ty.WellFormed.box_iff.mp hw)
  | tuple hget _ ih =>
      exact fun hw => ih (Ty.WellFormed.tuple_iff.mp hw _ (List.mem_of_getElem? hget))
  | cons hget _ ih =>
      exact fun hw => ih ((Ty.WellFormed.cons_iff.mp hw).2.2 _ (List.mem_of_getElem? hget))
  | mutBorrow _ ih => exact fun hw => ih (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1

/-- **Forgettability descends to a mutable borrow along a structural path**, and gives its
    kill-step. -/
theorem Forgettable.structAt_kill {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    ∀ {u R m}, Ty.StructAt u R m → ∀ {β : Option LftVar} {p c : Ty},
      m = .mutBorrow β p c → ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool},
      u.WellFormed D Δ → Forgettable D Δ Γ Α inside u →
      Subtype D Δ (Γ.killOpt (LftVar.toFree? β)) ∅ c p := by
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
      exact ih hm (Ty.WellFormed.box_iff.mp hw) hh
  | tuple hget _ ih =>
      intro β p c hm Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      have hmem := List.mem_of_getElem? hget
      exact ih hm (Ty.WellFormed.tuple_iff.mp hw _ hmem) (hh _ hmem)
  | cons hget _ ih =>
      intro β p c hm Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      have hmem := List.mem_of_getElem? hget
      exact ih hm ((Ty.WellFormed.cons_iff.mp hw).2.2 _ hmem) (hh _ hmem)
  | mutBorrow _ ih =>
      intro β p c hm Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih hm (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1 hh.2

/-- `m` is reached from `u` along the recursion of `Forgettable` (deep D1,
    `reports/bc3-assess-g18.md` §4.1): structural steps and the contents of mutable and shared
    loans. -/
inductive Ty.ForgetAt : Ty → Ty → Prop
  | nil {u : Ty} : Ty.ForgetAt u u
  | box {τ m : Ty} : Ty.ForgetAt τ m → Ty.ForgetAt (.box τ) m
  | tuple {τs : List Ty} {τ m : Ty} : τ ∈ τs → Ty.ForgetAt τ m →
      Ty.ForgetAt (.tuple τs) m
  | cons {T : String} {n : Nat} {τs υs : List Ty} {υ m : Ty} : υ ∈ υs →
      Ty.ForgetAt υ m → Ty.ForgetAt (.cons T n τs υs) m
  | mutBorrow {α : Option LftVar} {τ_p τ_c m : Ty} :
      Ty.ForgetAt τ_c m → Ty.ForgetAt (.mutBorrow α τ_p τ_c) m
  | mutLoan {β : Option LftVar} {τ m : Ty} :
      Ty.ForgetAt τ m → Ty.ForgetAt (.mutLoan β τ) m
  | shrLoan {β : Option LftVar} {τ m : Ty} :
      Ty.ForgetAt τ m → Ty.ForgetAt (.shrLoan β τ) m

theorem Ty.StructAt.forgetAt {u m : Ty} {P : PathElems} (h : Ty.StructAt u P m) :
    Ty.ForgetAt u m := by
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | tuple hget _ ih => exact .tuple (List.mem_of_getElem? hget) ih
  | cons hget _ ih => exact .cons (List.mem_of_getElem? hget) ih
  | mutBorrow _ ih => exact .mutBorrow ih

/-- **Forgettability descends to a mutable borrow along the recursion of `Forgettable`**, through
    loans, and gives its kill-step (deep D1). -/
theorem Forgettable.forgetAt_kill {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    ∀ {u m}, Ty.ForgetAt u m → ∀ {β : Option LftVar} {p c : Ty},
      m = .mutBorrow β p c → ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool},
      u.WellFormed D Δ → Forgettable D Δ Γ Α inside u →
      Subtype D Δ (Γ.killOpt (LftVar.toFree? β)) ∅ c p := by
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
      exact ih hm (Ty.WellFormed.box_iff.mp hw) hh
  | tuple hmem _ ih =>
      intro β p c hm Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih hm (Ty.WellFormed.tuple_iff.mp hw _ hmem) (hh _ hmem)
  | cons hmem _ ih =>
      intro β p c hm Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih hm ((Ty.WellFormed.cons_iff.mp hw).2.2 _ hmem) (hh _ hmem)
  | mutBorrow _ ih =>
      intro β p c hm Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih hm (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1 hh.2
  | mutLoan _ ih =>
      intro β p c hm Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih hm (Ty.WellFormed.mutLoan_iff.mp hw).1 hh.2.1
  | shrLoan _ ih =>
      intro β p c hm Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih hm (Ty.WellFormed.shrLoan_iff.mp hw).1 hh.2.1

/-- **Inversion of a trans-free `⊥` on the right** (deep D1): the source is forgettable
    (Subtype-Bot), is `⊥` itself (Refl), is a dead or subsumed mutable/shared loan whose content is
    below the same `⊥`, or is one of the focused symbolic / reserved forms. -/
theorem SubtypeTF.bot_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v w A : Ty} (h : SubtypeTF D Δ Γ Α v w) (hw : w = .bot A) :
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
  | mutBorrowDeadRight h1 => simp only [hw, reduceCtorEq] at h1
  | shrBorrowDeadRight h1 => simp only [hw, reduceCtorEq] at h1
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
  | consAdt _ _ h1 => simp only [hw, reduceCtorEq] at h1
  | adtStruct _ _ h1 => simp only [hw, reduceCtorEq] at h1
  | adtStructAdt _ _ h1 => simp only [hw, reduceCtorEq] at h1
  | fnPtr _ h1 => simp only [hw, reduceCtorEq] at h1
  | variants _ h1 | consVariants _ h1 | variantsAdt _ h1 | adtVariants _ h1 | variantsStruct _ h1
  | variantsCons _ h1 => simp only [hw, reduceCtorEq] at h1

/-- `SubtypeTF.bot_inv` keeping the side conditions of the loan rules (Dead-Left, Subsumed). -/
theorem SubtypeTF.bot_inv_side {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v w A : Ty} (h : SubtypeTF D Δ Γ Α v w) (hw : w = .bot A) :
    Forgettable D Δ Γ Α false v ∨ v = w ∨
      (∃ (β : Option Lifetime) (τ : Ty), v = .mutLoan β τ ∧ LftDead Γ β ∧
        SubtypeTF D Δ Γ Α τ w) ∨
      (∃ (β : Option Lifetime) (τ : Ty), v = .shrLoan β τ ∧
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
  | mutBorrowDeadRight h1 => simp only [hw, reduceCtorEq] at h1
  | shrBorrowDeadRight h1 => simp only [hw, reduceCtorEq] at h1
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
  | consAdt _ _ h1 => simp only [hw, reduceCtorEq] at h1
  | adtStruct _ _ h1 => simp only [hw, reduceCtorEq] at h1
  | adtStructAdt _ _ h1 => simp only [hw, reduceCtorEq] at h1
  | fnPtr _ h1 => simp only [hw, reduceCtorEq] at h1
  | variants _ h1 | consVariants _ h1 | variantsAdt _ h1 | adtVariants _ h1 | variantsStruct _ h1
  | variantsCons _ h1 => simp only [hw, reduceCtorEq] at h1

/-- **A node reaching a mutable borrow along `ForgetAt` below a `⊥` is forgettable** (deep D1):
    the dead or subsumed loans crossed on the way are forgettable by their side conditions. -/
theorem SubtypeTF.forgettable_of_forgetAt {D : DeclCtx} {Δ : TyVarCtx} {σ m : Ty}
    (hσ : Ty.ForgetAt σ m) (hmb : ∃ β p c, m = .mutBorrow β p c) :
    ∀ {Γ : LftCtx} {Α : LftSet} {A : Ty}, SubtypeTF D Δ Γ Α σ (.bot A) →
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
        refine .shrLoanOld rfl ((ih hmb hτ).retargetOr (.inr (LftSet.Retarget.of_mem_or_dead
          fun γ hγ => .inl (Finset.mem_insert_of_mem hγ)))) (.inr hs)
      · cases he
      · cases he
      · cases he

/-- `SubtypeTF.forgettable_of_forgetAt` with the end point a mutable borrow **or an ADT** (round
    m169A, the outermost WRAP of the fold pass, `reports/bc3-wC-m165.md` 4.2 (i)): an ADT type is
    none of the non-forgettable sources of `SubtypeTF.bot_inv_side` either. -/
theorem SubtypeTF.forgettable_of_forgetAt_m169A {D : DeclCtx} {Δ : TyVarCtx} {σ m : Ty}
    (hσ : Ty.ForgetAt σ m)
    (hmb : (∃ β p c, m = .mutBorrow β p c) ∨ ∃ T αs τs, m = .adt T αs τs) :
    ∀ {Γ : LftCtx} {Α : LftSet} {A : Ty}, SubtypeTF D Δ Γ Α σ (.bot A) →
      Forgettable D Δ Γ Α false σ := by
  induction hσ with
  | nil =>
      intro Γ Α A h
      rcases hmb with ⟨β, p, c, rfl⟩ | ⟨T, αs, τs, rfl⟩
      · rcases SubtypeTF.bot_inv_side h rfl with hf | he | ⟨_, _, he, -⟩ | ⟨_, _, he, -⟩ |
            ⟨_, _, he⟩ | ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩
        · exact hf
        · cases he
        · cases he
        · cases he
        · cases he
        · cases he
        · cases he
      · rcases SubtypeTF.bot_inv_side h rfl with hf | he | ⟨_, _, he, -⟩ | ⟨_, _, he, -⟩ |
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
        refine .shrLoanOld rfl ((ih hmb hτ).retargetOr (.inr (LftSet.Retarget.of_mem_or_dead
          fun γ hγ => .inl (Finset.mem_insert_of_mem hγ)))) (.inr hs)
      · cases he
      · cases he
      · cases he

/-- The heads crossed by `ForgetAt`: boxes, tuples, constructor values, mutable borrows, mutable
    and shared loans. -/
def Ty.ForgetShape : Ty → Prop
  | .box _ | .tuple _ | .cons .. | .mutBorrow .. | .mutLoan .. | .shrLoan .. => True
  | _ => False

/-- `SubtypeTF.bot_inv` at a `ForgetShape` source. -/
theorem SubtypeTF.bot_inv_shape {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v A : Ty} (h : SubtypeTF D Δ Γ Α v (.bot A)) (hv : v.ForgetShape) :
    Forgettable D Δ Γ Α false v ∨
      ∃ β τ, (v = .mutLoan β τ ∨ v = .shrLoan β τ) ∧ SubtypeTF D Δ Γ Α τ (.bot A) := by
  rcases SubtypeTF.bot_inv h rfl with hf | he | ⟨β, τ, he, hτ⟩ | ⟨β, τ, he, hτ⟩ | ⟨_, _, he⟩ |
      ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩
  · exact .inl hf
  · subst he; simp [Ty.ForgetShape] at hv
  · exact .inr ⟨β, τ, .inl he, hτ⟩
  · exact .inr ⟨β, τ, .inr he, hτ⟩
  · subst he; simp [Ty.ForgetShape] at hv
  · subst he; simp [Ty.ForgetShape] at hv
  · subst he; simp [Ty.ForgetShape] at hv

/-- **The node at a `⊥` of the target, or one below its dead or subsumed loans, is forgettable**
    (deep D1): if `σ ≤ ⊥ A` (trans-free), every mutable borrow `m` reached from `σ` along
    `ForgetAt` is reached from a forgettable node reached from `σ`. -/
theorem SubtypeTF.forgettable_at_bot_deep {D : DeclCtx} {Δ : TyVarCtx} {σ m : Ty}
    (hσ : Ty.ForgetAt σ m) (hmb : ∃ β p c, m = .mutBorrow β p c) :
    ∀ {Γ : LftCtx} {Α : LftSet} {A : Ty}, SubtypeTF D Δ Γ Α σ (.bot A) →
      ∃ u Α', Ty.ForgetAt σ u ∧ Ty.ForgetAt u m ∧ Forgettable D Δ Γ Α' false u := by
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
theorem Ty.ForgetAt.wellFormed {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {u m}, Ty.ForgetAt u m → u.WellFormed D Δ → m.WellFormed D Δ := by
  intro u m h
  induction h with
  | nil => exact id
  | box _ ih => exact fun hw => ih (Ty.WellFormed.box_iff.mp hw)
  | tuple hmem _ ih => exact fun hw => ih (Ty.WellFormed.tuple_iff.mp hw _ hmem)
  | cons hmem _ ih => exact fun hw => ih ((Ty.WellFormed.cons_iff.mp hw).2.2 _ hmem)
  | mutBorrow _ ih => exact fun hw => ih (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1
  | mutLoan _ ih => exact fun hw => ih (Ty.WellFormed.mutLoan_iff.mp hw).1
  | shrLoan _ ih => exact fun hw => ih (Ty.WellFormed.shrLoan_iff.mp hw).1

/-- The enclosing-shared-loan index reached along a structural path of a BC value (filtered at each
    mutable borrow, as in Subtype-MutableBorrow). -/
noncomputable def Ty.alphaS (Γ : LftCtx) : LftSet → Ty → PathElems → LftSet
  | Α, .box τ, .deref :: P => Ty.alphaS Γ Α τ P
  | Α, .mutBorrow α _ τ_c, .deref :: P => Ty.alphaS Γ (LftSet.filterLe Γ (LftVar.toFree? α) Α) τ_c P
  | Α, .tuple τs, .field i :: P =>
      match τs[i]? with
      | some τ => Ty.alphaS Γ Α τ P
      | none => Α
  | Α, .cons _ _ _ υs, .field k :: P =>
      match υs[k]? with
      | some υ => Ty.alphaS Γ Α υ P
      | none => Α
  | Α, _, _ => Α

/-- **`SubtypeTF.at_bot` at the tracked index**: the source node at a `⊥` of the target is below
    that `⊥` at the index reached along the structural path (`Value.alphaS`), when no mutable
    borrow of the target crossed by the path is dead (`Ty.PathLive`). -/
theorem SubtypeTF.at_bot_alpha {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {σ Q u}, Ty.StructAt σ Q u →
      ∀ {Γ : LftCtx} {Α : LftSet} {τ A : Ty}, SubtypeTF D Δ Γ Α σ τ →
        Ty.StructAt τ Q (.bot A) → Ty.PathLive Γ τ Q →
          SubtypeTF D Δ Γ (Ty.alphaS Γ Α σ Q) u (.bot A) := by
  intro σ Q u hσ
  induction hσ with
  | nil =>
      intro Γ Α τ A h hτ _
      cases hτ
      simpa only [Ty.alphaS] using h
  | @box τ₀ u P _ ih =>
      intro Γ Α τ A h hτ hl
      simp only [Ty.alphaS]
      cases hτ with
      | @box τ₁ _ _ hτ₁ =>
          have hl₁ : Ty.PathLive Γ τ₁ P := by
            simp only [Ty.PathLive] at hl
            exact hl
          cases h with
          | refl he => cases he; exact ih (.refl rfl) hτ₁ hl₁
          | box h0 h1 hc => cases h0; cases h1; exact ih hc hτ₁ hl₁
          | _ => simp only [reduceCtorEq] at *
      | mutBorrow =>
          cases h with
          | mutBorrowDeadRight _ _ _ _ hc' => exact absurd hc'.toShape (by simp [Ty.shape])
          | _ => simp only [reduceCtorEq] at *
  | @mutBorrow α τ_p τ_c u P _ ih =>
      intro Γ Α τ A h hτ hl
      simp only [Ty.alphaS]
      cases hτ with
      | mutBorrow hτ₁ =>
          simp only [Ty.PathLive] at hl
          obtain ⟨hβ, hl₁⟩ := hl
          cases h with
          | refl he =>
              injection he with e1 e2 e3
              subst e1 e2 e3
              exact ih (.refl rfl) hτ₁ hl₁
          | mutBorrow h0 h1 _ _ hcur _ =>
              simp only [Ty.mutBorrow.injEq] at h0 h1
              obtain ⟨rfl, rfl, rfl⟩ := h0
              obtain ⟨e2, rfl, rfl⟩ := h1
              rw [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt]
              exact ih hcur hτ₁ hl₁
          | mutBorrowDeadRight h1 hd _ _ _ =>
              simp only [Ty.mutBorrow.injEq] at h1
              exact absurd hd (hβ _ h1.1.symm)
          | _ => simp only [reduceCtorEq] at *
      | box =>
          cases h with
          | _ => simp only [reduceCtorEq] at *
  | @tuple τs i τ₀ u P hget _ ih =>
      intro Γ Α τ A h hτ hl
      simp only [Ty.alphaS, hget]
      cases hτ with
      | @tuple τs' _ τ₁ _ _ hget' hτ₁ =>
          have hl₁ : Ty.PathLive Γ τ₁ P := by
            simp only [Ty.PathLive] at hl
            exact hl τ₁ (by simp [hget'])
          cases h with
          | refl he =>
              cases he
              rw [hget] at hget'; cases hget'
              exact ih (.refl rfl) hτ₁ hl₁
          | tuple h0 h1 hlen hall =>
              cases h0; cases h1
              have hi : i < τs.length := (List.getElem?_eq_some_iff.mp hget).1
              have e₀ : τs[i] = τ₀ := (List.getElem?_eq_some_iff.mp hget).2
              have e₁ : τs'[i]'(hlen ▸ hi) = τ₁ := (List.getElem?_eq_some_iff.mp hget').2
              have h₁ := hall i hi
              rw [e₀, e₁] at h₁
              exact ih h₁ hτ₁ hl₁
          | _ => simp only [reduceCtorEq] at *
      | cons =>
          cases h with
          | _ => simp only [reduceCtorEq] at *
  | @cons T n τs υs k υ u P hget _ ih =>
      intro Γ Α τ A h hτ hl
      simp only [Ty.alphaS, hget]
      cases hτ with
      | @cons _ _ τs' υs' _ υ₁ _ _ hget' hτ₁ =>
          have hl₁ : Ty.PathLive Γ υ₁ P := by
            simp only [Ty.PathLive] at hl
            exact hl υ₁ (by simp [hget'])
          cases h with
          | refl he =>
              cases he
              rw [hget] at hget'; cases hget'
              exact ih (.refl rfl) hτ₁ hl₁
          | cons h0 h1 _ _ hlen hall _ =>
              cases h0; cases h1
              have hk : k < υs.length := (List.getElem?_eq_some_iff.mp hget).1
              have e₀ : υs[k] = υ := (List.getElem?_eq_some_iff.mp hget).2
              have e₁ : υs'[k]'(hlen ▸ hk) = υ₁ := (List.getElem?_eq_some_iff.mp hget').2
              have h₁ := hall k hk
              rw [e₀, e₁] at h₁
              exact ih h₁ hτ₁ hl₁
          | _ => simp only [reduceCtorEq] at *
      | tuple =>
          cases h with
          | _ => simp only [reduceCtorEq] at *

/-- **The source node at a `⊥` of the target is below that `⊥`** along a structural path of both
    sides (trans-free form, at some index), when no mutable borrow of the target crossed by the
    path is dead (`Ty.PathLive`: Subtype-MutableBorrow-Dead-Right does not compare the
    contents). -/
theorem SubtypeTF.at_bot {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {σ Q u}, Ty.StructAt σ Q u →
      ∀ {Γ : LftCtx} {Α : LftSet} {τ A : Ty}, SubtypeTF D Δ Γ Α σ τ →
        Ty.StructAt τ Q (.bot A) → Ty.PathLive Γ τ Q → ∃ Α', SubtypeTF D Δ Γ Α' u (.bot A) := by
  intro σ Q u hσ
  induction hσ with
  | nil =>
      intro Γ Α τ A h hτ _
      cases hτ
      exact ⟨Α, h⟩
  | @box τ₀ u P _ ih =>
      intro Γ Α τ A h hτ hl
      cases hτ with
      | @box τ₁ _ _ hτ₁ =>
          have hl₁ : Ty.PathLive Γ τ₁ P := by
            simp only [Ty.PathLive] at hl
            exact hl
          cases h with
          | refl he => cases he; exact ih (Α := Α) (.refl rfl) hτ₁ hl₁
          | box h0 h1 hc => cases h0; cases h1; exact ih hc hτ₁ hl₁
          | _ => simp only [reduceCtorEq] at *
      | mutBorrow =>
          cases h with
          | mutBorrowDeadRight _ _ _ _ hc' => exact absurd hc'.toShape (by simp [Ty.shape])
          | _ => simp only [reduceCtorEq] at *
  | @mutBorrow α τ_p τ_c u P _ ih =>
      intro Γ Α τ A h hτ hl
      cases hτ with
      | mutBorrow hτ₁ =>
          simp only [Ty.PathLive] at hl
          obtain ⟨hβ, hl₁⟩ := hl
          cases h with
          | refl he =>
              injection he with e1 e2 e3
              subst e1 e2 e3
              exact ih (Α := Α) (.refl rfl) hτ₁ hl₁
          | mutBorrow h0 h1 _ _ hcur _ =>
              simp only [Ty.mutBorrow.injEq] at h0 h1
              obtain ⟨e1, rfl, rfl⟩ := h0
              obtain ⟨e2, rfl, rfl⟩ := h1
              exact ih hcur hτ₁ hl₁
          | mutBorrowDeadRight h1 hd _ _ _ =>
              simp only [Ty.mutBorrow.injEq] at h1
              exact absurd hd (hβ _ h1.1.symm)
          | _ => simp only [reduceCtorEq] at *
      | box => cases h <;> simp only [reduceCtorEq] at *
  | @tuple τs i τ₀ u P hget _ ih =>
      intro Γ Α τ A h hτ hl
      cases hτ with
      | @tuple τs' _ τ₁ _ _ hget' hτ₁ =>
          have hl₁ : Ty.PathLive Γ τ₁ P := by
            simp only [Ty.PathLive] at hl
            exact hl τ₁ (by simp [hget'])
          cases h with
          | refl he =>
              cases he
              rw [hget] at hget'; cases hget'
              exact ih (Α := Α) (.refl rfl) hτ₁ hl₁
          | tuple h0 h1 hlen hall =>
              cases h0; cases h1
              have hi : i < τs.length := (List.getElem?_eq_some_iff.mp hget).1
              have e₀ : τs[i] = τ₀ := (List.getElem?_eq_some_iff.mp hget).2
              have e₁ : τs'[i]'(hlen ▸ hi) = τ₁ := (List.getElem?_eq_some_iff.mp hget').2
              have h₁ := hall i hi
              rw [e₀, e₁] at h₁
              exact ih h₁ hτ₁ hl₁
          | _ => simp only [reduceCtorEq] at *
      | cons => cases h <;> simp only [reduceCtorEq] at *
  | @cons T n τs υs k υ u P hget _ ih =>
      intro Γ Α τ A h hτ hl
      cases hτ with
      | @cons _ _ τs' υs' _ υ₁ _ _ hget' hτ₁ =>
          have hl₁ : Ty.PathLive Γ υ₁ P := by
            simp only [Ty.PathLive] at hl
            exact hl υ₁ (by simp [hget'])
          cases h with
          | refl he =>
              cases he
              rw [hget] at hget'; cases hget'
              exact ih (Α := Α) (.refl rfl) hτ₁ hl₁
          | cons h0 h1 _ _ hlen hall _ =>
              cases h0; cases h1
              have hk : k < υs.length := (List.getElem?_eq_some_iff.mp hget).1
              have e₀ : υs[k] = υ := (List.getElem?_eq_some_iff.mp hget).2
              have e₁ : υs'[k]'(hlen ▸ hk) = υ₁ := (List.getElem?_eq_some_iff.mp hget').2
              have h₁ := hall k hk
              rw [e₀, e₁] at h₁
              exact ih h₁ hτ₁ hl₁
          | _ => simp only [reduceCtorEq] at *
      | tuple => cases h <;> simp only [reduceCtorEq] at *

/-- **The source node at a `⊥` of the target is below that `⊥`, or below a forgettable node**
    along a structural path of both sides (trans-free form, at some index): without
    `Ty.PathLive`, the path may cross a dead mutable borrow of the target, related by
    Subtype-MutableBorrow-Dead-Right to a forgettable node of the source above the node. -/
theorem SubtypeTF.at_bot_or_forget {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {σ Q u}, Ty.StructAt σ Q u →
      ∀ {Γ : LftCtx} {Α : LftSet} {τ A : Ty}, SubtypeTF D Δ Γ Α σ τ →
        Ty.StructAt τ Q (.bot A) →
          (∃ Α', SubtypeTF D Δ Γ Α' u (.bot A)) ∨
            ∃ v Q₁ Q₂ Α', Ty.StructAt σ Q₁ v ∧ Ty.StructAt v Q₂ u ∧
              Forgettable D Δ Γ Α' false v := by
  intro σ Q u hσ
  induction hσ with
  | nil =>
      intro Γ Α τ A h hτ
      cases hτ
      exact .inl ⟨Α, h⟩
  | @box τ₀ u P hσ₀ ih =>
      intro Γ Α τ A h hτ
      have lift : ∀ {Γ : LftCtx} {Α : LftSet} {τ₁ : Ty}, SubtypeTF D Δ Γ Α τ₀ τ₁ →
          Ty.StructAt τ₁ P (.bot A) →
          (∃ Α', SubtypeTF D Δ Γ Α' u (.bot A)) ∨
            ∃ v Q₁ Q₂ Α', Ty.StructAt (.box τ₀) Q₁ v ∧ Ty.StructAt v Q₂ u ∧
              Forgettable D Δ Γ Α' false v := by
        intro Γ Α τ₁ h₁ hτ₁
        rcases ih h₁ hτ₁ with hl | ⟨v, Q₁, Q₂, Α', h1, h2, h3⟩
        · exact .inl hl
        · exact .inr ⟨v, .deref :: Q₁, Q₂, Α', .box h1, h2, h3⟩
      cases hτ with
      | @box τ₁ _ _ hτ₁ =>
          cases h with
          | refl he => cases he; exact lift (Α := Α) (.refl rfl) hτ₁
          | box h0 h1 hc => cases h0; cases h1; exact lift hc hτ₁
          | _ => simp only [reduceCtorEq] at *
      | mutBorrow =>
          cases h with
          | mutBorrowDeadRight _ _ _ _ hc' => exact absurd hc'.toShape (by simp [Ty.shape])
          | _ => simp only [reduceCtorEq] at *
  | @mutBorrow α τ_p τ_c u P hσ₀ ih =>
      intro Γ Α τ A h hτ
      have lift : ∀ {Γ : LftCtx} {Α : LftSet} {τ₁ : Ty}, SubtypeTF D Δ Γ Α τ_c τ₁ →
          Ty.StructAt τ₁ P (.bot A) →
          (∃ Α', SubtypeTF D Δ Γ Α' u (.bot A)) ∨
            ∃ v Q₁ Q₂ Α', Ty.StructAt (.mutBorrow α τ_p τ_c) Q₁ v ∧ Ty.StructAt v Q₂ u ∧
              Forgettable D Δ Γ Α' false v := by
        intro Γ Α τ₁ h₁ hτ₁
        rcases ih h₁ hτ₁ with hl | ⟨v, Q₁, Q₂, Α', h1, h2, h3⟩
        · exact .inl hl
        · exact .inr ⟨v, .deref :: Q₁, Q₂, Α', .mutBorrow h1, h2, h3⟩
      cases hτ with
      | mutBorrow hτ₁ =>
          cases h with
          | refl he =>
              injection he with e1 e2 e3
              subst e1 e2 e3
              exact lift (Α := Α) (.refl rfl) hτ₁
          | mutBorrow h0 h1 _ _ hcur _ =>
              simp only [Ty.mutBorrow.injEq] at h0 h1
              obtain ⟨e1, rfl, rfl⟩ := h0
              obtain ⟨e2, rfl, rfl⟩ := h1
              exact lift hcur hτ₁
          | mutBorrowDeadRight _ _ hf _ _ =>
              exact .inr ⟨_, [], .deref :: P, Α, .nil, .mutBorrow hσ₀, hf⟩
          | _ => simp only [reduceCtorEq] at *
      | box =>
          cases h with
          | _ => simp only [reduceCtorEq] at *
  | @tuple τs i τ₀ u P hget hσ₀ ih =>
      intro Γ Α τ A h hτ
      have lift : ∀ {Γ : LftCtx} {Α : LftSet} {τ₁ : Ty}, SubtypeTF D Δ Γ Α τ₀ τ₁ →
          Ty.StructAt τ₁ P (.bot A) →
          (∃ Α', SubtypeTF D Δ Γ Α' u (.bot A)) ∨
            ∃ v Q₁ Q₂ Α', Ty.StructAt (.tuple τs) Q₁ v ∧ Ty.StructAt v Q₂ u ∧
              Forgettable D Δ Γ Α' false v := by
        intro Γ Α τ₁ h₁ hτ₁
        rcases ih h₁ hτ₁ with hl | ⟨v, Q₁, Q₂, Α', h1, h2, h3⟩
        · exact .inl hl
        · exact .inr ⟨v, .field i :: Q₁, Q₂, Α', .tuple hget h1, h2, h3⟩
      cases hτ with
      | @tuple τs' _ τ₁ _ _ hget' hτ₁ =>
          cases h with
          | refl he =>
              cases he
              rw [hget] at hget'; cases hget'
              exact lift (Α := Α) (.refl rfl) hτ₁
          | tuple h0 h1 hlen hall =>
              cases h0; cases h1
              have hi : i < τs.length := (List.getElem?_eq_some_iff.mp hget).1
              have e₀ : τs[i] = τ₀ := (List.getElem?_eq_some_iff.mp hget).2
              have e₁ : τs'[i]'(hlen ▸ hi) = τ₁ := (List.getElem?_eq_some_iff.mp hget').2
              have h₁ := hall i hi
              rw [e₀, e₁] at h₁
              exact lift h₁ hτ₁
          | _ => simp only [reduceCtorEq] at *
      | cons =>
          cases h with
          | _ => simp only [reduceCtorEq] at *
  | @cons T n τs υs k υ u P hget hσ₀ ih =>
      intro Γ Α τ A h hτ
      have lift : ∀ {Γ : LftCtx} {Α : LftSet} {τ₁ : Ty}, SubtypeTF D Δ Γ Α υ τ₁ →
          Ty.StructAt τ₁ P (.bot A) →
          (∃ Α', SubtypeTF D Δ Γ Α' u (.bot A)) ∨
            ∃ v Q₁ Q₂ Α', Ty.StructAt (.cons T n τs υs) Q₁ v ∧ Ty.StructAt v Q₂ u ∧
              Forgettable D Δ Γ Α' false v := by
        intro Γ Α τ₁ h₁ hτ₁
        rcases ih h₁ hτ₁ with hl | ⟨v, Q₁, Q₂, Α', h1, h2, h3⟩
        · exact .inl hl
        · exact .inr ⟨v, .field k :: Q₁, Q₂, Α', .cons hget h1, h2, h3⟩
      cases hτ with
      | @cons _ _ τs' υs' _ υ₁ _ _ hget' hτ₁ =>
          cases h with
          | refl he =>
              cases he
              rw [hget] at hget'; cases hget'
              exact lift (Α := Α) (.refl rfl) hτ₁
          | cons h0 h1 _ _ hlen hall _ =>
              cases h0; cases h1
              have hk : k < υs.length := (List.getElem?_eq_some_iff.mp hget).1
              have e₀ : υs[k] = υ := (List.getElem?_eq_some_iff.mp hget).2
              have e₁ : υs'[k]'(hlen ▸ hk) = υ₁ := (List.getElem?_eq_some_iff.mp hget').2
              have h₁ := hall k hk
              rw [e₀, e₁] at h₁
              exact lift h₁ hτ₁
          | _ => simp only [reduceCtorEq] at *
      | tuple =>
          cases h with
          | _ => simp only [reduceCtorEq] at *

/-- Structural paths compose. -/
theorem Ty.StructAt.trans {u v m : Ty} {Q R : PathElems} (h₁ : Ty.StructAt u Q v) :
    Ty.StructAt v R m → ∃ S, Ty.StructAt u S m := by
  intro h₂
  induction h₁ with
  | nil => exact ⟨R, h₂⟩
  | box _ ih =>
      obtain ⟨S, hS⟩ := ih h₂
      exact ⟨_, .box hS⟩
  | tuple hget _ ih =>
      obtain ⟨S, hS⟩ := ih h₂
      exact ⟨_, .tuple hget hS⟩
  | cons hget _ ih =>
      obtain ⟨S, hS⟩ := ih h₂
      exact ⟨_, .cons hget hS⟩
  | mutBorrow _ ih =>
      obtain ⟨S, hS⟩ := ih h₂
      exact ⟨_, .mutBorrow hS⟩

/-- `ForgetAt` composes. -/
theorem Ty.ForgetAt.trans {u v m : Ty} (h₁ : Ty.ForgetAt u v) (h₂ : Ty.ForgetAt v m) :
    Ty.ForgetAt u m := by
  induction h₁ with
  | nil => exact h₂
  | box _ ih => exact .box (ih h₂)
  | tuple hmem _ ih => exact .tuple hmem (ih h₂)
  | cons hmem _ ih => exact .cons hmem (ih h₂)
  | mutBorrow _ ih => exact .mutBorrow (ih h₂)
  | mutLoan _ ih => exact .mutLoan (ih h₂)
  | shrLoan _ ih => exact .shrLoan (ih h₂)

/-- **The pin premise at a `⊥` region, deep form** (D1, `reports/bc3-assess-g18.md` §4.1): if
    `σ ≤ τ`, `τ` has a `⊥` at the structural path `Q`, and the node `u` of `σ` there reaches a
    mutable borrow `&β mut (τ_p | τ_c)` along `ForgetAt` (structural steps and the contents of
    mutable and shared loans), then `kill(Γ, β) ⊢ τ_c ≤ τ_p`. -/
theorem Subtype.pinPremise_of_botRegion_deep {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {σ τ u A τ_p τ_c : Ty} {β : Option LftVar} {Q : PathElems}
    (h : Subtype D Δ Γ Α σ τ) (hwf : σ.WellFormed D Δ)
    (hσQ : Ty.StructAt σ Q u) (hτQ : Ty.StructAt τ Q (.bot A))
    (huR : Ty.ForgetAt u (.mutBorrow β τ_p τ_c)) :
    Subtype D Δ (Γ.killOpt (LftVar.toFree? β)) ∅ τ_c τ_p := by
  rcases SubtypeTF.at_bot_or_forget hσQ (h.toTransFree hD hwf) hτQ with
    ⟨Α', hu⟩ | ⟨v, Q₁, Q₂, Α', h1, h2, hf⟩
  · obtain ⟨v, Α'', h1, h2, hf⟩ := SubtypeTF.forgettable_at_bot_deep huR ⟨_, _, _, rfl⟩ hu
    exact Forgettable.forgetAt_kill hD h2 rfl (h1.wellFormed (hσQ.wellFormed hwf)) hf
  · exact Forgettable.forgetAt_kill hD (h2.forgetAt.trans huR) rfl (h1.wellFormed hwf) hf

/-- **The source node at a `⊥` of the target is forgettable** (Subtype-Bot), along a structural
    path of both sides (trans-free form). -/
theorem SubtypeTF.forgettable_at_bot {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {σ Q u}, Ty.StructAt σ Q u → u.StructHead →
      ∀ {Γ : LftCtx} {Α : LftSet} {τ A : Ty}, SubtypeTF D Δ Γ Α σ τ →
        Ty.StructAt τ Q (.bot A) → Ty.PathLive Γ τ Q → ∃ Α', Forgettable D Δ Γ Α' false u := by
  intro σ Q u hσ hu Γ Α τ A h hτ hl
  obtain ⟨Α', h'⟩ := SubtypeTF.at_bot hσ h hτ hl
  have hs : u.ForgetShape := by
    cases u with
    | box => trivial
    | tuple => trivial
    | cons => trivial
    | mutBorrow => trivial
    | _ => simp [Ty.StructHead] at hu
  rcases SubtypeTF.bot_inv_shape h' hs with hf | ⟨_, _, he | he, _⟩
  · exact ⟨_, hf⟩
  · subst he; simp [Ty.StructHead] at hu
  · subst he; simp [Ty.StructHead] at hu

/-- **The pin premise at a `⊥` region** (D1): if `σ ≤ τ`, `τ` has a `⊥` at the structural path
    `Q` and `σ` has a mutable borrow `&β mut (τ_p | τ_c)` at the structural path `Q ++ R`, then
    `kill(Γ, β) ⊢ τ_c ≤ τ_p`. For a dead borrow (`β = ∅`) this is `Γ ⊢ τ_c ≤ τ_p`. -/
theorem Subtype.pinPremise_of_botRegion {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {σ τ u A τ_p τ_c : Ty} {β : Option LftVar} {Q R : PathElems}
    (h : Subtype D Δ Γ Α σ τ) (hwf : σ.WellFormed D Δ)
    (hσQ : Ty.StructAt σ Q u) (hτQ : Ty.StructAt τ Q (.bot A))
    (huR : Ty.StructAt u R (.mutBorrow β τ_p τ_c)) :
    Subtype D Δ (Γ.killOpt (LftVar.toFree? β)) ∅ τ_c τ_p := by
  rcases SubtypeTF.at_bot_or_forget hσQ (h.toTransFree hD hwf) hτQ with
    ⟨Α', h'⟩ | ⟨v, Q₁, Q₂, Α', h1, h2, hf⟩
  · have hu := huR.structHead (by simp [Ty.StructHead])
    have hs : u.ForgetShape := by
      cases u with
      | box => trivial
      | tuple => trivial
      | cons => trivial
      | mutBorrow => trivial
      | _ => simp [Ty.StructHead] at hu
    rcases SubtypeTF.bot_inv_shape h' hs with hf | ⟨_, _, he | he, _⟩
    · exact Forgettable.structAt_kill hD huR rfl (hσQ.wellFormed hwf) hf
    · subst he; simp [Ty.StructHead] at hu
    · subst he; simp [Ty.StructHead] at hu
  · obtain ⟨S, hS⟩ := h2.trans huR
    exact Forgettable.structAt_kill hD hS rfl (h1.wellFormed hwf) hf

end BorrowCheck.BC

end
