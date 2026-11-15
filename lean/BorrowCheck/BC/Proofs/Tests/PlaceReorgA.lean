module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.Proofs.MoveTransport
public import BorrowCheck.BC.Proofs.ForgetInversion
public import BorrowCheck.BC.Proofs.Lifetime

@[expose] public section

/-! Scratch (never imported, never committed): `reports/place-reorg-proposal.md`.
The judgement Fold-Cons and the premises of Reorg-Fold / Reorg-Forget-MutableBorrow, checked on
`reborrow`, `new`, `poll` and two rejection facts. Only plain BC subtyping and forgettability
are used (no `ExtSubtype`). -/

namespace BorrowCheck.BC.Tests.PlaceReorg

/-- **Fold-Cons** (proposed): fold `T::n⟨τ⃗⟩{υ⃗}` into `T⟨α⃗'⟩⟨τ⃗'⟩`, binding the existentials of
    constructor `n` to `γ⃗`; the fields are plain subtypes of the instantiated declared fields. -/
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

/-! ## `S` of `doc/BC/00-examples.typ` § Self-referential types (`u32` for `[u32]`)

`struct S { ∃x. alloc : Box<mut_loan x u32>, s1 : &x mut u32, s2 : &x mut u32 }` -/

def lx : Lifetime := ⟨"x"⟩

def S_d : TypeDecl where
  name := "S"
  lifetimes := []
  typeVars := []
  constructors :=
    [{ name := none, «exists» := [lx],
       fields := [{ name := none, type := .box (.mutLoan (some (LftVar.free lx)) u32) },
                  { name := none, type := .mutBorrow (some (LftVar.free lx)) u32 u32 },
                  { name := none, type := .mutBorrow (some (LftVar.free lx)) u32 u32 }] }]
  move := none
  copy := none
  forget := []
  call := []
  lifetimeConstraints := ∅

def D : DeclCtx := ⟨[S_d], []⟩

theorem hasTypeDecl_S : D.HasTypeDecl "S" S_d := by
  simp [DeclCtx.HasTypeDecl, D, S_d]

theorem fieldTypes_S (γ : Lifetime) :
    S_d.fieldTypes 0 [] [] [some γ] =
      [.box (.mutLoan (some γ) u32), .mutBorrow (some γ) u32 u32,
       .mutBorrow (some γ) u32 u32] := by
  simp [TypeDecl.fieldTypes, TypeDecl.ctor, TypeDecl.ctorBinders, TypeDecl.ctorExists,
    Constructor.types, Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg, u32, S_d]

def tS : Value := .adt "S" [] []


/-! ## `reborrow` at its forget (Reorg-Forget-MutableBorrow at `s`, `β = 'b`, one fold at `Π = []`,
`H = {'a}`)

`s : &'b mut (S | S::C{ Box<mut_loan 'a u32>, &'a mut (u32 | mut_loan 'b u32), &'a mut u32 })`,
`out : &'b mut u32`; `'b` frozen, `'a` revealed by Reorg-Unfold (live, unconstrained). -/

def la : Lifetime := ⟨"a"⟩
def lb : Lifetime := ⟨"b"⟩

def s1 : Value := .mutBorrow (some la) u32 (.mutLoan (some lb) u32)

def sCr : Value :=
  .cons "S" 0 [] [.box (.mutLoan (some la) u32), s1, .mutBorrow (some la) u32 u32]

def Γr : LftCtx where
  live := {lb, la}
  frozen := {lb}
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

/-- `Γ ∪ {'b ≤ 'a}`: the context of the content premise. -/
def Γrb : LftCtx where
  live := {lb, la}
  frozen := {lb}
  constraints := {⟨lb, la⟩}
  frozenLive := by simp
  liveValid := by simp

theorem lb_dead_kill_b : LftDead (Γr.kill (some lb)) (some lb) := by
  refine .mem ?_
  simp only [LftCtx.kill, LftCtx.killSet, Finset.mem_filter, not_and, not_not]
  intro _
  exact ⟨lb, by simp, .refl rfl⟩

theorem la_live_kill_b : la ∈ (Γr.kill (some lb)).live := by
  simp only [LftCtx.kill, LftCtx.killSet, Finset.mem_filter]
  refine ⟨by simp [Γr], ?_⟩
  rintro ⟨α, hα, hle⟩
  have : α = lb := by simpa using hα
  subst this
  have := LftLe.eq_of_no_outgoing (Γ := Γr) (α := la) (by simp [LftLive, Γr])
    (by simp [Γr]) hle rfl
  simp [lb, la] at this

theorem lb_dead_kill_a : LftDead (Γrb.kill (some la)) (some lb) := by
  refine .mem ?_
  simp only [LftCtx.kill, LftCtx.killSet, Finset.mem_filter, not_and, not_not]
  intro _
  exact ⟨la, by simp, .assum (by simp [Γrb])⟩

/-- Fold premise, in `kill(Γ, 'b)`: `S::C{…} ↝^fold_['a] S`. -/
theorem reborrow_fold (Δ : TyVarCtx) : Fold D Δ (Γr.kill (some lb)) [la] sCr tS := by
  refine .consAdt (T_d := S_d) (n := 0) (αs' := []) (τs := []) (τs' := [])
    (υs := [.box (.mutLoan (some la) u32), s1, .mutBorrow (some la) u32 u32])
    rfl rfl hasTypeDecl_S (by simp [S_d]) rfl rfl (fun _ hj => by simp at hj)
    (by simp [TypeDecl.ctorExists, TypeDecl.ctor, S_d]) (by simp) (fieldTypes_S la) rfl ?_
  intro k hk
  match k, hk with
  | 0, _ => exact .refl rfl
  | 1, _ =>
      exact .mutBorrow (α := some la) (β := some la) rfl rfl (.refl rfl) (.refl rfl)
        (.mutLoanDeadLeft (α := some lb) rfl rfl (by simp) lb_dead_kill_b (.refl rfl))
  | 2, _ => exact .refl rfl

/-- Kill-step premise: `kill(Γ, 'b) ⊢ S ≤ S`. -/
theorem reborrow_killStep (Δ : TyVarCtx) : Subtype D Δ (Γr.kill (some lb)) ∅ tS tS := .refl rfl

/-- Content premise: the *unfolded* current is forgettable in `Γ ∪ {'b ≤ 'a}` (plain). -/
theorem reborrow_content (Δ : TyVarCtx) : Forgettable D Δ Γrb ∅ true sCr := by
  refine .cons rfl hasTypeDecl_S (by simp [S_d]) (by simp [S_d])
    (by simp [S_d, TypeDecl.ctor]) ?_
  intro k hk
  match k, hk with
  | 0, _ => exact .box rfl (.mutLoan (β := some la) rfl (.lit rfl) (Or.inl rfl))
  | 1, _ =>
      exact .mutBorrow (β := some la) rfl
        (.mutLoanDeadLeft (α := some lb) rfl rfl (by simp) lb_dead_kill_a (.refl rfl))
        (.mutLoan (β := some lb) rfl (.lit rfl) (Or.inl rfl))
  | 2, _ => exact .mutBorrow (β := some la) rfl (.refl rfl) (.lit rfl)

/-! ## The content premise is necessary (§4.6)

`struct T<'l> { ∃x. buf : Box<mut_loan x u32>, r : &'l mut u32 }`,
`fn bad<'b, 'l>(t : &'b mut T<'l>) -> &'b mut u32 { &mut *(*t).r }` (no `'b ≤ 'l`).
At the forget of `t`: current `T::C{ Box<mut_loan a u32>, &l mut (u32 | mut_loan b u32) }`.
The fold (in `kill(Γ, 'b)`) and the kill-step hold, but the content is not forgettable in
`Γ ∪ {'b ≤ 'a}`: `r`'s own kill-step needs `'b` dead when `'l` ends. -/

def ll : Lifetime := ⟨"l"⟩

def T_d : TypeDecl where
  name := "T"
  lifetimes := [⟨ll, .covariant⟩]
  typeVars := []
  constructors :=
    [{ name := none, «exists» := [lx],
       fields := [{ name := none, type := .box (.mutLoan (some (LftVar.free lx)) u32) },
                  { name := none, type := .mutBorrow (some (LftVar.free ll)) u32 u32 }] }]
  move := none
  copy := none
  forget := []
  call := []
  lifetimeConstraints := ∅

def DT : DeclCtx := ⟨[T_d], []⟩

theorem hasTypeDecl_T : DT.HasTypeDecl "T" T_d := by
  simp [DeclCtx.HasTypeDecl, DT, T_d]

theorem fieldTypes_T (lam γ : Lifetime) :
    T_d.fieldTypes 0 [some lam] [] [some γ] =
      [.box (.mutLoan (some γ) u32), .mutBorrow (some lam) u32 u32] := by
  simp [TypeDecl.fieldTypes, TypeDecl.ctor, TypeDecl.ctorBinders, TypeDecl.ctorExists,
    Constructor.types, Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg, u32, T_d, ll, lx]
  exact ⟨rfl, rfl⟩

def rBad : Value := .mutBorrow (some ll) u32 (.mutLoan (some lb) u32)
def tC : Value := .cons "T" 0 [] [.box (.mutLoan (some la) u32), rBad]
def tT : Value := .adt "T" [some (LftVar.free ll)] []

def Γt : LftCtx where
  live := {lb, ll, la}
  frozen := {lb, ll}
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

def Γtb : LftCtx where
  live := {lb, ll, la}
  frozen := {lb, ll}
  constraints := {⟨lb, la⟩}
  frozenLive := by simp
  liveValid := by simp

theorem lb_dead_kill_bt : LftDead (Γt.kill (some lb)) (some lb) := by
  refine .mem ?_
  simp only [LftCtx.kill, LftCtx.killSet, Finset.mem_filter, not_and, not_not]
  intro _
  exact ⟨lb, by simp, .refl rfl⟩

/-- The fold premise holds in `kill(Γ, 'b)`. -/
theorem bad_fold (Δ : TyVarCtx) : Fold DT Δ (Γt.kill (some lb)) [la] tC tT := by
  refine .consAdt (T_d := T_d) (n := 0) (αs' := [some ll]) (τs := []) (τs' := [])
    (υs := [.box (.mutLoan (some la) u32), rBad])
    rfl rfl hasTypeDecl_T (by simp [T_d]) rfl rfl (fun _ hj => by simp at hj)
    (by simp [TypeDecl.ctorExists, TypeDecl.ctor, T_d]) (by simp) (fieldTypes_T ll la) rfl ?_
  intro k hk
  match k, hk with
  | 0, _ => exact .refl rfl
  | 1, _ =>
      exact .mutBorrow (α := some ll) (β := some ll) rfl rfl (.refl rfl) (.refl rfl)
        (.mutLoanDeadLeft (α := some lb) rfl rfl (by simp) lb_dead_kill_bt (.refl rfl))

/-- In `Γ ∪ {'b ≤ 'a}`, `'b` is only below `'b` and `'a`. -/
theorem le_from_b {a c : Option Lifetime} (h : LftLe Γtb a c) (ha : a = some lb) :
    c = some lb ∨ c = some la := by
  induction h with
  | refl heq => exact Or.inl (heq ▸ ha)
  | assum hc =>
      simp only [Γtb, Finset.mem_singleton, LftConstraint.mk.injEq] at hc
      obtain ⟨-, rfl⟩ := hc
      exact Or.inr rfl
  | trans h₁ h₂ ih₁ ih₂ =>
      rcases ih₁ ha with h | h
      · exact ih₂ h
      · -- from `'a`: no outgoing constraint
        have := LftLe.eq_of_no_outgoing (Γ := Γtb) (α := la) (by simp [LftLive, Γtb])
          (by simp [Γtb, la, lb]) h₂ h
        exact Or.inr this
  | deadLe hd =>
      subst ha
      exact absurd hd (by simp [LftLive, Γtb])

theorem lb_live_kill_l : lb ∈ (Γtb.kill (some ll)).live := by
  simp only [LftCtx.kill, LftCtx.killSet, Finset.mem_filter]
  refine ⟨by simp [Γtb], ?_⟩
  rintro ⟨α, hα, hle⟩
  have : α = ll := by simpa using hα
  subst this
  rcases le_from_b hle rfl with h | h <;> simp [ll, lb, la] at h

theorem loan_not_le_lit {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {κ : Lifetime} (hκ : κ ∈ Γ.live) :
    ¬ Subtype D Δ Γ ∅ (.mutLoan (some κ) u32) u32 := by
  intro h
  have hw : (Value.mutLoan (some κ) u32).WellFormed D Δ := .mutLoan (α := some κ) rfl (.lit rfl)
  have htf := h.toTransFree hD hw
  rcases Subtype.isMoveable_inv_mutLoan (α := some κ) htf (by simp [u32]) with hf | ⟨hd, _⟩
  · exact LftDead.not_live (Forgettable.mutLoan_dead (β := some κ) hD hw hf) hκ
  · rcases hd with hd | hd
    · cases hd
    · exact LftDead.not_live hd hκ

theorem rBad_wf (Δ : TyVarCtx) : rBad.WellFormed DT Δ :=
  .mutBorrow (α := some ll) rfl (.symm (.mutLoan (α := some lb) rfl (.refl rfl))) (.lit rfl)
    (.mutLoan (α := some lb) rfl (.lit rfl))

theorem fieldTypes_T_empty :
    T_d.fieldTypes 0 T_d.emptyLftArgs [] (T_d.emptyExistsArgs 0) =
      [.box (.mutLoan none u32), .mutBorrow none u32 u32] := by
  simp [TypeDecl.fieldTypes, TypeDecl.ctor, TypeDecl.ctorBinders, TypeDecl.ctorExists,
    TypeDecl.emptyLftArgs, TypeDecl.emptyExistsArgs, Constructor.types, Value.substDecl,
    TypeDecl.substLftVar, TypeDecl.lftArg, u32, T_d, ll, lx]
  exact ⟨rfl, rfl⟩

theorem tC_wf (Δ : TyVarCtx) : tC.WellFormed DT Δ := by
  refine .cons (T_d := T_d) (τs := []) (υs := [.box (.mutLoan (some la) u32), rBad]) rfl
    (fun _ h => by simp at h) hasTypeDecl_T (by simp [T_d])
    (by simp [T_d]) (by simp [T_d, TypeDecl.ctor]) ?_ ?_
  · intro k hk hk'
    simp only [fieldTypes_T_empty]
    match k, hk with
    | 0, _ =>
        exact .box rfl rfl (.symm (.mutLoan (α := some la) rfl
          (.symm (.mutLoan (α := none) rfl (.refl rfl)))))
    | 1, _ =>
        have hc : Compat DT u32 (.mutLoan (some lb) u32) :=
          .symm (.mutLoan (α := some lb) rfl (.refl rfl))
        exact .mutBorrow (α := none) (β := some ll) rfl rfl (.refl rfl) hc
  · intro υ hυ
    simp only [tC, List.mem_cons, List.not_mem_nil, or_false] at hυ
    rcases hυ with rfl | rfl
    · exact .box rfl (.mutLoan (α := some la) rfl (.lit rfl))
    · exact rBad_wf Δ

/-- **The content premise fails**: without it, Reorg-Forget-MutableBorrow would accept `bad`. -/
theorem bad_content_fails (hD : DT.WellFormed) (Δ : TyVarCtx) :
    ¬ Forgettable DT Δ Γtb ∅ true tC := by
  intro h
  have hr := Forgettable.cons_inv hD (tC_wf Δ) h 1 (by simp [tC])
  simp only [tC, List.getElem_cons_succ, List.getElem_cons_zero] at hr
  have ⟨hks, _⟩ := Forgettable.mutBorrow_inv (β := some ll) (p := u32)
    (c := .mutLoan (some lb) u32) hD (rBad_wf Δ) hr
  exact loan_not_le_lit hD lb_live_kill_l hks

/-! ## `new`: Reorg-Fold at `s` in the live context, `γ⃗ = ['a]` -/

def sNew : Value :=
  .cons "S" 0 [] [.box (.mutLoan (some la) u32), .mutBorrow (some la) u32 u32,
    .mutBorrow (some la) u32 u32]

theorem new_fold (Δ : TyVarCtx) (Γ : LftCtx) : Fold D Δ Γ [la] sNew tS := by
  refine .consAdt (T_d := S_d) (n := 0) (αs' := []) (τs := []) (τs' := [])
    (υs := [.box (.mutLoan (some la) u32), .mutBorrow (some la) u32 u32,
      .mutBorrow (some la) u32 u32])
    rfl rfl hasTypeDecl_S (by simp [S_d]) rfl rfl (fun _ hj => by simp at hj)
    (by simp [TypeDecl.ctorExists, TypeDecl.ctor, S_d]) (by simp) (fieldTypes_S la) rfl ?_
  intro k hk
  match k, hk with
  | 0, _ => exact .refl rfl
  | 1, _ => exact .refl rfl
  | 2, _ => exact .refl rfl

/-! ## `poll`: Reorg-Fold at `*f` (through the live `&'f mut`), in the live context

`enum Fut { ∃x: Running(mut_loan x u32, &x mut u32), Idle(u32) }`; after an ended reborrow `r`
of `*(*f).1`, the field is `&g mut (u32 | mut_loan ∅ u32)`. -/

def Fut_d : TypeDecl where
  name := "Fut"
  lifetimes := []
  typeVars := []
  constructors :=
    [{ name := some "Running", «exists» := [lx],
       fields := [{ name := none, type := .mutLoan (some (LftVar.free lx)) u32 },
                  { name := none, type := .mutBorrow (some (LftVar.free lx)) u32 u32 }] },
     { name := some "Idle", «exists» := [], fields := [{ name := none, type := u32 }] }]
  move := none
  copy := none
  forget := []
  call := []
  lifetimeConstraints := ∅

def DF : DeclCtx := ⟨[Fut_d], []⟩

theorem hasTypeDecl_Fut : DF.HasTypeDecl "Fut" Fut_d := by
  simp [DeclCtx.HasTypeDecl, DF, Fut_d]

def lg : Lifetime := ⟨"g"⟩

theorem fieldTypes_Fut (γ : Lifetime) :
    Fut_d.fieldTypes 0 [] [] [some γ] = [.mutLoan (some γ) u32, .mutBorrow (some γ) u32 u32] := by
  simp [TypeDecl.fieldTypes, TypeDecl.ctor, TypeDecl.ctorBinders, TypeDecl.ctorExists,
    Constructor.types, Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg, u32, Fut_d]

def running : Value :=
  .cons "Fut" 0 [] [.mutLoan (some lg) u32, .mutBorrow (some lg) u32 (.mutLoan none u32)]

theorem poll_fold (Δ : TyVarCtx) (Γ : LftCtx) :
    Fold DF Δ Γ [lg] running (.adt "Fut" [] []) := by
  refine .consAdt (T_d := Fut_d) (n := 0) (αs' := []) (τs := []) (τs' := [])
    (υs := [.mutLoan (some lg) u32, .mutBorrow (some lg) u32 (.mutLoan none u32)])
    rfl rfl hasTypeDecl_Fut (by simp [Fut_d]) rfl rfl (fun _ hj => by simp at hj)
    (by simp [TypeDecl.ctorExists, TypeDecl.ctor, Fut_d]) (by simp) (fieldTypes_Fut lg) rfl ?_
  intro k hk
  match k, hk with
  | 0, _ => exact .refl rfl
  | 1, _ =>
      exact .mutBorrow (α := some lg) (β := some lg) rfl rfl (.refl rfl) (.refl rfl)
        (.mutLoanDeadLeft (α := none) rfl rfl (by simp) .empty (.refl rfl))

/-! ## G5-K0 is still accepted by BC: Reorg-Forget-MutableBorrow of `x_r`, fold on its own spine

`x_r : &'r mut (S | S::C{ Box<mut_loan e u32>, &e mut (u32 | mut_loan 'r u32), &e mut u32 })`:
the current holds the loan of `'r` itself, so ending `'r` later forms a cycle. The fold is valid
in `kill(Γ, 'r)` (the kill-step context), not in `Γ`. -/

def lr : Lifetime := ⟨"r"⟩
def le : Lifetime := ⟨"e"⟩

/-- `S::C{ Box<mut_loan e u32>, &e mut (u32 | mut_loan r u32), &e mut u32 }`: `s1` holds the loan
    of the forgotten borrow `r` itself (as in `reborrow` with `'b := 'r`). -/
def sK0 : Value :=
  .cons "S" 0 [] [.box (.mutLoan (some le) u32), .mutBorrow (some le) u32 (.mutLoan (some lr) u32),
    .mutBorrow (some le) u32 u32]

def Γk0 : LftCtx where
  live := {lr, le}
  frozen := ∅
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

theorem lr_dead_kill : LftDead (Γk0.kill (some lr)) (some lr) := by
  refine .mem ?_
  simp only [LftCtx.kill, LftCtx.killSet, Finset.mem_filter, not_and, not_not]
  intro _
  exact ⟨lr, by simp, .refl rfl⟩

theorem k0_fold (Δ : TyVarCtx) : Fold D Δ (Γk0.kill (some lr)) [le] sK0 tS := by
  refine .consAdt (T_d := S_d) (n := 0) (αs' := []) (τs := []) (τs' := [])
    (υs := [.box (.mutLoan (some le) u32), .mutBorrow (some le) u32 (.mutLoan (some lr) u32),
      .mutBorrow (some le) u32 u32])
    rfl rfl hasTypeDecl_S (by simp [S_d]) rfl rfl (fun _ hj => by simp at hj)
    (by simp [TypeDecl.ctorExists, TypeDecl.ctor, S_d]) (by simp) (fieldTypes_S le) rfl ?_
  intro k hk
  match k, hk with
  | 0, _ => exact .refl rfl
  | 1, _ =>
      exact .mutBorrow (α := some le) (β := some le) rfl rfl (.refl rfl) (.refl rfl)
        (.mutLoanDeadLeft (α := some lr) rfl rfl (by simp) lr_dead_kill (.refl rfl))
  | 2, _ => exact .refl rfl

#print axioms reborrow_fold
#print axioms reborrow_content
#print axioms bad_fold
#print axioms bad_content_fails
#print axioms new_fold
#print axioms poll_fold
#print axioms k0_fold

end BorrowCheck.BC.Tests.PlaceReorg

end
