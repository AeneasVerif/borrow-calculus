module

public import BorrowCheck.BC.Proofs.ExtSubtypingCut

@[expose] public section

/-! Scratch (never imported, never committed): the restricted reflection lemma of
`reports/p19-restate.md`, core case.

`T` is a structure whose field `k0` is declared `Box<T⟨params⟩>` (a uniform recursive
occurrence, free of the constructor's existentials). Following the self-loan path
`[field k0, *]`, every type reachable from a folded `T⟨α⃗, τ⃗⟩` contains a folded copy of `T`
at some depth. `Deep.persist`: no extended subtyping step (any hide or reveal set, any mode)
destroys that copy; it can only replace the region by `⊥`. The arguments of the copy satisfy
a predicate `C` closed under ExtSubtype-Adt steps (in the design, `C` is "`τ_f` is a plain
subtype of `T⟨α⃗, τ⃗⟩`"; ExtSubtype-Adt has sealed premises, so this closure is plain).
`Deep.endable` is the consumer side: BC's endability of the region reaches the copy.

The counterexample `R⟨λ, Q⟩` of `p19-refute-validation.md` has no such path (`R` has no field
mentioning `R`), so it does not satisfy `Deep`. -/

namespace BorrowCheck.BC.Selfref19Restate

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- Along the self path, `v` reaches a folded copy of `T` whose arguments satisfy `C`,
    or `⊥`. Loan wrappers are transparent (`Value.stripLoans`). -/
inductive Deep (T : String) (k0 na : Nat) (C : List (Option LftVar) → List Value → Prop) :
    Value → Prop where
  | leaf : ∀ {v : Value} {as : List (Option LftVar)} {ts : List Value},
      v.stripLoans = .adt T as ts → ts.length = na → C as ts → Deep T k0 na C v
  | bot : ∀ {v τ : Value}, v.stripLoans = .bot τ → Deep T k0 na C v
  | box : ∀ {v w : Value}, v.stripLoans = .box w → Deep T k0 na C w → Deep T k0 na C v
  | cons : ∀ {v w : Value} {ts υs : List Value},
      v.stripLoans = .cons T 0 ts υs → ts.length = na → υs[k0]? = some w →
      Deep T k0 na C w → Deep T k0 na C v

/-- The possible heads of a `Deep` value below its loan wrappers. -/
def Shape (T : String) (x : Value) : Prop :=
  (∃ as ts, x = .adt T as ts) ∨ (∃ τ, x = .bot τ) ∨ (∃ w, x = .box w) ∨
    ∃ ts υs, x = .cons T 0 ts υs

variable {T : String} {k0 na : Nat} {C : List (Option LftVar) → List Value → Prop}

theorem Deep.shape {v : Value} (h : Deep T k0 na C v) : Shape T v.stripLoans := by
  cases h with
  | leaf he _ _ => exact Or.inl ⟨_, _, he⟩
  | bot he => exact Or.inr (Or.inl ⟨_, he⟩)
  | box he _ => exact Or.inr (Or.inr (Or.inl ⟨_, he⟩))
  | cons he _ _ _ => exact Or.inr (Or.inr (Or.inr ⟨_, _, he⟩))

theorem Deep.of_strip {v w : Value} (he : v.stripLoans = w.stripLoans)
    (h : Deep T k0 na C w) : Deep T k0 na C v := by
  cases h with
  | leaf h hl hc => exact .leaf (he.trans h) hl hc
  | bot h => exact .bot (he.trans h)
  | box h hd => exact .box (he.trans h) hd
  | cons h hl hk hd => exact .cons (he.trans h) hl hk hd

theorem Deep.of_strip' {v w : Value} (h : Deep T k0 na C w)
    (he : v.stripLoans = w.stripLoans) : Deep T k0 na C v :=
  Deep.of_strip he h

/-- A `Deep` folded header: its arguments satisfy `C`. -/
theorem Deep.adt_inv {v : Value} {T' : String} {as : List (Option LftVar)}
    {ts : List Value} (h : Deep T k0 na C v) (he : v.stripLoans = .adt T' as ts) :
    T' = T ∧ ts.length = na ∧ C as ts := by
  cases h with
  | leaf h hl hc =>
      rw [he] at h
      simp only [Value.adt.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, hl, hc⟩
  | bot h => rw [he] at h; cases h
  | box h _ => rw [he] at h; cases h
  | cons h _ _ _ => rw [he] at h; cases h

/-- A `Deep` box: its content is `Deep`. -/
theorem Deep.box_inv {v w : Value} (h : Deep T k0 na C v) (he : v.stripLoans = .box w) :
    Deep T k0 na C w := by
  cases h with
  | leaf h _ _ => rw [he] at h; cases h
  | bot h => rw [he] at h; cases h
  | box h hd =>
      rw [he] at h
      cases h
      exact hd
  | cons h _ _ _ => rw [he] at h; cases h

/-- A `Deep` constructor application: it is a `T` application at constructor `0`, and its
    field `k0` is `Deep`. -/
theorem Deep.cons_inv {v : Value} {T' : String} {n : Nat} {ts υs : List Value}
    (h : Deep T k0 na C v) (he : v.stripLoans = .cons T' n ts υs) :
    T' = T ∧ n = 0 ∧ ts.length = na ∧ ∃ w, υs[k0]? = some w ∧ Deep T k0 na C w := by
  cases h with
  | leaf h _ _ => rw [he] at h; cases h
  | bot h => rw [he] at h; cases h
  | box h _ => rw [he] at h; cases h
  | cons h hl hk hd =>
      rw [he] at h
      simp only [Value.cons.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl, hl, _, hk, hd⟩

/-- Close a case whose left side is not of a `Deep` shape. -/
local macro "deep_vacuous" hd:term : tactic =>
  `(tactic| exact absurd (Deep.shape $hd) (by simp [Shape, Value.stripLoans]))

mutual

/-- **Copy persistence (restricted reflection, shape part).** For a structure `T` whose
    field `k0` is `Box<T⟨params⟩>`, an extended subtyping step keeps a folded copy of `T`
    along the self path, with arguments still satisfying `C`, or produces `⊥` there. -/
theorem Deep.persist
    (hself : ∀ T_d, D.HasTypeDecl T T_d → ∀ αs τs γs τf, αs.length = T_d.lifetimes.length →
      τs.length = na → γs.length = (T_d.ctorExists 0).length → T_d.fieldTypes 0 αs τs γs = τf →
      τf[k0]? = some (.box (.adt T (αs.map LftVar.ofOpt) τs)))
    (hC : ∀ {Γ : ExtLftCtx} {Α : LftSet} {m : SubtypeMode} {as as' : List (Option LftVar)}
      {ts ts' : List Value}, C as ts →
      ExtSubtype D Δ Γ Α m (.adt T as ts) (.adt T as' ts') → C as' ts')
    {Γ : ExtLftCtx} {Α : LftSet} {m : SubtypeMode} {v w : Value}
    (h : ExtSubtype D Δ Γ Α m v w) : Deep T k0 na C v → Deep T k0 na C w := by
  intro hd
  match h, hd with
  | .refl h₀ h₁ _, hd =>
      subst h₀ h₁
      exact hd
  | .literalValue h₀ _, hd =>
      subst h₀
      deep_vacuous hd
  | .transRule h₀ h₁, hd =>
      have ih0 := Deep.persist hself hC h₁
      have ih1 := Deep.persist hself hC h₀
      exact ih0 (ih1 hd)
  | .mutBorrow h₀ _ _ _ _ _, hd =>
      subst h₀
      deep_vacuous hd
  | .shrBorrow h₀ _ _ _ _, hd =>
      subst h₀
      deep_vacuous hd
  | .mutLoan h₀ h₁ _ _ hs, hd =>
      have ih0 := Deep.persist hself hC hs
      subst h₀ h₁
      exact Deep.of_strip' (ih0 (Deep.of_strip' hd rfl)) rfl
  | .resBorrow h₀ _ _ _ _ _ _, hd =>
      subst h₀
      deep_vacuous hd
  | .resBorrowActivate h₀ _ _ _ _, hd =>
      subst h₀
      deep_vacuous hd
  | .resBorrowRight h₀ _ _, hd =>
      subst h₀
      deep_vacuous hd
  | .resLoan h₀ h₁ _ _ _ _ _ hf, hd =>
      have ih0 := Deep.persist hself hC hf
      subst h₀ h₁
      exact Deep.of_strip' (ih0 (Deep.of_strip' hd rfl)) rfl
  | .resLoanActivate h₀ h₁ _ _ _ _ _ _ hf, hd =>
      have ih0 := Deep.persist hself hC hf
      subst h₀ h₁
      exact Deep.of_strip' (ih0 (Deep.of_strip' hd rfl)) rfl
  | .resLoanDeadRight h₀ h₁ _ _ _ _ _ _ _, hd =>
      subst h₀ h₁
      exact Deep.of_strip' hd rfl
  | .shrLoan h₀ h₁ _ _ hs, hd =>
      have ih0 := Deep.persist hself hC hs
      subst h₀ h₁
      exact Deep.of_strip' (ih0 (Deep.of_strip' hd rfl)) rfl
  | .shrLoanSubsumed h₀ h₁ _ _ _ _ hs, hd =>
      have ih0 := Deep.persist hself hC hs
      subst h₀ h₁
      exact ih0 (Deep.of_strip' hd rfl)
  | .box h₀ h₁ hs, hd =>
      have ih0 := Deep.persist hself hC hs
      subst h₀ h₁
      exact .box rfl (ih0 (Deep.box_inv hd rfl))
  | .bot _ h₁ _ _ _, hd =>
      subst h₁
      exact .bot rfl
  | .mutLoanDeadLeft h₀ h₁ _ _ hs, hd =>
      have ih0 := Deep.persist hself hC hs
      subst h₀ h₁
      exact ih0 (Deep.of_strip' hd rfl)
  | .shrLoanDeadLeft h₀ h₁ _ _ hs, hd =>
      have ih0 := Deep.persist hself hC hs
      subst h₀ h₁
      exact ih0 (Deep.of_strip' hd rfl)
  | .mutLoanRight h₀ h₁ _ _ hs _, hd =>
      have ih0 := Deep.persist hself hC hs
      subst h₀ h₁
      exact Deep.of_strip' (ih0 hd) rfl
  | .mutLoanSame h₀ h₁ _ hs, hd =>
      have ih0 := Deep.persist hself hC hs
      subst h₀ h₁
      exact Deep.of_strip' (ih0 hd) rfl
  | .shrLoanRight h₀ h₁ _ hs, hd =>
      have ih0 := Deep.persist hself hC hs
      subst h₀ h₁
      exact Deep.of_strip' (ih0 hd) rfl
  | .tuple h₀ _ _ _ _ _, hd =>
      subst h₀
      deep_vacuous hd
  | .adt h₀ h₁ _ _ hlenτ _ _ _ _, hd =>
      subst h₀ h₁
      obtain ⟨rfl, hl, hc⟩ := Deep.adt_inv hd rfl
      exact .leaf rfl (hlenτ.symm.trans hl) (hC hc h)
  | .cons h₀ h₁ hlenτ _ hlenυ _ hlenΓ hall, hd =>
      have ihall := fun k hk => Deep.persist hself hC (hall k hk)
      subst h₀ h₁
      obtain ⟨rfl, rfl, hl, w₀, hk, hw₀⟩ := Deep.cons_inv hd rfl
      obtain ⟨hk0, rfl⟩ := List.getElem?_eq_some_iff.mp hk
      have hk0' : k0 < _ := hlenυ ▸ hk0
      exact .cons rfl (hlenτ.symm.trans hl) (List.getElem?_eq_getElem hk0')
        (ihall k0 hk0 hw₀)
  | .consAdt h₀ h₁ hT_d hlenα hlenτ _ _ hlenγ _ _ _ _ hτf hlenυ _ hlenΓ hall, hd =>
      have ihall := fun k hk hk' => Deep.persist hself hC (hall k hk hk')
      subst h₀ h₁
      obtain ⟨rfl, rfl, hl, w₀, hk, hw₀⟩ := Deep.cons_inv hd rfl
      obtain ⟨hk0, rfl⟩ := List.getElem?_eq_some_iff.mp hk
      have hγ : (List.map some _).length = _ := (List.length_map _).trans hlenγ
      have hfield := hself _ hT_d _ _ _ _ hlenα (hlenτ.symm.trans hl) hγ hτf
      obtain ⟨hk0f, hfe⟩ := List.getElem?_eq_some_iff.mp hfield
      have hbox := ihall k0 hk0 hk0f hw₀
      rw [hfe] at hbox
      obtain ⟨-, hl', hc'⟩ := Deep.adt_inv (Deep.box_inv hbox rfl) rfl
      exact .leaf rfl hl' hc'
  | .adtStruct h₀ h₁ hT_d hlenα _ hlenτ _ hlenγ _ _ _ _ hτf hlenυ _ hlenΓ hall, hd =>
      have ihall := fun k hk hk' => Deep.persist hself hC (hall k hk hk')
      subst h₀ h₁
      obtain ⟨rfl, hla, hc⟩ := Deep.adt_inv hd rfl
      have hγ : (List.map some _).length = _ := (List.length_map _).trans hlenγ
      have hfield := hself _ hT_d _ _ _ _ hlenα hla hγ hτf
      obtain ⟨hk0f, hfe⟩ := List.getElem?_eq_some_iff.mp hfield
      have hl := congrArg List.length hτf
      simp only [TypeDecl.fieldTypes, Constructor.types, List.length_map] at hl
      have hk0 := hk0f
      rw [← hl, ← hlenυ] at hk0
      refine .cons rfl (hlenτ.symm.trans hla) (List.getElem?_eq_getElem hk0) (ihall k0 hk0 hk0f ?_)
      rw [hfe]
      exact .box rfl (.leaf rfl hla hc)
  | .fnPtr _ _ _ _ hv₀ _ _ _ _ _ _ _ _ _ _ _ _ _, hd =>
      obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₀
      deep_vacuous hd
  | .symbolicElim h₀ _ _, hd =>
      subst h₀
      deep_vacuous hd
  | .symbolicSubtype h₀ _ _ _, hd =>
      subst h₀
      deep_vacuous hd
  | .ifThenElse h₀ _ _ _, hd =>
      subst h₀
      deep_vacuous hd
  | .sharedShrLoanLeft _ h₀ h₁ hs, hd =>
      have ih0 := Deep.persist hself hC hs
      subst h₀ h₁
      exact ih0 (Deep.of_strip' hd rfl)
  | .sharedBot _ _ h₁ _, hd =>
      subst h₁
      exact .bot rfl
  | .sharedMutLoanRight _ h₀ h₁ _ hs, hd =>
      have ih0 := Deep.persist hself hC hs
      subst h₀ h₁
      exact Deep.of_strip' (ih0 hd) rfl
  | .sharedResLoan _ h₀ h₁ _ _ _ _ _ hf, hd =>
      have ih0 := Deep.persist hself hC hf
      subst h₀ h₁
      exact Deep.of_strip' (ih0 (Deep.of_strip' hd rfl)) rfl
  | .sharedResLoanActivate _ h₀ h₁ _ _ _ _, hd =>
      subst h₀ h₁
      exact Deep.of_strip' hd rfl
termination_by structural h

/-- The variance-indexed judgement of the mutual block carries no obligation. -/
theorem Deep.persistV {Γ : ExtLftCtx} {m : SubtypeMode} {p : Variance} {τ τ' : Value}
    (_ : ExtSubtypeV D Δ Γ m p τ τ') : True := trivial

/-- Extended forgettability carries no obligation. -/
theorem Deep.persistF {Γ : ExtLftCtx} {α : Option Lifetime} {Α : LftSet} {inside : Bool}
    {τ : Value} (_ : ExtForgettable D Δ Γ α Α inside τ) : True := trivial

end

/-! ### The consumer side: BC's endability reaches the copy -/

section Consumer

variable {Γ : LftCtx}

theorem Endable.strip : ∀ {v : Value}, v.Endable D Δ Γ → v.stripLoans.Endable D Δ Γ
  | .mutLoan _ _, h => by
      cases h with
      | mutLoan he hτ =>
          cases he
          simp only [Value.stripLoans]
          exact Endable.strip hτ
      | lit he | var he | shrBorrow he | bot he | fnPtr he | symbolic he => cases he
      | tuple he _ | box he _ | cons he _ | shrLoan he _ => cases he
      | mutBorrow he _ _ | resBorrow he _ _ | ifThenElse he _ _ => cases he
      | resLoan he _ _ _ | adtPending he _ _ _ | adt he _ _ _ => cases he
  | .shrLoan _ _, h => by
      cases h with
      | shrLoan he hτ =>
          cases he
          simp only [Value.stripLoans]
          exact Endable.strip hτ
      | lit he | var he | shrBorrow he | bot he | fnPtr he | symbolic he => cases he
      | tuple he _ | box he _ | cons he _ | mutLoan he _ => cases he
      | mutBorrow he _ _ | resBorrow he _ _ | ifThenElse he _ _ => cases he
      | resLoan he _ _ _ | adtPending he _ _ _ | adt he _ _ _ => cases he
  | .resLoan _ _ _ _ _, h => by
      cases h with
      | resLoan he _ hf _ =>
          cases he
          simp only [Value.stripLoans]
          exact Endable.strip hf
      | lit he | var he | shrBorrow he | bot he | fnPtr he | symbolic he => cases he
      | tuple he _ | box he _ | cons he _ | mutLoan he _ | shrLoan he _ => cases he
      | mutBorrow he _ _ | resBorrow he _ _ | ifThenElse he _ _ => cases he
      | adtPending he _ _ _ | adt he _ _ _ => cases he
  | .lit _, h => h
  | .var _, h => h
  | .tuple _, h => h
  | .mutBorrow _ _ _, h => h
  | .shrBorrow _ _, h => h
  | .resBorrow _ _ _ _, h => h
  | .box _, h => h
  | .bot _, h => h
  | .fnPtr _ _ _ _, h => h
  | .adt _ _ _, h => h
  | .cons _ _ _ _, h => h
  | .symbolic _ _, h => h
  | .ifThenElse _ _ _, h => h

/-- **Consumer.** BC's endability of a region whose self path is `Deep` reaches the folded
    copy: the copy is endable (so `τ_f`, a plain subtype of it in the design, has an endable
    source), or the path meets `⊥` (the forgettable fallback). -/
theorem Deep.endable {v : Value} (hd : Deep T k0 na C v) (he : v.Endable D Δ Γ) :
    (∃ as ts, C as ts ∧ (Value.adt T as ts).Endable D Δ Γ) ∨
      ∃ w τ : Value, w.stripLoans = .bot τ := by
  induction hd with
  | leaf hs _ hc =>
      have h' := Endable.strip he
      rw [hs] at h'
      exact Or.inl ⟨_, _, hc, h'⟩
  | bot hs => exact Or.inr ⟨_, _, hs⟩
  | box hs _ ih =>
      have h' := Endable.strip he
      rw [hs] at h'
      cases h' with
      | box heq hw =>
          cases heq
          exact ih hw
      | lit he | var he | shrBorrow he | bot he | fnPtr he | symbolic he => cases he
      | tuple he _ | cons he _ | mutLoan he _ | shrLoan he _ => cases he
      | mutBorrow he _ _ | resBorrow he _ _ | ifThenElse he _ _ => cases he
      | resLoan he _ _ _ | adtPending he _ _ _ | adt he _ _ _ => cases he
  | cons hs _ hk _ ih =>
      have h' := Endable.strip he
      rw [hs] at h'
      cases h' with
      | cons heq hall =>
          cases heq
          obtain ⟨hk0, rfl⟩ := List.getElem?_eq_some_iff.mp hk
          exact ih (hall _ hk0)
      | lit he | var he | shrBorrow he | bot he | fnPtr he | symbolic he => cases he
      | tuple he _ | box he _ | mutLoan he _ | shrLoan he _ => cases he
      | mutBorrow he _ _ | resBorrow he _ _ | ifThenElse he _ _ => cases he
      | resLoan he _ _ _ | adtPending he _ _ _ | adt he _ _ _ => cases he

end Consumer

/-! ### A declaration satisfying the hypothesis

`T⟨X⟩ := T { self : Box⟨T⟨X⟩⟩, r : X }`, the generic container of `p19-validation.md` (G5),
with the self loan below `self`. Its field `0` reproduces the folded header verbatim. -/

section Instance

def Td : TypeDecl where
  name := "T"
  lifetimes := []
  typeVars := [⟨"X", .covariant⟩]
  constructors :=
    [{ name := none, «exists» := [],
       fields := [{ name := none, type := .box (.adt "T" [] [.var "X"]) },
                  { name := none, type := .var "X" }] }]
  move := none
  copy := none
  forget := [true]
  call := [false]
  lifetimeConstraints := ∅

theorem fieldTypes_Td (P : Value) :
    Td.fieldTypes 0 [] [P] [] = [.box (.adt "T" [] [P]), P] := by
  simp (config := {decide := true}) [TypeDecl.fieldTypes, TypeDecl.ctor, Td, Constructor.types,
    Value.substDecl, TypeDecl.ctorBinders, TypeDecl.ctorExists, TypeDecl.tyArg,
    List.findIdx?_cons]

def D0 : DeclCtx := ⟨[Td], []⟩

theorem hasTypeDecl_Td_inv {T_d : TypeDecl} (h : D0.HasTypeDecl "T" T_d) : T_d = Td := by
  simp [DeclCtx.HasTypeDecl, D0, Td] at h
  exact h.symm

/-- **Non-vacuity.** The G5 container satisfies the hypothesis `hself` of `Deep.persist`, with
    the self field `0` and the declared arity `1`. -/
theorem hself_Td : ∀ T_d, D0.HasTypeDecl "T" T_d → ∀ αs τs γs τf,
    αs.length = T_d.lifetimes.length → τs.length = 1 →
    γs.length = (T_d.ctorExists 0).length → T_d.fieldTypes 0 αs τs γs = τf →
    τf[0]? = some (.box (.adt "T" (αs.map LftVar.ofOpt) τs)) := by
  intro T_d hT αs τs γs τf hα hτ hγ hf
  have hTd := hasTypeDecl_Td_inv hT
  subst hTd
  have hα0 : αs = [] := List.eq_nil_of_length_eq_zero (by simpa [Td] using hα)
  have hγ0 : γs = [] := List.eq_nil_of_length_eq_zero (by
    simpa [Td, TypeDecl.ctorExists, TypeDecl.ctor] using hγ)
  obtain ⟨P, rfl⟩ : ∃ P, τs = [P] := by
    match τs, hτ with
    | [P], _ => exact ⟨P, rfl⟩
  subst hα0 hγ0 hf
  rw [fieldTypes_Td]
  rfl

/-- The core lemma, instantiated: on the G5 container, every extended subtyping step from a
    folded `T⟨P⟩` keeps a folded copy of `T` (at arity `1`) along the self path, or meets `⊥`. -/
theorem persist_Td {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet} {m : SubtypeMode} {P w : Value}
    (h : ExtSubtype D0 Δ Γ Α m (.adt "T" [] [P]) w) :
    Deep "T" 0 1 (fun _ _ => True) w :=
  Deep.persist hself_Td (fun _ _ => trivial) h (.leaf rfl rfl trivial)

end Instance

/--
info: 'BorrowCheck.BC.Selfref19Restate.Deep.persist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Deep.persist

/--
info: 'BorrowCheck.BC.Selfref19Restate.Deep.endable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Deep.endable

/--
info: 'BorrowCheck.BC.Selfref19Restate.persist_Td' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms persist_Td

end BorrowCheck.BC.Selfref19Restate

end
