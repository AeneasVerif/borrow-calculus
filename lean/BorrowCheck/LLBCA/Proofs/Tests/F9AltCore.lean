module

public import BorrowCheck.LLBCA.Hidden
public import BorrowCheck.BC.ExtSubtyping
public import BorrowCheck.BC.Proofs.ReplaceDeadSubst
public import BorrowCheck.BC.Proofs.LftMapTransport

@[expose] public section

/-! Scratch (never imported, never committed): `reports/f9-alternatives.md`.

1. `fieldTypes_getElem?_existsFree` (core lemma of candidate G): the instantiated type of a
   field whose declared type mentions no existential of its constructor (other than names
   shadowed by a lifetime parameter) does not depend on the instantiation `γ⃗`.
2. F9, mechanized on the declarations of `p19-restate.md`, Checkpoint 19:
   `E⟨X⟩ ::= ∃γ. E { f : Box<T⟨X⟩> }`, `T⟨X⟩ ::= T { self : Box<E::C_0⟨X⟩{Box<T⟨X⟩>}>, r : X }`.
   - `f9_fold`: the hide of the explicit `E` inside the ghost is an ExtSubtype derivation;
   - `f9_read_before`: `uread^1` of the old ghost along `Π = [.(0,0), *, .(0,0), *]` is `T⟨P⟩`;
   - `f9_read_after_empty`: `uread^1` of the folded ghost along `Π` is empty (current `uread`);
   - `f9_G_read`: reading `E⟨P⟩`'s field at any instantiation gives `Box<T⟨P⟩>`.
3. `f9lam_fold`: F9-λ's local hide step (the existential binds the lifetime of the copy). -/

namespace BorrowCheck.BC.Tests.F9AltCore

open BorrowCheck BorrowCheck.BC

/-! ### Core lemma of candidate G -/

private theorem lftArg_ctorBinders_existsFree {T_d : TypeDecl} {n : Nat} {x : Lifetime}
    (hx : x ∉ T_d.ctorExists n ∨ ∃ b ∈ T_d.lifetimes, b.name = x)
    (αs : List (Option Lifetime)) (γs γs' : List (Option Lifetime)) :
    (T_d.ctorBinders n).lftArg
        ((T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs).map LftVar.ofOpt) x =
      (T_d.ctorBinders n).lftArg
        ((T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs').map LftVar.ofOpt) x := by
  simp only [TypeDecl.lftArg, TypeDecl.ctorBinders, List.findIdx?_append]
  cases hL : T_d.lifetimes.findIdx? (fun b => decide (b.name = x)) with
  | some i =>
      have hi : i < T_d.lifetimes.length := (List.findIdx?_eq_some_iff_getElem.mp hL).1
      have hi' : i < (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none)).length := by
        simpa using hi
      simp only [Option.some_or, List.map_append]
      rw [List.getElem?_append_left (by simpa using hi),
        List.getElem?_append_left (by simpa using hi)]
  | none =>
      have hM : ∀ γ ∈ T_d.ctorExists n, γ ≠ x := by
        rintro γ hγ rfl
        rcases hx with hx | ⟨b', hb', hname⟩
        · exact hx hγ
        · rw [List.findIdx?_eq_none_iff] at hL
          have := hL b' hb'
          simp [hname] at this
      have hM' : List.findIdx? (fun b : LftBinder => decide (b.name = x))
          ((T_d.ctor n).exists.map
            fun γ => ({ name := γ, variance := Variance.invariant } : LftBinder)) = none := by
        rw [List.findIdx?_eq_none_iff]
        intro b hb
        obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hb
        simpa using hM γ hγ
      rw [show T_d.ctorExists n = (T_d.ctor n).exists from rfl, hM']
      rfl

/-- **Core lemma of candidate G.** A field whose declared type mentions no existential lifetime
    of its constructor (up to names shadowed by a lifetime parameter) has the same
    instantiated type at every instantiation `γ⃗` of the existentials. -/
theorem fieldTypes_getElem?_existsFree {T_d : TypeDecl} {n k : Nat} {f : Value}
    (hf : (T_d.ctor n).types[k]? = some f) (hne : f.noEmptyLifetime)
    (hfree : ∀ x ∈ f.allLifetimes, x ∉ T_d.ctorExists n ∨ ∃ b ∈ T_d.lifetimes, b.name = x)
    (αs : List (Option Lifetime)) (τs : List Value) (γs γs' : List (Option Lifetime)) :
    (T_d.fieldTypes n αs τs γs)[k]? = (T_d.fieldTypes n αs τs γs')[k]? := by
  simp only [TypeDecl.fieldTypes, List.getElem?_map, hf, Option.map_some]
  congr 1
  have h := Value.substDecl_mapOpt (T_d := T_d.ctorBinders n) (T₁ := T_d.ctorBinders n)
    (fun a => a) f hne (S := f.allLifetimes) subset_rfl
    (αs := (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs).map LftVar.ofOpt)
    (αs₁ := (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs').map LftVar.ofOpt)
    (τs := τs) (τs₁ := τs)
    (fun x hx => by
      rw [LftVar.mapFree_id]
      exact lftArg_ctorBinders_existsFree (hfree x hx) αs γs γs')
    (fun a => Value.mapOptLifetimes_id _)
  rwa [Value.mapOptLifetimes_id] at h

/-! ### F9 on concrete declarations -/

/-- The type `T⟨P⟩`. -/
def TP : Value := .adt "T" [] [.var "P"]

/-- `E⟨X⟩ ::= ∃γ. E { f : Box<T⟨X⟩> }`. -/
def E_d : TypeDecl where
  name := "E"
  lifetimes := []
  typeVars := [⟨"X", .covariant⟩]
  constructors :=
    [{ name := none, «exists» := [⟨"g"⟩],
       fields := [{ name := none, type := .box (.adt "T" [] [.var "X"]) }] }]
  move := none
  copy := none
  forget := [true]
  call := [false]
  lifetimeConstraints := ∅

/-- `T⟨X⟩ ::= T { self : Box<E::C_0⟨X⟩{Box<T⟨X⟩>}>, r : X }`. -/
def T_d : TypeDecl where
  name := "T"
  lifetimes := []
  typeVars := [⟨"X", .covariant⟩]
  constructors :=
    [{ name := none, «exists» := [],
       fields := [{ name := none,
                    type := .box (.cons "E" 0 [.var "X"] [.box (.adt "T" [] [.var "X"])]) },
                  { name := none, type := .var "X" }] }]
  move := none
  copy := none
  forget := [true]
  call := [false]
  lifetimeConstraints := ∅

def D : DeclCtx := ⟨[E_d, T_d], []⟩

theorem hasTypeDecl_E : D.HasTypeDecl "E" E_d := by
  simp [DeclCtx.HasTypeDecl, D, E_d]

theorem hasTypeDecl_T : D.HasTypeDecl "T" T_d := by
  simp [DeclCtx.HasTypeDecl, D, E_d, T_d]

/-- The explicit `E` of the ghost: `E::C_0⟨P⟩{Box<T⟨P⟩>}`. -/
def Econs : Value := .cons "E" 0 [.var "P"] [.box TP]

/-- The folded `E⟨P⟩`. -/
def Eadt : Value := .adt "E" [] [.var "P"]

/-- The ghost before the step (`T⟨P⟩` unfolded once): `T::C_0⟨P⟩{Box(E::C_0⟨P⟩{Box T⟨P⟩}), P}`. -/
def ghost₀ : Value := .cons "T" 0 [.var "P"] [.box Econs, .var "P"]

/-- The ghost after F9's fold: `T::C_0⟨P⟩{Box(E⟨P⟩), P}`. -/
def ghost₁ : Value := .cons "T" 0 [.var "P"] [.box Eadt, .var "P"]

theorem fieldTypes_E (γs : List (Option Lifetime)) :
    E_d.fieldTypes 0 [] [.var "P"] γs = [.box TP] := by
  simp [TypeDecl.fieldTypes, TypeDecl.ctor, E_d, Constructor.types, Value.substDecl,
    TypeDecl.tyArg, TP]

/-- F9's fold of the explicit `E` at the hidden `γ` (ExtSubtype-Cons-Adt). -/
theorem fold_E (Δ : TyVarCtx) (Γ : LftCtx) (γ : Lifetime) :
    ExtSubtype D Δ ⟨Γ, {γ}, ∅, ∅⟩ ∅ .regular Econs Eadt := by
  refine .consAdt (T_d := E_d) (n := 0) (αs' := []) (τs := [.var "P"]) (τs' := [.var "P"])
    (υs := [.box TP]) (τf := [.box TP]) (γs := [γ])
    (Γs := [⟨Γ, ∅, ∅, ∅⟩]) rfl rfl hasTypeDecl_E rfl rfl ?_
    (by simp [E_d]) rfl (by simp) (by simp) (fun _ hi => by simp at hi) ?_ (fieldTypes_E _) rfl
    ?_ rfl ?_
  · intro j hj
    match j, hj with
    | 0, _ => exact .refl rfl
  · intro j hj
    match j, hj with
    | 0, _ => simp [ExtLftCtx.NoForbidden, Value.lifetimes]
  · refine ⟨fun k => ?_, ?_, ?_, ?_, ?_⟩
    · match k with
      | ⟨0, _⟩ => rfl
    · simp [ExtLftCtx.withHide]
    · simp [ExtLftCtx.withHide]
    · intro k j hkj
      match k, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hkj
    · intro k
      simp [ExtLftCtx.withHide, ExtLftCtx.exists]
  · intro k hk _
    match k, hk with
    | 0, _ => exact .refl rfl rfl (by simp [ExtLftCtx.NoForbidden, ExtLftCtx.forbidden,
        ExtLftCtx.exists, TP, Value.lifetimes])

/-- **F9's ghost step is derivable**: inside the explicit `T`, under `Box`, the explicit `E`
    is folded at the hidden `γ`; the field `r : P` is unchanged. -/
theorem f9_fold (Δ : TyVarCtx) (Γ : LftCtx) (γ : Lifetime) :
    ExtSubtype D Δ ⟨Γ, {γ}, ∅, ∅⟩ ∅ .regular ghost₀ ghost₁ := by
  refine .cons (Γs := [⟨Γ, {γ}, ∅, ∅⟩, ⟨Γ, ∅, ∅, {γ}⟩]) rfl rfl rfl ?_ rfl ?_ rfl ?_
  · intro j hj
    match j, hj with
    | 0, _ => exact .refl rfl
  · refine ⟨fun k => ?_, ?_, ?_, ?_, ?_⟩
    · match k with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    · intro x hx
      simp at hx
      simpa using hx
    · intro x hx
      simp at hx
    · intro k j hkj
      match k, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hkj
      | ⟨0, _⟩, ⟨1, _⟩ => simp [ExtLftCtx.exists]
      | ⟨1, _⟩, ⟨0, _⟩ => simp [ExtLftCtx.exists]
      | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hkj
    · intro k
      match k with
      | ⟨0, _⟩ => simp [ExtLftCtx.exists]
      | ⟨1, _⟩ => simp [ExtLftCtx.exists]
  · intro k hk
    match k, hk with
    | 0, _ => exact .box rfl rfl (fold_E Δ Γ γ)
    | 1, _ => exact .refl rfl rfl (by simp [ExtLftCtx.NoForbidden, Value.lifetimes])

/-- The cover path of F9: `Π = [.(0,0), *, .(0,0), *]`. -/
def Pi9 : List LLBCA.SelfCover.UProj := [.ctorField 0 0, .deref, .ctorField 0 0, .deref]

/-- Before the step, `uread^1(ghost₀, Π) ∋ T⟨P⟩` (a copy of `τ_f = T⟨P⟩`). -/
theorem f9_read_before : LLBCA.SelfCover.UReadIter D ghost₀ Pi9 1 TP := by
  unfold ghost₀ Econs Pi9
  exact .succ (.zero rfl)
    (.cons rfl rfl rfl (.box rfl rfl (.cons rfl rfl rfl (.box rfl rfl (.nil rfl)))))

/-- The current `uread` reads nothing through the folded existential header `E⟨P⟩`. -/
theorem uread_Eadt_empty {n k : Nat} {Pi : List LLBCA.SelfCover.UProj} {τ : Value} :
    ¬ LLBCA.SelfCover.URead D Eadt (.ctorField n k :: Pi) τ := by
  intro h
  cases h with
  | mutLoan h₁ _ _ => simp [Eadt] at h₁
  | shrLoan h₁ _ _ => simp [Eadt] at h₁
  | resLoan h₁ _ _ => simp [Eadt] at h₁
  | box h₁ _ _ => simp [Eadt] at h₁
  | mutBorrow h₁ _ _ => simp [Eadt] at h₁
  | resBorrow h₁ _ _ => simp [Eadt] at h₁
  | tuple h₁ _ _ _ => simp [Eadt] at h₁
  | cons h₁ _ _ _ => simp [Eadt] at h₁
  | adt h₁ h₂ hd hex hf _ =>
      simp only [Eadt, Value.adt.injEq] at h₁
      obtain ⟨rfl, -, -⟩ := h₁
      simp only [List.cons.injEq, LLBCA.SelfCover.UProj.ctorField.injEq] at h₂
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h₂
      have : _ = some E_d := hasTypeDecl_E
      rw [DeclCtx.HasTypeDecl, this] at hd
      cases hd
      cases n with
      | zero => simp [TypeDecl.ctorExists, TypeDecl.ctor, E_d] at hex
      | succ n =>
          simp [TypeDecl.fieldTypes, TypeDecl.ctor, E_d, Constructor.types] at hf

/-- **After F9's fold, `uread^1(ghost₁, Π) = ∅`**: the deep clause of `covers` fails at depth 1
    (and, by the same argument, at every depth: every read of `Π^k` crosses `E⟨P⟩`). -/
theorem f9_read_after_empty {τ : Value} : ¬ LLBCA.SelfCover.UReadIter D ghost₁ Pi9 1 τ := by
  intro h
  cases h with
  | succ h₀ h₁ =>
      cases h₀ with
      | zero h₀ =>
          subst h₀
          cases h₁ with
          | mutLoan h₁ _ _ => simp [ghost₁] at h₁
          | shrLoan h₁ _ _ => simp [ghost₁] at h₁
          | resLoan h₁ _ _ => simp [ghost₁] at h₁
          | box h₁ _ _ => simp [ghost₁] at h₁
          | mutBorrow h₁ _ _ => simp [ghost₁] at h₁
          | resBorrow h₁ _ _ => simp [ghost₁] at h₁
          | tuple h₁ _ _ _ => simp [ghost₁] at h₁
          | adt h₁ _ _ _ _ _ => simp [ghost₁] at h₁
          | cons h₁ h₂ hk hr =>
              simp only [ghost₁, Value.cons.injEq] at h₁
              obtain ⟨rfl, rfl, rfl, rfl⟩ := h₁
              simp only [Pi9, List.cons.injEq, LLBCA.SelfCover.UProj.ctorField.injEq] at h₂
              obtain ⟨⟨-, rfl⟩, rfl⟩ := h₂
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
              subst hk
              cases hr with
              | mutLoan h₁ _ _ => simp at h₁
              | shrLoan h₁ _ _ => simp at h₁
              | resLoan h₁ _ _ => simp at h₁
              | mutBorrow h₁ _ _ => simp at h₁
              | resBorrow h₁ _ _ => simp at h₁
              | tuple h₁ _ _ _ => simp at h₁
              | cons h₁ _ _ _ => simp at h₁
              | adt h₁ _ _ _ _ _ => simp at h₁
              | box h₁ h₂ hr =>
                  simp only [Value.box.injEq] at h₁
                  subst h₁
                  simp only [List.cons.injEq] at h₂
                  obtain ⟨-, rfl⟩ := h₂
                  exact uread_Eadt_empty hr

/-- **Candidate G's read** of `E⟨P⟩`'s field `0` does not depend on the instantiation: the
    declared field `Box<T⟨X⟩>` mentions no existential (`fieldTypes_getElem?_existsFree`). -/
theorem f9_G_read (γs γs' : List (Option Lifetime)) :
    (E_d.fieldTypes 0 [] [.var "P"] γs)[0]? = (E_d.fieldTypes 0 [] [.var "P"] γs')[0]? :=
  fieldTypes_getElem?_existsFree (f := .box (.adt "T" [] [.var "X"]))
    (by simp [TypeDecl.ctor, E_d, Constructor.types])
    (by simp [Value.noEmptyLifetime])
    (by simp [Value.allLifetimes]) [] [.var "P"] γs γs'

/-- `#print axioms` check targets. -/
theorem f9_summary (Δ : TyVarCtx) (Γ : LftCtx) (γ : Lifetime) :
    ExtSubtype D Δ ⟨Γ, {γ}, ∅, ∅⟩ ∅ .regular ghost₀ ghost₁ ∧
      LLBCA.SelfCover.UReadIter D ghost₀ Pi9 1 TP ∧
      (∀ τ, ¬ LLBCA.SelfCover.UReadIter D ghost₁ Pi9 1 τ) ∧
      ∀ γs, (E_d.fieldTypes 0 [] [.var "P"] γs)[0]? = some (.box TP) :=
  ⟨f9_fold Δ Γ γ, f9_read_before, fun _ => f9_read_after_empty,
    fun γs => by rw [fieldTypes_E]; rfl⟩

#print axioms f9_summary
#print axioms fieldTypes_getElem?_existsFree

/-! ### F9-λ: the hide binds a lifetime of the recursive copy (local step only)

`E'⟨X⟩ ::= ∃g. E' { f : Box<T'⟨g, X⟩> }`. BC folds the explicit
`E'::C_0⟨P⟩{Box(mut_loan ∅ T'⟨λ, P⟩)}` (the self-loan of the cycle, typed `T'⟨λ, P⟩`) at the
hidden `γ⃗ = [λ]`, dropping the dead loan wrapper by MutableLoan-Dead-Left (unsealed). Only
the local derivation is mechanized; the trace around it is on paper
(`reports/f9-alternatives.md` §1.3). -/

def E'_d : TypeDecl where
  name := "E'"
  lifetimes := []
  typeVars := [⟨"X", .covariant⟩]
  constructors :=
    [{ name := none, «exists» := [⟨"g"⟩],
       fields := [{ name := none,
                    type := .box (.adt "T'" [some (.free ⟨"g"⟩)] [.var "X"]) }] }]
  move := none
  copy := none
  forget := [true]
  call := [false]
  lifetimeConstraints := ∅

def D' : DeclCtx := ⟨[E'_d], []⟩

theorem hasTypeDecl_E' : D'.HasTypeDecl "E'" E'_d := by
  simp [DeclCtx.HasTypeDecl, D', E'_d]

/-- `T'⟨λ, P⟩`. -/
def T'l (lam : Lifetime) : Value := .adt "T'" [some (.free lam)] [.var "P"]

theorem fieldTypes_E' (lam : Lifetime) :
    E'_d.fieldTypes 0 [] [.var "P"] [some lam] = [.box (T'l lam)] := by
  simp [TypeDecl.fieldTypes, TypeDecl.ctor, E'_d, Constructor.types, Value.substDecl,
    TypeDecl.tyArg, TypeDecl.substLftVar, TypeDecl.lftArg, TypeDecl.ctorBinders, T'l,
    LftVar.ofOpt, TypeDecl.ctorExists, List.findIdx?_cons]

/-- **F9-λ's hide step**: the explicit `E'` holding the self-loan `mut_loan ∅ T'⟨λ, P⟩` folds
    to `E'⟨P⟩`, hiding `λ` itself. Afterwards `λ` occurs nowhere in the BC type, while LLBCα's
    `τ_f = T'⟨λ, P⟩` still mentions it; reading `E'⟨P⟩` at any other `γ'` gives `T'⟨γ', P⟩`. -/
theorem f9lam_fold (Δ : TyVarCtx) (Γ : LftCtx) (lam : Lifetime) :
    ExtSubtype D' Δ ⟨Γ, {lam}, ∅, ∅⟩ ∅ .regular
      (.cons "E'" 0 [.var "P"] [.box (.mutLoan none (T'l lam))]) (.adt "E'" [] [.var "P"]) := by
  refine .consAdt (T_d := E'_d) (n := 0) (αs' := []) (τs := [.var "P"]) (τs' := [.var "P"])
    (υs := [.box (.mutLoan none (T'l lam))]) (τf := [.box (T'l lam)]) (γs := [lam])
    (Γs := [⟨Γ, ∅, ∅, ∅⟩]) rfl rfl hasTypeDecl_E' rfl rfl ?_
    (by simp [E'_d]) rfl (by simp) (by simp) (fun _ hi => by simp at hi) ?_
    (fieldTypes_E' lam) rfl ?_ rfl ?_
  · intro j hj
    match j, hj with
    | 0, _ => exact .refl rfl
  · intro j hj
    match j, hj with
    | 0, _ => simp [ExtLftCtx.NoForbidden, Value.lifetimes]
  · refine ⟨fun k => ?_, ?_, ?_, ?_, ?_⟩
    · match k with
      | ⟨0, _⟩ => rfl
    · simp [ExtLftCtx.withHide]
    · simp [ExtLftCtx.withHide]
    · intro k j hkj
      match k, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hkj
    · intro k
      simp [ExtLftCtx.withHide, ExtLftCtx.exists]
  · intro k hk _
    match k, hk with
    | 0, _ => exact .box rfl rfl (.mutLoanDeadLeft rfl rfl (by simp) .empty
        (.refl rfl rfl (by simp [ExtLftCtx.NoForbidden, ExtLftCtx.forbidden,
          ExtLftCtx.exists])))

#print axioms f9lam_fold

end BorrowCheck.BC.Tests.F9AltCore

end
