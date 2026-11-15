import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Proofs.ForgetInversion
import BorrowCheck.LLBCA.Proofs.Sim.Environment.SelfCoverSubtype

/-! Scratch (never imported, never committed): F9-μ of `reports/f9-refute.md`.
F9 with `E`'s field wrapped in a loan at the existential:

    E⟨X⟩ ::= E ∃γ { f : Box<mut_loan γ T⟨X⟩> }
    T⟨X⟩ ::= T { self : Box<E::C_0⟨X⟩{Box<T⟨X⟩>}>, r : X }        (as in F9)
-/

namespace BorrowCheck.BC.F9Mu

abbrev γ : Lifetime := ⟨"γ"⟩

abbrev Ed : TypeDecl where
  name := "E"
  lifetimes := []
  typeVars := [⟨"X", .covariant⟩]
  constructors :=
    [{ name := none, «exists» := [γ],
       fields := [{ name := none,
                    type := .box (.mutLoan (some (.free γ)) (.adt "T" [] [.var "X"])) }] }]
  «move» := none
  «copy» := none
  forget := [true]
  call := [true]
  lifetimeConstraints := ∅

abbrev Td : TypeDecl where
  name := "T"
  lifetimes := []
  typeVars := [⟨"X", .covariant⟩]
  constructors :=
    [{ name := none, «exists» := [],
       fields := [{ name := none,
                    type := .box (.cons "E" 0 [.var "X"] [.box (.adt "T" [] [.var "X"])]) },
                  { name := none, type := .var "X" }] }]
  «move» := none
  «copy» := none
  forget := [true]
  call := [true]
  lifetimeConstraints := ∅

abbrev D : DeclCtx := ⟨[Td, Ed], []⟩

/-- **Both declarations are well formed** (all conjuncts of `TypeDecl.WellFormed`,
    including `WfForgettable` and `WfExists`). -/
theorem wfE : Ed.WellFormed D := by
  unfold BorrowCheck.BC.TypeDecl.WellFormed
  refine ⟨?c, ?ctors, ?var, ?mv, ?cp, ?call, ?fg, ?ex⟩
  case c => unfold BorrowCheck.BC.TypeDecl.Consistent; bc_solve
  case ctors => bc_solve
  case var => bc_solve
  case mv => bc_solve
  case cp => bc_solve
  case call => apply BorrowCheck.BC.Tactics.wfCall_of_tyvars; bc_solve
  case fg => bc_solve
  case ex =>
    intro n hn k hk
    match n, hn, k, hk with
    | 0, _, 0, _ => simp [TypeDecl.ctorExists, TypeDecl.ctor, Value.restrictedLfts, Value.lifetimes, LftVar.freeLifetimes]

theorem wfT : Td.WellFormed D := by
  unfold BorrowCheck.BC.TypeDecl.WellFormed
  refine ⟨?c, ?ctors, ?var, ?mv, ?cp, ?call, ?fg, ?ex⟩
  case c => unfold BorrowCheck.BC.TypeDecl.Consistent; bc_solve
  case ctors => bc_solve
  case var => bc_solve
  case mv => bc_solve
  case cp => bc_solve
  case call => apply BorrowCheck.BC.Tactics.wfCall_of_tyvars; bc_solve
  case fg => bc_solve
  case ex =>
    intro n hn k hk
    match n, hn, k, hk with
    | 0, _, 0, _ => simp [TypeDecl.ctorExists, TypeDecl.ctor, Value.restrictedLfts, Value.lifetimes, LftVar.freeLifetimes]
    | 0, _, 1, _ => simp [TypeDecl.ctorExists, TypeDecl.ctor, Value.restrictedLfts]

theorem wf : D.WellFormed := by
  refine ⟨?_, fun _ h => by simp at h, by decide, by decide⟩
  intro T_d h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact wfT
  · exact wfE

/-! ### The types of the trace -/

abbrev P : Value := .var "P"
/-- The base future type of the cyclic loan, `T⟨P⟩`. -/
abbrev τf : Value := .adt "T" [] [P]
/-- The ghost after the cycle forms (`toBC(v'_c)`), the self-loan seen as `mut_loan ∅ T⟨P⟩`. -/
abbrev τc : Value := .cons "T" 0 [P] [.box (.cons "E" 0 [P] [.box (.mutLoan none τf)]), P]
/-- The ghost after BC folds the explicit `E::C_0` (ExtSubtype-Cons-Adt hiding `γ'`). -/
abbrev τc' : Value := .cons "T" 0 [P] [.box (.adt "E" [] [P]), P]

open BorrowCheck.LLBCA in
abbrev Pi : List SelfCover.UProj := [.ctorField 0 0, .deref, .ctorField 0 0, .deref]

theorem hasT : D.HasTypeDecl "T" Td := by simp [DeclCtx.HasTypeDecl, List.find?]
theorem hasE : D.HasTypeDecl "E" Ed := by simp [DeclCtx.HasTypeDecl, List.find?]

theorem fieldTypes_Td :
    Td.fieldTypes 0 [] [P] (Td.emptyExistsArgs 0) =
      [.box (.cons "E" 0 [P] [.box τf]), P] := by
  simp (config := {decide := true}) [TypeDecl.fieldTypes, TypeDecl.ctor, Constructor.types,
    Value.substDecl, TypeDecl.ctorBinders, TypeDecl.ctorExists, TypeDecl.tyArg,
    TypeDecl.emptyExistsArgs, List.findIdx?_cons]

theorem fieldTypes_Ed :
    Ed.fieldTypes 0 [] [P] (Ed.emptyExistsArgs 0) = [.box (.mutLoan none τf)] := by
  simp (config := {decide := true}) [TypeDecl.fieldTypes, TypeDecl.ctor, Constructor.types,
    Value.substDecl, TypeDecl.ctorBinders, TypeDecl.ctorExists, TypeDecl.tyArg,
    TypeDecl.emptyExistsArgs, List.findIdx?_cons]

theorem fieldTypes_Td0 :
    Td.fieldTypes 0 [] [P] [] = [.box (.cons "E" 0 [P] [.box τf]), P] := by
  simp (config := {decide := true}) [TypeDecl.fieldTypes, TypeDecl.ctor, Constructor.types,
    Value.substDecl, TypeDecl.ctorBinders, TypeDecl.ctorExists, TypeDecl.tyArg,
    List.findIdx?_cons]

section Reads
open BorrowCheck.LLBCA

theorem r1 : SelfCover.URead D τc Pi (.mutLoan none τf) :=
  .cons rfl rfl rfl (.box rfl rfl (.cons rfl rfl rfl (.box rfl rfl (.nil rfl))))

theorem r3 : SelfCover.URead D τf Pi τf := by
  refine .adt (αs := []) (τ_k := .box (.cons "E" 0 [P] [.box τf])) rfl rfl hasT rfl ?_ ?_
  · rw [fieldTypes_Td]; rfl
  · exact .box rfl rfl (.cons rfl rfl rfl (.box rfl rfl (.nil rfl)))

theorem r2 : SelfCover.URead D (.mutLoan none τf) Pi τf :=
  .mutLoan (α := none) rfl (by simp) r3

end Reads

/-! ### `covers` holds for the ghost at formation -/

section Before
open BorrowCheck.LLBCA

theorem iter_before : ∀ k τ, SelfCover.UReadIter D τc Pi (k + 1) τ →
    τ = .mutLoan none τf ∨ τ = τf := by
  intro k
  induction k with
  | zero =>
      intro τ h
      cases h with
      | succ hk hr =>
          cases hk with
          | zero he =>
              subst he
              exact Or.inl (SelfCover.URead.det hr r1)
  | succ k ih =>
      intro τ h
      cases h with
      | succ hk hr =>
          rcases ih _ hk with rfl | rfl
          · exact Or.inr (SelfCover.URead.det hr r2)
          · exact Or.inr (SelfCover.URead.det hr r3)

theorem iter_before_exists : ∀ k, ∃ τ, SelfCover.UReadIter D τc Pi (k + 1) τ := by
  intro k
  induction k with
  | zero => exact ⟨_, .succ (.zero rfl) r1⟩
  | succ k ih =>
      obtain ⟨τ, hτ⟩ := ih
      rcases iter_before k τ hτ with rfl | rfl
      · exact ⟨_, .succ hτ r2⟩
      · exact ⟨_, .succ hτ r3⟩

/-- **`covers(Γ, T⟨P⟩, τ_c)` holds** (deep clause, `k₀ = 1`), for every `Δ`, `Γ`. -/
theorem covers_before (Δ : LLBCA.TyVarCtx) (Γ : LLBCA.LftCtx) :
    SelfCover.Covers D Δ Γ τf τc := by
  refine Or.inr ⟨Pi, 1, by simp, fun k hk => ?_⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  refine ⟨iter_before_exists k', fun τ h => ⟨∅, ?_⟩⟩
  rcases iter_before k' τ h with rfl | rfl
  · exact SubtypeM.refl (by simp [SelfCover.strip])
  · exact SubtypeM.refl (by simp [SelfCover.strip])

end Before

/-! ### After the fold: no deep cover, no fallback -/

section After
open BorrowCheck.LLBCA

/-- The folded `E⟨P⟩` (its constructor has an existential) is read by nothing. -/
theorem adtE_no_read {e : SelfCover.UProj} {Q : List SelfCover.UProj} {τ : Value}
    (h : SelfCover.URead D (.adt "E" (List.map LftVar.ofOpt ([] : List (Option Lifetime))) [P])
      (e :: Q) τ) : False := by
  obtain ⟨n, k, T_d, x, -, hd, hex, hk, -⟩ := SelfCover.URead.adt_inv h
  have hT : T_d = Ed := by
    simp [DeclCtx.HasTypeDecl, List.find?] at hd
    exact hd.symm
  subst hT
  rcases n with _ | n
  · simp [TypeDecl.ctorExists, TypeDecl.ctor] at hex
  · simp [TypeDecl.fieldTypes, TypeDecl.ctor, Constructor.types] at hk

theorem var_no_read {e : SelfCover.UProj} {Q : List SelfCover.UProj} {τ : Value}
    (h : SelfCover.URead D P (e :: Q) τ) : False := by
  obtain ⟨hQ, -⟩ := SelfCover.URead.opaque_inv h (by simp [SelfCover.Opaque])
  exact List.cons_ne_nil _ _ hQ

theorem box_no_ctor {x τ : Value} {n k : Nat} {Q : List SelfCover.UProj}
    (h : SelfCover.URead D (.box x) (.ctorField n k :: Q) τ) : False := by
  obtain ⟨he, -⟩ := SelfCover.URead.box_inv h
  cases he

theorem no_second {Q : List SelfCover.UProj} {τ₁ τ₂ : Value} (hne : Q ≠ [])
    (h₁ : SelfCover.URead D τc' Q τ₁) (h₂ : SelfCover.URead D τ₁ Q τ₂) : False := by
  rcases Q with _ | ⟨e, Q⟩
  · exact hne rfl
  obtain ⟨k, x, rfl, hk, hr⟩ := SelfCover.URead.cons_inv h₁
  match k, hk with
  | 0, hk =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      rcases Q with _ | ⟨e', Q'⟩
      · have := SelfCover.URead.nil_inv hr
        subst this
        exact box_no_ctor h₂
      · obtain ⟨rfl, hr'⟩ := SelfCover.URead.box_inv hr
        rcases Q' with _ | ⟨e'', Q''⟩
        · have := SelfCover.URead.nil_inv hr'
          subst this
          exact adtE_no_read h₂
        · exact adtE_no_read hr'
  | 1, hk =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      rcases Q with _ | ⟨e', Q'⟩
      · have := SelfCover.URead.nil_inv hr
        subst this
        exact var_no_read h₂
      · exact var_no_read hr
  | k + 2, hk => simp at hk

theorem iter2 {Q : List SelfCover.UProj} : ∀ k τ, SelfCover.UReadIter D τc' Q (k + 2) τ →
    ∃ τ₁ τ₂, SelfCover.URead D τc' Q τ₁ ∧ SelfCover.URead D τ₁ Q τ₂ := by
  intro k
  induction k with
  | zero =>
      intro τ h
      cases h with
      | succ h1 hr =>
          cases h1 with
          | succ h0 hr0 =>
              cases h0 with
              | zero he =>
                  subst he
                  exact ⟨_, _, hr0, hr⟩
  | succ k ih =>
      intro τ h
      cases h with
      | succ hk _ => exact ih _ hk

/-- `P` without the `Forget` bound. -/
def Δ0 : LLBCA.TyVarCtx := ⟨fun a => if a = "P" then some (.var "P") else none, ∅⟩

theorem wf_τf : τf.WellFormed D Δ0.toBC := by
  refine .adt (αs := []) rfl hasT rfl rfl ?_
  intro τ hτ
  simp only [List.mem_singleton] at hτ
  subst hτ
  exact .var rfl (by simp [Δ0, LLBCA.TyVarCtx.toBC, LLBCA.TyVarCtx.Contains])

/-- **`fallback(Γ, T⟨P⟩)` fails**: `T⟨P⟩` has no forgettable supertype when `P` is not
    `Forget` (`T`'s forget clause selects `X`, as `WfForgettable` forces for `r : X`). -/
theorem not_fallback (Γ : LLBCA.LftCtx) : ¬ SelfCover.Fallback D Δ0 Γ τf := by
  rintro ⟨τ', Α, Α', hs, hf⟩
  have hs' := SubtypeM.mono_alpha hs (Finset.subset_union_left (s₂ := Α'))
  have hf' := Forgettable.mono_alpha hf (Finset.subset_union_right (s₁ := Α))
  have hτ : Forgettable D Δ0.toBC Γ.toLftCtx (Α ∪ Α') true τf := .subtype hs' hf'
  have hH := hτ.forgetHead wf wf_τf
  simp only [ForgetHead] at hH
  have hP := hH Td hasT 0 [] P (by rw [List.map_nil, fieldTypes_Td0]; simp)
  have hH' := hP.forgetHead wf
    (.var rfl (by simp [Δ0, LLBCA.TyVarCtx.toBC, LLBCA.TyVarCtx.Contains]))
  simp [ForgetHead, TyVarForget, Δ0, LLBCA.TyVarCtx.toBC] at hH'

/-- **`covers(Γ, T⟨P⟩, τ'_c)` fails** after the fold, for every `Q` and `k₀`. -/
theorem not_covers_after (Γ : LLBCA.LftCtx) : ¬ SelfCover.Covers D Δ0 Γ τf τc' := by
  rintro (hfb | ⟨Q, k₀, hne, hall⟩)
  · exact not_fallback Γ hfb
  · obtain ⟨⟨τ, hτ⟩, -⟩ := hall (k₀ + 2) (by omega)
    obtain ⟨τ₁, τ₂, h₁, h₂⟩ := iter2 k₀ τ hτ
    exact no_second hne h₁ h₂

end After

/-! ### The fold step (BC, Reorg-Subtype-Exists on the ghost) -/

section Fold

/-- A lifetime created by Reorg-FreshLifetime: live, unconstrained, unfrozen. -/
abbrev γ' : Lifetime := ⟨"g"⟩

def Γ0 : LftCtx where
  live := {γ'}
  frozen := ∅
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

/-- The extended context of Reorg-Subtype-Exists with `Α = {γ'}` (hide set). -/
def Γx : ExtLftCtx := ⟨Γ0, {γ'}, ∅, ∅⟩
/-- The context of the right field of `T`, which receives no hidden lifetime. -/
def Γr : ExtLftCtx := ⟨Γ0, ∅, ∅, {γ'}⟩
/-- The context inside the folded `E` (its hide set without `γ'`). -/
def Γi : ExtLftCtx := ⟨Γ0, ∅, ∅, ∅⟩

theorem fieldTypes_Ed_γ' :
    Ed.fieldTypes 0 [] [P] [some γ'] = [.box (.mutLoan (some (.free γ')) τf)] := by
  simp (config := {decide := true}) [TypeDecl.fieldTypes, TypeDecl.ctor, Constructor.types,
    Value.substDecl, TypeDecl.ctorBinders, TypeDecl.ctorExists, TypeDecl.tyArg,
    List.findIdx?_cons]

/-- **The fold is derivable**: `⟨Γ0, {γ'}, ∅, ∅⟩ ⊢^∃ τ_c ≤ τ'_c`, through ExtSubtype-Cons
    (`T`), ExtSubtype-Box, ExtSubtype-Cons-Adt (`E`, `γ⃗ = [γ']`), ExtSubtype-Box,
    ExtSubtype-MutableLoan-Dead-Left (`∅` is dead) and ExtSubtype-Refl. -/
theorem fold (Δ : TyVarCtx) : ExtSubtype D Δ Γx ∅ .regular τc τc' := by
  refine .cons (Γs := [Γx, Γr]) rfl rfl rfl (fun j hj => ?_) rfl ?split rfl (fun k hk => ?_)
  · match j, hj with
    | 0, _ => exact Compat.refl rfl
  case split =>
    refine ⟨fun k => ?_, ?_, ?_, ?_, fun k => ?_⟩
    · match k with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    · intro x hx
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
      obtain ⟨⟨i, hi⟩, hx⟩ := hx
      match i, hi with
      | 0, _ => exact hx
      | 1, _ => simp [Γr] at hx
    · intro x hx
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
      obtain ⟨⟨i, hi⟩, hx⟩ := hx
      match i, hi with
      | 0, _ => exact hx
      | 1, _ => exact hx
    · intro k j hkj
      match k, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hkj
      | ⟨0, _⟩, ⟨1, _⟩ => simp [Γx, Γr, ExtLftCtx.exists]
      | ⟨1, _⟩, ⟨0, _⟩ => simp [Γx, Γr, ExtLftCtx.exists]
      | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hkj
    · match k with
      | ⟨0, _⟩ => simp [Γx, ExtLftCtx.exists]
      | ⟨1, _⟩ => simp [Γx, Γr, ExtLftCtx.exists]
  · match k, hk with
    | 0, _ =>
        refine .box rfl rfl ?_
        refine .consAdt (T_d := Ed) (αs' := []) (γs := [γ']) (Γs := [Γi]) rfl rfl hasE rfl rfl
          (fun j hj => ?_) (by decide) rfl (by simp [Γx]) (by simp) (fun i hi => by simp at hi)
          (fun j hj => ?_) fieldTypes_Ed_γ' rfl ?split2 rfl (fun k hk hk' => ?_)
        · match j, hj with
          | 0, _ => exact Compat.refl rfl
        · match j, hj with
          | 0, _ => simp [ExtLftCtx.NoForbidden, Value.lifetimes]
        case split2 =>
          refine ⟨fun k => ?_, ?_, ?_, ?_, fun k => ?_⟩
          · match k with
            | ⟨0, _⟩ => rfl
          · intro x hx
            simp [Γi] at hx
          · intro x hx
            simp [Γi] at hx
          · intro k j hkj
            match k, j with
            | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hkj
          · match k with
            | ⟨0, _⟩ => simp [Γx, Γi, ExtLftCtx.withHide, ExtLftCtx.exists]
        · match k, hk with
          | 0, _ =>
              refine .box rfl rfl ?_
              exact .mutLoan (α := none) (β := some γ') rfl rfl (.deadLe .empty)
                ⟨by simp [ExtLftCtx.NotForbidden], by simp [ExtLftCtx.NotForbidden, Γi, ExtLftCtx.forbidden, ExtLftCtx.exists]⟩
                (.refl rfl rfl (by simp [ExtLftCtx.NoForbidden, Value.lifetimes]))
    | 1, _ => exact .refl rfl rfl (by simp [ExtLftCtx.NoForbidden, Value.lifetimes])

end Fold

/-! ### Option 2∅: `uread` reads every folded header at `∅⃗`

`URead0` is `SelfCover.URead` with the premise `T_d.ctorExists n = []` of the folded-header
clause dropped (the clause already instantiates the existentials with `∅⃗`,
`T_d.emptyExistsArgs n`). -/

section Option0
open BorrowCheck.LLBCA

inductive URead0 (D : DeclCtx) : Value → List SelfCover.UProj → Value → Prop where
  | nil : ∀ {τ τ' : Value}, τ' = τ → URead0 D τ [] τ'
  | mutLoan : ∀ {τ σ τ' : Value} {α : Option LftVar} {Q : List SelfCover.UProj},
      τ = .mutLoan α σ → Q ≠ [] → URead0 D σ Q τ' → URead0 D τ Q τ'
  | box : ∀ {τ σ τ' : Value} {Q Q' : List SelfCover.UProj},
      τ = .box σ → Q = .deref :: Q' → URead0 D σ Q' τ' → URead0 D τ Q τ'
  | cons : ∀ {τ υ_k τ' : Value} {T : String} {n k : Nat} {τs υs : List Value}
      {Q Q' : List SelfCover.UProj},
      τ = .cons T n τs υs → Q = .ctorField n k :: Q' → υs[k]? = some υ_k →
      URead0 D υ_k Q' τ' → URead0 D τ Q τ'
  | adt : ∀ {τ τ_k τ' : Value} {T : String} {T_d : TypeDecl} {n k : Nat}
      {αs : List (Option Lifetime)} {τs : List Value} {Q Q' : List SelfCover.UProj},
      τ = .adt T (αs.map LftVar.ofOpt) τs → Q = .ctorField n k :: Q' →
      D.HasTypeDecl T T_d →
      (T_d.fieldTypes n αs τs (T_d.emptyExistsArgs n))[k]? = some τ_k →
      URead0 D τ_k Q' τ' → URead0 D τ Q τ'
  -- (shrLoan, resLoan, mutBorrow, resBorrow, tuple: as in `SelfCover.URead`, unused here)

theorem s1 : URead0 D τc' Pi (.mutLoan none τf) := by
  refine .cons rfl rfl rfl (.box rfl rfl ?_)
  refine .adt (αs := []) (T_d := Ed) (τ_k := .box (.mutLoan none τf)) rfl rfl hasE ?_
    (.box rfl rfl (.nil rfl))
  rw [fieldTypes_Ed]; rfl

theorem s2 : URead0 D τf Pi τf := by
  refine .adt (αs := []) (τ_k := .box (.cons "E" 0 [P] [.box τf])) rfl rfl hasT ?_ ?_
  · rw [fieldTypes_Td]; rfl
  · exact .box rfl rfl (.cons rfl rfl rfl (.box rfl rfl (.nil rfl)))

theorem s3 : URead0 D (.mutLoan none τf) Pi τf := .mutLoan rfl (by simp) s2

/-- Reading `[*]` (resp. `[]`) at the end of `Π`. -/
theorem tail_box {x τ : Value} (h : URead0 D (.box x) [.deref] τ) : τ = x := by
  cases h with
  | box he hQ hr =>
      cases he; cases hQ
      cases hr with
      | nil he => exact he
      | _ => simp_all
  | _ => simp_all

theorem read_E {τ : Value} (h : URead0 D (.adt "E" (List.map LftVar.ofOpt ([] : List (Option Lifetime))) [P])
    [.ctorField 0 0, .deref] τ) : τ = .mutLoan none τf := by
  cases h with
  | adt he hQ hd hk hr =>
      simp only [Value.adt.injEq, LftVar.map_ofOpt_inj] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      cases hQ
      simp [DeclCtx.HasTypeDecl, List.find?] at hd
      subst hd
      rw [fieldTypes_Ed] at hk
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      exact tail_box hr
  | _ => simp_all

theorem read_T {τ : Value} (h : URead0 D τf Pi τ) : τ = τf := by
  cases h with
  | adt he hQ hd hk hr =>
      simp only [Value.adt.injEq] at he
      obtain ⟨rfl, h1, rfl⟩ := he
      have : _ = [] := List.map_eq_nil_iff.mp h1.symm
      subst this
      cases hQ
      simp [DeclCtx.HasTypeDecl, List.find?] at hd
      subst hd
      rw [fieldTypes_Td] at hk
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      cases hr with
      | box he hQ hr =>
          cases he; cases hQ
          cases hr with
          | cons he hQ hk hr =>
              cases he; cases hQ
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
              subst hk
              exact tail_box hr
          | _ => simp_all
      | _ => simp_all
  | _ => simp_all

theorem read_ml {τ : Value} (h : URead0 D (.mutLoan none τf) Pi τ) : τ = τf := by
  cases h with
  | mutLoan he _ hr =>
      cases he
      exact read_T hr
  | _ => simp_all

theorem read_c' {τ : Value} (h : URead0 D τc' Pi τ) : τ = .mutLoan none τf := by
  cases h with
  | cons he hQ hk hr =>
      cases he; cases hQ
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      cases hr with
      | box he hQ hr =>
          cases he; cases hQ
          exact read_E hr
      | _ => simp_all
  | _ => simp_all

inductive UReadIter0 (D : DeclCtx) (τ : Value) (Q : List SelfCover.UProj) :
    Nat → Value → Prop where
  | zero : ∀ {τ' : Value}, τ' = τ → UReadIter0 D τ Q 0 τ'
  | succ : ∀ {k : Nat} {τ'' τ' : Value},
      UReadIter0 D τ Q k τ'' → URead0 D τ'' Q τ' → UReadIter0 D τ Q (k + 1) τ'

/-- `covers` with `URead0`. -/
def Covers0 (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (Γ : LLBCA.LftCtx) (τ_f τ_c : Value) : Prop :=
  SelfCover.Fallback D Δ Γ τ_f ∨
    ∃ (Q : List SelfCover.UProj) (k₀ : Nat), Q ≠ [] ∧ ∀ k ≥ k₀,
      (∃ τ, UReadIter0 D τ_c Q k τ) ∧
      ∀ τ, UReadIter0 D τ_c Q k τ → ∃ Α,
        Subtype D Δ.toBC Γ.toLftCtx Α τ_f (SelfCover.strip τ)

theorem iter0 : ∀ k τ, UReadIter0 D τc' Pi (k + 1) τ → τ = .mutLoan none τf ∨ τ = τf := by
  intro k
  induction k with
  | zero =>
      intro τ h
      cases h with
      | succ hk hr =>
          cases hk with
          | zero he => subst he; exact Or.inl (read_c' hr)
  | succ k ih =>
      intro τ h
      cases h with
      | succ hk hr =>
          rcases ih _ hk with rfl | rfl
          · exact Or.inr (read_ml hr)
          · exact Or.inr (read_T hr)

theorem iter0_exists : ∀ k, ∃ τ, UReadIter0 D τc' Pi (k + 1) τ := by
  intro k
  induction k with
  | zero => exact ⟨_, .succ (.zero rfl) s1⟩
  | succ k ih =>
      obtain ⟨τ, hτ⟩ := ih
      rcases iter0 k τ hτ with rfl | rfl
      · exact ⟨_, .succ hτ s3⟩
      · exact ⟨_, .succ hτ s2⟩

/-- **With option 2∅ the cover survives the fold of F9-μ**: `covers(Γ, T⟨P⟩, τ'_c)`, `k₀ = 1`
    (`strip` removes the loan wrapper read at `∅`). -/
theorem covers0_after (Δ : LLBCA.TyVarCtx) (Γ : LLBCA.LftCtx) : Covers0 D Δ Γ τf τc' := by
  refine Or.inr ⟨Pi, 1, by simp, fun k hk => ?_⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  refine ⟨iter0_exists k', fun τ h => ⟨∅, ?_⟩⟩
  rcases iter0 k' τ h with rfl | rfl
  · exact SubtypeM.refl (by simp [SelfCover.strip])
  · exact SubtypeM.refl (by simp [SelfCover.strip])

end Option0

/-! ### BC accepts the formation of the cycle; #19's goal holds in the F9 state -/

section Formation

abbrev α : Lifetime := ⟨"a"⟩

/-- BC's current type of `l = &α mut *x` after `(*(*l).self).f = move x`. -/
abbrev τcBC : Value :=
  .cons "T" 0 [P] [.box (.cons "E" 0 [P] [.box (.mutLoan (some (.free α)) τf)]), P]

theorem α_dead : LftDead Γ0 (some α) := .mem (by decide)

/-- **Endable-MutBorrow at the end of `α`** (Reorg-EndLifetimes forming the cycle): the
    current is below the promise once `α` is dead (Subtype-Cons-Adt for `T`, Subtype-Cons
    for the explicit `E`, Subtype-MutableLoan-Dead-Left), and the current is endable. -/
theorem formation_endable (Δ : TyVarCtx) :
    Value.Endable D Δ Γ0 (.mutBorrow (some (.free α)) τf τcBC) := by
  refine .mutBorrow (α := some α) rfl (fun _ => ?_) ?_
  · refine .consAdt (T_d := Td) (αs' := []) rfl rfl hasT rfl rfl (fun j hj => ?_) (by decide)
      rfl fieldTypes_Td0 rfl (fun k hk => ?_)
    · match j, hj with
      | 0, _ => exact Compat.refl rfl
    · match k, hk with
      | 0, _ =>
          refine .box rfl rfl (.cons rfl rfl rfl (fun j hj => ?_) rfl (fun k hk => ?_))
          · match j, hj with
            | 0, _ => exact Compat.refl rfl
          · match k, hk with
            | 0, _ => exact .box rfl rfl (.mutLoanDeadLeft rfl rfl (by simp) α_dead (.refl rfl))
      | 1, _ => exact .refl rfl
  · have hT : Value.Endable D Δ Γ0 τf :=
      .adt (αs := []) rfl hasT (fun ⟨i, hi, _⟩ => by simp at hi)
        (fun j hj _ => by
          match j, hj with
          | 0, _ => exact .var rfl)
    refine .cons rfl (fun k hk => ?_)
    match k, hk with
    | 0, _ =>
        refine .box rfl (.cons rfl (fun k hk => ?_))
        match k, hk with
        | 0, _ => exact .box rfl (.mutLoan (α := some α) rfl hT)
    | 1, _ => exact .var rfl

/-- **#19's goal in the F9 state**: the base future type `T⟨P⟩` is endable outright in
    every context (no lifetime; its forget-selected argument is a type variable), so it is
    an endable source (first disjunct of `BCEndableSource`, `τ' = τ_f`). -/
theorem τf_endable (Δ : TyVarCtx) (Γ : LftCtx) : Value.Endable D Δ Γ τf :=
  .adt (αs := []) rfl hasT (fun ⟨i, hi, _⟩ => by simp at hi)
    (fun j hj _ => by
      match j, hj with
      | 0, _ => exact .var rfl)

end Formation

/-! ### Repair G (`reports/f9-alternatives.md`): refuted by F9-μ

`exists_free(T_d, n, k)`: the declared type of field `k` of `C_n` mentions no existential of
`C_n` (`E` and `T` have no lifetime parameter, so no shadowing). `UReadG` is `SelfCover.URead`
with G's two premises: the folded-header clause requires `exists_free` instead of
`cons_exists = []`, and the explicit-constructor clause requires `exists_free` too.
(Only the clauses used by the shapes below are kept; the others can only add reads
through loans, boxes, borrows and tuples, which the ghosts below do not have at the
relevant positions — see the case analysis.) -/

section RepairG
open BorrowCheck.LLBCA

def ExistsFree (D : DeclCtx) (T : String) (n k : Nat) : Prop :=
  ∃ T_d, D.HasTypeDecl T T_d ∧ ∀ f, (T_d.ctor n).types[k]? = some f →
    ∀ γ ∈ T_d.ctorExists n, γ ∉ f.allLifetimes

inductive UReadG (D : DeclCtx) : Value → List SelfCover.UProj → Value → Prop where
  | nil : ∀ {τ τ' : Value}, τ' = τ → UReadG D τ [] τ'
  | mutLoan : ∀ {τ σ τ' : Value} {α : Option LftVar} {Q : List SelfCover.UProj},
      τ = .mutLoan α σ → Q ≠ [] → UReadG D σ Q τ' → UReadG D τ Q τ'
  | shrLoan : ∀ {τ σ τ' : Value} {α : Option LftVar} {Q : List SelfCover.UProj},
      τ = .shrLoan α σ → Q ≠ [] → UReadG D σ Q τ' → UReadG D τ Q τ'
  | resLoan : ∀ {τ τ_p τ_c τ_f τ' : Value} {α β : Option LftVar} {Q : List SelfCover.UProj},
      τ = .resLoan α τ_p τ_c β τ_f → Q ≠ [] → UReadG D τ_f Q τ' → UReadG D τ Q τ'
  | box : ∀ {τ σ τ' : Value} {Q Q' : List SelfCover.UProj},
      τ = .box σ → Q = .deref :: Q' → UReadG D σ Q' τ' → UReadG D τ Q τ'
  | mutBorrow : ∀ {τ τ_p τ_c τ' : Value} {α : Option LftVar} {Q Q' : List SelfCover.UProj},
      τ = .mutBorrow α τ_p τ_c → Q = .deref :: Q' → UReadG D τ_c Q' τ' → UReadG D τ Q τ'
  | resBorrow : ∀ {τ τ_p τ_f τ' : Value} {α β : Option LftVar} {Q Q' : List SelfCover.UProj},
      τ = .resBorrow α τ_p β τ_f → Q = .deref :: Q' → UReadG D τ_p Q' τ' → UReadG D τ Q τ'
  | tuple : ∀ {τ τ_k τ' : Value} {τs : List Value} {k : Nat} {Q Q' : List SelfCover.UProj},
      τ = .tuple τs → Q = .field k :: Q' → τs[k]? = some τ_k → UReadG D τ_k Q' τ' →
      UReadG D τ Q τ'
  | cons : ∀ {τ υ_k τ' : Value} {T : String} {n k : Nat} {τs υs : List Value}
      {Q Q' : List SelfCover.UProj},
      τ = .cons T n τs υs → Q = .ctorField n k :: Q' → ExistsFree D T n k →
      υs[k]? = some υ_k → UReadG D υ_k Q' τ' → UReadG D τ Q τ'
  | adt : ∀ {τ τ_k τ' : Value} {T : String} {T_d : TypeDecl} {n k : Nat}
      {αs : List (Option Lifetime)} {τs : List Value} {Q Q' : List SelfCover.UProj},
      τ = .adt T (αs.map LftVar.ofOpt) τs → Q = .ctorField n k :: Q' →
      D.HasTypeDecl T T_d → ExistsFree D T n k →
      (T_d.fieldTypes n αs τs (T_d.emptyExistsArgs n))[k]? = some τ_k →
      UReadG D τ_k Q' τ' → UReadG D τ Q τ'

inductive UReadIterG (D : DeclCtx) (τ : Value) (Q : List SelfCover.UProj) :
    Nat → Value → Prop where
  | zero : ∀ {τ' : Value}, τ' = τ → UReadIterG D τ Q 0 τ'
  | succ : ∀ {k : Nat} {τ'' τ' : Value},
      UReadIterG D τ Q k τ'' → UReadG D τ'' Q τ' → UReadIterG D τ Q (k + 1) τ'

def CoversG (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (Γ : LLBCA.LftCtx) (τ_f τ_c : Value) : Prop :=
  SelfCover.Fallback D Δ Γ τ_f ∨
    ∃ (Q : List SelfCover.UProj) (k₀ : Nat), Q ≠ [] ∧ ∀ k ≥ k₀,
      (∃ τ, UReadIterG D τ_c Q k τ) ∧
      ∀ τ, UReadIterG D τ_c Q k τ → ∃ Α,
        Subtype D Δ.toBC Γ.toLftCtx Α τ_f (SelfCover.strip τ)

/-- `E`'s only field mentions its existential (in the loan wrapper). -/
theorem not_existsFree_E : ¬ ExistsFree D "E" 0 0 := by
  rintro ⟨T_d, hd, h⟩
  simp [DeclCtx.HasTypeDecl, List.find?] at hd
  subst hd
  have := h (.box (.mutLoan (some (.free γ)) (.adt "T" [] [.var "X"])))
    (by simp [TypeDecl.ctor, Constructor.types]) γ
    (by simp [TypeDecl.ctorExists, TypeDecl.ctor])
  simp [Value.allLifetimes] at this

theorem adtE_noG {e : SelfCover.UProj} {Q : List SelfCover.UProj} {τ : Value}
    (h : UReadG D (.adt "E" (List.map LftVar.ofOpt ([] : List (Option Lifetime))) [P])
      (e :: Q) τ) : False := by
  cases h with
  | adt he hQ hd hfree hk hr =>
      rename_i T_d n k αs τs Q'
      simp only [Value.adt.injEq] at he
      obtain ⟨rfl, h1, rfl⟩ := he
      have : αs = [] := by simpa using h1.symm
      subst this
      simp [DeclCtx.HasTypeDecl, List.find?] at hd
      subst hd
      rcases n with _ | n
      · rcases k with _ | k
        · exact not_existsFree_E hfree
        · simp [TypeDecl.fieldTypes, TypeDecl.ctor, Constructor.types] at hk
      · simp [TypeDecl.fieldTypes, TypeDecl.ctor, Constructor.types] at hk
  | _ => simp_all

theorem consE_noG {e : SelfCover.UProj} {Q : List SelfCover.UProj} {τ υ : Value}
    (h : UReadG D (.cons "E" 0 [P] [υ]) (e :: Q) τ) : False := by
  cases h with
  | cons he hQ hfree hk hr =>
      rename_i T n k τs υs Q'
      simp only [Value.cons.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      rcases k with _ | k
      · exact not_existsFree_E hfree
      · simp at hk
  | _ => simp_all

theorem var_noG {e : SelfCover.UProj} {Q : List SelfCover.UProj} {τ : Value}
    (h : UReadG D P (e :: Q) τ) : False := by
  cases h <;> simp_all

theorem box_noG {x τ : Value} {n k : Nat} {Q : List SelfCover.UProj}
    (h : UReadG D (.box x) (.ctorField n k :: Q) τ) : False := by
  cases h <;> simp_all

/-- From a ghost `T::C_0⟨P⟩{Box(e), P}` whose `e` (an explicit `E::C_0` or the folded `E⟨P⟩`)
    G cannot enter, no path is read twice. -/
theorem no_secondG {e : Value} (he : ∀ {x : SelfCover.UProj} {Q : List SelfCover.UProj} {τ : Value},
      UReadG D e (x :: Q) τ → False)
    {Q : List SelfCover.UProj} {τ₁ τ₂ : Value} (hne : Q ≠ [])
    (h₁ : UReadG D (.cons "T" 0 [P] [.box e, P]) Q τ₁) (h₂ : UReadG D τ₁ Q τ₂) : False := by
  cases h₁ with
  | cons hc hQ hfree hk hr =>
      rename_i υ_k T n k τs υs Q₁
      simp only [Value.cons.injEq] at hc
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
      subst hQ
      match k, hk with
      | 0, hk =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          cases hr with
          | nil h => subst h; exact box_noG h₂
          | box hb hQ' hr' =>
              cases hb
              subst hQ'
              rename_i Q₂
              rcases Q₂ with _ | ⟨x, Q₃⟩
              · cases hr' with
                | nil h => subst h; exact he h₂
                | _ => simp_all
              · exact he hr'
          | _ => simp_all
      | 1, hk =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          rcases Q₁ with _ | ⟨x, Q₃⟩
          · cases hr with
            | nil h => subst h; exact var_noG h₂
            | _ => simp_all
          · exact var_noG hr
      | k + 2, hk => simp at hk
  | _ => simp_all

theorem iter2G {τ_c : Value} {Q : List SelfCover.UProj} :
    ∀ k τ, UReadIterG D τ_c Q (k + 2) τ → ∃ τ₁ τ₂, UReadG D τ_c Q τ₁ ∧ UReadG D τ₁ Q τ₂ := by
  intro k
  induction k with
  | zero =>
      intro τ h
      cases h with
      | succ h1 hr =>
          cases h1 with
          | succ h0 hr0 =>
              cases h0 with
              | zero he => subst he; exact ⟨_, _, hr0, hr⟩
  | succ k ih =>
      intro τ h
      cases h with
      | succ hk _ => exact ih _ hk

theorem not_coversG_of {e : Value}
    (he : ∀ {x : SelfCover.UProj} {Q : List SelfCover.UProj} {τ : Value},
      UReadG D e (x :: Q) τ → False) (Γ : LLBCA.LftCtx) :
    ¬ CoversG D Δ0 Γ τf (.cons "T" 0 [P] [.box e, P]) := by
  rintro (hfb | ⟨Q, k₀, hne, hall⟩)
  · exact not_fallback Γ hfb
  · obtain ⟨⟨τ, hτ⟩, -⟩ := hall (k₀ + 2) (by omega)
    obtain ⟨τ₁, τ₂, h₁, h₂⟩ := iter2G k₀ τ hτ
    exact no_secondG he hne h₁ h₂

/-- **G cannot establish the cover at formation** (L3): the ghost formed at the end of `α`
    (`τ_c`, as in F9) is only readable through `E::C_0`'s field, which mentions `γ`. -/
theorem not_coversG_formation (Γ : LLBCA.LftCtx) : ¬ CoversG D Δ0 Γ τf τc :=
  not_coversG_of (fun h => consE_noG h) Γ

/-- **G (without the symmetric cons premise, or with it) fails after the fold** (L2). -/
theorem not_coversG_after (Γ : LLBCA.LftCtx) : ¬ CoversG D Δ0 Γ τf τc' :=
  not_coversG_of (fun h => adtE_noG h) Γ

end RepairG

end BorrowCheck.BC.F9Mu

/--
info: 'BorrowCheck.BC.F9Mu.not_coversG_formation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms BorrowCheck.BC.F9Mu.not_coversG_formation
/--
info: 'BorrowCheck.BC.F9Mu.not_coversG_after' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms BorrowCheck.BC.F9Mu.not_coversG_after
/--
info: 'BorrowCheck.BC.F9Mu.covers0_after' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms BorrowCheck.BC.F9Mu.covers0_after
/--
info: 'BorrowCheck.BC.F9Mu.fold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms BorrowCheck.BC.F9Mu.fold
/--
info: 'BorrowCheck.BC.F9Mu.wf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms BorrowCheck.BC.F9Mu.wf
/--
info: 'BorrowCheck.BC.F9Mu.formation_endable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms BorrowCheck.BC.F9Mu.formation_endable
/--
info: 'BorrowCheck.BC.F9Mu.covers_before' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms BorrowCheck.BC.F9Mu.covers_before
