module

public import BorrowCheck.BC.Proofs.ExtSubtypingCut
public import BorrowCheck.BC.EvalRvalue

@[expose] public section

/-! Side-condition (T°) scratch (never imported, never committed). See `reports/ks-sidecond.md`.

(T°) changes only the kill-step premise of ExtForgettable-MutableBorrow:
```
hide_ks = hide(kill(Γ, β)) ∖ lfts_below_borrows(τ_c)
⟨kill(Γ,β).ctx, hide_ks, ∅, cons ∪ rv ∪ (hide(kill(Γ,β)) ∖ hide_ks)⟩ ⊢ τ_c ≤^∃ τ_p
```
-/

namespace BorrowCheck.BC
namespace KSSide

/-! ### `lfts_below_borrows` -/

/-- `lfts_below_borrows(τ)`: the lifetimes (ignoring layout annotations, as `lifetimes_nl`)
    occurring in the current of a mutable borrow, the current `τ_p` of a reserved borrow (which
    becomes a current on activation) or the current of a reserved loan, nested in `τ`. -/
def lbb : Value → Finset Lifetime
  | .lit _ => ∅
  | .var _ => ∅
  | .tuple τs => τs.foldl (fun acc τ => acc ∪ lbb τ) ∅
  | .mutBorrow _ _ τ_c => τ_c.lifetimes
  | .shrBorrow _ τ => lbb τ
  | .mutLoan _ τ => lbb τ
  | .shrLoan _ τ => lbb τ
  | .resBorrow _ τ_p _ _ => τ_p.lifetimes
  | .resLoan _ _ τ_c _ τ_f => τ_c.lifetimes ∪ lbb τ_f
  | .box τ => lbb τ
  | .adt _ _ τs => τs.foldl (fun acc τ => acc ∪ lbb τ) ∅
  | .cons _ _ _ υs => υs.foldl (fun acc υ => acc ∪ lbb υ) ∅
  | .bot _ => ∅
  | .fnPtr _ _ _ _ => ∅
  | .symbolic _ _ => ∅
  | .ifThenElse _ τ₀ τ₁ => lbb τ₀ ∪ lbb τ₁

/-- The (T°) kill-step context of ExtForgettable-MutableBorrow for `&β mut (τ_p | τ_c)`. -/
noncomputable def ksCtx (Γ : ExtLftCtx) (β : Option Lifetime) (τ_c : Value) : ExtLftCtx :=
  ⟨(Γ.kill β).ctx, (Γ.kill β).hide \ lbb τ_c, ∅,
    Γ.consumed ∪ Γ.reveal ∪ ((Γ.kill β).hide ∩ lbb τ_c)⟩

/-- (T°) moves lifetimes from `hide` to `consumed` only: the forbidden set is unchanged. -/
theorem ksCtx_forbidden (Γ : ExtLftCtx) (β : Option Lifetime) (τ_c : Value) :
    (ksCtx Γ β τ_c).forbidden =
      (⟨(Γ.kill β).ctx, (Γ.kill β).hide, ∅, Γ.consumed ∪ Γ.reveal⟩ : ExtLftCtx).forbidden := by
  ext x
  simp only [ksCtx, ExtLftCtx.forbidden, ExtLftCtx.exists, Finset.union_empty,
    Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  tauto

/-- When `hide ∩ lfts_below_borrows(τ_c) = ∅`, (T°) is today's kill-step context. -/
theorem ksCtx_eq_of_disjoint (Γ : ExtLftCtx) (β : Option Lifetime) (τ_c : Value)
    (h : (Γ.kill β).hide ∩ lbb τ_c = ∅) :
    ksCtx Γ β τ_c = ⟨(Γ.kill β).ctx, (Γ.kill β).hide, ∅, Γ.consumed ∪ Γ.reveal⟩ := by
  have h' : (Γ.kill β).hide \ lbb τ_c = (Γ.kill β).hide := by
    ext x
    simp only [Finset.mem_sdiff, and_iff_left_iff_imp]
    intro hx hl
    have : x ∈ (Γ.kill β).hide ∩ lbb τ_c := Finset.mem_inter.mpr ⟨hx, hl⟩
    rw [h] at this
    simp at this
  simp only [ksCtx, h', h, Finset.union_empty]

/-! ### Plain subtyping relates the current of a borrow whose current is unfolded only to an
unfolded current or `⊥` (extension of F4 to depth 1) -/

/-- The current of the borrow below the loan wrappers of `v`, if any (for a reserved borrow,
    its `τ_p`, which becomes the current on activation). -/
def curOf : Value → Option Value
  | .mutBorrow _ _ τ_c => some τ_c
  | .resBorrow _ τ_p _ _ => some τ_p
  | _ => none

def curView (v : Value) : Option Value := curOf v.stripLoans

def CurMotive (T : String) (v w : Value) : Prop :=
  (∀ c, curView v = some c → c.HeadCons T →
      w.HeadBot ∨ ∃ c', curView w = some c' ∧ (c'.HeadCons T ∨ c'.HeadBot)) ∧
  (∀ c, curView v = some c → c.HeadBot →
      w.HeadBot ∨ ∃ c', curView w = some c' ∧ c'.HeadBot)

def Both (T : String) (v w : Value) : Prop := HeadConsMotive T v w ∧ CurMotive T v w

theorem Both.refl (T : String) (v : Value) : Both T v v :=
  ⟨.refl T v, fun c hc _ => Or.inr ⟨c, hc, Or.inl ‹_›⟩, fun c hc hb => Or.inr ⟨c, hc, hb⟩⟩

theorem Both.trans {T : String} {u v w : Value} (h₀ : Both T u v) (h₁ : Both T v w) :
    Both T u w := by
  refine ⟨h₀.1.trans h₁.1, fun c hc hh => ?_, fun c hc hb => ?_⟩
  · rcases h₀.2.1 c hc hh with hv | ⟨c', hc', hc'h | hc'b⟩
    · exact Or.inl (h₁.1.2 hv)
    · exact h₁.2.1 c' hc' hc'h
    · rcases h₁.2.2 c' hc' hc'b with hw | ⟨c'', hc'', hb''⟩
      · exact Or.inl hw
      · exact Or.inr ⟨c'', hc'', Or.inr hb''⟩
  · rcases h₀.2.2 c hc hb with hv | ⟨c', hc', hb'⟩
    · exact Or.inl (h₁.1.2 hv)
    · exact h₁.2.2 c' hc' hb'

theorem Both.of_strip' {T : String} {v w v' w' : Value} (h : Both T v' w')
    (hv : v.stripLoans = v'.stripLoans) (hw : w.stripLoans = w'.stripLoans) : Both T v w := by
  simp only [Both, HeadConsMotive, CurMotive, curView, Value.HeadCons, Value.HeadBot, hv, hw]
  exact h

theorem Both.toBot (T : String) (v τ : Value) : Both T v (.bot τ) :=
  ⟨.toBot T v τ, fun _ _ _ => Or.inl ⟨τ, rfl⟩, fun _ _ _ => Or.inl ⟨τ, rfl⟩⟩

theorem Both.of_left {T : String} {v w : Value} (hc : ¬ v.HeadCons T) (hb : ¬ v.HeadBot)
    (hcur : curView v = none) : Both T v w :=
  ⟨.of_left hc hb, fun _ h _ => (by simp [hcur] at h),
    fun _ h _ => (by simp [hcur] at h)⟩

/-- Same current view on both sides. -/
theorem Both.sameCur {T : String} {v w : Value} (hc : ¬ v.HeadCons T) (hb : ¬ v.HeadBot)
    (hcur : curView v = curView w) : Both T v w :=
  ⟨.of_left hc hb, fun c h hh => Or.inr ⟨c, hcur ▸ h, Or.inl hh⟩,
    fun c h hb => Or.inr ⟨c, hcur ▸ h, hb⟩⟩

/-- A borrow-like pair whose currents are related by `Both`. -/
theorem Both.ofCur {T : String} {v w c c' : Value} (hc : ¬ v.HeadCons T) (hb : ¬ v.HeadBot)
    (hv : curView v = some c) (hw : curView w = some c') (h : Both T c c') : Both T v w := by
  refine ⟨.of_left hc hb, fun c₀ h₀ hh => ?_, fun c₀ h₀ hb₀ => ?_⟩
  · rw [hv] at h₀; cases h₀
    rcases h.1.1 hh with h' | h'
    · exact Or.inr ⟨c', hw, Or.inl h'⟩
    · exact Or.inr ⟨c', hw, Or.inr h'⟩
  · rw [hv] at h₀; cases h₀
    exact Or.inr ⟨c', hw, h.1.2 hb₀⟩

local macro "vac" : tactic =>
  `(tactic| exact Both.of_left (by simp [Value.HeadCons, Value.stripLoans])
    (by simp [Value.HeadBot, Value.stripLoans]) (by simp [curView, curOf, Value.stripLoans]))

theorem SubtypeM.both {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {m : SubtypeMode} {v w : Value} {T : String} (hT : D.AllCtorsExist T)
    (h : SubtypeM D Δ Γ Α m v w) : Both T v w := by
  refine SubtypeM.recAll
    (motive_1 := fun _ _ _ v₀ v₁ _ => Both T v₀ v₁)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
    ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
    ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
    ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?sharedShrLoanLeft ?sharedBot ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
    ?covariant ?contravariant ?invariant ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow
    ?fShrBorrow ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse h
  case refl =>
    intro _ _ _ v₀ τ he
    subst he
    exact .refl T v₀
  case transRule =>
    intro _ _ _ _ _ _ _ _ ih₀ ih₁
    exact ih₀.trans ih₁
  case literalValue => intros; subst_vars; vac
  case mutBorrow =>
    intros; rename_i ihc; subst_vars
    exact Both.ofCur (by simp [Value.HeadCons, Value.stripLoans])
      (by simp [Value.HeadBot, Value.stripLoans]) rfl rfl ihc
  case shrBorrow => intros; subst_vars; vac
  case mutLoan =>
    intros; subst_vars
    exact Both.of_strip' ‹_› rfl rfl
  case shrLoan =>
    intros; subst_vars
    exact Both.of_strip' ‹_› rfl rfl
  case resBorrow =>
    intros; rename_i ihp _; subst_vars
    exact Both.ofCur (by simp [Value.HeadCons, Value.stripLoans])
      (by simp [Value.HeadBot, Value.stripLoans]) rfl rfl ihp
  case resBorrowActivate =>
    intros; subst_vars
    exact Both.sameCur (by simp [Value.HeadCons, Value.stripLoans])
      (by simp [Value.HeadBot, Value.stripLoans]) rfl
  case resBorrowRight =>
    intros; subst_vars
    exact Both.sameCur (by simp [Value.HeadCons, Value.stripLoans])
      (by simp [Value.HeadBot, Value.stripLoans]) rfl
  case resLoan =>
    intros; rename_i he₀ he₁ _ _ _ _ _ _ _ ihf
    subst_vars
    exact Both.of_strip' ihf rfl rfl
  case resLoanActivate =>
    intros; subst_vars
    exact Both.of_strip' (.refl T _) rfl rfl
  case resLoanDeadRight =>
    intros; subst_vars
    exact Both.of_strip' (.refl T _) rfl rfl
  case shrLoanSubsumed =>
    intros; subst_vars
    exact Both.of_strip' ‹_› rfl rfl
  case box => intros; subst_vars; vac
  case tuple => intros; subst_vars; vac
  case bot =>
    intros; subst_vars
    exact .toBot T _ _
  case mutLoanDeadLeft =>
    intros; subst_vars
    exact Both.of_strip' ‹_› rfl rfl
  case shrLoanDeadLeft =>
    intros; subst_vars
    exact Both.of_strip' ‹_› rfl rfl
  case mutLoanRight =>
    intros; subst_vars
    exact Both.of_strip' ‹_› rfl rfl
  case mutLoanSame =>
    intros; subst_vars
    exact Both.of_strip' ‹_› rfl rfl
  case shrLoanRight =>
    intros; subst_vars
    exact Both.of_strip' ‹_› rfl rfl
  case adt => intros; subst_vars; vac
  case cons =>
    intro _ _ _ _ _ T' n τs τs' υs υs' he₀ he₁ _ _ _ _ _
    subst he₀ he₁
    refine ⟨⟨fun ⟨_, _, _, he⟩ => Or.inl ⟨n, τs', υs', ?_⟩, fun ⟨_, he⟩ => ?_⟩, ?_, ?_⟩
    · simp only [Value.stripLoans, Value.cons.injEq] at he
      rw [he.1]
      rfl
    · simp [Value.stripLoans] at he
    · intro _ h; simp [curView, curOf, Value.stripLoans] at h
    · intro _ h; simp [curView, curOf, Value.stripLoans] at h
  case consAdt =>
    intro _ _ _ _ _ T' T_d n _ _ _ _ _ he₀ he₁ hT_d _ _ _ hn hex _ _ _ _
    subst he₀ he₁
    refine Both.of_left (fun ⟨_, _, _, he⟩ => ?_) (fun ⟨_, he⟩ => ?_)
      (by simp [curView, curOf, Value.stripLoans])
    · simp only [Value.stripLoans, Value.cons.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact hT T_d hT_d n hn hex
    · simp [Value.stripLoans] at he
  case adtStruct => intros; subst_vars; vac
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀
    intros
    obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes he₀
    vac
  case symbolicElim => intros; subst_vars; vac
  case symbolicSubtype => intros; subst_vars; vac
  case ifThenElse => intros; subst_vars; vac
  case sharedShrLoanLeft =>
    intros; subst_vars
    exact Both.of_strip' ‹_› rfl rfl
  case sharedBot =>
    intros; subst_vars
    exact .toBot T _ _
  case sharedMutLoanRight =>
    intros; subst_vars
    exact Both.of_strip' ‹_› rfl rfl
  case sharedResLoan =>
    intros; rename_i ihf
    subst_vars
    exact Both.of_strip' ihf rfl rfl
  case sharedResLoanActivate =>
    intros; subst_vars
    exact Both.of_strip' (.refl T _) rfl rfl
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case fSubtype => intros; trivial
  case fVar => intros; trivial
  case fBox => intros; trivial
  case fTuple => intros; trivial
  case fLit => intros; trivial
  case fMutBorrow => intros; trivial
  case fShrBorrow => intros; trivial
  case fMutLoan => intros; trivial
  case fShrLoan => intros; trivial
  case fResLoan => intros; trivial
  case fResBorrow => intros; trivial
  case fAdt => intros; trivial
  case fCons => intros; trivial
  case fStruct => intros; trivial
  case fBot => intros; trivial
  case fFnPtr => intros; trivial
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial

/-- Plain subtyping never relates a borrow whose current is an unfolded `T` to a borrow whose
    current is a folded `T` (depth-1 F4). -/
theorem SubtypeM.not_cur_fold {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {m : SubtypeMode} {T : String} (hT : D.AllCtorsExist T) {α β : Option LftVar}
    {τ_p τ'_p : Value} {n : Nat} {τs υs : List Value} {αs : List (Option LftVar)}
    {τs' : List Value}
    (h : SubtypeM D Δ Γ Α m (.mutBorrow α τ_p (.cons T n τs υs))
      (.mutBorrow β τ'_p (.adt T αs τs'))) : False := by
  rcases (SubtypeM.both hT h).2.1 _ rfl ⟨n, τs, υs, rfl⟩ with ⟨_, he⟩ | ⟨c', hc', ⟨_, _, _, he⟩ | ⟨_, he⟩⟩
  · simp [Value.stripLoans] at he
  · simp only [curView, curOf, Value.stripLoans, Option.some.injEq] at hc'
    subst hc'
    simp [Value.stripLoans] at he
  · simp only [curView, curOf, Value.stripLoans, Option.some.injEq] at hc'
    subst hc'
    simp [Value.stripLoans] at he

/-! ## G5-K variant A under (T°)

Declarations and types as in `G5KBC.lean`. -/

namespace VA

def x : Lifetime := ⟨"x"⟩

def S_d : TypeDecl where
  name := "S"
  lifetimes := []
  typeVars := []
  constructors :=
    [{ name := none, «exists» := [x],
       fields := [{ name := none, type := .shrBorrow (some (.free x)) (.lit .bool) },
                  { name := none, type := .box (.adt "S" [] []) }] }]
  move := none
  copy := none
  forget := []
  call := []
  lifetimeConstraints := ∅

def D : DeclCtx := ⟨[S_d], []⟩

theorem allCtorsExist_S : D.AllCtorsExist "S" := by
  intro T_d hT_d n hn
  simp only [DeclCtx.HasTypeDecl, D, S_d, List.find?_cons, decide_true,
    Option.some.injEq] at hT_d
  subst hT_d
  simp only [List.length_cons, List.length_nil] at hn
  obtain rfl : n = 0 := by omega
  simp [TypeDecl.ctorExists, TypeDecl.ctor]

def Sty : Value := .adt "S" [] []

def cur (η r : Lifetime) : Value :=
  .cons "S" 0 [] [.shrBorrow (some (.free η)) (.lit .bool),
    .box (.mutLoan (some (.free r)) Sty)]

/-- `w`'s current. -/
def wCur (η r : Lifetime) : Value := .mutBorrow (some (.free r)) Sty (cur η r)

/-- `η` lies below the nested borrow `r` in `w`'s current. -/
theorem η_mem_lbb (η r : Lifetime) : η ∈ lbb (wCur η r) := by
  simp [lbb, wCur, cur, Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?]

/-- With `Α = {η}` (G5-K step 2), (T°) leaves no binder in `w`'s kill-step. -/
theorem ksCtx_hide (Γ : ExtLftCtx) (η r w : Lifetime) (hH : Γ.hide ⊆ {η}) :
    (ksCtx Γ (some w) (wCur η r)).hide = ∅ := by
  simp only [ksCtx, ExtLftCtx.kill]
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.notMem_empty, iff_false, not_and,
    not_not]
  intro ha
  have := hH ha.1
  rw [Finset.mem_singleton] at this
  subst this
  exact η_mem_lbb a r

/-- **(T°) refuses G5-K variant A, step 2.** In any context without binders (in particular
    (T°)'s kill-step context of `w` when `Α = {η}`), `w`'s current is not related to its
    promise: the fold of `r`'s current at depth 2 is impossible. -/
theorem w_killStep_rejected {Δ : TyVarCtx} {Kc : LftCtx} {Y : Finset Lifetime} {Α : LftSet}
    {m : SubtypeMode} {η r : Lifetime} :
    ¬ ExtSubtype D Δ ⟨Kc, ∅, ∅, Y⟩ Α m (wCur η r) (.mutBorrow (some (.free r)) Sty Sty) :=
  fun h => SubtypeM.not_cur_fold allCtorsExist_S (h.erase rfl rfl)

/-- The same, stated on (T°)'s context. -/
theorem w_killStep_rejected_ks {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet} {m : SubtypeMode}
    {η r w : Lifetime} (hH : Γ.hide ⊆ {η}) :
    ¬ ExtSubtype D Δ (ksCtx Γ (some w) (wCur η r)) Α m (wCur η r)
      (.mutBorrow (some (.free r)) Sty Sty) := by
  intro h
  have hh := ksCtx_hide Γ η r w hH
  exact SubtypeM.not_cur_fold allCtorsExist_S (h.erase hh rfl)

end VA

/-! ## Phantom variant A′ / C″′: (T°) accepts a fold below a nested borrow binding a lifetime
that occurs nowhere in the folded value

`enum OB<'l> = None | Some(&'l bool)`, `struct S := ∃x. S { f : OB<x>, next : Box<S> }`.
After `(**w).f = OB::None`, the current of `r` is `S{ None, Box<mut_loan ℓ S> }` (`ℓ = r` in
variant A′, `ℓ = u` in C″′); `x` occurs in no type. The hidden set of Reorg-Subtype-Exists is
any spare live, unfrozen, unconstrained `ζ` (e.g. revealed earlier with `Β = {ζ}`, `𝒞 = ∅`). -/

namespace PH

def x : Lifetime := ⟨"x"⟩
def l : Lifetime := ⟨"l"⟩

def OB_d : TypeDecl where
  name := "OB"
  lifetimes := [⟨l, .covariant⟩]
  typeVars := []
  constructors :=
    [{ name := some "None", «exists» := [], fields := [] },
     { name := some "Some", «exists» := [],
       fields := [{ name := none, type := .shrBorrow (some (.free l)) (.lit .bool) }] }]
  move := none
  copy := none
  forget := []
  call := []
  lifetimeConstraints := ∅

def S_d : TypeDecl where
  name := "S"
  lifetimes := []
  typeVars := []
  constructors :=
    [{ name := none, «exists» := [x],
       fields := [{ name := none, type := .adt "OB" [some (.free x)] [] },
                  { name := none, type := .box (.adt "S" [] []) }] }]
  move := none
  copy := none
  forget := []
  call := []
  lifetimeConstraints := ∅

def D : DeclCtx := ⟨[S_d, OB_d], []⟩

theorem hasTypeDecl_S : D.HasTypeDecl "S" S_d := by
  simp [DeclCtx.HasTypeDecl, D, S_d]

theorem hasTypeDecl_OB : D.HasTypeDecl "OB" OB_d := by
  simp [DeclCtx.HasTypeDecl, D, S_d, OB_d]

def Sty : Value := .adt "S" [] []

/-- `r`'s current after `f` was overwritten by `None`: no lifetime but the loan's `ℓ`. -/
def cur (ℓ : Lifetime) : Value :=
  .cons "S" 0 [] [.cons "OB" 0 [] [], .box (.mutLoan (some (.free ℓ)) Sty)]

def wCur (ℓ r : Lifetime) : Value := .mutBorrow (some (.free r)) Sty (cur ℓ)

theorem lbb_wCur (ℓ r : Lifetime) : lbb (wCur ℓ r) = {ℓ} := by
  simp [lbb, wCur, cur, Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?, Sty]

/-- (T°) does not touch `w`'s kill-step context when the hidden set avoids `ℓ`. -/
theorem ksCtx_unchanged (Γ : ExtLftCtx) (ℓ r w ζ : Lifetime) (hH : Γ.hide ⊆ {ζ})
    (hζ : ζ ≠ ℓ) :
    ksCtx Γ (some w) (wCur ℓ r) =
      ⟨(Γ.kill (some w)).ctx, (Γ.kill (some w)).hide, ∅, Γ.consumed ∪ Γ.reveal⟩ := by
  refine ksCtx_eq_of_disjoint _ _ _ ?_
  rw [lbb_wCur]
  ext a
  simp only [ExtLftCtx.kill, Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty,
    iff_false, not_and]
  intro ha hℓ
  have := hH ha.1
  rw [Finset.mem_singleton] at this
  exact hζ (this ▸ hℓ)

theorem fieldTypes_S (γ : Lifetime) :
    S_d.fieldTypes 0 [] [] ([γ].map some) =
      [.adt "OB" [some (.free γ)] [], .box Sty] := by
  simp [TypeDecl.fieldTypes, TypeDecl.ctor, TypeDecl.ctorBinders, TypeDecl.ctorExists, S_d,
    Constructor.types, Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg, Sty, x]

theorem fieldTypes_None (γ : Lifetime) :
    OB_d.fieldTypes 0 [some γ] [] [] = [] := by
  simp [TypeDecl.fieldTypes, TypeDecl.ctor, OB_d, Constructor.types]

theorem split_nil (Γ : ExtLftCtx) : Γ.Split [] := by
  refine ⟨fun k => k.elim0, by simp, by simp, fun k => k.elim0, fun k => k.elim0⟩

/-- `None ≤ OB<γ>` (Cons-Adt, no existential), for a non-forbidden `γ`. -/
theorem none_le {Δ : TyVarCtx} {Kc : LftCtx} {Y : Finset Lifetime} {Α : LftSet} {γ : Lifetime}
    (hγY : γ ∉ Y) :
    ExtSubtype D Δ ⟨Kc, ∅, ∅, Y⟩ Α .regular (.cons "OB" 0 [] []) (.adt "OB" [some (.free γ)] []) :=
  .consAdt (T_d := OB_d) (n := 0) (αs' := [some γ]) (τs := []) (τs' := []) (υs := [])
    (τf := []) (γs := []) (Γs := []) rfl rfl hasTypeDecl_OB rfl rfl
    (fun _ hj => by simp at hj) (by simp [OB_d]) (by simp [TypeDecl.ctorExists, TypeDecl.ctor, OB_d])
    (by simp) (by simp)
    (fun i hi => by
      obtain rfl : i = 0 := by simp at hi; omega
      intro a ha
      simp only [List.getElem_cons_zero, Option.some.injEq] at ha
      subst ha
      simp [ExtLftCtx.forbidden, ExtLftCtx.exists, hγY])
    (fun _ hj => by simp at hj) (fieldTypes_None γ) (by simp [TypeDecl.ctor, OB_d])
    (split_nil _) rfl (fun _ hk => by simp at hk)

/-- The phantom fold of `cur ℓ` at `ζ`, in any context where `ℓ` is dead. -/
theorem fold {Δ : TyVarCtx} {Kc : LftCtx} {Y : Finset Lifetime} {Α : LftSet} {ζ ℓ : Lifetime}
    (hζY : ζ ∉ Y) (hdead : LftDead Kc (some ℓ)) :
    ExtSubtype D Δ ⟨Kc, {ζ}, ∅, Y⟩ Α .regular (cur ℓ) Sty := by
  refine .consAdt (T_d := S_d) (n := 0) (αs' := []) (τs := []) (τs' := [])
    (υs := [.cons "OB" 0 [] [], .box (.mutLoan (some (.free ℓ)) Sty)])
    (τf := [.adt "OB" [some (.free ζ)] [], .box Sty]) (γs := [ζ])
    (Γs := [⟨Kc, ∅, ∅, Y⟩, ⟨Kc, ∅, ∅, Y⟩]) rfl rfl hasTypeDecl_S rfl rfl
    (fun _ hj => by simp at hj) (by simp [S_d]) rfl (by simp) (by simp)
    (fun _ hi => by simp at hi) (fun _ hj => by simp at hj) (fieldTypes_S ζ) rfl ?_ rfl ?_
  · refine ⟨fun k => ?_, ?_, ?_, ?_, ?_⟩
    · match k with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    · refine Finset.biUnion_subset.mpr (fun k _ => ?_)
      match k with
      | ⟨0, _⟩ => simp
      | ⟨1, _⟩ => simp
    · refine Finset.biUnion_subset.mpr (fun k _ => ?_)
      match k with
      | ⟨0, _⟩ => simp
      | ⟨1, _⟩ => simp
    · intro k j _
      match k, j with
      | ⟨0, _⟩, ⟨0, _⟩ => simp [ExtLftCtx.exists]
      | ⟨0, _⟩, ⟨1, _⟩ => simp [ExtLftCtx.exists]
      | ⟨1, _⟩, ⟨0, _⟩ => simp [ExtLftCtx.exists]
      | ⟨1, _⟩, ⟨1, _⟩ => simp [ExtLftCtx.exists]
    · intro k
      match k with
      | ⟨0, _⟩ => simp [ExtLftCtx.withHide, ExtLftCtx.exists]
      | ⟨1, _⟩ => simp [ExtLftCtx.withHide, ExtLftCtx.exists]
  · intro k hk _
    match k, hk with
    | 0, _ => exact none_le hζY
    | 1, _ =>
      exact .box rfl rfl (.mutLoanDeadLeft rfl rfl (by decide) hdead
        (.refl rfl rfl (by simp [ExtLftCtx.NoForbidden, Sty, Value.lifetimes])))

/-- **(T°) accepts the phantom G5-K step 2.** `w`'s kill-step (whose (T°) context is today's,
    `ksCtx_unchanged`) folds `r`'s current at depth 2, binding the spare `ζ`. -/
theorem w_killStep {Δ : TyVarCtx} {Kc : LftCtx} {Y : Finset Lifetime} {ζ ℓ r : Lifetime}
    (hζY : ζ ∉ Y) (hrY : r ∉ Y) (hrζ : r ≠ ζ) (hdead : LftDead Kc (some ℓ)) :
    ExtSubtype D Δ ⟨Kc, {ζ}, ∅, Y⟩ ∅ .regular (wCur ℓ r) (.mutBorrow (some (.free r)) Sty Sty) :=
  .mutBorrow (α := some r) (β := some r) rfl rfl (.refl rfl)
    ⟨fun a ha => by
        cases ha
        simp [ExtLftCtx.forbidden, ExtLftCtx.exists, hrY, hrζ],
     fun a ha => by
        cases ha
        simp [ExtLftCtx.forbidden, ExtLftCtx.exists, hrY, hrζ]⟩
    (.refl rfl rfl (by simp [ExtLftCtx.NoForbidden, Sty, Value.lifetimes]))
    (fold hζY hdead)

end PH

/-! ## `reborrow` under (T°)

`struct S := ∃x. S { alloc : Box<mut_loan x U>, s1 : &x mut U, s2 : &x mut U }` (`U` stands
for `[u32]`). At the forget of `s : &b mut (S | cur)`, `lfts_below_borrows(cur) = {b}`, so `a`
stays a binder and (T°)'s context is today's; the kill-step fold goes through. -/

namespace RB

def x : Lifetime := ⟨"x"⟩

def U : Value := .lit .bool

def S_d : TypeDecl where
  name := "S"
  lifetimes := []
  typeVars := []
  constructors :=
    [{ name := none, «exists» := [x],
       fields := [{ name := some "alloc", type := .box (.mutLoan (some (.free x)) U) },
                  { name := some "s1", type := .mutBorrow (some (.free x)) U U },
                  { name := some "s2", type := .mutBorrow (some (.free x)) U U }] }]
  move := none
  copy := none
  forget := []
  call := []
  lifetimeConstraints := ∅

def D : DeclCtx := ⟨[S_d], []⟩

theorem hasTypeDecl_S : D.HasTypeDecl "S" S_d := by
  simp [DeclCtx.HasTypeDecl, D, S_d]

def Sty : Value := .adt "S" [] []

/-- `s`'s current after `out = &mut (*s).s1`. -/
def cur (a b : Lifetime) : Value :=
  .cons "S" 0 [] [.box (.mutLoan (some (.free a)) U),
    .mutBorrow (some (.free a)) U (.mutLoan (some (.free b)) U),
    .mutBorrow (some (.free a)) U U]

theorem lbb_cur (a b : Lifetime) : lbb (cur a b) = {b} := by
  simp [lbb, cur, Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?, U]

theorem ksCtx_unchanged (Γ : ExtLftCtx) (a b : Lifetime) (hH : Γ.hide ⊆ {a}) (hab : a ≠ b) :
    ksCtx Γ (some b) (cur a b) =
      ⟨(Γ.kill (some b)).ctx, (Γ.kill (some b)).hide, ∅, Γ.consumed ∪ Γ.reveal⟩ := by
  refine ksCtx_eq_of_disjoint _ _ _ ?_
  rw [lbb_cur]
  ext c
  simp only [ExtLftCtx.kill, Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty,
    iff_false, not_and]
  intro hc hcb
  have := hH hc.1
  rw [Finset.mem_singleton] at this
  exact hab (this ▸ hcb)

theorem fieldTypes_S (γ : Lifetime) :
    S_d.fieldTypes 0 [] [] ([γ].map some) =
      [.box (.mutLoan (some (.free γ)) U), .mutBorrow (some (.free γ)) U U,
       .mutBorrow (some (.free γ)) U U] := by
  simp [TypeDecl.fieldTypes, TypeDecl.ctor, TypeDecl.ctorBinders, TypeDecl.ctorExists, S_d,
    Constructor.types, Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg, U, x]

theorem rep3 (c : ExtLftCtx) (k : Fin (List.replicate 3 c).length) :
    (List.replicate 3 c)[k] = c := by
  simp only [Fin.getElem_fin, List.getElem_replicate]

/-- **`reborrow`'s kill-step under (T°)**: the spine fold of `s`'s current at `a`, with
    `mut_loan b U ≤ U` by Dead-Left (`b` is dead in `kill(Γ, b)`). -/
theorem s_killStep {Δ : TyVarCtx} {Kc : LftCtx} {Y : Finset Lifetime} {Α : LftSet}
    {a b : Lifetime} (haY : a ∉ Y) (hdead : LftDead Kc (some b)) :
    ExtSubtype D Δ ⟨Kc, {a}, ∅, Y⟩ Α .regular (cur a b) Sty := by
  have hnf : ∀ {Y' : Finset Lifetime}, a ∉ Y' → ∀ v : Value, v.lifetimes ⊆ {a} →
      (⟨Kc, ∅, ∅, Y'⟩ : ExtLftCtx).NoForbidden v := by
    intro Y' haY v hv
    simp only [ExtLftCtx.NoForbidden, ExtLftCtx.forbidden, ExtLftCtx.exists,
      Finset.union_empty, Finset.empty_union]
    ext c
    simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
    intro hc hcY
    have := hv hc
    rw [Finset.mem_singleton] at this
    exact haY (this ▸ hcY)
  have hnfa : (⟨Kc, ∅, ∅, Y⟩ : ExtLftCtx).NotForbidden (some a) := by
    intro c hc
    cases hc
    simp [ExtLftCtx.forbidden, ExtLftCtx.exists, haY]
  refine .consAdt (T_d := S_d) (n := 0) (αs' := []) (τs := []) (τs' := [])
    (υs := [.box (.mutLoan (some (.free a)) U),
      .mutBorrow (some (.free a)) U (.mutLoan (some (.free b)) U),
      .mutBorrow (some (.free a)) U U])
    (τf := [.box (.mutLoan (some (.free a)) U), .mutBorrow (some (.free a)) U U,
       .mutBorrow (some (.free a)) U U]) (γs := [a])
    (Γs := List.replicate 3 ⟨Kc, ∅, ∅, Y⟩) rfl rfl hasTypeDecl_S rfl rfl
    (fun _ hj => by simp at hj) (by simp [S_d]) rfl (by simp) (by simp)
    (fun _ hi => by simp at hi) (fun _ hj => by simp at hj) (fieldTypes_S a) rfl ?_ rfl ?_
  · refine ⟨fun k => by rw [rep3]; rfl, ?_, ?_,
      fun k j _ => by rw [rep3, rep3]; simp [ExtLftCtx.exists],
      fun k => ?_⟩
    · exact Finset.biUnion_subset.mpr (fun k _ => by rw [rep3]; simp)
    · exact Finset.biUnion_subset.mpr (fun k _ => by rw [rep3]; simp)
    · rw [rep3]
      simp [ExtLftCtx.withHide, ExtLftCtx.exists]
  · intro k hk _
    match k, hk with
    | 0, _ =>
      exact .refl rfl rfl (hnf haY _ (by
        simp [Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?, U]))
    | 1, _ =>
      exact .mutBorrow (α := some a) (β := some a) rfl rfl (.refl rfl) ⟨hnfa, hnfa⟩
        (.refl rfl rfl (hnf (by simp [ExtLftCtx.forbidden, ExtLftCtx.exists, haY]) _
          (by simp [Value.lifetimes, U])))
        (.mutLoanDeadLeft rfl rfl (by decide) hdead
          (.refl rfl rfl (hnf haY _ (by simp [Value.lifetimes, U]))))
    | 2, _ =>
      exact .refl rfl rfl (hnf haY _ (by
        simp [Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?, U]))

end RB

/-! ## Expressiveness: a program today's rules and (T⁻) accept, and (T°) rejects

`struct H := ∃x. H { buf : Box<mut_loan x U>, p : Box<mut_loan x (&x mut U)>,
h : &x mut &x mut U }` and `fn get<'b>(t : &'b mut H) -> &'b mut U { &mut **(*t).h }`.
At the forget of `t`, `x` is on the spine (the lifetime of `h`) *and* below the nested borrow
`h` (its current `&x mut (U | mut_loan b U)`). -/

namespace HX

def x : Lifetime := ⟨"x"⟩

def U : Value := .lit .bool

def bx (α : Lifetime) : Value := .mutBorrow (some (.free α)) U U

def H_d : TypeDecl where
  name := "H"
  lifetimes := []
  typeVars := []
  constructors :=
    [{ name := none, «exists» := [x],
       fields := [{ name := some "buf", type := .box (.mutLoan (some (.free x)) U) },
                  { name := some "p", type := .box (.mutLoan (some (.free x)) (bx x)) },
                  { name := some "h", type := .mutBorrow (some (.free x)) (bx x) (bx x) }] }]
  move := none
  copy := none
  forget := []
  call := []
  lifetimeConstraints := ∅

def D : DeclCtx := ⟨[H_d], []⟩

theorem hasTypeDecl_H : D.HasTypeDecl "H" H_d := by
  simp [DeclCtx.HasTypeDecl, D, H_d]

theorem allCtorsExist_H : D.AllCtorsExist "H" := by
  intro T_d hT_d n hn
  simp only [DeclCtx.HasTypeDecl, D, H_d, List.find?_cons, decide_true,
    Option.some.injEq] at hT_d
  subst hT_d
  simp only [List.length_cons, List.length_nil] at hn
  obtain rfl : n = 0 := by omega
  simp [TypeDecl.ctorExists, TypeDecl.ctor]

def Hty : Value := .adt "H" [] []

def cur (a b : Lifetime) : Value :=
  .cons "H" 0 [] [.box (.mutLoan (some (.free a)) U),
    .box (.mutLoan (some (.free a)) (bx a)),
    .mutBorrow (some (.free a)) (bx a) (.mutBorrow (some (.free a)) U (.mutLoan (some (.free b)) U))]

theorem a_mem_lbb (a b : Lifetime) : a ∈ lbb (cur a b) := by
  simp [lbb, cur, bx, Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?, U]

/-- With `Α = {a}`, (T°) leaves no binder in `t`'s kill-step. -/
theorem ksCtx_hide (Γ : ExtLftCtx) (a b : Lifetime) (hH : Γ.hide ⊆ {a}) :
    (ksCtx Γ (some b) (cur a b)).hide = ∅ := by
  simp only [ksCtx, ExtLftCtx.kill]
  ext c
  simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.notMem_empty, iff_false, not_and,
    not_not]
  intro hc
  have := hH hc.1
  rw [Finset.mem_singleton] at this
  subst this
  exact a_mem_lbb c b

/-- **(T°) rejects `get`**: `t`'s kill-step cannot fold its own spine. -/
theorem t_killStep_rejected {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet} {m : SubtypeMode}
    {a b : Lifetime} (hH : Γ.hide ⊆ {a}) :
    ¬ ExtSubtype D Δ (ksCtx Γ (some b) (cur a b)) Α m (cur a b) Hty :=
  fun h => SubtypeM.not_cons_adt allCtorsExist_H rfl (h.erase (ksCtx_hide Γ a b hH) rfl)

theorem fieldTypes_H (γ : Lifetime) :
    H_d.fieldTypes 0 [] [] ([γ].map some) =
      [.box (.mutLoan (some (.free γ)) U), .box (.mutLoan (some (.free γ)) (bx γ)),
       .mutBorrow (some (.free γ)) (bx γ) (bx γ)] := by
  simp [TypeDecl.fieldTypes, TypeDecl.ctor, TypeDecl.ctorBinders, TypeDecl.ctorExists, H_d,
    Constructor.types, Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg, U, x, bx]

/-- **Today's rules (and (T⁻)) accept `get`**: today's kill-step context `⟨Kc, {a}, ∅, Y⟩`
    folds the spine at `a`; inside `h`'s current, `mut_loan b U ≤ U` by Dead-Left. -/
theorem t_killStep_today {Δ : TyVarCtx} {Kc : LftCtx} {Y : Finset Lifetime} {Α : LftSet}
    {a b : Lifetime} (haY : a ∉ Y) (hdead : LftDead Kc (some b)) :
    ExtSubtype D Δ ⟨Kc, {a}, ∅, Y⟩ Α .regular (cur a b) Hty := by
  have hnf : ∀ {Y' : Finset Lifetime}, a ∉ Y' → ∀ v : Value, v.lifetimes ⊆ {a} →
      (⟨Kc, ∅, ∅, Y'⟩ : ExtLftCtx).NoForbidden v := by
    intro Y' haY v hv
    simp only [ExtLftCtx.NoForbidden, ExtLftCtx.forbidden, ExtLftCtx.exists,
      Finset.union_empty, Finset.empty_union]
    ext c
    simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
    intro hc hcY
    have := hv hc
    rw [Finset.mem_singleton] at this
    exact haY (this ▸ hcY)
  have hnfa : ∀ {Y' : Finset Lifetime}, a ∉ Y' →
      (⟨Kc, ∅, ∅, Y'⟩ : ExtLftCtx).NotForbidden (some a) := by
    intro Y' haY c hc
    cases hc
    simp [ExtLftCtx.forbidden, ExtLftCtx.exists, haY]
  have haY' : a ∉ (⟨Kc, ∅, ∅, Y⟩ : ExtLftCtx).forbidden := by
    simp [ExtLftCtx.forbidden, ExtLftCtx.exists, haY]
  refine .consAdt (T_d := H_d) (n := 0) (αs' := []) (τs := []) (τs' := [])
    (υs := [.box (.mutLoan (some (.free a)) U),
      .box (.mutLoan (some (.free a)) (bx a)),
      .mutBorrow (some (.free a)) (bx a)
        (.mutBorrow (some (.free a)) U (.mutLoan (some (.free b)) U))])
    (τf := [.box (.mutLoan (some (.free a)) U), .box (.mutLoan (some (.free a)) (bx a)),
       .mutBorrow (some (.free a)) (bx a) (bx a)]) (γs := [a])
    (Γs := List.replicate 3 ⟨Kc, ∅, ∅, Y⟩) rfl rfl hasTypeDecl_H rfl rfl
    (fun _ hj => by simp at hj) (by simp [H_d]) rfl (by simp) (by simp)
    (fun _ hi => by simp at hi) (fun _ hj => by simp at hj) (fieldTypes_H a) rfl ?_ rfl ?_
  · refine ⟨fun k => by rw [RB.rep3]; rfl, ?_, ?_,
      fun k j _ => by rw [RB.rep3, RB.rep3]; simp [ExtLftCtx.exists],
      fun k => ?_⟩
    · exact Finset.biUnion_subset.mpr (fun k _ => by rw [RB.rep3]; simp)
    · exact Finset.biUnion_subset.mpr (fun k _ => by rw [RB.rep3]; simp)
    · rw [RB.rep3]
      simp [ExtLftCtx.withHide, ExtLftCtx.exists]
  · intro k hk _
    match k, hk with
    | 0, _ =>
      exact .refl rfl rfl (hnf haY _ (by
        simp [Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?, U]))
    | 1, _ =>
      exact .refl rfl rfl (hnf haY _ (by
        simp [Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?, U, bx]))
    | 2, _ =>
      exact .mutBorrow (α := some a) (β := some a) rfl rfl (.refl rfl) ⟨hnfa haY, hnfa haY⟩
        (.refl rfl rfl (hnf haY' _ (by
          simp [Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?, U, bx])))
        (.mutBorrow (α := some a) (β := some a) rfl rfl (.refl rfl) ⟨hnfa haY, hnfa haY⟩
          (.refl rfl rfl (hnf haY' _ (by simp [Value.lifetimes, U])))
          (.mutLoanDeadLeft rfl rfl (by decide) hdead
            (.refl rfl rfl (hnf haY _ (by simp [Value.lifetimes, U])))))

end HX

/-! ## Variant (T°∩): bind only lifetimes that occur on the spine at a checked position -/

/-- `lfts_spine(τ)`: lifetimes at positions where every extended rule checks `∉ forbidden`,
    outside the currents of nested mutable borrows (resp. `τ_p` of reserved borrows, `τ_c` of
    reserved loans). Sealed parts (promises, shared contents, type arguments, function
    pointers) count fully. The reserved borrow's first lifetime is excluded
    (ExtForgettable-ReservedBorrow does not check it); `if-then-else` intersects. -/
def spl : Value → Finset Lifetime
  | .lit _ => ∅
  | .var _ => ∅
  | .tuple τs => τs.foldl (fun acc τ => acc ∪ spl τ) ∅
  | .mutBorrow α τ_p _ => LftVar.freeLifetimes α ∪ τ_p.lifetimes
  | .shrBorrow α τ => LftVar.freeLifetimes α ∪ τ.lifetimes
  | .mutLoan α τ => LftVar.freeLifetimes α ∪ spl τ
  | .shrLoan α τ => LftVar.freeLifetimes α ∪ spl τ
  | .resBorrow _ _ β τ_f => LftVar.freeLifetimes β ∪ τ_f.lifetimes
  | .resLoan α τ_p _ β τ_f =>
      LftVar.freeLifetimes α ∪ τ_p.lifetimes ∪ LftVar.freeLifetimes β ∪ spl τ_f
  | .box τ => spl τ
  | .adt _ αs τs => (αs.flatMap (fun α => (LftVar.toFree? α).toList)).toFinset ∪
      τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅
  | .cons _ _ _ υs => υs.foldl (fun acc υ => acc ∪ spl υ) ∅
  | .bot _ => ∅
  | .fnPtr n C τs τ => (Value.fnPtr n C τs τ).lifetimes
  | .symbolic _ _ => ∅
  | .ifThenElse _ τ₀ τ₁ => spl τ₀ ∩ spl τ₁

noncomputable def ksCtxI (Γ : ExtLftCtx) (β : Option Lifetime) (τ_c : Value) : ExtLftCtx :=
  ⟨(Γ.kill β).ctx, (Γ.kill β).hide ∩ spl τ_c, ∅,
    Γ.consumed ∪ Γ.reveal ∪ ((Γ.kill β).hide \ spl τ_c)⟩

theorem ksCtxI_eq_of_subset (Γ : ExtLftCtx) (β : Option Lifetime) (τ_c : Value)
    (h : (Γ.kill β).hide ⊆ spl τ_c) :
    ksCtxI Γ β τ_c = ⟨(Γ.kill β).ctx, (Γ.kill β).hide, ∅, Γ.consumed ∪ Γ.reveal⟩ := by
  simp only [ksCtxI, Finset.inter_eq_left.mpr h, Finset.sdiff_eq_empty_iff_subset.mpr h,
    Finset.union_empty]

/-- (T°∩) refuses the phantom G5-K step 2: the spare `ζ` is not on `w`'s spine. -/
theorem PH_rejected {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet} {m : SubtypeMode}
    {ℓ r w ζ : Lifetime} (hH : Γ.hide ⊆ {ζ}) (hζ : ζ ≠ r) :
    ¬ ExtSubtype PH.D Δ (ksCtxI Γ (some w) (PH.wCur ℓ r)) Α m (PH.wCur ℓ r)
      (.mutBorrow (some (.free r)) PH.Sty PH.Sty) := by
  intro h
  have hall : PH.D.AllCtorsExist "S" := by
    intro T_d hT_d n hn
    simp only [DeclCtx.HasTypeDecl, PH.D, PH.S_d, PH.OB_d, List.find?_cons, decide_true,
      Option.some.injEq] at hT_d
    subst hT_d
    simp only [List.length_cons, List.length_nil] at hn
    obtain rfl : n = 0 := by omega
    simp [TypeDecl.ctorExists, TypeDecl.ctor]
  have hh : (ksCtxI Γ (some w) (PH.wCur ℓ r)).hide = ∅ := by
    simp only [ksCtxI, ExtLftCtx.kill]
    ext c
    simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
    intro hc hs
    have := hH hc.1
    rw [Finset.mem_singleton] at this
    subst this
    simp [spl, PH.wCur, PH.Sty, Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?] at hs
    exact hζ hs
  exact SubtypeM.not_cur_fold hall (h.erase hh rfl)

/-- (T°∩) keeps `get` (HX): `a` is on `t`'s spine, so the context is today's. -/
theorem HX_kept (Γ : ExtLftCtx) (a b : Lifetime) (hH : Γ.hide ⊆ {a}) :
    ksCtxI Γ (some b) (HX.cur a b) =
      ⟨(Γ.kill (some b)).ctx, (Γ.kill (some b)).hide, ∅, Γ.consumed ∪ Γ.reveal⟩ := by
  refine ksCtxI_eq_of_subset _ _ _ (fun c hc => ?_)
  have := hH (Finset.mem_of_mem_inter_left (by simpa [ExtLftCtx.kill] using hc))
  rw [Finset.mem_singleton] at this
  subst this
  simp [spl, HX.cur, HX.bx, Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?, HX.U]

/-- (T°∩) keeps `reborrow`. -/
theorem RB_kept (Γ : ExtLftCtx) (a b : Lifetime) (hH : Γ.hide ⊆ {a}) :
    ksCtxI Γ (some b) (RB.cur a b) =
      ⟨(Γ.kill (some b)).ctx, (Γ.kill (some b)).hide, ∅, Γ.consumed ∪ Γ.reveal⟩ := by
  refine ksCtxI_eq_of_subset _ _ _ (fun c hc => ?_)
  have := hH (Finset.mem_of_mem_inter_left (by simpa [ExtLftCtx.kill] using hc))
  rw [Finset.mem_singleton] at this
  subst this
  simp [spl, RB.cur, Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?, RB.U]

end KSSide
end BorrowCheck.BC

end

/--
info: 'BorrowCheck.BC.KSSide.VA.w_killStep_rejected_ks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BorrowCheck.BC.KSSide.VA.w_killStep_rejected_ks

/--
info: 'BorrowCheck.BC.KSSide.PH.w_killStep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BorrowCheck.BC.KSSide.PH.w_killStep

/--
info: 'BorrowCheck.BC.KSSide.RB.s_killStep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BorrowCheck.BC.KSSide.RB.s_killStep

/--
info: 'BorrowCheck.BC.KSSide.HX.t_killStep_rejected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BorrowCheck.BC.KSSide.HX.t_killStep_rejected

/--
info: 'BorrowCheck.BC.KSSide.HX.t_killStep_today' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BorrowCheck.BC.KSSide.HX.t_killStep_today

/--
info: 'BorrowCheck.BC.KSSide.PH_rejected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BorrowCheck.BC.KSSide.PH_rejected
