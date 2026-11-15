import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Proofs.ForgetInversion
import BorrowCheck.BC.Proofs.MoveTransport
import BorrowCheck.LLBCA.Proofs.Sim.Environment.SelfCoverSubtype

/-! Scratch (never imported, never committed): `reports/p19-refute-cp27.md`, O-θ-rev.
L3-fold (`P19InstFold.lean`) after a reveal of the recorded `η`: once `η` is live but no
longer hidden, `covers(Γ, τ_f, τ_c)` fails for **every** path, whatever its instantiations
(they must be hidden, hence differ from `η`, and `mut_loan η P ≤ mut_loan θ P` needs `η ≤ θ`,
which an unconstrained hidden `θ` never satisfies). -/

set_option linter.unusedSimpArgs false

namespace BorrowCheck.BC.P19R27Rev

abbrev d : Lifetime := ⟨"d"⟩
abbrev γ : Lifetime := ⟨"g"⟩
abbrev X : Value := .var "X"

abbrev Vd : TypeDecl where
  name := "V"
  lifetimes := [⟨d, .invariant⟩]
  typeVars := [⟨"X", .invariant⟩]
  constructors :=
    [{ name := none, «exists» := [], fields := [] },
     { name := none, «exists» := [γ],
       fields := [{ name := none,
                    type := .box (.mutLoan (some (.free d))
                      (.tuple [.box (.adt "V" [some (.free d)] [X]),
                               .box (.mutLoan (some (.free γ)) X)])) },
                  { name := none, type := .mutBorrow (some (.free γ)) X X },
                  { name := none, type := .box (.mutLoan (some (.free γ)) X) }] }]
  «move» := some [false]
  «copy» := none
  forget := [true]
  call := [true]
  lifetimeConstraints := ∅

abbrev D : DeclCtx := ⟨[Vd], []⟩

theorem wfV : Vd.WellFormed D := by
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
    | 1, _, 0, _ => simp [TypeDecl.ctorExists, TypeDecl.ctor, Value.restrictedLfts,
        Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?]
    | 1, _, 1, _ => simp [TypeDecl.ctorExists, TypeDecl.ctor, Value.restrictedLfts,
        Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?]
    | 1, _, 2, _ => simp [TypeDecl.ctorExists, TypeDecl.ctor, Value.restrictedLfts,
        Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?]

theorem wf : D.WellFormed := by
  refine ⟨?_, fun _ h => by simp at h, by decide, by decide⟩
  intro T_d h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  subst h
  exact wfV

theorem hasV : D.HasTypeDecl "V" Vd := by simp [DeclCtx.HasTypeDecl, List.find?]

abbrev P : Value := .var "P"
abbrev δ : Lifetime := ⟨"e"⟩
abbrev η : Lifetime := ⟨"h"⟩
abbrev VδP : Value := .adt "V" ([some δ].map LftVar.ofOpt) [P]
abbrev τf : Value := .tuple [.box VδP, .box (.mutLoan (some (.free η)) P)]
abbrev τc : Value := .tuple [.box VδP, .box P]

/-- The slot `s` read at an instantiation whose head is `θ`. -/
abbrev Cθ (θ : Lifetime) : Value := .tuple [.box VδP, .box (.mutLoan (some (.free θ)) P)]
abbrev sθ (θ : Lifetime) : Value := .box (.mutLoan (some (.free δ)) (Cθ θ))
abbrev bθ (θ : Lifetime) : Value := .mutBorrow (some (.free θ)) P P
abbrev tθ (θ : Lifetime) : Value := .box (.mutLoan (some (.free θ)) P)

def Δ1 : LLBCA.TyVarCtx := ⟨fun a => if a = "P" then some (.var "P") else none, {⟨"P", .move⟩}⟩

theorem fieldTypes_V (θ : Lifetime) (rest : List Lifetime) :
    Vd.fieldTypes 1 [some δ] [P] ((θ :: rest).map some) = [sθ θ, bθ θ, tθ θ] := by
  simp (config := {decide := true}) [TypeDecl.fieldTypes, TypeDecl.ctor, Constructor.types,
    Value.substDecl, TypeDecl.ctorBinders, TypeDecl.ctorExists, TypeDecl.tyArg,
    TypeDecl.substLftVar, TypeDecl.lftArg, List.findIdx?_cons]


theorem fieldTypes_V_none (n : Nat) (h : n ≠ 1) (γs : List (Option Lifetime)) :
    Vd.fieldTypes n [some δ] [P] γs = [] := by
  rcases n with _ | _ | n
  · simp [TypeDecl.fieldTypes, TypeDecl.ctor, Constructor.types]
  · exact absurd rfl h
  · simp [TypeDecl.fieldTypes, TypeDecl.ctor, Constructor.types]

/-- The types `uread` reaches from `τ_c` along a path whose instantiations lie in `H`. -/
def Base : List Value := [τc, .box VδP, VδP, .box P, P]
def Fam (θ : Lifetime) : List Value :=
  [sθ θ, .mutLoan (some (.free δ)) (Cθ θ), Cθ θ, bθ θ, tθ θ, .mutLoan (some (.free θ)) P]
def R (H : Finset Lifetime) (r : Value) : Prop := r ∈ Base ∨ ∃ θ ∈ H, r ∈ Fam θ

theorem R_base {H : Finset Lifetime} {r : Value} (h : r ∈ Base) : R H r := Or.inl h
theorem R_fam {H : Finset Lifetime} {r : Value} {θ : Lifetime} (hθ : θ ∈ H) (h : r ∈ Fam θ) :
    R H r := Or.inr ⟨θ, hθ, h⟩

open LLBCA in
theorem reads_in {H : Finset Lifetime} {τ r : Value} {Q : List SelfCover.UProj}
    (h : SelfCover.URead D τ Q r) :
    (∀ {n k : Nat} {ηs : List Lifetime}, .ctorField n k ηs ∈ Q → ∀ θ ∈ ηs, θ ∈ H) →
    R H τ → R H r := by
  induction h with
  | nil he => intro _ hτ; subst he; exact hτ
  | mutLoan he _ _ ih =>
      intro hQ hτ; subst he; apply ih hQ
      rcases hτ with hb | ⟨θ, hθ, hf⟩
      · simp [Base] at hb
      · simp only [Fam, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with h | h | h | h | h | h <;> simp only [reduceCtorEq, Value.mutLoan.injEq] at h
        · rw [h.2]; exact R_fam hθ (by simp [Fam])
        · rw [h.2]; exact R_base (by simp [Base])
  | shrLoan he _ _ ih =>
      intro _ hτ; subst he
      rcases hτ with hb | ⟨θ, hθ, hf⟩ <;> simp [Base, Fam] at *
  | resLoan he _ _ ih =>
      intro _ hτ; subst he
      rcases hτ with hb | ⟨θ, hθ, hf⟩ <;> simp [Base, Fam] at *
  | box he hQ' _ ih =>
      intro hQ hτ; subst he; subst hQ'
      apply ih (fun hm => hQ (List.mem_cons_of_mem _ hm))
      rcases hτ with hb | ⟨θ, hθ, hf⟩
      · simp only [Base, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with h | h | h | h | h <;> simp only [reduceCtorEq, Value.box.injEq] at h
        · rw [h]; exact R_base (by simp [Base])
        · rw [h]; exact R_base (by simp [Base])
      · simp only [Fam, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with h | h | h | h | h | h <;> simp only [reduceCtorEq, Value.box.injEq] at h
        · rw [h]; exact R_fam hθ (by simp [Fam])
        · rw [h]; exact R_fam hθ (by simp [Fam])
  | mutBorrow he hQ' _ ih =>
      intro hQ hτ; subst he; subst hQ'
      apply ih (fun hm => hQ (List.mem_cons_of_mem _ hm))
      rcases hτ with hb | ⟨θ, hθ, hf⟩
      · simp [Base] at hb
      · simp only [Fam, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with h | h | h | h | h | h <;> simp only [reduceCtorEq, Value.mutBorrow.injEq] at h
        rw [h.2.2]; exact R_base (by simp [Base])
  | resBorrow he _ _ ih =>
      intro _ hτ; subst he
      rcases hτ with hb | ⟨θ, hθ, hf⟩ <;> simp [Base, Fam] at *
  | @tuple τ0 τ_k τ' τs k Q Q' he hQ' hk _ ih =>
      intro hQ hτ; subst he; subst hQ'
      apply ih (fun hm => hQ (List.mem_cons_of_mem _ hm))
      rcases hτ with hb | ⟨θ, hθ, hf⟩
      · simp only [Base, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with h | h | h | h | h <;> simp only [reduceCtorEq, Value.tuple.injEq] at h
        subst h
        match k, hk with
        | 0, hk => simp at hk; subst hk; exact R_base (by simp [Base])
        | 1, hk => simp at hk; subst hk; exact R_base (by simp [Base])
      · simp only [Fam, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with h | h | h | h | h | h <;> simp only [reduceCtorEq, Value.tuple.injEq] at h
        subst h
        match k, hk with
        | 0, hk => simp at hk; subst hk; exact R_base (by simp [Base])
        | 1, hk => simp at hk; subst hk; exact R_fam hθ (by simp [Fam])
  | cons he _ _ _ ih =>
      intro _ hτ; subst he
      rcases hτ with hb | ⟨θ, hθ, hf⟩ <;> simp [Base, Fam] at *
  | @adt τ0 τ_k τ' T T_d n k αs τs ηs Q Q' he hQ' hd hle hk _ ih =>
      intro hQ hτ; subst he; subst hQ'
      apply ih (fun hm => hQ (List.mem_cons_of_mem _ hm))
      have hτ' : Value.adt T (αs.map LftVar.ofOpt) τs = VδP := by
        rcases hτ with hb | ⟨θ, hθ, hf⟩
        · simp only [Base, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with h | h | h | h | h <;> first | exact h | simp only [reduceCtorEq] at h
        · simp only [Fam, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with h | h | h | h | h | h <;> simp only [reduceCtorEq] at h
      simp only [Value.adt.injEq] at hτ'
      obtain ⟨rfl, h1, rfl⟩ := hτ'
      have : αs = [some δ] := by
        have h2 := congrArg (List.map LftVar.toFree?) h1
        simp only [List.map_map, Function.comp_def, LftVar.toFree?_ofOpt, List.map_id',
          List.map_cons, List.map_nil] at h2
        exact h2.trans rfl
      subst this
      simp [DeclCtx.HasTypeDecl, List.find?] at hd
      subst hd
      by_cases hn : n = 1
      · subst hn
        cases ηs with
        | nil => simp [TypeDecl.ctorExists, TypeDecl.ctor] at hle
        | cons θ rest =>
            have hθ : θ ∈ H := hQ (List.mem_cons_self) θ List.mem_cons_self
            rw [fieldTypes_V] at hk
            match k, hk with
            | 0, hk => simp at hk; subst hk; exact R_fam hθ (by simp [Fam])
            | 1, hk => simp at hk; subst hk; exact R_fam hθ (by simp [Fam])
            | 2, hk => simp at hk; subst hk; exact R_fam hθ (by simp [Fam])
      · rw [fieldTypes_V_none n hn] at hk; simp at hk

abbrev mlη : Value := .mutLoan (some (.free η)) P

theorem P_wf : P.WellFormed D Δ1.toBC :=
  .var rfl (by simp [Δ1, LLBCA.TyVarCtx.toBC, LLBCA.TyVarCtx.Contains])

theorem mlη_wf : mlη.WellFormed D Δ1.toBC := .mutLoan (α := some η) rfl P_wf

theorem P_not_forget : ¬ TyVarForget Δ1.toBC "P" := by
  simp [TyVarForget, Δ1, LLBCA.TyVarCtx.toBC]

theorem P_moveable : P.isMoveable D Δ1.toBC :=
  .var rfl (by simp [TyVarMove, Δ1, LLBCA.TyVarCtx.toBC])

theorem mlη_not_forgettable {Γ : LftCtx} {Α : LftSet} {inside : Bool}
    (hf : Forgettable D Δ1.toBC Γ Α inside mlη) : False := by
  have hH := hf.forgetHead wf mlη_wf
  simp only [ForgetHead] at hH
  exact P_not_forget hH.2.2

/-- `mut_loan η P` is below no moveable type while `η` is live. -/
theorem no_sub_ml {Γ : LftCtx} {Α : LftSet} {σ : Value} (hη : η ∈ Γ.live)
    (hmv : σ.isMoveable D Δ1.toBC) (h : SubtypeTF D Δ1.toBC Γ Α mlη σ) : False := by
  rcases Subtype.isMoveable_inv_mutLoan (α := some η) h hmv with hf | ⟨hα, -⟩
  · exact mlη_not_forgettable hf
  · rcases hα with hα | hα
    · simp at hα
    · cases hα with
      | mem hn => exact hn hη

/-- `Box<mut_loan η P> ≤ Box<σ'>` fails for a moveable `σ'`. -/
theorem no_sub_box {Γ : LftCtx} {Α : LftSet} {σ' : Value} (hη : η ∈ Γ.live)
    (hmv : σ'.isMoveable D Δ1.toBC) (h : SubtypeTF D Δ1.toBC Γ Α (.box mlη) (.box σ')) :
    False := by
  cases h
  all_goals first
    | (simp at *; done)
    | skip
  case refl he =>
    simp only [Value.box.injEq] at he
    subst he
    cases hmv with
    | @mutLoan v α τ he' hn _ =>
        cases α with
        | none => simp at he'
        | some a => simp at hn
    | _ => simp_all
  case box =>
    simp only [Value.box.injEq] at *
    subst_vars
    exact no_sub_ml hη hmv ‹_›

theorem tf_wf : τf.WellFormed D Δ1.toBC := by
  refine .tuple rfl (fun τ hτ => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
  rcases hτ with rfl | rfl
  · refine .box rfl (.adt (T_d := Vd) (αs := [some δ]) rfl hasV rfl rfl (fun τ hτ => ?_))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    subst hτ
    exact P_wf
  · exact .box rfl mlη_wf


/-- Into an unconstrained lifetime `θ`, only `θ` itself and dead lifetimes are `≤`. -/
theorem le_unconstrained {Γ : LftCtx} {θ : Lifetime}
    (hθ : ∀ c ∈ Γ.constraints, c.shorter ≠ θ ∧ c.longer ≠ θ) {x y : Option Lifetime}
    (h : LftLe Γ x y) : y = some θ → x = some θ ∨ LftDead Γ x := by
  induction h with
  | refl he => intro hy; exact Or.inl (he.trans hy)
  | @assum α β hc =>
      intro hy
      simp only [Option.some.injEq] at hy
      subst hy
      exact absurd rfl (hθ _ hc).2
  | trans h₁ _ ih₁ ih₂ =>
      intro hy
      rcases ih₂ hy with hb | hd
      · exact ih₁ hb
      · exact Or.inr (hd.leDead h₁)
  | deadLe hd => intro _; exact Or.inr hd

/-- `mut_loan η P ≤ mut_loan θ P` fails for an unconstrained `θ ≠ η` while `η` is live. -/
theorem no_sub_ml_ml {Γ : LftCtx} {Α : LftSet} {θ : Lifetime} (hη : η ∈ Γ.live) (hne : θ ≠ η)
    (hθ : ∀ c ∈ Γ.constraints, c.shorter ≠ θ ∧ c.longer ≠ θ)
    (h : SubtypeTF D Δ1.toBC Γ Α mlη (.mutLoan (some (.free θ)) P)) : False := by
  cases h
  all_goals first
    | (simp at *; done)
    | skip
  case refl he =>
    simp only [Value.mutLoan.injEq, Option.some.injEq, LftVar.free.injEq, and_true] at he
    exact hne he.symm
  case mutLoan α β τ τ' hle _ hA hB =>
    cases α <;> cases β <;> simp [Bind.bind, Option.bind, Pure.pure] at hA hB
    obtain ⟨rfl, rfl⟩ := hA
    obtain ⟨rfl, rfl⟩ := hB
    rcases le_unconstrained hθ hle rfl with h | h
    · exact hne (by simpa using h.symm)
    · cases h with
      | mem hn => exact hn hη
  case mutLoanDeadLeft α τ τ' hd _ hA _ =>
    cases α <;> simp [Bind.bind, Option.bind, Pure.pure] at hA
    obtain ⟨rfl, rfl⟩ := hA
    cases hd with
    | mem hn => exact hn hη
  case mutLoanRight α τ τ' _ hf hA _ =>
    subst hA
    exact mlη_not_forgettable hf
  case mutLoanSame α τ τ' hs hA hB =>
    subst hA
    cases α <;> simp [Bind.bind, Option.bind, Pure.pure] at hB
    all_goals
      first
        | (obtain ⟨-, rfl⟩ := hB; exact no_sub_ml hη P_moveable hs)

/-- `Box<mut_loan η P> ≤ Box<mut_loan θ P>` fails likewise. -/
theorem no_sub_box_ml {Γ : LftCtx} {Α : LftSet} {θ : Lifetime} (hη : η ∈ Γ.live) (hne : θ ≠ η)
    (hθ : ∀ c ∈ Γ.constraints, c.shorter ≠ θ ∧ c.longer ≠ θ)
    (h : SubtypeTF D Δ1.toBC Γ Α (.box mlη) (.box (.mutLoan (some (.free θ)) P))) : False := by
  cases h
  all_goals first
    | (simp at *; done)
    | skip
  case refl he =>
    simp only [Value.box.injEq, Value.mutLoan.injEq, Option.some.injEq, LftVar.free.injEq,
      and_true] at he
    exact hne he.symm
  case box =>
    simp only [Value.box.injEq] at *
    subst_vars
    exact no_sub_ml_ml hη hne hθ ‹_›

/-- `τ_f` is below no stripped read of `τ_c` along a path instantiated in `H ∌ η`, all of whose
    lifetimes are unconstrained. -/
theorem no_sub_read {Γ : LftCtx} {Α : LftSet} {H : Finset Lifetime} {r : Value}
    (hη : η ∈ Γ.live) (hηH : η ∉ H)
    (hH : ∀ θ ∈ H, ∀ c ∈ Γ.constraints, c.shorter ≠ θ ∧ c.longer ≠ θ) (hr : R H r)
    (h : Subtype D Δ1.toBC Γ Α τf (LLBCA.SelfCover.strip r)) : False := by
  have htf := Subtype.toTransFree wf tf_wf h
  rcases hr with hb | ⟨θ, hθ, hf⟩
  · simp only [Base, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> simp only [LLBCA.SelfCover.strip] at htf
    all_goals
      cases htf
      all_goals first
        | (simp at *; done)
        | skip
    rename_i τs τs' _ hall e0 e1
    simp only [τf, τc, Value.tuple.injEq] at e0 e1
    subst e0; subst e1
    have h1 := hall 1 (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
    exact no_sub_box hη P_moveable h1
  · have hne : θ ≠ η := fun he => hηH (he ▸ hθ)
    simp only [Fam, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [LLBCA.SelfCover.strip] at htf
    all_goals
      cases htf
      all_goals first
        | (simp at *; done)
        | skip
    all_goals
      first
        | (rename_i e; simp [Cθ] at e; exact hne e.symm)
        | (rename_i τs τs' _ hall e0 e1
           simp only [τf, Cθ, Value.tuple.injEq] at e0 e1
           subst e0; subst e1
           have h1 := hall 1 (by simp)
           simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
           exact no_sub_box_ml hη hne (hH θ hθ) h1)

theorem readsIter_in {H : Finset Lifetime} {Q : List LLBCA.SelfCover.UProj} {k : Nat} {r : Value}
    (hQ : ∀ {n k : Nat} {ηs : List Lifetime}, .ctorField n k ηs ∈ Q → ∀ θ ∈ ηs, θ ∈ H)
    (h : LLBCA.SelfCover.UReadIter D τc Q k r) : R H r := by
  induction h with
  | zero he => subst he; exact R_base (by simp [Base])
  | succ _ hr ih => exact reads_in hr hQ ih

/-- **O-θ-rev is decisive.** In the L3-fold state, once the recorded `η` is revealed (live, not
    hidden; the hidden lifetimes unconstrained, as `hidden_wf` requires), `covers(Γ, τ_f, τ_c)`
    fails: no fallback, and along every path whose instantiations are hidden every deep read of
    `τ_c` is above `τ_f` only if `η ≤ θ` for some hidden `θ`. -/
theorem not_covers_revealed (Γ : LLBCA.LftCtx) (hη : η ∈ Γ.toLftCtx.live) (hηh : η ∉ Γ.hidden)
    (hunc : ∀ θ ∈ Γ.hidden, ∀ c ∈ Γ.toLftCtx.constraints, c.shorter ≠ θ ∧ c.longer ≠ θ) :
    ¬ LLBCA.SelfCover.Covers D Δ1 Γ τf τc := by
  rintro (⟨τ', Α, Α', hs, hf⟩ | ⟨Q, k₀, -, hQ, hall⟩)
  · have hs' := SubtypeM.mono_alpha hs (Finset.subset_union_left (s₂ := Α'))
    have hf' := Forgettable.mono_alpha hf (Finset.subset_union_right (s₁ := Α))
    have hτ : Forgettable D Δ1.toBC Γ.toLftCtx (Α ∪ Α') true τf := .subtype hs' hf'
    have hH := hτ.forgetHead wf tf_wf
    simp only [ForgetHead] at hH
    have hb := hH (.box mlη) (by simp)
    have hbw : (Value.box mlη).WellFormed D Δ1.toBC := .box rfl mlη_wf
    have hH2 := hb.forgetHead wf hbw
    simp only [ForgetHead] at hH2
    exact mlη_not_forgettable hH2
  · obtain ⟨⟨τ, hτ⟩, hgood⟩ := hall k₀ le_rfl
    obtain ⟨Α, hs⟩ := hgood τ hτ
    have hQ' : ∀ {n k : Nat} {ηs : List Lifetime}, .ctorField n k ηs ∈ Q → ∀ θ ∈ ηs,
        θ ∈ Γ.hidden := fun hm θ hθ => hQ hm (List.mem_toFinset.mpr hθ)
    exact no_sub_read hη hηh hunc (readsIter_in hQ' hτ) hs

/-- info: 'BorrowCheck.BC.P19R27Rev.not_covers_revealed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms not_covers_revealed

end BorrowCheck.BC.P19R27Rev
