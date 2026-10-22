module

public import BorrowCheck.BC.Proofs.WeakenExcept
public import BorrowCheck.BC.Proofs.HR.DeclExtend
public import BorrowCheck.BC.Proofs.HR.Ctx
public import BorrowCheck.BC.Proofs.VarianceRename
public import BorrowCheck.BC.Proofs.WFReopen
public import BorrowCheck.BC.Proofs.TyVars

/-!
# Variance soundness under a function-pointer binder

Helpers for the function-pointer case of variance soundness
(`WfVariance.substDeclBoth_nodes`, `Variance.lean`). The components of a
function pointer are compared opened at fresh lifetimes `γ⃗`; under the
instantiation of a declaration `T_d` these become extra binders of the
extended declaration `T_d.extendLfts γ⃗`, instantiated by themselves
(`Value.substDecl_openBody_extendOpt`). The variance premises transfer to the
extended declaration (`WfVariance.extendLfts`), and the two instantiated
function pointers are related by `SharedSubtype-FnPtr` / `Subtype-FnPtr` once
their opened components and constraints are
(`SharedSubtype.fnPtr_substDecl`, `Subtype.fnPtr_substDecl`).
-/

@[expose] public section

namespace BorrowCheck.BC

/-- The lifetime arguments of the extended instantiation. -/
theorem TypeDecl.lftArg_extendArgsOpt {U : TypeDecl} {βs : List (Option Lifetime)}
    {ext : List Lifetime} {a : Lifetime} :
    (U.extendLfts ext).lftArg (U.extendArgsOpt βs ext) a =
      if a ∈ U.boundLifetimes then U.lftArg βs a else if a ∈ ext then some a else none := by
  have key := TypeDecl.lftArg_map (T_d := U.extendLfts ext) (αs := U.extendArgsOpt βs ext)
    (f := LftVar.ofOpt) rfl (α := a)
  rw [← TypeDecl.extendArgs_map_ofOpt] at key
  split_ifs with hb he
  · rw [TypeDecl.lftArg_extend_of_bound hb, ← TypeDecl.lftArg_map (f := LftVar.ofOpt) rfl] at key
    exact LftVar.ofOpt_inj.mp key
  · rw [TypeDecl.lftArg_extend_of_fresh hb he] at key
    exact LftVar.ofOpt_inj.mp (by rw [key]; rfl)
  · rw [TypeDecl.lftArg_extend_none hb he] at key
    exact LftVar.ofOpt_inj.mp (by rw [key]; rfl)

/-- A lifetime argument instantiating a binder is one of the arguments. -/
theorem TypeDecl.lftArg_some_mem {L : Type} {T_d : TypeDecl} {αs : List (Option L)}
    {γ : Lifetime} {x : L} (h : T_d.lftArg αs γ = some x) : some x ∈ αs := by
  unfold TypeDecl.lftArg at h
  split at h
  · rename_i i _
    cases hi : αs[i]? with
    | none => rw [hi] at h; cases h
    | some y =>
        rw [hi, Option.getD_some] at h
        subst h
        exact List.mem_of_getElem? hi
  · cases h

/-- A type argument is one of the arguments. -/
theorem TypeDecl.tyArg_some_mem {T_d : TypeDecl} {τs : List Value} {a : String} {v : Value}
    (h : T_d.tyArg τs a = some v) : v ∈ τs := by
  unfold TypeDecl.tyArg at h
  split at h
  · exact List.mem_of_getElem? h
  · cases h

theorem TypeDecl.boundLifetimes_extendLfts_iff {U : TypeDecl} {e : List Lifetime}
    {x : Lifetime} :
    x ∈ (U.extendLfts e).boundLifetimes ↔ x ∈ U.boundLifetimes ∨ x ∈ e := by
  simp [TypeDecl.boundLifetimes, TypeDecl.extendLfts]

/-- A lifetime used consistently with the variances of `T_d` is used consistently
    with those of any extension of `T_d` (the new binders are invariant). -/
theorem WfVarLft.extendLfts {T_d : TypeDecl} {γs : List Lifetime} {α : Option Lifetime}
    {q : Variance} (h : WfVarLft T_d α q) : WfVarLft (T_d.extendLfts γs) α q := by
  rcases α with _ | a
  · trivial
  · simp only [WfVarLft] at h ⊢
    rcases h with ha | ⟨i, hi, hname, hle⟩
    · by_cases hγ : a ∈ γs
      · right
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hγ
        have hlt : T_d.lifetimes.length + j < (T_d.extendLfts γs).lifetimes.length := by
          simp [TypeDecl.extendLfts]; omega
        refine ⟨T_d.lifetimes.length + j, hlt, ?_, ?_⟩
        · simp [TypeDecl.extendLfts, List.getElem_append_right]
        · simp only [TypeDecl.extendLfts, List.getElem_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem_map]
          cases q with
          | covariant => trivial
          | contravariant => trivial
          | invariant => trivial
      · left
        intro hm
        rcases TypeDecl.boundLifetimes_extendLfts_iff.mp hm with h' | h'
        · exact ha h'
        · exact hγ h'
    · right
      have hlt : i < (T_d.extendLfts γs).lifetimes.length := by
        simp [TypeDecl.extendLfts]; omega
      refine ⟨i, hlt, ?_, ?_⟩
      · simp only [TypeDecl.extendLfts, List.getElem_append_left hi]; exact hname
      · simp only [TypeDecl.extendLfts, List.getElem_append_left hi]; exact hle

/-- **Variance conditions survive extending the declaration** with fresh
    (invariant) lifetime binders. -/
theorem WfVariance.extendLfts {D : DeclCtx} {γs : List Lifetime} :
    ∀ (N : Nat) {sh : Bool} {p : Variance} {T_d : TypeDecl} (τ : Value), τ.nodes < N →
      WfVariance D sh p T_d τ → WfVariance D sh p (T_d.extendLfts γs) τ := by
  intro N
  induction N with
  | zero => intro _ _ _ τ hN; exact absurd hN (Nat.not_lt_zero _)
  | succ N IH =>
  intro sh p T_d τ hN h
  cases h with
  | lit heq => exact .lit heq
  | var hi heq hname hle => exact .var hi heq hname hle
  | @tuple _ _ _ _ vs heq hvs =>
      subst heq
      simp only [Value.nodes] at hN
      exact .tuple rfl (fun i hi =>
        IH _ (by have := Values.nodes_getElem_le vs i hi; omega) (hvs i hi))
  | mutBorrow heq hα hp hc =>
      subst heq
      simp only [Value.nodes] at hN
      exact .mutBorrow rfl hα.extendLfts (IH _ (by omega) hp) (IH _ (by omega) hc)
  | shrBorrow heq hα h₀ =>
      subst heq
      simp only [Value.nodes] at hN
      exact .shrBorrow rfl hα.extendLfts (IH _ (by omega) h₀)
  | mutLoan heq hα h₀ =>
      subst heq
      simp only [Value.nodes] at hN
      exact .mutLoan rfl hα.extendLfts (IH _ (by omega) h₀)
  | resBorrow heq hα hβ hp hf =>
      subst heq
      simp only [Value.nodes] at hN
      exact .resBorrow rfl hα.extendLfts hβ.extendLfts (IH _ (by omega) hp)
        (IH _ (by omega) hf)
  | resLoan heq hα hβ hp hc hf =>
      subst heq
      simp only [Value.nodes] at hN
      exact .resLoan rfl hα.extendLfts hβ.extendLfts (fun hs => IH _ (by omega) (hp hs))
        (IH _ (by omega) hc) (IH _ (by omega) hf)
  | shrLoanRegular heq hα h₀ =>
      subst heq
      simp only [Value.nodes] at hN
      exact .shrLoanRegular rfl hα.extendLfts (IH _ (by omega) h₀)
  | shrLoanShared heq h₀ =>
      subst heq
      simp only [Value.nodes] at hN
      exact .shrLoanShared rfl (IH _ (by omega) h₀)
  | box heq h₀ =>
      subst heq
      simp only [Value.nodes] at hN
      exact .box rfl (IH _ (by omega) h₀)
  | @adt _ _ _ _ U U_d αs ts heq hd hlenα hlenτ hl hts =>
      subst heq
      simp only [Value.nodes] at hN
      exact .adt rfl hd hlenα hlenτ (fun i hi => (hl i hi).extendLfts)
        (fun j hj => IH _ (by have := Values.nodes_getElem_le ts j hj; omega) (hts j hj))
  | @cons _ _ _ _ U n ts ws heq hws =>
      subst heq
      simp only [Value.nodes] at hN
      exact .cons rfl (fun k hk =>
        IH _ (by have := Values.nodes_getElem_le ws k hk; omega) (hws k hk))
  | bot heq => exact .bot heq
  | @fnPtr _ _ _ _ n C fs f₀ βs₀ heq hfr hfs hf₀ hcl hC =>
      subst heq
      have hwv : WfVariance D sh p T_d (.fnPtr n C fs f₀) := .fnPtr rfl hfr hfs hf₀ hcl hC
      simp only [Value.nodes] at hN
      obtain ⟨βs, hβ⟩ := Fresh.exists (T_d.boundLifetimes ∪ γs.toFinset ∪
        (Value.fnPtr n C fs f₀).allLifetimes) n
      obtain ⟨hfs', hf₀', hcl', hC'⟩ := WfVariance.fnPtr_forall hwv (βs' := βs)
        (hβ.mono fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)
      refine .fnPtr rfl (hβ.mono fun x hx => ?_) (fun k hk => ?_) ?_ hcl'
        (fun c hc => ⟨(hC' c hc).1.extendLfts, (hC' c hc).2.extendLfts⟩)
      · simp only [Finset.mem_union, TypeDecl.boundLifetimes_extendLfts_iff,
          List.mem_toFinset] at hx ⊢
        tauto
      · exact IH _ (by
          rw [Value.nodes_openBody]
          have := Values.nodes_getElem_le fs k hk
          omega) (hfs' k hk)
      · exact IH _ (by rw [Value.nodes_openBody]; omega) hf₀'

/-- Opening a binder at nonempty lifetimes creates no empty lifetime. -/
theorem Value.noEmptyLifetime_openLft (βs : List Lifetime) :
    ∀ (τ : Value) (k : Nat), τ.noEmptyLifetime →
      (τ.openLft k (βs.map some)).noEmptyLifetime := by
  have hopt : ∀ {α : Option LftVar} {k : Nat}, α ≠ none →
      α.bind (LftVar.openLft k (βs.map some)) ≠ none := by
    intro α k h
    rcases α with _ | (a | ⟨d, i⟩)
    · exact absurd rfl h
    · simp [LftVar.openLft]
    · simp only [Option.bind_some, LftVar.openLft]
      split
      · split
        · rename_i β hβ
          simp only [List.getElem?_map] at hβ
          rcases hβ' : βs[i]? with _ | b
          · rw [hβ'] at hβ; cases hβ
          · rw [hβ'] at hβ
            cases hβ
            simp [LftVar.ofOpt]
        · simp
      · simp
  intro τ
  induction τ using Value.induct with
  | lit | var | symbolic => intro _ _; simp only [Value.openLft, Value.noEmptyLifetime]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k h
      simp only [Value.openLft, Value.noEmptyLifetime] at h ⊢
      exact ⟨ih₀ k h.1, ih₁ k h.2⟩
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      intro k h
      simp only [Value.openLft, Value.noEmptyLifetime] at h ⊢
      exact ⟨hopt h.1, hopt h.2.1, ihp k h.2.2.1, ihc k h.2.2.2.1, ihf k h.2.2.2.2⟩
  | resBorrow _ _ _ _ ihp ihf =>
      intro k h
      simp only [Value.openLft, Value.noEmptyLifetime] at h ⊢
      exact ⟨hopt h.1, hopt h.2.1, ihp k h.2.2.1, ihf k h.2.2.2⟩
  | tuple vs ih =>
      intro k h
      simp only [Value.openLft, Value.noEmptyLifetime, List.mem_map] at h ⊢
      rintro _ ⟨v, hv, rfl⟩
      exact ih v hv k (h v hv)
  | mutBorrow _ _ _ ihp ihc =>
      intro k h
      simp only [Value.openLft, Value.noEmptyLifetime] at h ⊢
      exact ⟨hopt h.1, ihp k h.2.1, ihc k h.2.2⟩
  | shrBorrow _ _ ih | mutLoan _ _ ih | shrLoan _ _ ih =>
      intro k h
      simp only [Value.openLft, Value.noEmptyLifetime] at h ⊢
      exact ⟨hopt h.1, ih k h.2⟩
  | box _ ih =>
      intro k h
      simp only [Value.openLft, Value.noEmptyLifetime] at h ⊢
      exact ih k h
  | adt _ αs vs ih =>
      intro k h
      simp only [Value.openLft, Value.noEmptyLifetime, List.mem_map] at h ⊢
      refine ⟨?_, ?_⟩
      · rintro _ ⟨α, hα, rfl⟩
        exact hopt (h.1 α hα)
      · rintro _ ⟨v, hv, rfl⟩
        exact ih v hv k (h.2 v hv)
  | cons _ _ τs υs ihτ ihυ =>
      intro k h
      simp only [Value.openLft, Value.noEmptyLifetime, List.mem_map] at h ⊢
      refine ⟨?_, ?_⟩
      · rintro _ ⟨v, hv, rfl⟩
        exact ihτ v hv k (h.1 v hv)
      · rintro _ ⟨v, hv, rfl⟩
        exact ihυ v hv k (h.2 v hv)
  | bot _ ih =>
      intro k h
      simp only [Value.openLft, Value.noEmptyLifetime] at h ⊢
      exact ih k h
  | fnPtr _ C vs v ihs ih =>
      intro k h
      simp only [Value.openLft, Value.noEmptyLifetime] at h ⊢
      refine ⟨fun c hc => ?_, fun w hw => ?_, ih (k + 1) h.2.2⟩
      · simp only [LftVarConstraint.openLft, List.mem_map] at hc
        obtain ⟨c₀, hc₀, rfl⟩ := hc
        exact ⟨hopt (h.1 c₀ hc₀).1, hopt (h.1 c₀ hc₀).2⟩
      · obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
        exact ihs w₀ hw₀ (k + 1) (h.2.1 w₀ hw₀)

/-- Opening a binder does not change the type variables. -/
theorem Value.tyvars_openLft_eq (βs : List (Option Lifetime)) :
    ∀ v : Value, ∀ k : Nat, (v.openLft k βs).tyvars = v.tyvars := by
  have hlist : ∀ {vs : List Value}, (∀ v ∈ vs, ∀ k : Nat, (v.openLft k βs).tyvars = v.tyvars) →
      ∀ k : Nat, (vs.map (Value.openLft k βs)).foldl (fun acc τ => acc ∪ τ.tyvars) ∅ =
        vs.foldl (fun acc τ => acc ∪ τ.tyvars) ∅ := by
    intro vs ih k
    ext x
    simp only [foldl_union_mem, List.mem_map]
    constructor
    · rintro (hx | ⟨τ, ⟨v, hv, rfl⟩, hx⟩)
      · exact .inl hx
      · exact .inr ⟨v, hv, by rwa [ih v hv k] at hx⟩
    · rintro (hx | ⟨v, hv, hx⟩)
      · exact .inl hx
      · exact .inr ⟨_, ⟨v, hv, rfl⟩, by rwa [ih v hv k]⟩
  refine Value.induct ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intro _ _; simp only [Value.openLft]
  case var => intro _ _; simp only [Value.openLft]
  case tuple => intro _ ih k; simp only [Value.openLft, Value.tyvars]; exact hlist ih k
  case mutBorrow => intro _ _ _ ihp ihc k; simp only [Value.openLft, Value.tyvars, ihp, ihc]
  case shrBorrow => intro _ _ ih k; simp only [Value.openLft, Value.tyvars, ih]
  case mutLoan => intro _ _ ih k; simp only [Value.openLft, Value.tyvars, ih]
  case shrLoan => intro _ _ ih k; simp only [Value.openLft, Value.tyvars, ih]
  case resLoan =>
    intro _ _ _ _ _ ihp ihc ihf k; simp only [Value.openLft, Value.tyvars, ihp, ihc, ihf]
  case resBorrow => intro _ _ _ _ ihp ihf k; simp only [Value.openLft, Value.tyvars, ihp, ihf]
  case box => intro _ ih k; simp only [Value.openLft, Value.tyvars, ih]
  case adt => intro _ _ _ ih k; simp only [Value.openLft, Value.tyvars]; exact hlist ih k
  case cons => intro _ _ _ _ _ ih k; simp only [Value.openLft, Value.tyvars]; exact hlist ih k
  case bot => intro _ _ _; simp only [Value.openLft, Value.tyvars]
  case fnPtr =>
    intro _ _ _ _ ihs ih k
    simp only [Value.openLft, Value.tyvars, ih, hlist ihs (k + 1)]
  case symbolic => intro _ _ _; simp only [Value.openLft]
  case ifThenElse => intro _ _ _ ih₀ ih₁ k; simp only [Value.openLft, Value.tyvars, ih₀, ih₁]

/-- Opening the instantiation of a component of a function pointer at lifetimes
    fresh for the declaration and the component is instantiating its opening at
    the extended declaration. -/
theorem Value.substDecl_openBody_extendOpt {T_d : TypeDecl} {γs : List Lifetime}
    (hT : ∀ γ ∈ γs, γ ∉ T_d.boundLifetimes) {x : Value}
    (hx : ∀ γ ∈ γs, γ ∉ x.allLifetimes) (αs : List (Option Lifetime)) {τs : List Value}
    (hτs : ∀ τ ∈ τs, τ.Closed) :
    (x.substDecl T_d ((αs.map LftVar.ofOpt).map (·.map (LftVar.shift 0)))
        (τs.map (Value.shiftLft 0))).openBody (γs.map some) =
      (x.openBody (γs.map some)).substDecl (T_d.extendLfts γs)
        ((T_d.extendArgsOpt αs γs).map LftVar.ofOpt) τs := by
  have h0 : τs.map (Value.shiftLft 0) = τs := by
    conv_rhs => rw [← List.map_id τs]
    exact List.map_congr_left fun v hv => Value.shiftLft_of_LC v [] 0 (hτs v hv) (by simp)
  have h := Value.substDecl_openLft_extend hT x 0 (αs.map LftVar.ofOpt) τs hx
  rw [LftVar.map_map_ofOpt_shift, h0, TypeDecl.extendArgs_map_ofOpt] at h
  rw [LftVar.map_map_ofOpt_shift, h0]
  exact h

/-- Instantiate an optional-free constraint at the arguments of a declaration. -/
def LftOptConstraint.substArgs (U : TypeDecl) (αs : List (Option Lifetime))
    (c : LftOptConstraint) : LftOptConstraint :=
  ⟨c.shorter.bind (U.lftArg αs), c.longer.bind (U.lftArg αs)⟩

/-- Opening the instantiated constraints of a function pointer at lifetimes fresh
    for the declaration and the constraints. -/
theorem LftVarConstraint.openBody_substConstraints_extendOpt {T_d : TypeDecl}
    {γs : List Lifetime} (hT : ∀ γ ∈ γs, γ ∉ T_d.boundLifetimes)
    {C : List LftVarConstraint} (hC : ∀ γ ∈ γs, γ ∉ LftVarConstraint.lifetimes C)
    (αs : List (Option Lifetime)) :
    LftVarConstraint.openBody (γs.map some)
        (T_d.substConstraints ((αs.map LftVar.ofOpt).map (·.map (LftVar.shift 0))) C) =
      (T_d.extendLfts γs).substConstraints ((T_d.extendArgsOpt αs γs).map LftVar.ofOpt)
        (LftVarConstraint.openBody (γs.map some) C) := by
  have := TypeDecl.substConstraints_openLft_extend (T_d := T_d) (βs := γs) hT 0
    (αs.map LftVar.ofOpt) (C := C) hC
  rw [LftVar.map_map_ofOpt_shift, TypeDecl.extendArgs_map_ofOpt] at this
  rw [LftVar.map_map_ofOpt_shift]
  exact this

theorem LftVarConstraint.closed_openBody_substConstraints_extendOpt {T_d : TypeDecl}
    {γs : List Lifetime} (hT : ∀ γ ∈ γs, γ ∉ T_d.boundLifetimes)
    {C : List LftVarConstraint} (hC : ∀ γ ∈ γs, γ ∉ LftVarConstraint.lifetimes C)
    (hcl : LftVarConstraint.Closed (LftVarConstraint.openBody (γs.map some) C))
    (αs : List (Option Lifetime)) :
    LftVarConstraint.Closed (LftVarConstraint.openBody (γs.map some)
        (T_d.substConstraints ((αs.map LftVar.ofOpt).map (·.map (LftVar.shift 0))) C)) := by
  rw [LftVarConstraint.openBody_substConstraints_extendOpt hT hC]
  intro c hc
  simp only [TypeDecl.substConstraints, List.mem_map] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := hc
  obtain ⟨a, ha⟩ := LftVar.closed_iff_exists_ofOpt.mp (hcl c₀ hc₀).1
  obtain ⟨b, hb⟩ := LftVar.closed_iff_exists_ofOpt.mp (hcl c₀ hc₀).2
  simp only [ha, hb, TypeDecl.substLftVar_ofOpt]
  exact ⟨LftVar.closedIn_ofOpt [] _, LftVar.closedIn_ofOpt [] _⟩

theorem LftVarConstraint.openFree_substConstraints_extendOpt {T_d : TypeDecl}
    {γs : List Lifetime} (hT : ∀ γ ∈ γs, γ ∉ T_d.boundLifetimes)
    {C : List LftVarConstraint} (hC : ∀ γ ∈ γs, γ ∉ LftVarConstraint.lifetimes C)
    (hcl : LftVarConstraint.Closed (LftVarConstraint.openBody (γs.map some) C))
    (αs : List (Option Lifetime)) :
    LftVarConstraint.openFree (γs.map some)
        (T_d.substConstraints ((αs.map LftVar.ofOpt).map (·.map (LftVar.shift 0))) C) =
      (LftVarConstraint.openFree (γs.map some) C).map
        (LftOptConstraint.substArgs (T_d.extendLfts γs) (T_d.extendArgsOpt αs γs)) := by
  rw [LftVarConstraint.openFree, LftVarConstraint.openBody_substConstraints_extendOpt hT hC,
    LftVarConstraint.openFree]
  simp only [TypeDecl.substConstraints, List.map_map]
  refine List.map_congr_left (fun c₀ hc₀ => ?_)
  obtain ⟨a, ha⟩ := LftVar.closed_iff_exists_ofOpt.mp (hcl c₀ hc₀).1
  obtain ⟨b, hb⟩ := LftVar.closed_iff_exists_ofOpt.mp (hcl c₀ hc₀).2
  simp only [Function.comp_apply, LftVarConstraint.toFree, ha, hb, TypeDecl.substLftVar_ofOpt,
    LftVar.toFree?_ofOpt, LftOptConstraint.substArgs]

/-- **Function pointers instantiated at two argument lists**, shared subtyping:
    with `γ⃗` fresh, it suffices to compare the opened components at the
    extended declaration, in the context extended with the target's constraints,
    and the endpoints of each constraint (shorter one upwards, longer one
    downwards). -/
theorem SharedSubtype.fnPtr_substDecl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {n : Nat} {C : List LftVarConstraint} {fs : List Value} {f₀ : Value}
    {αs αt : List (Option Lifetime)} {τs τt : List Value} {γs : List Lifetime}
    (hcs : ∀ v ∈ τs, v.Closed) (hct : ∀ v ∈ τt, v.Closed)
    (hfr : Fresh n γs (Γ.lifetimes ∪
      ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes ∪
      ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).allLifetimes))
    (hT : ∀ γ ∈ γs, γ ∉ T_d.boundLifetimes)
    (hγ : ∀ γ ∈ γs, γ ∉ (Value.fnPtr n C fs f₀).allLifetimes)
    (hcl : LftVarConstraint.Closed (LftVarConstraint.openBody (γs.map some) C))
    (hlft : ∀ c ∈ LftVarConstraint.openFree (γs.map some) C,
      LftLe (Γ.extend γs ((LftVarConstraint.openFree (γs.map some) C).map
          (LftOptConstraint.substArgs (T_d.extendLfts γs) (T_d.extendArgsOpt αt γs))))
        (c.shorter.bind ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αs γs)))
        (c.shorter.bind ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αt γs))) ∧
      LftLe (Γ.extend γs ((LftVarConstraint.openFree (γs.map some) C).map
          (LftOptConstraint.substArgs (T_d.extendLfts γs) (T_d.extendArgsOpt αt γs))))
        (c.longer.bind ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αt γs)))
        (c.longer.bind ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αs γs))))
    (hargs : ∀ k (hk : k < fs.length),
      SharedSubtype D Δ (Γ.extend γs ((LftVarConstraint.openFree (γs.map some) C).map
          (LftOptConstraint.substArgs (T_d.extendLfts γs) (T_d.extendArgsOpt αt γs))))
        ((fs[k].openBody (γs.map some)).substDecl (T_d.extendLfts γs)
          ((T_d.extendArgsOpt αt γs).map LftVar.ofOpt) τt)
        ((fs[k].openBody (γs.map some)).substDecl (T_d.extendLfts γs)
          ((T_d.extendArgsOpt αs γs).map LftVar.ofOpt) τs))
    (hret : SharedSubtype D Δ (Γ.extend γs ((LftVarConstraint.openFree (γs.map some) C).map
          (LftOptConstraint.substArgs (T_d.extendLfts γs) (T_d.extendArgsOpt αt γs))))
        ((f₀.openBody (γs.map some)).substDecl (T_d.extendLfts γs)
          ((T_d.extendArgsOpt αs γs).map LftVar.ofOpt) τs)
        ((f₀.openBody (γs.map some)).substDecl (T_d.extendLfts γs)
          ((T_d.extendArgsOpt αt γs).map LftVar.ofOpt) τt)) :
    SharedSubtype D Δ Γ ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs)
      ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt) := by
  -- GAMMA-TODO(R4-replace): FALSE as stated (owner decision E; machine-checked:
  -- `Tests/GammaEndTransport.lean`, `r4_shared_inconsistent` for this theorem, `r4_inconsistent`
  -- for `Subtype.fnPtr_substDecl`: `fn() → Q<a>` at `[mutLoan(∅, u32)]`/`[u32]`, `Q<a^+>` with `a`
  -- not `Callable`-marked; the hypotheses hold by *-MutableLoan-Dead-Left, the conclusion needs
  -- `Q<mutLoan(γ, u32)> ≤ Q<u32>` with `γ` live).
  -- The conclusion now needs the premises of the new rule, at
  -- `(Γ.freshBelow γ).extend γs …` on the components after `replace_dead(Γ, γ, ·)` (dead lifetimes
  -- of `αs`, `αt`, `τs`, `τt` become `γ`). The hypotheses give them at `Γ.extend γs …` on the
  -- unreplaced components; transporting needs the replacement morphism (R4: derivations at
  -- `Γ` between loan-free types, compared only free-vs-free and bound-vs-bound as here, map
  -- along `replace_dead(Γ, γ, ·)` into `Γ'`). Not the old rule in general (`x ≤ β` for dead `x` and
  -- bound `β` has no image). Old proof (direct `fnPtr` application): see HEAD.
  -- Deep counterpart closed in Session 29 (`{Shared,Subtype}DTF.fnPtr_substDeclD`, restated at
  -- the replaced arguments and proved with `SharedDTF.replaceDead`, `DeepTF/ReplaceDead.lean`).
  -- The core form cannot follow that route here: the transport of core derivations needs cut
  -- elimination (`SharedSubtype.toSharedDTF`), which is downstream of this module (it uses
  -- `WfVariance.substDecl` through `TransFree.lean`).
  sorry


/-- `SharedSubtype.fnPtr_substDecl`, for regular subtyping. -/
theorem Subtype.fnPtr_substDecl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {T_d : TypeDecl} {n : Nat} {C : List LftVarConstraint} {fs : List Value} {f₀ : Value}
    {αs αt : List (Option Lifetime)} {τs τt : List Value} {γs : List Lifetime}
    (hcs : ∀ v ∈ τs, v.Closed) (hct : ∀ v ∈ τt, v.Closed)
    (hfr : Fresh n γs (Γ.lifetimes ∪
      ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes ∪
      ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).allLifetimes))
    (hT : ∀ γ ∈ γs, γ ∉ T_d.boundLifetimes)
    (hγ : ∀ γ ∈ γs, γ ∉ (Value.fnPtr n C fs f₀).allLifetimes)
    (hcl : LftVarConstraint.Closed (LftVarConstraint.openBody (γs.map some) C))
    (hlft : ∀ c ∈ LftVarConstraint.openFree (γs.map some) C,
      LftLe (Γ.extend γs ((LftVarConstraint.openFree (γs.map some) C).map
          (LftOptConstraint.substArgs (T_d.extendLfts γs) (T_d.extendArgsOpt αt γs))))
        (c.shorter.bind ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αs γs)))
        (c.shorter.bind ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αt γs))) ∧
      LftLe (Γ.extend γs ((LftVarConstraint.openFree (γs.map some) C).map
          (LftOptConstraint.substArgs (T_d.extendLfts γs) (T_d.extendArgsOpt αt γs))))
        (c.longer.bind ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αt γs)))
        (c.longer.bind ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αs γs))))
    (hargs : ∀ k (hk : k < fs.length),
      Subtype D Δ (Γ.extend γs ((LftVarConstraint.openFree (γs.map some) C).map
          (LftOptConstraint.substArgs (T_d.extendLfts γs) (T_d.extendArgsOpt αt γs)))) ∅
        ((fs[k].openBody (γs.map some)).substDecl (T_d.extendLfts γs)
          ((T_d.extendArgsOpt αt γs).map LftVar.ofOpt) τt)
        ((fs[k].openBody (γs.map some)).substDecl (T_d.extendLfts γs)
          ((T_d.extendArgsOpt αs γs).map LftVar.ofOpt) τs))
    (hret : Subtype D Δ (Γ.extend γs ((LftVarConstraint.openFree (γs.map some) C).map
          (LftOptConstraint.substArgs (T_d.extendLfts γs) (T_d.extendArgsOpt αt γs)))) ∅
        ((f₀.openBody (γs.map some)).substDecl (T_d.extendLfts γs)
          ((T_d.extendArgsOpt αs γs).map LftVar.ofOpt) τs)
        ((f₀.openBody (γs.map some)).substDecl (T_d.extendLfts γs)
          ((T_d.extendArgsOpt αt γs).map LftVar.ofOpt) τt)) :
    Subtype D Δ Γ Α ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs)
      ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt) := by
  -- GAMMA-TODO(R4-replace): FALSE as stated (owner decision E; machine-checked:
  -- `Tests/GammaEndTransport.lean`, `r4_shared_inconsistent` for this theorem, `r4_inconsistent`
  -- for `Subtype.fnPtr_substDecl`: `fn() → Q<a>` at `[mutLoan(∅, u32)]`/`[u32]`, `Q<a^+>` with `a`
  -- not `Callable`-marked; the hypotheses hold by *-MutableLoan-Dead-Left, the conclusion needs
  -- `Q<mutLoan(γ, u32)> ≤ Q<u32>` with `γ` live).
  -- The conclusion now needs the premises of the new rule, at
  -- `(Γ.freshBelow γ).extend γs …` on the components after `replace_dead(Γ, γ, ·)` (dead lifetimes
  -- of `αs`, `αt`, `τs`, `τt` become `γ`). The hypotheses give them at `Γ.extend γs …` on the
  -- unreplaced components; transporting needs the replacement morphism (R4: derivations at
  -- `Γ` between loan-free types, compared only free-vs-free and bound-vs-bound as here, map
  -- along `replace_dead(Γ, γ, ·)` into `Γ'`). Not the old rule in general (`x ≤ β` for dead `x` and
  -- bound `β` has no image). Old proof (direct `fnPtr` application): see HEAD.
  -- Believed FALSE in general for `Subtype` (owner decision E): a dead loan of `τs`/`τt` under
  -- an unmarked ADT parameter becomes live after `replace_dead`, losing forgettability.
  -- Deep counterpart closed in Session 29 (`{Shared,Subtype}DTF.fnPtr_substDeclD`, restated at
  -- the replaced arguments and proved with `SharedDTF.replaceDead`, `DeepTF/ReplaceDead.lean`).
  -- The core form cannot follow that route here: the transport of core derivations needs cut
  -- elimination (`SharedSubtype.toSharedDTF`), which is downstream of this module (it uses
  -- `WfVariance.substDecl` through `TransFree.lean`).
  sorry

end BorrowCheck.BC
