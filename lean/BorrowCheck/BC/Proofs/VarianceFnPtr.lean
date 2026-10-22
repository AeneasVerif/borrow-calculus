module

public import BorrowCheck.BC.Proofs.FnPtrSame
public import BorrowCheck.BC.Proofs.HR.DeclExtend
public import BorrowCheck.BC.Proofs.HR.Ctx
public import BorrowCheck.BC.Proofs.VarianceRename
public import BorrowCheck.BC.Proofs.WFReopen
public import BorrowCheck.BC.Proofs.TyVars
public import BorrowCheck.BC.Proofs.ReplaceDeadSubst
public import BorrowCheck.BC.Proofs.CallableShapeSubst

/-!
# Variance soundness under a function-pointer binder

Helpers for the function-pointer case of variance soundness
(`WfVariance.substDeclBoth_nodes`, `Variance.lean`). The components of a
function pointer are compared opened at fresh lifetimes `γ⃗`; under the
instantiation of a declaration `T_d` these become extra binders of the
extended declaration `T_d.extendLfts γ⃗`, instantiated by themselves
(`Value.substDecl_openBody_extendOpt`). The variance premises transfer to the
extended declaration (`WfVariance.extendLfts`). The rules compare the components after
`replace_dead(Γ, γ, ·)` at a fresh `γ`; those of an instantiated pointer are its components
instantiated at the replaced arguments (`TypeDecl.replArgs`, `Value.substDecl_mapOpt_repl`,
moved here from `DeepTF/ReplaceDead.lean`), so the two instantiated function pointers are
related by `SharedSubtype-FnPtr` / `Subtype-FnPtr` once the opened components and the
constraints at the replaced arguments are (`FnPrem`, `fnPtr_substDecl_prems`, moved here from
`DeepTF/Variance.lean`; `SharedSubtype.fnPtr_substDecl`, `Subtype.fnPtr_substDecl`).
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

/-! ### Function pointers under a declaration (moved from `DeepTF/SubstDeclTrans.lean`) -/

/-- The opened constraints of an instantiated function pointer, at the extended
    declaration. -/
abbrev fnCx (T_d : TypeDecl) (C₀ : List LftVarConstraint) (βs : List Lifetime)
    (αs : List (Option Lifetime)) : List LftOptConstraint :=
  (LftVarConstraint.openFree (βs.map some) C₀).map
    (LftOptConstraint.substArgs (T_d.extendLfts βs) (T_d.extendArgsOpt αs βs))

/-- An opened component of a declared function pointer, instantiated at the
    extended declaration. -/
abbrev fnFx (T_d : TypeDecl) (x : Value) (βs : List Lifetime) (αs : List (Option Lifetime))
    (τs : List Value) : Value :=
  (x.openBody (βs.map some)).substDecl (T_d.extendLfts βs) ((T_d.extendArgsOpt αs βs).map LftVar.ofOpt)
    τs

theorem Value.substDecl_fnPtr_eq (T : TypeDecl) (m : Nat) (C : List LftVarConstraint)
    (fs : List Value) (f : Value) (αs : List (Option LftVar)) (τs : List Value) :
    (Value.fnPtr m C fs f).substDecl T αs τs = Value.fnPtr m
      (T.substConstraints (αs.map (·.map (LftVar.shift 0))) C)
      (fs.map (fun x => x.substDecl T (αs.map (·.map (LftVar.shift 0))) (τs.map (Value.shiftLft 0))))
      (f.substDecl T (αs.map (·.map (LftVar.shift 0))) (τs.map (Value.shiftLft 0))) := by
  simp only [Value.substDecl]

/-- Opening the components of an instantiated function pointer. -/
theorem fnPtr_inst_rw {T_d : TypeDecl} {m : Nat} {C₀ : List LftVarConstraint} {fs : List Value}
    {f₀ : Value} {βs : List Lifetime} (hT : ∀ γ ∈ βs, γ ∉ T_d.boundLifetimes)
    (hγ : ∀ γ ∈ βs, γ ∉ (Value.fnPtr m C₀ fs f₀).allLifetimes)
    (hcl : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C₀))
    (αs : List (Option Lifetime)) {τs : List Value} (hτs : ∀ v ∈ τs, v.Closed) :
    LftVarConstraint.openFree (βs.map some)
        (T_d.substConstraints ((αs.map LftVar.ofOpt).map (·.map (LftVar.shift 0))) C₀) =
      fnCx T_d C₀ βs αs ∧
    LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
        (T_d.substConstraints ((αs.map LftVar.ofOpt).map (·.map (LftVar.shift 0))) C₀)) ∧
    (∀ x ∈ fs, (x.substDecl T_d ((αs.map LftVar.ofOpt).map (·.map (LftVar.shift 0)))
        (τs.map (Value.shiftLft 0))).openBody (βs.map some) = fnFx T_d x βs αs τs) ∧
    (f₀.substDecl T_d ((αs.map LftVar.ofOpt).map (·.map (LftVar.shift 0)))
        (τs.map (Value.shiftLft 0))).openBody (βs.map some) = fnFx T_d f₀ βs αs τs := by
  obtain ⟨hCv, hfsv, hf₀v⟩ := Value.allLifetimes_fnPtr_components (n := m) (C := C₀)
    (τs := fs) (τ := f₀)
  have hC : ∀ γ ∈ βs, γ ∉ LftVarConstraint.lifetimes C₀ := fun γ hb hm => hγ γ hb (hCv γ hm)
  exact ⟨LftVarConstraint.openFree_substConstraints_extendOpt hT hC hcl αs,
    LftVarConstraint.closed_openBody_substConstraints_extendOpt hT hC hcl αs,
    fun x hx => Value.substDecl_openBody_extendOpt hT (fun γ hb hm => hγ γ hb (hfsv x hx γ hm))
      αs hτs,
    Value.substDecl_openBody_extendOpt hT (fun γ hb hm => hγ γ hb (hf₀v γ hm)) αs hτs⟩


/-! ### Instantiation at replaced arguments -/

/-- The lifetime arguments `ᾱ` mapped by `g`, padded to the arity of `T_d`, followed by
    `g(∅)` for each of the extra binders `η⃗` (proof-only). Instantiating at them, in the
    declaration extended by `η⃗` (the free lifetimes of a type that are not binders of
    `T_d`, which instantiation sends to `∅`), is mapping the instantiation by `g`
    (`Value.substDecl_mapOpt_repl`). -/
def TypeDecl.replArgs (T_d : TypeDecl) (ηs : List Lifetime)
    (g : Option Lifetime → Option Lifetime) (αs : List (Option Lifetime)) :
    List (Option Lifetime) :=
  (List.range T_d.lifetimes.length).map (fun i => g ((αs[i]?).getD none)) ++
    ηs.map (fun _ => g none)

theorem TypeDecl.lftArg_replArgs {T_d : TypeDecl} {ηs : List Lifetime}
    (g : Option Lifetime → Option Lifetime) (αs : List (Option Lifetime)) {x : Lifetime}
    (hx : x ∈ T_d.boundLifetimes ∨ (x ∈ ηs ∧ x ∉ T_d.boundLifetimes)) :
    (T_d.extendLfts ηs).lftArg (T_d.replArgs ηs g αs) x = g (T_d.lftArg αs x) := by
  simp only [TypeDecl.lftArg, TypeDecl.extendLfts, TypeDecl.replArgs, List.findIdx?_append]
  cases h₁ : T_d.lifetimes.findIdx? (fun b => b.name = x) with
  | some i =>
      have hi : i < T_d.lifetimes.length := (List.findIdx?_eq_some_iff_getElem.mp h₁).1
      simp only [Option.some_or]
      rw [List.getElem?_append_left (by simpa using hi)]
      simp [hi]
  | none =>
      have hxη : x ∈ ηs := by
        rcases hx with hx | ⟨hx, -⟩
        · exfalso
          rw [List.findIdx?_eq_none_iff] at h₁
          simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map] at hx
          obtain ⟨b, hb, rfl⟩ := hx
          simpa using h₁ b hb
        · exact hx
      cases h₂ : (ηs.map (fun β => (⟨β, .invariant⟩ : LftBinder))).findIdx?
          (fun b => b.name = x) with
      | none =>
          exfalso
          rw [List.findIdx?_eq_none_iff] at h₂
          simpa using h₂ _ (List.mem_map_of_mem hxη)
      | some j =>
          have hj : j < ηs.length := by
            simpa using (List.findIdx?_eq_some_iff_getElem.mp h₂).1
          simp [List.getElem?_append_right, hj]

/-- **Instantiation at replaced arguments.** Mapping an instantiation by `g` is the
    instantiation, in `T_d` extended by the other free lifetimes `η⃗` of the type, at the
    replaced arguments `T_d.replArgs η⃗ g ᾱ` and the mapped type arguments. -/
theorem Value.substDecl_mapOpt_repl {T_d : TypeDecl} {ηs : List Lifetime}
    (g : Option Lifetime → Option Lifetime)
    {τ : Value} (hne : τ.noEmptyLifetime)
    (hS : τ.allLifetimes ⊆ T_d.boundLifetimes ∪ ηs.toFinset) (αs : List (Option Lifetime))
    (τs : List Value) :
    (τ.substDecl T_d (αs.map LftVar.ofOpt) τs).mapOptLifetimes g =
      τ.substDecl (T_d.extendLfts ηs) ((T_d.replArgs ηs g αs).map LftVar.ofOpt)
        (τs.map (Value.mapOptLifetimes g)) := by
  refine Value.substDecl_mapOpt g τ hne hS (fun x hx => ?_) (fun a => ?_)
  · rw [← TypeDecl.lftArg_map (f := LftVar.ofOpt) rfl, ← TypeDecl.lftArg_map (f := LftVar.ofOpt) rfl,
      LftVar.mapFree_ofOpt, TypeDecl.lftArg_replArgs g αs]
    simp only [Finset.mem_union, List.mem_toFinset] at hx
    by_cases hb : x ∈ T_d.boundLifetimes
    · exact .inl hb
    · exact .inr ⟨hx.resolve_left hb, hb⟩
  · show _ = (T_d.tyArg (τs.map (Value.mapOptLifetimes g)) a).getD (.var a)
    rw [TypeDecl.tyArg_map_ext]
    cases T_d.tyArg τs a with
    | none => simp [Value.mapOptLifetimes]
    | some v => simp

theorem TypeDecl.lftArg_none_of_not_bound {L : Type} {T_d : TypeDecl} {αs : List (Option L)}
    {x : Lifetime} (hx : x ∉ T_d.boundLifetimes) : T_d.lftArg αs x = none := by
  have : T_d.lifetimes.findIdx? (fun b => b.name = x) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro b hb
    rw [decide_eq_false_iff_not]
    intro hbx
    apply hx
    simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map]
    exact ⟨b, hb, hbx⟩
  simp [TypeDecl.lftArg, this]

/-- A replaced argument is `γ` or one of the arguments. -/
theorem TypeDecl.mem_replArgs_substDead {T_d : TypeDecl} {ηs : List Lifetime} {Γ : LftCtx}
    {γ : Lifetime} {αs : List (Option Lifetime)} {x : Lifetime}
    (h : some x ∈ T_d.replArgs ηs (Γ.substDead γ) αs) : x = γ ∨ some x ∈ αs := by
  have hd : ∀ a : Option Lifetime, Γ.substDead γ a = some x → x = γ ∨ a = some x := by
    intro a ha
    by_cases hda : LftDead Γ a
    · rw [LftCtx.substDead_of_dead hda] at ha
      exact .inl (Option.some.inj ha).symm
    · rw [LftCtx.substDead_of_not_dead hda] at ha
      exact .inr ha
  simp only [TypeDecl.replArgs, List.mem_append, List.mem_map, List.mem_range] at h
  rcases h with ⟨i, -, hi⟩ | ⟨-, -, hi⟩
  · rcases hd _ hi with h | h
    · exact .inl h
    · refine .inr ?_
      cases hαi : αs[i]? with
      | none => rw [hαi] at h; simp at h
      | some a =>
          rw [hαi, Option.getD_some] at h
          subst h
          exact List.mem_of_getElem? hαi
  · rcases hd _ hi with h | h
    · exact .inl h
    · simp at h

/-- The type variables outside the annotations of a `callable` type are `Callable`. -/
theorem Value.Callable.tyVarCallable_of_mem {D : DeclCtx} {Δ : TyVarCtx} {x : Value}
    (h : x.Callable D Δ) : ∀ a ∈ x.tyvars, TyVarCallable Δ a := by
  induction h with
  | lit he => subst he; simp [Value.tyvars]
  | var he hv =>
      subst he
      intro a ha
      simp only [Value.tyvars, Finset.mem_singleton] at ha
      subst ha
      exact hv
  | tuple he _ ih =>
      subst he
      intro a ha
      simp only [Value.tyvars, foldl_union_mem] at ha
      rcases ha with ha | ⟨τ, hτ, ha⟩
      · simp at ha
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
        exact ih i hi a ha
  | mutBorrow he _ _ ihp ihc =>
      subst he
      intro a ha
      simp only [Value.tyvars, Finset.mem_union] at ha
      rcases ha with ha | ha
      · exact ihp a ha
      · exact ihc a ha
  | shrBorrow he _ ih =>
      subst he
      intro a ha
      simp only [Value.tyvars] at ha
      exact ih a ha
  | box he _ ih =>
      subst he
      intro a ha
      simp only [Value.tyvars] at ha
      exact ih a ha
  | adt he _ _ _ ih =>
      subst he
      intro a ha
      simp only [Value.tyvars, foldl_union_mem] at ha
      rcases ha with ha | ⟨τ, hτ, ha⟩
      · simp at ha
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
        exact ih i hi a ha
  | cons he _ ih =>
      subst he
      intro a ha
      simp only [Value.tyvars, foldl_union_mem] at ha
      rcases ha with ha | ⟨τ, hτ, ha⟩
      · simp at ha
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
        exact ih i hi a ha
  | fnPtr he _ _ _ ihs iht =>
      subst he
      intro a ha
      simp only [Value.tyvars, Finset.mem_union, foldl_union_mem] at ha
      rcases ha with (ha | ⟨τ, hτ, ha⟩) | ha
      · simp at ha
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
        exact ihs i hi a (by rw [Value.openBody, Value.tyvars_openLft_eq]; exact ha)
      · exact iht a (by rw [Value.openBody, Value.tyvars_openLft_eq]; exact ha)

theorem Option.getD_map_mapOpt (o : Option Value) (a : String)
    (g : Option Lifetime → Option Lifetime) :
    (o.map (Value.mapOptLifetimes g)).getD (.var a) = (o.getD (.var a)).mapOptLifetimes g := by
  cases o with
  | none => simp [Value.mapOptLifetimes]
  | some v => simp

theorem TypeDecl.tyArg_isSome_of_lt {T_d : TypeDecl} {τs : List Value} {j : Nat}
    (hj : j < T_d.typeVars.length) (hlen : T_d.typeVars.length = τs.length) :
    ∃ v, T_d.tyArg τs (T_d.typeVars[j]).name = some v := by
  unfold TypeDecl.tyArg
  cases h : T_d.typeVars.findIdx? (fun b => b.name = (T_d.typeVars[j]).name) with
  | none =>
      exfalso
      rw [List.findIdx?_eq_none_iff] at h
      simpa using h _ (List.getElem_mem hj)
  | some k =>
      have hk : k < τs.length := hlen ▸ (List.findIdx?_eq_some_iff_getElem.mp h).1
      exact ⟨τs[k], by simp [List.getElem?_eq_getElem hk]⟩

/-- The premises of the old-shape comparison of two instantiations of a declared function
    pointer at one opening `γ⃗`, in the context `X` (proof-only): the opened components are
    compared at the extended declaration, in `X` extended with the target's constraints,
    and the endpoints of each constraint are compared. -/
def FnPrem (P : LftCtx → Value → Value → Prop) (X : LftCtx) (T : TypeDecl) (n : Nat)
    (C : List LftVarConstraint) (fs : List Value) (f₀ : Value)
    (αs αt : List (Option Lifetime)) (τs τt : List Value) (γs : List Lifetime) : Prop :=
  (∀ γ ∈ γs, γ ∉ T.boundLifetimes) ∧
  (∀ γ ∈ γs, γ ∉ (Value.fnPtr n C fs f₀).allLifetimes) ∧
  LftVarConstraint.Closed (LftVarConstraint.openBody (γs.map some) C) ∧
  (∀ c ∈ LftVarConstraint.openFree (γs.map some) C,
    LftLe (X.extend γs (fnCx T C γs αt))
      (c.shorter.bind ((T.extendLfts γs).lftArg (T.extendArgsOpt αs γs)))
      (c.shorter.bind ((T.extendLfts γs).lftArg (T.extendArgsOpt αt γs))) ∧
    LftLe (X.extend γs (fnCx T C γs αt))
      (c.longer.bind ((T.extendLfts γs).lftArg (T.extendArgsOpt αt γs)))
      (c.longer.bind ((T.extendLfts γs).lftArg (T.extendArgsOpt αs γs)))) ∧
  (∀ k (hk : k < fs.length),
    P (X.extend γs (fnCx T C γs αt)) (fnFx T fs[k] γs αt τt) (fnFx T fs[k] γs αs τs)) ∧
  P (X.extend γs (fnCx T C γs αt)) (fnFx T f₀ γs αs τs) (fnFx T f₀ γs αt τt)

/-- **Function pointers instantiated at two argument lists, deep forms** (any judgement `P`
    with the shape of the function-pointer premises). With `η⃗` the free lifetimes of the
    pointer that are not binders of `T_d`, the premises of the FnPtr rule at a fresh `γ`
    (components after `replace_dead(Γ, γ, ·)`, in `Γ.freshBelow γ`) are the old-shape
    premises (`FnPrem`) of the instantiations at the replaced arguments
    (`Value.substDecl_mapOpt_repl`), in `T_d` extended by `η⃗`. -/
theorem fnPtr_substDecl_prems (P : LftCtx → Value → Value → Prop) {Γ : LftCtx}
    {T_d : TypeDecl} {n : Nat} {C : List LftVarConstraint} {fs : List Value} {f₀ : Value}
    {αs αt : List (Option Lifetime)} {τs τt : List Value}
    (hcs : ∀ v ∈ τs, v.Closed) (hct : ∀ v ∈ τt, v.Closed) {ηs : List Lifetime}
    (hS : (Value.fnPtr n C fs f₀).allLifetimes ⊆ T_d.boundLifetimes ∪ ηs.toFinset)
    (hne : (Value.fnPtr n C fs f₀).noEmptyLifetime) (γ : Lifetime) (βs : List Lifetime)
    (hprem : FnPrem P (Γ.freshBelow γ) (T_d.extendLfts ηs) n C fs f₀
      (T_d.replArgs ηs (Γ.substDead γ) αs) (T_d.replArgs ηs (Γ.substDead γ) αt)
      (τs.map (Value.mapOptLifetimes (Γ.substDead γ)))
      (τt.map (Value.mapOptLifetimes (Γ.substDead γ))) βs) :
    let v₀ := (Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs
    let v₁ := (Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt
    ∀ {C₀ C₁ : List LftVarConstraint} {τs₀ τs₁ : List Value} {τ₀ τ₁ : Value},
      v₀ = .fnPtr n C₀ τs₀ τ₀ → v₁ = .fnPtr n C₁ τs₁ τ₁ →
      (LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₁)) ∧
        LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₀)) ∧
        ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₁))).SatisfiesList
          (LftVarConstraint.openFree (βs.map some)
            (LftVarConstraint.mapFree (Γ.substDead γ) C₀))) ∧
      (∀ k (hk : k < τs₀.length) (hk' : k < τs₁.length),
        P ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
            (LftVarConstraint.mapFree (Γ.substDead γ) C₁)))
          ((τs₁[k].mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))
          ((τs₀[k].mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))) ∧
      P ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₁)))
        ((τ₀.mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))
        ((τ₁.mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some)) := by
  intro v₀ v₁ C₀ C₁ τs₀ τs₁ τ₀ τ₁ he₀ he₁
  obtain ⟨hT, hγ, hcl, hlft, hargs, hret⟩ := hprem
  -- the replaced pointers are the instantiations at the replaced arguments
  have hpieces : ∀ {as : List (Option Lifetime)} {ts : List Value} {C' : List LftVarConstraint}
      {τs' : List Value} {τ' : Value},
      (Value.fnPtr n C fs f₀).substDecl T_d (as.map LftVar.ofOpt) ts = .fnPtr n C' τs' τ' →
      LftVarConstraint.mapFree (Γ.substDead γ) C' =
          (T_d.extendLfts ηs).substConstraints
            (((T_d.replArgs ηs (Γ.substDead γ) as).map LftVar.ofOpt).map
              (·.map (LftVar.shift 0))) C ∧
        τs'.map (Value.mapOptLifetimes (Γ.substDead γ)) =
          fs.map (fun x => x.substDecl (T_d.extendLfts ηs)
            (((T_d.replArgs ηs (Γ.substDead γ) as).map LftVar.ofOpt).map
              (·.map (LftVar.shift 0)))
            ((ts.map (Value.mapOptLifetimes (Γ.substDead γ))).map (Value.shiftLft 0))) ∧
        τ'.mapOptLifetimes (Γ.substDead γ) =
          f₀.substDecl (T_d.extendLfts ηs)
            (((T_d.replArgs ηs (Γ.substDead γ) as).map LftVar.ofOpt).map
              (·.map (LftVar.shift 0)))
            ((ts.map (Value.mapOptLifetimes (Γ.substDead γ))).map (Value.shiftLft 0)) := by
    intro as ts C' τs' τ' he
    have h := Value.substDecl_mapOpt_repl (ηs := ηs) (Γ.substDead γ) hne hS as ts
    rw [he, Value.substDecl_fnPtr_eq] at h
    simp only [Value.mapOptLifetimes] at h
    injection h with _ hC hfs hf
    exact ⟨hC, hfs, hf⟩
  obtain ⟨hC₀, hfs₀, hf₀⟩ := hpieces he₀
  obtain ⟨hC₁, hfs₁, hf₁⟩ := hpieces he₁
  have hcs' : ∀ v ∈ τs.map (Value.mapOptLifetimes (Γ.substDead γ)), v.Closed := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact (Value.closedIn_mapOptLifetimes_iff _ u).mpr (hcs u hu)
  have hct' : ∀ v ∈ τt.map (Value.mapOptLifetimes (Γ.substDead γ)), v.Closed := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact (Value.closedIn_mapOptLifetimes_iff _ u).mpr (hct u hu)
  obtain ⟨hCx₀, hcl₀, hfx₀, hfr₀⟩ := fnPtr_inst_rw hT hγ hcl (T_d.replArgs ηs (Γ.substDead γ) αs) hcs'
  obtain ⟨hCx₁, hcl₁, hfx₁, hfr₁⟩ := fnPtr_inst_rw hT hγ hcl (T_d.replArgs ηs (Γ.substDead γ) αt) hct'
  have hcomp : ∀ {τs' : List Value} {as : List (Option Lifetime)} {ts : List Value}
      (hm : τs'.map (Value.mapOptLifetimes (Γ.substDead γ)) =
        fs.map (fun x => x.substDecl (T_d.extendLfts ηs)
          (((T_d.replArgs ηs (Γ.substDead γ) as).map LftVar.ofOpt).map (·.map (LftVar.shift 0)))
          ((ts.map (Value.mapOptLifetimes (Γ.substDead γ))).map (Value.shiftLft 0))))
      (k : Nat) (hk : k < τs'.length) (hk' : k < fs.length),
      τs'[k].mapOptLifetimes (Γ.substDead γ) =
        fs[k].substDecl (T_d.extendLfts ηs)
          (((T_d.replArgs ηs (Γ.substDead γ) as).map LftVar.ofOpt).map (·.map (LftVar.shift 0)))
          ((ts.map (Value.mapOptLifetimes (Γ.substDead γ))).map (Value.shiftLft 0)) := by
    intro τs' as ts hm k hk hk'
    have h := congrArg (fun l => l[k]?) hm
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk',
      Option.map_some, Option.some.injEq] at h
    exact h
  have hlen₀ : τs₀.length = fs.length := by simpa using congrArg List.length hfs₀
  have hlen₁ : τs₁.length = fs.length := by simpa using congrArg List.length hfs₁
  refine ⟨⟨?_, ?_, ?_⟩, fun k hk hk' => ?_, ?_⟩
  · rw [hC₁]; exact hcl₁
  · rw [hC₀]; exact hcl₀
  · rw [hC₀, hC₁, hCx₀, hCx₁]
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    have hsat := LftCtx.extend_satisfies_of_mem (Γ.freshBelow γ) βs
      (List.mem_map_of_mem (f := LftOptConstraint.substArgs ((T_d.extendLfts ηs).extendLfts βs)
        ((T_d.extendLfts ηs).extendArgsOpt (T_d.replArgs ηs (Γ.substDead γ) αt) βs)) hc₀)
    exact .trans (.trans (hlft c₀ hc₀).1 hsat) (hlft c₀ hc₀).2
  · have hkf : k < fs.length := hlen₀ ▸ hk
    rw [hC₁, hCx₁, hcomp hfs₁ k hk' hkf, hcomp hfs₀ k hk hkf, hfx₁ _ (List.getElem_mem hkf),
      hfx₀ _ (List.getElem_mem hkf)]
    exact hargs k hkf
  · rw [hC₁, hCx₁, hf₀, hf₁, hfr₀, hfr₁]
    exact hret

/-- Replacing the lifetimes of a well-formed type keeps it well formed (local copy of
    `Value.WellFormed.mapOpt`, which is downstream). -/
theorem Value.WellFormed.mapOptV {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {v : Value}
    (h : v.WellFormed D Δ) (g : Option Lifetime → Option Lifetime) :
    (v.mapOptLifetimes g).WellFormed D Δ := by
  obtain ⟨hc, hl, hcs⟩ := Value.WellFormed.iff_closed_L.mp h
  exact Value.WellFormed.iff_closed_L.mpr ⟨(Value.closedIn_mapOptLifetimes_iff g v).mpr hc,
    (Value.WellFormedL.mapOptLifetimes_iff hD v g hc).mpr hl, Value.WellFormedCS.mapOpt v g hcs⟩

/-- The side conditions on the arguments survive a map of their lifetimes. -/
theorem SubstWfOkC.mapOpt {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx} {τs τs' : List Value}
    (hok : SubstWfOkC D T_d Δ τs τs') (g : Option Lifetime → Option Lifetime)
    (ηs : List Lifetime) :
    SubstWfOkC D (T_d.extendLfts ηs) Δ (τs.map (Value.mapOptLifetimes g))
      (τs'.map (Value.mapOptLifetimes g)) := by
  have hwl : ∀ {ρs : List Value}, (∀ v ∈ ρs, v.WellFormed D Δ) →
      ∀ v ∈ ρs.map (Value.mapOptLifetimes g), v.WellFormedL D Δ := by
    intro ρs h v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact ((h u hu).mapOptV hok.decls g).toL
  have hwf : ∀ {ρs : List Value}, (∀ v ∈ ρs, v.WellFormed D Δ) →
      ∀ v ∈ ρs.map (Value.mapOptLifetimes g), v.WellFormed D Δ := by
    intro ρs h v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact (h u hu).mapOptV hok.decls g
  have hcl : ∀ {ρs : List Value}, (∀ v ∈ ρs, v.Closed) →
      ∀ v ∈ ρs.map (Value.mapOptLifetimes g), v.Closed := by
    intro ρs h v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact (Value.closedIn_mapOptLifetimes_iff g u).mpr (h u hu)
  have hcall : ∀ {ρs : List Value}, VarCallableHyp D Δ T_d ρs →
      VarCallableHyp D Δ (T_d.extendLfts ηs) (ρs.map (Value.mapOptLifetimes g)) := by
    intro ρs h a ha
    show ((T_d.tyArg (ρs.map (Value.mapOptLifetimes g)) a).getD (.var a)).Callable D Δ
    rw [TypeDecl.tyArg_map_ext, Option.getD_map_mapOpt]
    exact (h a ha).mapOpt g
  refine ⟨⟨hok.decls, (List.length_map _).symm ▸ hok.len, (List.length_map _).symm ▸ hok.len',
    hwl hok.argsWF,
    hwl hok.argsWF', ?_, hcl hok.closed, hcl hok.closed'⟩, hcall hok.callable,
    hcall hok.callable', hwf hok.argsWF, hwf hok.argsWF'⟩
  simp only [List.map_map, Function.comp_def, Value.shape_mapOptLifetimes]
  exact hok.shape

/-- The premises of `SharedSubtype-FnPtr` / `Subtype-FnPtr` between two instantiations of a
    declared function pointer at a fresh `γ` and opening `γ⃗`, from the old-shape premises
    (`FnPrem`) of the instantiations at the replaced arguments (`fnPtr_substDecl_prems`). -/
theorem fnPtr_substDecl_core (P : LftCtx → Value → Value → Prop) {Q : Prop}
    {Γ : LftCtx} {T_d : TypeDecl} {n : Nat} {C : List LftVarConstraint} {fs : List Value}
    {f₀ : Value} {αs αt : List (Option Lifetime)} {τs τt : List Value}
    (rule : ∀ {γ : Lifetime} {C₀ C₁ : List LftVarConstraint}
      {τs₀ τs₁ : List Value} {τ₀ τ₁ : Value} {βs : List Lifetime},
      γ ∉ Γ.lifetimes ∪ ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes ∪ ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).allLifetimes →
      Value.replaceDead Γ γ ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs) = .fnPtr n C₀ τs₀ τ₀ →
      Value.replaceDead Γ γ ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt) = .fnPtr n C₁ τs₁ τ₁ →
      τs₀.length = τs₁.length →
      Fresh n βs ((Γ.freshBelow γ).lifetimes ∪ ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes ∪ ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).allLifetimes) →
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C₁) →
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C₀) →
      ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C₁)).SatisfiesList
        (LftVarConstraint.openFree (βs.map some) C₀) →
      (∀ k (hk : k < τs₀.length) (hk' : k < τs₁.length),
        P ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C₁))
          (τs₁[k].openBody (βs.map some)) (τs₀[k].openBody (βs.map some))) →
      P ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C₁))
        (τ₀.openBody (βs.map some)) (τ₁.openBody (βs.map some)) → Q)
    (hcs : ∀ v ∈ τs, v.Closed) (hct : ∀ v ∈ τt, v.Closed) {ηs : List Lifetime}
    (hS : (Value.fnPtr n C fs f₀).allLifetimes ⊆ T_d.boundLifetimes ∪ ηs.toFinset)
    (hne : (Value.fnPtr n C fs f₀).noEmptyLifetime)
    (L : Finset Lifetime)
    (hprem : ∀ γ, γ ∉ L ∪ Γ.lifetimes ∪
        ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes ∪
        ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).allLifetimes → ∀ γs,
      Fresh n γs (L ∪ (Γ.freshBelow γ).lifetimes ∪
        ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes ∪
        ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).allLifetimes) →
      FnPrem P (Γ.freshBelow γ) (T_d.extendLfts ηs) n C fs f₀
        (T_d.replArgs ηs (Γ.substDead γ) αs) (T_d.replArgs ηs (Γ.substDead γ) αt)
        (τs.map (Value.mapOptLifetimes (Γ.substDead γ)))
        (τt.map (Value.mapOptLifetimes (Γ.substDead γ))) γs) : Q := by
  obtain ⟨γ, hγ⟩ := Infinite.exists_notMem_finset (L ∪ Γ.lifetimes ∪
    ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes ∪
    ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).allLifetimes)
  obtain ⟨βs, hβ⟩ := Fresh.exists (L ∪ (Γ.freshBelow γ).lifetimes ∪
    ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes ∪
    ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).allLifetimes) n
  have h := fnPtr_substDecl_prems P hcs hct hS hne γ βs (hprem γ hγ βs hβ)
    (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _) (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)
  replace hγ : γ ∉ Γ.lifetimes ∪
      ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes ∪
      ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).allLifetimes :=
    fun hm => hγ (by simp only [Finset.mem_union] at hm ⊢; tauto)
  replace hβ := hβ.mono (Y := (Γ.freshBelow γ).lifetimes ∪
      ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes ∪
      ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).allLifetimes)
    (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)
  have hrd : ∀ (as : List (Option Lifetime)) (ts : List Value),
      Value.replaceDead Γ γ ((Value.fnPtr n C fs f₀).substDecl T_d (as.map LftVar.ofOpt) ts) =
        .fnPtr n (LftVarConstraint.mapFree (Γ.substDead γ)
            (T_d.substConstraints ((as.map LftVar.ofOpt).map (·.map (LftVar.shift 0))) C))
          ((fs.map (fun x => x.substDecl T_d ((as.map LftVar.ofOpt).map (·.map (LftVar.shift 0)))
            (ts.map (Value.shiftLft 0)))).map (Value.mapOptLifetimes (Γ.substDead γ)))
          ((f₀.substDecl T_d ((as.map LftVar.ofOpt).map (·.map (LftVar.shift 0)))
            (ts.map (Value.shiftLft 0))).mapOptLifetimes (Γ.substDead γ)) := by
    intro as ts
    rw [Value.substDecl_fnPtr_eq]
    simp [Value.replaceDead, Value.mapOptLifetimes]
  refine rule hγ (hrd αs τs) (hrd αt τt) (by simp) hβ h.1.1 h.1.2.1 h.1.2.2
    (fun k hk hk' => ?_) h.2.2
  have h' := h.2.1 k (by simp only [List.length_map] at hk ⊢; exact hk)
    (by simp only [List.length_map] at hk' ⊢; exact hk')
  simp only [List.getElem_map] at h' ⊢
  exact h'

/-- **Function pointers instantiated at two argument lists**, shared subtyping: the
    premises of `SharedSubtype-FnPtr` at a fresh `γ` (components after
    `replace_dead(Γ, γ, ·)`, in `Γ.freshBelow γ`) are the old-shape premises (`FnPrem`) of
    the instantiations at the replaced arguments (`Value.substDecl_mapOpt_repl`), in `T_d`
    extended by the other free lifetimes `η⃗` of the pointer. -/
theorem SharedSubtype.fnPtr_substDecl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {n : Nat} {C : List LftVarConstraint} {fs : List Value} {f₀ : Value}
    {αs αt : List (Option Lifetime)} {τs τt : List Value} (L : Finset Lifetime)
    (hcs : ∀ v ∈ τs, v.Closed) (hct : ∀ v ∈ τt, v.Closed) {ηs : List Lifetime}
    (hS : (Value.fnPtr n C fs f₀).allLifetimes ⊆ T_d.boundLifetimes ∪ ηs.toFinset)
    (hne : (Value.fnPtr n C fs f₀).noEmptyLifetime)
    (hc₀ : ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).Callable D Δ)
    (hc₁ : ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).Callable D Δ)
    (hw₁ : ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).WellFormed D Δ)
    (hprem : ∀ γ, γ ∉ L ∪ Γ.lifetimes ∪
        ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes ∪
        ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).allLifetimes → ∀ γs,
      Fresh n γs (L ∪ (Γ.freshBelow γ).lifetimes ∪
        ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes ∪
        ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).allLifetimes) →
      FnPrem (SharedSubtype D Δ) (Γ.freshBelow γ) (T_d.extendLfts ηs) n C fs f₀
        (T_d.replArgs ηs (Γ.substDead γ) αs) (T_d.replArgs ηs (Γ.substDead γ) αt)
        (τs.map (Value.mapOptLifetimes (Γ.substDead γ)))
        (τt.map (Value.mapOptLifetimes (Γ.substDead γ))) γs) :
    SharedSubtype D Δ Γ ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs)
      ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt) :=
  fnPtr_substDecl_core (SharedSubtype D Δ)
    (fun hγ h₀ h₁ hlen hβ hcl' hcl hsat hargs hret =>
      .fnPtr_same hc₀ hc₁ hw₁ hγ rfl h₀ h₁ hlen hβ hcl' rfl hcl hsat
        (fun k hk => hargs k hk (hlen ▸ hk)) hret)
    hcs hct hS hne L hprem

/-- `SharedSubtype.fnPtr_substDecl`, for regular subtyping. -/
theorem Subtype.fnPtr_substDecl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {T_d : TypeDecl} {n : Nat} {C : List LftVarConstraint} {fs : List Value} {f₀ : Value}
    {αs αt : List (Option Lifetime)} {τs τt : List Value} (L : Finset Lifetime)
    (hcs : ∀ v ∈ τs, v.Closed) (hct : ∀ v ∈ τt, v.Closed) {ηs : List Lifetime}
    (hS : (Value.fnPtr n C fs f₀).allLifetimes ⊆ T_d.boundLifetimes ∪ ηs.toFinset)
    (hne : (Value.fnPtr n C fs f₀).noEmptyLifetime)
    (hc₀ : ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).Callable D Δ)
    (hc₁ : ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).Callable D Δ)
    (hw₁ : ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).WellFormed D Δ)
    (hprem : ∀ γ, γ ∉ L ∪ Γ.lifetimes ∪
        ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes ∪
        ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).allLifetimes → ∀ γs,
      Fresh n γs (L ∪ (Γ.freshBelow γ).lifetimes ∪
        ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes ∪
        ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).allLifetimes) →
      FnPrem (fun X a b => Subtype D Δ X ∅ a b) (Γ.freshBelow γ) (T_d.extendLfts ηs) n C fs f₀
        (T_d.replArgs ηs (Γ.substDead γ) αs) (T_d.replArgs ηs (Γ.substDead γ) αt)
        (τs.map (Value.mapOptLifetimes (Γ.substDead γ)))
        (τt.map (Value.mapOptLifetimes (Γ.substDead γ))) γs) :
    Subtype D Δ Γ Α ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs)
      ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt) :=
  fnPtr_substDecl_core (fun X a b => Subtype D Δ X ∅ a b)
    (fun hγ h₀ h₁ hlen hβ hcl' hcl hsat hargs hret =>
      .fnPtr_same hc₀ hc₁ hw₁ hγ rfl h₀ h₁ hlen hβ hcl' rfl hcl hsat
        (fun k hk => hargs k hk (hlen ▸ hk)) hret)
    hcs hct hS hne L hprem

theorem fresh_split {γ : Lifetime} {G A B : Finset Lifetime} (h : γ ∉ G ∪ A ∪ B) :
    γ ∉ G ∧ γ ∉ A ∧ γ ∉ B := by
  simp only [Finset.mem_union, not_or] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem fresh_join {γ : Lifetime} {G A B : Finset Lifetime} (hG : γ ∉ G) (hA : γ ∉ A)
    (hB : γ ∉ B) : γ ∉ G ∪ A ∪ B := by
  simp only [Finset.mem_union, not_or]
  exact ⟨⟨hG, hA⟩, hB⟩

end BorrowCheck.BC

