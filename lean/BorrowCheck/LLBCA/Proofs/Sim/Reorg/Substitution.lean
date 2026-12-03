module

public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstCompat
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstExtend
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstFnPtr
public import BorrowCheck.BC.Proofs.HR.Ctx
public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Fresh
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.OpenBinders
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.ReorgBorrowGraph
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Core.Monotonicity
public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.BC.Proofs.Path
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.FnPtrOpen
public import BorrowCheck.BC.Proofs.LayoutEquivalent
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FrozenForgetTransport
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.LLBCA.Proofs.EraseHidden
public import BorrowCheck.LLBCA.Proofs.EraseCyclicSets
public import BorrowCheck.BC.Proofs.Basic
public import BorrowCheck.LLBCA.EvalStatement

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Renaming commutes with the embedding of a list of LLBCα lifetimes. -/
private theorem listOfOpt_map_rename (σ : Lifetime → Lifetime) (l : List (Option Lifetime)) :
    (l.map (Option.map σ)).flatMap (fun a => [BC.LftVar.ofOpt a]) =
      (l.flatMap fun a => [BC.LftVar.ofOpt a]).map (Option.map (BC.LftVar.rename σ)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa using ih

/-- `listOfOpt_map_rename`, in the bind form of the list coercion. -/
private theorem listBindOfOpt_map_rename (σ : Lifetime → Lifetime) (l : List (Option Lifetime)) :
    (l.map (Option.map σ) >>= fun a => pure (BC.LftVar.ofOpt a)) =
      (l >>= fun a => pure (BC.LftVar.ofOpt a)).map (Option.map (BC.LftVar.rename σ)) :=
  listOfOpt_map_rename σ l

/-- The renaming of an embedded LLBCα lifetime, in the bind form of the coercion. -/
private theorem bindFree_map_rename (σ : Lifetime → Lifetime) (a : Option Lifetime) :
    (a.map σ >>= fun x => pure (BC.LftVar.free x)) =
      (a >>= fun x => pure (BC.LftVar.free x)).map (BC.LftVar.rename σ) := by
  cases a with
  | none => rfl
  | some a => rfl

/-- The renaming of a list of embedded LLBCα lifetimes. -/
@[simp] private theorem map_rename_map_ofOpt (σ : Lifetime → Lifetime) (αs : List (Option Lifetime)) :
    (αs.map BC.LftVar.ofOpt).map (fun α => α.map (BC.LftVar.rename σ)) =
      (αs.map (Option.map σ)).map BC.LftVar.ofOpt := by
  simp only [List.map_map, Function.comp_def, BC.LftVar.map_rename_ofOpt]

private theorem latestFuture_substLifetimes
    (σ : Lifetime → Lifetime) (τ_f : BC.Ty) (τs : List BC.Ty) :
    latestFuture (τ_f.substLifetimes σ)
        (τs.map (BC.Ty.substLifetimes σ)) =
      (latestFuture τ_f τs).substLifetimes σ := by
  induction τs generalizing τ_f with
  | nil => rfl
  | cons τ τs ih =>
      simpa [latestFuture] using ih τ

private theorem Value.substLifetimes_variants (σ : Lifetime → Lifetime) (T : String)
    (n : Nat) (τs : List BC.Ty) (vs : List Value) (V : List (Option (List BC.Ty))) :
    Value.substLifetimes σ (.variants T n τs vs V) =
      .variants T n (τs.map (BC.Ty.substLifetimes σ)) (vs.map (Value.substLifetimes σ))
        (V.map (Option.map (List.map (BC.Ty.substLifetimes σ)))) := by
  simp only [Value.substLifetimes, Value.variants.injEq, true_and]
  congr 1
  funext υs?
  cases υs? <;> rfl

private theorem ToBC.substLifetimes
    {v : Value} {τ : BC.Ty} (σ : Lifetime → Lifetime)
    (h : v.toBC = τ) :
    (v.substLifetimes σ).toBC = τ.substLifetimes σ := by
  subst τ
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      cases v with
      | ifThenElse s b inner τ_i_0 τ =>
          have hi := ih (sizeOf inner) (by simp at hsize; omega) rfl
          cases b with
          | false =>
              simp only [Value.substLifetimes,
                  Value.toBC, Bool.false_eq_true,
                if_false, BC.Ty.substLifetimes, hi]
          | true =>
              simp only [Value.substLifetimes,
                  Value.toBC, if_true, BC.Ty.substLifetimes, hi]
      | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
          cases res with
          | false =>
              cases vis with
              | false => simp only [Value.substLifetimes,
                      Value.toBC, latestFuture_substLifetimes]
              | true =>
                  simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                      BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Ty.substLifetimes,
                    latestFuture_substLifetimes]
          | true =>
              have hc := ih (sizeOf c) (by simp at hsize; omega) rfl
              simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                  BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Ty.substLifetimes,
                latestFuture_substLifetimes, hc]
      | resBorrow res =>
          cases res with
          | false =>
              simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                  BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Ty.substLifetimes,
                latestFuture_substLifetimes]
          | true =>
              simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                  BC.LftVar.map_rename_ofOpt, BC.LftVar.rename, Value.toBC, BC.Ty.substLifetimes,
                latestFuture_substLifetimes, Option.map_some]
      | activatedResLoan | activatedResBorrow =>
          simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Ty.substLifetimes]
      | cyclicResLoan vis =>
          cases vis with
          | false | true =>
              simp only [Value.substLifetimes,
                  BC.LftVar.rename, Value.toBC, BC.Ty.substLifetimes,
                latestFuture_substLifetimes, Option.map_some]
      | cyclicResBorrow =>
          simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Ty.substLifetimes, latestFuture_substLifetimes]
      | lit q lv =>
          cases q with
          | none =>
              cases lv with
              | mk transparent lit =>
                  cases transparent with
                  | false | true =>
                      simp [Value.substLifetimes,
                          Value.toBC, Literal.toBC,
                        BC.Ty.substLifetimes]
          | some tag =>
              obtain ⟨s, vis⟩ := tag
              cases lv with
              | mk transparent lit =>
                  cases vis with
                  | false =>
                      cases transparent with
                      | false | true =>
                          simp [Value.substLifetimes,
                              Value.toBC, Literal.toBC,
                            BC.Ty.substLifetimes]
                  | true =>
                      cases transparent with
                      | false | true =>
                          simp [Value.substLifetimes,
                              Value.toBC, Literal.toBC,
                            BC.Ty.substLifetimes]
      | fnPtr f τs τ_fn τ_fn_0 =>
          simp only [Value.substLifetimes, Value.toBC]
      | var name inner =>
          simp only [Value.substLifetimes,
              Value.toBC, BC.Ty.substLifetimes]
      | tuple vs =>
          simp only [Value.substLifetimes,
              Value.toBC, BC.Ty.substLifetimes,
            BC.Ty.tuple.injEq, List.map_map]
          apply List.map_congr_left
          intro inner hmem
          exact ih (sizeOf inner) (by
            have hlt := List.sizeOf_lt_of_mem hmem
            simp only [Value.tuple.sizeOf_spec] at hsize
            omega) rfl
      | mutLoan vis ℓ α₀ α τ_f τs =>
          cases vis with
          | false =>
              simp only [Value.substLifetimes,
                  Value.toBC, latestFuture_substLifetimes]
          | true =>
              simp only [Value.substLifetimes,
                  BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Ty.substLifetimes,
                Option.map_some, latestFuture_substLifetimes]
      | mutBorrow ℓ α₀ α τ_p_0 τ_p inner =>
          have hi := ih (sizeOf inner) (by
            simp only [Value.mutBorrow.sizeOf_spec] at hsize
            omega) rfl
          simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Ty.substLifetimes, hi]
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
          cases ov with
          | none => simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Ty.substLifetimes]
          | some w => simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Ty.substLifetimes]
      | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
          cases vis with
          | false =>
              simp only [Value.substLifetimes,
                  Value.toBC, latestFuture_substLifetimes]
          | true =>
              simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                  BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Ty.substLifetimes,
                latestFuture_substLifetimes]
      | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c inner =>
          simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Ty.substLifetimes]
      | virtualMutLoan α₀ α inner τ_f τs =>
          simp only [Value.substLifetimes,
              BC.LftVar.rename, Value.toBC, BC.Ty.substLifetimes,
            Option.map_some, latestFuture_substLifetimes]
      | fakeMutLoan α inner =>
          have hi := ih (sizeOf inner) (by
            simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
            omega) rfl
          simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Ty.substLifetimes, hi]
      | shrLoan vis ℓ α inner =>
          have hi := ih (sizeOf inner) (by
            simp only [Value.shrLoan.sizeOf_spec] at hsize
            omega) rfl
          cases vis with
          | false => simp only [Value.substLifetimes,
                  Value.toBC, hi]
          | true => simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                  BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Ty.substLifetimes, hi]
      | shrBorrow ℓ α₀ τ₀ α τ =>
          simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Ty.substLifetimes]
      | deadShrBorrow α τ₀ τ ov =>
          cases ov with
          | none => simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Ty.substLifetimes]
          | some w => simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Ty.substLifetimes]
      | box inner =>
          have hi := ih (sizeOf inner) (by
            simp only [Value.box.sizeOf_spec] at hsize
            omega) rfl
          simp only [Value.substLifetimes,
              Value.toBC, BC.Ty.substLifetimes, hi]
      | adt T index flag αs τs vs =>
          cases flag with
          | false =>
              cases αs with
              | none =>
                  simp only [Value.substLifetimes,
                      Option.map_none, Value.toBC,
                    BC.Ty.substLifetimes, List.map_nil]
              | some lfts =>
                  simp [Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes,
                    listOfOpt_map_rename]
          | true =>
              simp only [Value.substLifetimes,
                  Value.toBC, BC.Ty.substLifetimes,
                BC.Ty.cons.injEq, true_and, List.map_map]
              apply List.map_congr_left
              intro inner hmem
              exact ih (sizeOf inner) (by
                have hlt := List.sizeOf_lt_of_mem hmem
                simp only [Value.adt.sizeOf_spec] at hsize
                omega) rfl
      | variants T n τs vs V =>
          have hfs : (vs.map (Value.substLifetimes σ)).map Value.toBC =
              (vs.map Value.toBC).map (BC.Ty.substLifetimes σ) := by
            simp only [List.map_map]
            apply List.map_congr_left
            intro inner hmem
            exact ih (sizeOf inner) (by
              have hlt := List.sizeOf_lt_of_mem hmem
              simp only [Value.variants.sizeOf_spec] at hsize
              omega) rfl
          rw [Value.substLifetimes_variants]
          simp only [Value.toBC, BC.Ty.substLifetimes_variants, List.map_set, Option.map_some,
            hfs]
      | bot inner τ =>
          cases inner with
          | none => simp only [Value.substLifetimes,
                Value.toBC, BC.Ty.substLifetimes]
          | some inner => simp only [Value.substLifetimes,
                Value.toBC, BC.Ty.substLifetimes]

private theorem Value.toBC_substLifetimes
    (σ : Lifetime → Lifetime) (v : Value) :
    (v.substLifetimes σ).toBC = v.toBC.substLifetimes σ :=
  ToBC.substLifetimes σ rfl

private theorem bindingsToBC_substLifetimes
    (σ : Lifetime → Lifetime) (bindings : List (Binder × Value)) :
    bindingsToBC
        (bindings.map (fun (b, v) =>
          (b, v.substLifetimes σ))) =
      (bindingsToBC bindings).map
        (fun (x, τ) => (x, τ.substLifetimes σ)) := by
  induction bindings with
  | nil => rfl
  | cons p bindings ih =>
      obtain ⟨b, v⟩ := p
      cases b with
      | anon =>
          simpa [bindingsToBC,
            Value.toBC_substLifetimes σ v] using ih
      | named x =>
          simpa [bindingsToBC,
            Value.toBC_substLifetimes σ v] using
            congrArg (List.cons (x,
              BC.Ty.substLifetimes σ v.toBC)) ih

private theorem Env.bindings_substLifetimes
    (σ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimes σ).bindings =
      Ω.bindings.map (fun (b, v) =>
        (b, v.substLifetimes σ)) := by
  cases Ω with
  | mk elems =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame => simpa [Env.substLifetimes] using ih
          | binding b v => simpa [Env.substLifetimes] using ih

private theorem Env.outFrames_bindings_substLifetimes
    (σ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimes σ).outFrames.bindings =
      Ω.outFrames.bindings.map (fun (b, v) =>
        (b, v.substLifetimes σ)) := by
  cases Ω with
  | mk elems =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame =>
              simpa [Env.substLifetimes, Env.outFrames] using
                Env.bindings_substLifetimes σ ⟨rest⟩
          | binding b v => exact ih

private theorem Env.curFrame_bindings_substLifetimes
    (σ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimes σ).curFrame.bindings =
      Ω.curFrame.bindings.map (fun (b, v) =>
        (b, v.substLifetimes σ)) := by
  cases Ω with
  | mk elems =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame => rfl
          | binding b v => simpa [Env.substLifetimes] using ih

theorem Env.toBC_substLifetimes
    (σ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimes σ).toBC =
      Ω.toBC.substLifetimes σ := by
  unfold Env.toBC
  rw [Env.curFrame_bindings_substLifetimes]
  apply congrArg BC.Env.mk
  exact bindingsToBC_substLifetimes σ Ω.curFrame.bindings

/-- **The reverse direction, for a lifetime in the image of `σ`.** A lifetime
    `σ` produces is dead in the substituted context only if its preimages were
    dead already. This is what transports the strict mode's "no dead shared
    loan" condition, which — unlike everything else in `Value.WellFormed` —
    reads deadness *negatively*. -/
private theorem BC.LftDead.substLifetimesTight_inv
    {σ : Lifetime → Lifetime} {Γ : BC.LftCtx}
    (hcompat : LftSubstCompat σ Γ)
    {α : Option Lifetime}
    (h : BC.LftDead (BC.LftCtx.substLifetimesTight σ Γ) (α.map σ)) :
    BC.LftDead Γ α := by
  rcases α with _ | α
  · exact (.emptyDead rfl)
  · exact .dead rfl (fun hlive => h.not_live
      (BC.LftLive.substLifetimesTight hcompat hlive))

private theorem BC.Compat.substLifetimes
    (σ : Lifetime → Lifetime) {τ τ' : BC.Ty}
    (h : BC.Compat D τ τ') :
    BC.Compat D (τ.substLifetimes σ) (τ'.substLifetimes σ) :=
  BorrowCheck.BC.Compat.substLifetimes σ h

/-- Renaming lifetimes preserves BC well-formedness: the predicate only
    constrains type variables, declared arities and the compatibility of the
    types a value stores, none of which a lifetime renaming can disturb. -/
theorem BC.Ty.WellFormedL.substLifetimes {Δ : BC.TyVarCtx}
    (σ : Lifetime → Lifetime) {τ : BC.Ty}
    (h : BC.Ty.WellFormedL D Δ τ) :
    BC.Ty.WellFormedL D Δ (τ.substLifetimes σ) := by
  have key : ∀ n, ∀ {τ : BC.Ty}, BC.Ty.WellFormedL D Δ τ →
      τ.size < n → BC.Ty.WellFormedL D Δ (τ.substLifetimes σ) := by
    intro n
    induction n with
    | zero => intro τ _ hsize; omega
    | succ n ih =>
        intro τ h hsize
        have listKey : ∀ (τs : List BC.Ty),
            (∀ υ ∈ τs, BC.Ty.WellFormedL D Δ υ) →
            BC.Tys.size τs < n + 1 →
            ∀ υ ∈ τs.map (BC.Ty.substLifetimes σ),
              BC.Ty.WellFormedL D Δ υ := by
          intro τs hall hsz υ hυ
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ
          have hmem := BC.Tys.size_lt_of_mem hw
          exact ih (hall w hw) (by omega)
        cases τ with
        | symbolic => simpa only [BC.Ty.substLifetimes] using h
        | ifThenElse s τ₀ τ₁ =>
            simp only [BC.Ty.substLifetimes, BC.Ty.WellFormedL] at h ⊢
            exact ⟨BC.Compat.substLifetimes σ h.1,
              ih h.2.1 (by simp only [BC.Ty.size] at hsize; omega), ih h.2.2 (by simp only [BC.Ty.size] at hsize; omega)⟩
        | resLoan α p c β f =>
            simp only [BC.Ty.substLifetimes, BC.Ty.WellFormedL] at h ⊢
            exact ⟨BC.Compat.substLifetimes σ h.1, BC.Compat.substLifetimes σ h.2.1,
              ih h.2.2.1 (by simp only [BC.Ty.size] at hsize; omega),
              ih h.2.2.2.1 (by simp only [BC.Ty.size] at hsize; omega), ih h.2.2.2.2 (by simp only [BC.Ty.size] at hsize; omega)⟩
        | resBorrow α p β f =>
            simp only [BC.Ty.substLifetimes, BC.Ty.WellFormedL] at h ⊢
            exact ⟨BC.Compat.substLifetimes σ h.1,
              ih h.2.1 (by simp only [BC.Ty.size] at hsize; omega), ih h.2.2 (by simp only [BC.Ty.size] at hsize; omega)⟩
        | lit l => simp only [BC.Ty.substLifetimes, BC.Ty.WellFormedL.lit_iff]
        | fnPtr m C τs τ =>
            obtain ⟨βs, hlen, hC, hτs, hτ⟩ := BC.Ty.WellFormedL.fnPtr_iff.mp h
            simp only [BC.Ty.size] at hsize
            have hopen : ∀ υ : BC.Ty,
                (υ.substLifetimes σ).open ((βs.map σ).map some) =
                  (υ.open (βs.map some)).substLifetimes σ := fun υ =>
              (BorrowCheck.BC.Ty.substLifetimes_openBody σ βs υ).symm
            rw [BorrowCheck.BC.Ty.substLifetimes_fnPtr]
            refine BC.Ty.WellFormedL.fnPtr_iff.mpr ⟨βs.map σ, by simpa using hlen, ?_, ?_, ?_⟩
            · rw [← BorrowCheck.BC.LftVarConstraint.substLifetimes_openBody]
              exact (BorrowCheck.BC.LftVarConstraint.closed_substLifetimes_iff).mpr hC
            · intro υ hυ
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ
              rw [hopen]
              exact ih (hτs w hw) (by
                have := BC.Tys.size_lt_of_mem hw
                rw [BorrowCheck.BC.Ty.size_openBody]; omega)
            · rw [hopen]
              exact ih hτ (by rw [BorrowCheck.BC.Ty.size_openBody]; omega)
        | var name =>
            simpa only [BC.Ty.substLifetimes,
              BC.Ty.WellFormedL.var_iff] using h
        | tuple τs =>
            simp only [BC.Ty.substLifetimes,
              BC.Ty.WellFormedL.tuple_iff] at h ⊢
            exact listKey τs h (by
              simp only [BC.Ty.size] at hsize; omega)
        | mutBorrow α τ_p τ_c =>
            simp only [BC.Ty.substLifetimes,
              BC.Ty.WellFormedL] at h ⊢
            exact ⟨BC.Compat.substLifetimes σ h.1,
              ih h.2.1 (by
                simp only [BC.Ty.size] at hsize; omega),
              ih h.2.2 (by
                simp only [BC.Ty.size] at hsize; omega)⟩
        | shrBorrow α τ_b =>
            simp only [BC.Ty.substLifetimes,
              BC.Ty.WellFormedL] at h ⊢
            exact ih h (by
              simp only [BC.Ty.size] at hsize; omega)
        | mutLoan α τ_i =>
            simp only [BC.Ty.substLifetimes,
              BC.Ty.WellFormedL] at h ⊢
            exact ih h (by
              simp only [BC.Ty.size] at hsize; omega)
        | shrLoan α τ_i =>
            simp only [BC.Ty.substLifetimes,
              BC.Ty.WellFormedL] at h ⊢
            exact ih h (by
              simp only [BC.Ty.size] at hsize; omega)
        | box τ_i =>
            simp only [BC.Ty.substLifetimes,
              BC.Ty.WellFormedL.box_iff] at h ⊢
            exact ih h (by
              simp only [BC.Ty.size] at hsize; omega)
        | bot τ_i =>
            simp only [BC.Ty.substLifetimes,
              BC.Ty.WellFormedL.bot_iff] at h ⊢
            exact ih h (by
              simp only [BC.Ty.size] at hsize; omega)
        | adt T αs τs =>
            obtain ⟨⟨T_d, hd, hlenα, hlenτ⟩, hargs⟩ :=
              BC.Ty.WellFormedL.adt_iff.mp h
            simp only [BC.Ty.substLifetimes]
            refine BC.Ty.WellFormedL.adt_iff.mpr
              ⟨⟨T_d, hd, by simpa using hlenα, by simpa using hlenτ⟩, ?_⟩
            exact listKey τs hargs (by
              simp only [BC.Ty.size] at hsize; omega)
        | cons T m τs υs =>
            obtain ⟨hargs, ⟨T_d, hd, hlenτ, hm, hlenf, hcompat⟩, hυs⟩ :=
              BC.Ty.WellFormedL.cons_iff.mp h
            have hfields :
                T_d.fieldTypes m
                    (List.replicate T_d.lifetimes.length none)
                    (τs.map (BC.Ty.substLifetimes σ)) =
                  (T_d.fieldTypes m (List.replicate T_d.lifetimes.length none) τs).map
                    (BC.Ty.substLifetimes σ) := by
              simpa only [List.map_replicate, Option.map_none] using
                (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ)
                  (T_d := T_d) (n := m)
                  (αs := List.replicate T_d.lifetimes.length none) (τs := τs) rfl)
            simp only [BC.Ty.substLifetimes]
            refine BC.Ty.WellFormedL.cons_iff.mpr
              ⟨listKey τs hargs (by
                  simp only [BC.Ty.size] at hsize; omega),
                ⟨T_d, hd, by simpa using hlenτ, hm, ?_, ?_⟩, ?_⟩
            · rw [hfields]; simpa using hlenf
            · intro k hk hk'
              have hkk : k < (T_d.fieldTypes m (List.replicate T_d.lifetimes.length none) τs).length := by
                have := hfields ▸ hk
                simpa using this
              have hkυ : k < υs.length := by simpa using hk'
              rw [List.getElem_of_eq hfields hk]
              simp only [List.getElem_map]
              exact BC.Compat.substLifetimes σ (hcompat k hkk hkυ)
            · exact listKey υs hυs (by
                simp only [BC.Ty.size] at hsize; omega)
        | variants T τs V =>
            obtain ⟨hargs, ⟨T_d, hd, hlenτ, hlenV, hne, hflen, hfcomp⟩, hυs⟩ :=
              BC.Ty.WellFormedL.variants_iff.mp h
            rw [BC.Ty.substLifetimes_variants]
            refine BC.Ty.WellFormedL.variants_iff.mpr
              ⟨listKey τs hargs (by simp only [BC.Ty.size] at hsize; omega),
                ⟨T_d, hd, by simpa using hlenτ, by simpa using hlenV,
                  BC.Variants.exists_ne_none_map_optMap hne, ?_, ?_⟩, ?_⟩
            · intro m υs hm
              obtain ⟨υs₀, h₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp hm
              simpa using hflen m υs₀ h₀
            · intro m υs hm k hk hk'
              obtain ⟨υs₀, h₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp hm
              rw [BC.TypeDecl.subst_field_substLifetimes_empty hk']
              simpa only [List.getElem_map] using
                BC.Compat.substLifetimes σ (hfcomp m υs₀ h₀ k (by simpa using hk) hk')
            · rw [BC.Variants.forall_mem_map_optMap]
              intro υs hυs' υ hυ
              have h₁ := BC.Tys.size_lt_of_mem hυ
              have h₂ := BC.Variants.size_lt_of_mem hυs'
              exact ih (hυs υs hυs' υ hυ) (by simp only [BC.Ty.size] at hsize; omega)
  exact key (τ.size + 1) h (Nat.lt_succ_self _)

/-- Renaming lifetimes preserves BC well-formedness. -/
private theorem BC.Ty.WellFormed.substLifetimes {Δ : BC.TyVarCtx}
    (σ : Lifetime → Lifetime) {τ : BC.Ty}
    (h : BC.Ty.WellFormed D Δ τ) :
    BC.Ty.WellFormed D Δ (τ.substLifetimes σ) :=
  BorrowCheck.BC.Ty.WellFormed.substLifetimes σ h

theorem BC.Ty.WellFormed.renameLifetimes {Δ : BC.TyVarCtx}
    (σ : Lifetime → Lifetime) {τ : BC.Ty} (h : BC.Ty.WellFormed D Δ τ) :
    BC.Ty.WellFormed D Δ (τ.substLifetimes σ) :=
  BC.Ty.WellFormed.substLifetimes σ h


/-- `Subtype`, `SubtypeV` and `Forgettable` are mutually inductive, so this is a
    *structural* induction on the derivation. A `sizeOf`-based measure would not
    do: `Subtype-Cons-Adt` and `Subtype-Adt-Struct` compare the field values
    against the instantiated declared field types, whose size comes from `𝒟` and
    is unrelated to either compared value.

    The recursor is applied positionally (rather than through `induction … with`)
    because `Subtype` and `Forgettable` share constructor names, which `with`
    rejects as duplicate alternatives. -/
private theorem BC.AdtLftForgettable.substLifetimes
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {T : String} {αs : List (Option Lifetime)}
    [hcompat : LftSubstCompat σ Γ]
    (h : BC.AdtLftForgettable D Γ T αs) :
    BC.AdtLftForgettable D (BC.LftCtx.substLifetimesTight σ Γ) T
      (αs.map (Option.map σ)) := by
  obtain ⟨T_d, hd, hcons⟩ := h
  refine ⟨T_d, hd, fun c hc => ?_⟩
  have hle := BC.LftLe.substLifetimesTight σ (hcons c hc)
  simp only [BC.TypeDecl.substParams_lft] at hle ⊢
  simpa only [← BC.TypeDecl.lftArg_map (f := Option.map σ) rfl] using hle

private theorem BC.LftSet.filterLe_image_subst (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} [hc : LftSubstCompat σ Γ] {μ : Option Lifetime} {Α : BC.LftSet} :
    ∀ β ∈ (BC.LftSet.filterLe Γ μ Α).image (Option.map σ),
      β ∈ BC.LftSet.filterLe (BC.LftCtx.substLifetimesTight σ Γ)
        (μ.map σ) (Α.image (Option.map σ)) ∨
      BC.LftDead (BC.LftCtx.substLifetimesTight σ Γ) β := by
  intro β hβ
  obtain ⟨β₀, hβ₀, rfl⟩ := Finset.mem_image.mp hβ
  obtain ⟨hv, hle, γ, hγ, hβγ⟩ := BC.LftSet.mem_filterLe.mp hβ₀
  have hv' : BC.LftLiveOpt (BC.LftCtx.substLifetimesTight σ Γ) (β₀.map σ) := by
    rcases β₀ with _ | b
    · exact hv.elim
    · exact BC.LftLive.substLifetimesTight hc hv
  exact Or.inl (BC.LftSet.mem_filterLe.mpr ⟨hv', BC.LftLe.substLifetimesTight σ hle,
    γ.map σ, Finset.mem_image_of_mem _ hγ,
    BC.LftLe.substLifetimesTight σ hβγ⟩)

private theorem BC.LftSet.filterLe_image_subst_retarget (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} [hc : LftSubstCompat σ Γ] {μ : Option Lifetime} {Α : BC.LftSet} :
    ∀ β ∈ (BC.LftSet.filterLe Γ μ Α).image (Option.map σ),
      BC.LftDead (BC.LftCtx.substLifetimesTight σ Γ) β ∨
      ∃ γ ∈ BC.LftSet.filterLe (BC.LftCtx.substLifetimesTight σ Γ) (μ.map σ)
        (Α.image (Option.map σ)),
        BC.LftLe (BC.LftCtx.substLifetimesTight σ Γ) β γ := by
  intro β hβ
  rcases BC.LftSet.filterLe_image_subst σ β hβ with hmem | hdead
  · exact Or.inr ⟨β, hmem, BC.LftLe.refl⟩
  · exact Or.inl hdead

/-- `replace_dead(Γ, γ, ·)` followed by a compatible collapse `σγ` of `Γ'` equals `σ` followed by
    `{dead_σ(Γ) ↦ γ'}`, when `σγ` sends `γ ↦ γ'` and agrees with `σ` on the live lifetimes of
    `Γ` (the other lifetimes of `v`, layout annotations included, are replaced by `γ`). -/
private theorem BC.Ty.substLifetimes_mapOpt_substDead_compat {σ σγ : Lifetime → Lifetime}
    {Γ : BC.LftCtx} (hcompat : LftSubstCompat σ Γ) {γ γ' : Lifetime} (hσγ : σγ γ = γ')
    (hagree : ∀ x ∈ Γ.live, σγ x = σ x) (v : BC.Ty) :
    (v.mapOptLifetimes (Γ.replaceDead γ)).substLifetimes σγ =
      (v.substLifetimes σ).mapOptLifetimes ((Γ.substLifetimes σ).replaceDead γ') := by
  rw [BC.Ty.substLifetimes_eq_mapOpt, BC.Ty.substLifetimes_eq_mapOpt,
    BC.Ty.mapOptLifetimes_comp, BC.Ty.mapOptLifetimes_comp]
  refine BC.Ty.mapOptLifetimes_congr ?_ v fun x _ => ?_
  · simp only [BC.LftCtx.replaceDead, if_pos (BC.LftDead.emptyDead rfl), Option.map_some, hσγ,
      Option.map_none]
  · have hd := hcompat.dead_iff (a := some x)
    simp only [Option.map_some] at hd
    simp only [BC.LftCtx.replaceDead, Option.map_some]
    by_cases h : BC.LftDead Γ (some x)
    · rw [if_pos h, if_pos (hd.mpr h), Option.map_some, hσγ]
    · have hx : x ∈ Γ.live := by
        by_contra hn
        exact h (.dead rfl hn)
      rw [if_neg h, if_neg (fun h' => h (hd.mp h')), Option.map_some, hagree x hx]

/-- Setup for renaming an instance of the function-pointer rule along a compatible
    collapse `σ`: the fresh `γ` is sent to a lifetime `γ'` fresh for the image, by a
    collapse `σγ` compatible with `Γ'` whose image of `Γ'` is `σ(Γ).freshBelow γ'`, and the
    replaced types are mapped onto the replaced images. -/
private theorem LftSubstCompat.fnPtr_substDead_setup {σ : Lifetime → Lifetime}
    {Γ : BC.LftCtx} (hcompat : LftSubstCompat σ Γ) {v₀ v₁ : BC.Ty} {γ : Lifetime}
    (hγ : γ ∉ Γ.lifetimes ∪ v₀.lifetimes ∪ v₁.lifetimes) :
    ∃ (γ' : Lifetime) (σγ : Lifetime → Lifetime), LftSubstCompat σγ (Γ.freshBelow γ) ∧
      γ' ∉ (Γ.substLifetimes σ).lifetimes ∪ (v₀.substLifetimes σ).lifetimes ∪
        (v₁.substLifetimes σ).lifetimes ∧
      (v₀.mapOptLifetimes (Γ.replaceDead γ)).substLifetimes σγ =
        (v₀.substLifetimes σ).mapOptLifetimes ((Γ.substLifetimes σ).replaceDead γ') ∧
      (v₁.mapOptLifetimes (Γ.replaceDead γ)).substLifetimes σγ =
        (v₁.substLifetimes σ).mapOptLifetimes ((Γ.substLifetimes σ).replaceDead γ') ∧
      (Γ.freshBelow γ).substLifetimes σγ = (Γ.substLifetimes σ).freshBelow γ' := by
  obtain ⟨γs, hγs⟩ := BC.Fresh.exists ((Γ.substLifetimes σ).lifetimes ∪
    (v₀.substLifetimes σ).lifetimes ∪ (v₁.substLifetimes σ).lifetimes) 1
  obtain ⟨γ', rfl⟩ := List.length_eq_one_iff.mp hγs.1
  have hγ' := hγs.not_mem (List.mem_singleton_self γ')
  have hγ'Γ : γ' ∉ Γ.live.image σ := fun h => hγ' (Finset.mem_union_left _
    (Finset.mem_union_left _ (by
      simp only [BC.LftCtx.lifetimes, Finset.mem_union]
      exact Or.inl h)))
  have hγΓ : γ ∉ Γ.live := fun h => hγ (Finset.mem_union_left _ (Finset.mem_union_left _ (by
    simp only [BC.LftCtx.lifetimes, Finset.mem_union]
    exact Or.inl h)))
  obtain ⟨σγ, h₁, h₂, h₃, h₄⟩ := hcompat.freshBelow_renaming hγΓ hγ'Γ
  have hag : ∀ x ∈ Γ.live, σγ x = σ x := fun x hx =>
    h₂ x (fun he => hγΓ (he ▸ hx)) (fun he => hγ'Γ (he ▸ Finset.mem_image_of_mem σ hx))
  exact ⟨γ', σγ, h₃, hγ',
    BC.Ty.substLifetimes_mapOpt_substDead_compat hcompat h₁ hag v₀,
    BC.Ty.substLifetimes_mapOpt_substDead_compat hcompat h₁ hag v₁, h₄⟩

/-- Lifetime renaming transports shared subtyping, subtyping and
    forgettability; proven together since the judgements are mutually
    defined (`Subtype-SharedBorrow` has a shared subtyping premise). -/
private theorem BC.substLifetimesBlock {Δ : TyVarCtx} :
    (∀ {Γ : BC.LftCtx} {τ τ' : BC.Ty} (h : BC.SharedSubtype D Δ.toBC Γ τ τ'),
      (fun Γ τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [LftSubstCompat σ Γ],
      BC.SharedSubtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
        (τ.substLifetimes σ) (τ'.substLifetimes σ)) Γ τ τ' h) ∧
    (∀ {Γ : BC.LftCtx} {Α : BC.LftSet} {τ τ' : BC.Ty}
      (h : BC.Subtype D Δ.toBC Γ Α τ τ'), (fun Γ Α τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [LftSubstCompat σ Γ],
      BC.Subtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
        (Α.image (Option.map σ))
        (τ.substLifetimes σ) (τ'.substLifetimes σ)) Γ Α τ τ' h) ∧
    (∀ {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool} {τ : BC.Ty}
      (h : BC.Forgettable D Δ.toBC Γ Α inside τ), (fun Γ Α inside τ _ =>
      ∀ {σ : Lifetime → Lifetime} [LftSubstCompat σ Γ],
      BC.Forgettable D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
        (Α.image (Option.map σ)) inside (τ.substLifetimes σ)) Γ Α inside τ h) := by
  suffices key : (∀ {Γ : BC.LftCtx} {Α : BC.LftSet} {m : BC.SubtypeMode} {τ τ' : BC.Ty}
      (h : BC.SubtypeM D Δ.toBC Γ Α m τ τ'), (fun Γ Α m τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hcompat : LftSubstCompat σ Γ],
      BC.SubtypeM D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
        (Α.image (Option.map σ)) m
        (τ.substLifetimes σ) (τ'.substLifetimes σ)) Γ Α m τ τ' h) ∧
    (∀ {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool} {τ : BC.Ty}
      (h : BC.Forgettable D Δ.toBC Γ Α inside τ), (fun Γ Α inside τ _ =>
      ∀ {σ : Lifetime → Lifetime} [hcompat : LftSubstCompat σ Γ],
      BC.Forgettable D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
        (Α.image (Option.map σ)) inside (τ.substLifetimes σ)) Γ Α inside τ h) from by
    refine ⟨?_, fun h => key.1 h, fun h => key.2 h⟩
    intro Γ τ τ' h σ _
    have h' := key.1 h (σ := σ)
    simp only [Finset.image_empty] at h'
    exact h'
  refine ⟨@BC.SubtypeM.recAll D Δ.toBC
      (fun Γ Α m τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hcompat : LftSubstCompat σ Γ],
      BC.SubtypeM D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
        (Α.image (Option.map σ)) m
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ m p τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hcompat : LftSubstCompat σ Γ],
      BC.SubtypeMV D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ) m p
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ Α inside τ _ =>
      ∀ {σ : Lifetime → Lifetime} [hcompat : LftSubstCompat σ Γ],
      BC.Forgettable D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
        (Α.image (Option.map σ)) inside (τ.substLifetimes σ))
      ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRightForget ?mutLoanRight ?shrLoanRight
      ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse
      ?variants ?consVariants ?variantsCons ?variantsAdt
      ?sharedShrLoanLeft ?sharedBot
      ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
      ?covariant ?contravariant ?invariant ?fsubtype ?fvar ?fbox ?ftuple ?flit ?fmutBorrow
      ?fshrBorrow ?fmutLoan ?fshrLoan ?fresBorrow ?fresLoan ?fadt ?fcons ?fstruct ?fbot ?ffnPtr
      ?fsymbolic ?fifThenElse ?fvariants,
    @BC.Forgettable.recAll D Δ.toBC
      (fun Γ Α m τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hcompat : LftSubstCompat σ Γ],
      BC.SubtypeM D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
        (Α.image (Option.map σ)) m
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ m p τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hcompat : LftSubstCompat σ Γ],
      BC.SubtypeMV D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ) m p
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ Α inside τ _ =>
      ∀ {σ : Lifetime → Lifetime} [hcompat : LftSubstCompat σ Γ],
      BC.Forgettable D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
        (Α.image (Option.map σ)) inside (τ.substLifetimes σ))
      ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRightForget ?mutLoanRight ?shrLoanRight
      ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse
      ?variants ?consVariants ?variantsCons ?variantsAdt
      ?sharedShrLoanLeft ?sharedBot
      ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
      ?covariant ?contravariant ?invariant ?fsubtype ?fvar ?fbox ?ftuple ?flit ?fmutBorrow
      ?fshrBorrow ?fmutLoan ?fshrLoan ?fresBorrow ?fresLoan ?fadt ?fcons ?fstruct ?fbot ?ffnPtr
      ?fsymbolic ?fifThenElse ?fvariants⟩
  case fsubtype =>
      intro Γ Α inside τ τ' hs hf ihs ihf σ hcompat
      exact .subtype ihs ihf
  case literalValue =>
      intro Γ Α _ v₀ v₁ lit hs ht σ hcompat
      subst hs; subst ht
      simpa [BC.Ty.substLifetimes, BC.Literal.Val.toType] using
        (BC.SubtypeM.literalValue (D := D) (Δ := Δ.toBC)
          (Γ := BC.LftCtx.substLifetimesTight σ Γ) (Α := Α.image (Option.map σ)) rfl rfl)
  case symbolicElim =>
      intros
      rename_i hs ht hne σ hcompat
      subst hs; subst ht
      simp only [BC.Ty.substLifetimes]
      exact .symbolicElim rfl rfl hne
  case symbolicSubtype =>
      intros
      rename_i hs ht hne hsub ih σ hcompat
      subst hs; subst ht
      simp only [BC.Ty.substLifetimes] at ih ⊢
      exact .symbolicSubtype rfl rfl hne ih
  case ifThenElse =>
      intros
      rename_i hs ht h₀ h₁ ih₀ ih₁ σ hcompat
      subst hs; subst ht
      simp only [BC.Ty.substLifetimes]
      exact .ifThenElse rfl rfl ih₀ ih₁
  case fsymbolic =>
      intros
      rename_i hs σ hcompat
      subst hs
      simp only [BC.Ty.substLifetimes]
      exact .symbolic rfl
  case fifThenElse =>
      intros
      rename_i hs h₀ h₁ ih₀ ih₁ σ hcompat
      subst hs
      simp only [BC.Ty.substLifetimes]
      exact .ifThenElse rfl ih₀ ih₁
  case variants =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ h₀ h₁ hd hlenτ harity hargs hV hV' hne hnone hlenυ _ hσd hlen'
        hcomp ih σ hcompat
      subst h₀ h₁ hσd
      rw [BC.Ty.substLifetimes_variants, BC.Ty.substLifetimes_variants]
      refine .variants rfl rfl hd (by simpa using hlenτ) (by simpa using harity)
        (fun j hj => ?_) (by simpa using hV) (by simpa using hV')
        (BC.Variants.exists_ne_none_map_optMap hne) (fun n hn => ?_)
        (fun n υs υs' h => ?_) (fun n υs υs' h k hk hk' => ?_) rfl (fun n υs' h => ?_)
        (fun n υs' h k hk hk' => ?_)
      · simpa only [List.getElem_map] using
          BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
      · rw [Ne, BC.Variants.lookup_map_optMap_eq_none] at hn ⊢
        exact hnone n hn
      · obtain ⟨hl, hl'⟩ := h
        obtain ⟨υs₀, h₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp hl
        obtain ⟨υs₀', h₀', rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp hl'
        simpa using hlenυ n υs₀ υs₀' ⟨h₀, h₀'⟩
      · obtain ⟨hl, hl'⟩ := h
        obtain ⟨υs₀, h₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp hl
        obtain ⟨υs₀', h₀', rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp hl'
        simpa only [List.getElem_map] using
          ih n υs₀ υs₀' ⟨h₀, h₀'⟩ k (by simpa using hk) (by simpa using hk') (σ := σ)
      · obtain ⟨hl, hl'⟩ := h
        obtain ⟨υs₀', h₀', rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp hl'
        simpa using hlen' n υs₀' ⟨BC.Variants.lookup_map_optMap_eq_none.mp hl, h₀'⟩
      · obtain ⟨hl, hl'⟩ := h
        obtain ⟨υs₀', h₀', rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp hl'
        rw [BC.TypeDecl.subst_field_substLifetimes_empty hk']
        simpa only [List.getElem_map] using BC.Compat.substLifetimes σ
          (hcomp n υs₀' ⟨BC.Variants.lookup_map_optMap_eq_none.mp hl, h₀'⟩ k (by simpa using hk)
              hk')
  case consVariants =>
      intro _ _ _ _ _ _ _ _ _ _ _ h₀ h₁ hd hV hn hnone σ hcompat
      subst h₀ h₁
      rw [BC.Ty.substLifetimes_variants]
      simp only [BC.Ty.substLifetimes]
      refine .consVariants rfl rfl hd (by simpa using hV) ?_ (fun n' hn' => ?_)
      · rw [BC.Variants.lookup_map_optMap, hn]
        rfl
      · rw [BC.Variants.lookup_map_optMap, hnone n' hn']
        rfl
  case variantsCons =>
      intro _ _ _ _ _ _ _ _ _ _ υs _ _ h₀ h₁ hd hV hlenτ hargs hn hnone hlenυ _ ih σ hcompat
      subst h₀ h₁
      rw [BC.Ty.substLifetimes_variants]
      simp only [BC.Ty.substLifetimes]
      refine .variantsCons (υs := υs.map (·.substLifetimes σ)) rfl rfl hd
        (by simpa using hV) (by simpa using hlenτ) (fun j hj => ?_) ?_ (fun n' hn' => ?_)
        (by simpa using hlenυ) (fun k hk => ?_)
      · simpa only [List.getElem_map] using
          BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
      · rw [BC.Variants.lookup_map_optMap, hn]
        rfl
      · rw [BC.Variants.lookup_map_optMap, hnone n' hn']
        rfl
      · simpa only [List.getElem_map] using ih k (by simpa using hk) (σ := σ)
  case variantsAdt =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ h₀ h₁ hd hα hlenτ harity hargs hV hne hσd hlen _ ih σ hcompat
      subst h₀ h₁ hσd
      rw [BC.Ty.substLifetimes_variants]
      simp only [BC.Ty.substLifetimes, map_rename_map_ofOpt]
      refine .variantsAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ)
        (by simpa using harity) (fun j hj => ?_) (by simpa using hV)
        (BC.Variants.exists_ne_none_map_optMap hne) rfl (fun n υs h => ?_)
        (fun n υs h k hk hk' => ?_)
      · simpa only [List.getElem_map] using
          BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
      · obtain ⟨υs₀, h₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp h
        simpa using hlen n υs₀ h₀
      · obtain ⟨υs₀, h₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp h
        rw [BC.TypeDecl.subst_field_substLifetimes hk']
        simpa only [List.getElem_map] using ih n υs₀ h₀ k (by simpa using hk) hk' (σ := σ)
  case fvariants =>
      intro _ _ _ _ _ _ _ _ he hd hτ hV hlen _ ih σ hcompat
      subst he
      rw [BC.Ty.substLifetimes_variants]
      refine .variants rfl hd (by simpa using hτ) (by simpa using hV) (fun n υs h => ?_)
        (fun n υs h k hk => ?_)
      · obtain ⟨υs₀, h₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp h
        simpa using hlen n υs₀ h₀
      · obtain ⟨υs₀, h₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp h
        simpa only [List.getElem_map] using ih n υs₀ h₀ k (by simpa using hk) (σ := σ)
  case resLoan =>
      intro Γ Α _ v₀ v₁ α α' β β' p p' c c' f f' hv hw ha hb hp hc hf ihp ihc ihf σ hcompat
      subst hv; subst hw
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .resLoan rfl rfl (BC.LftLe.substLifetimesTight σ ha) (BC.LftLe.substLifetimesTight σ hb)
        (by simpa using ihp)
        ((ihc (hcompat := hcompat)).change_alpha (BC.LftSet.filterLe_image_subst σ)) ihf
  case resBorrow =>
      intro Γ Α _ v₀ v₁ α α' β β' p p' f f' hv hw ha hb hp hf ihp ihf σ hcompat
      subst hv; subst hw
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .resBorrow rfl rfl (BC.LftLe.substLifetimesTight σ ha) (BC.LftLe.substLifetimesTight σ hb)
        ((ihp (hcompat := hcompat)).change_alpha (BC.LftSet.filterLe_image_subst σ))
        (by simpa using ihf)
  case resLoanActivate =>
      intro Γ Α _ v₀ v₁ α β p c f hv hw hne hd hcf hfg ihfg σ hcompat
      subst hv; subst hw
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .resLoanActivate rfl rfl hne (BC.LftDead.substLifetimesTight σ hd)
        (BC.Compat.substLifetimes σ hcf)
        (by simpa only [BC.Ty.substLifetimes, Finset.image_empty, ← bindFree_map_rename] using ihfg)
  case resBorrowActivate =>
      intro Γ Α _ v₀ v₁ α β p f hv hw hne hd σ hcompat
      subst hv; subst hw
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .resBorrowActivate rfl rfl hne (BC.LftDead.substLifetimesTight σ hd)
  case resLoanDeadRight =>
      intro Γ Α _ v₀ v₁ α β p c f hv hw hne hd hpc hcf σ hcompat
      subst hv; subst hw
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .resLoanDeadRight rfl rfl hne (BC.LftDead.substLifetimesTight σ hd)
        (BC.Compat.substLifetimes σ hpc) (BC.Compat.substLifetimes σ hcf)
  case resBorrowRight =>
      intro Γ Α _ v₀ v₁ α β p f hv hw σ hcompat
      subst hv; subst hw
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .resBorrowRight rfl rfl
  case fresLoan =>
      intro Γ Α inside v α β p c f hv hc hf ihc ihf σ hcompat
      subst hv
      have hfuture := ihf (σ := σ) (hcompat := inferInstance)
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename] at hfuture ihc ⊢
      exact .resLoan rfl ihc hfuture
  case fresBorrow =>
      intro Γ Α inside v α β p f hv hf ih σ hcompat
      subst hv
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename] at ih ⊢
      exact .resBorrow rfl ih
  case refl =>
      intros
      rename_i h₀ σ hcompat
      subst h₀
      exact .refl
  case transRule =>
      intros
      rename_i ih₀ ih₁ σ hcompat
      exact BC.SubtypeM.trans ih₀ ih₁
  case mutBorrow =>
      intros
      rename_i h₀ h₁ hle _ _ ihp ihc σ hcompat
      subst h₀
      subst h₁
      simp only [Finset.image_empty] at ihp
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .mutBorrow rfl rfl
        (BC.LftLe.substLifetimesTight σ hle) ihp
        ((ihc (hcompat := hcompat)).change_alpha (BC.LftSet.filterLe_image_subst σ))
  case shrBorrow =>
      intros
      rename_i h₀ h₁ hle hshared ihs σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .shrBorrow rfl rfl
        (BC.LftLe.substLifetimesTight σ hle)
        (ihs (hcompat := hcompat))
  case mutLoan =>
      intros
      rename_i h₀ h₁ hle _ ih σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .mutLoan rfl rfl
        (BC.LftLe.substLifetimesTight σ hle) ih
  case shrLoan =>
      intros
      rename_i h₀ h₁ hle _ ih σ hcompat
      subst h₀
      subst h₁
      simp only [Finset.image_insert] at ih
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .shrLoanOld rfl rfl
        (BC.LftLe.substLifetimesTight σ hle) ih
  case shrLoanSubsumed =>
      /- Subtype-SharedLoan-Subsumed: the witness `β ∈ Α` travels into the
         renamed index by `Finset.mem_image_of_mem`. -/
      intros
      rename_i h₀ h₁ hne hmem hle _ ih σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .shrLoanSubsumedOld rfl rfl hne
        (Finset.mem_image_of_mem (Option.map σ) hmem)
        (BC.LftLe.substLifetimesTight σ hle) ih
  case box =>
      intros
      rename_i h₀ h₁ _ ih σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Ty.substLifetimes]
      exact .box rfl rfl ih
  case tuple =>
      intros
      rename_i τs τs' h₀ h₁ hlen _ ih σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Ty.substLifetimes]
      exact .tuple rfl rfl (by simpa) (fun i hi => by
        have hcomponent := ih i (by simpa using hi) (σ := σ)
        simpa only [List.getElem_map] using hcomponent)
  case bot =>
      intros
      rename_i h₀ h₁ _ hc hfb ih σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Ty.substLifetimes]
      refine .botOld rfl rfl ih (BC.Compat.substLifetimes σ hc) (fun hm => ?_)
      obtain ⟨τ'', rfl⟩ := hfb hm
      exact ⟨τ''.substLifetimes σ, by simp only [BC.Ty.substLifetimes]⟩
  case mutLoanDeadLeft =>
      intros
      rename_i h₀ h₁ hne hdead _ ih σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .mutLoanDeadLeftOld rfl rfl hne
        (BC.LftDead.substLifetimesTight σ hdead) ih
  case shrLoanDeadLeft =>
      intros
      rename_i h₀ h₁ hne hdead _ ih σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .shrLoanDeadLeftOld rfl rfl hne
        (BC.LftDead.substLifetimesTight σ hdead) ih
  case mutLoanRightForget =>
      intros
      rename_i h₀ h₁ hne _ _ ihinner ihforget σ hcompat
      subst h₀
      subst h₁
      have ihinner := ihinner (σ := σ) (hcompat := inferInstance)
      rw [BC.LftCtx.substLifetimesTight_kill σ] at ihinner
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .mutLoanRightForgetOld rfl rfl hne ihinner ihforget
  case mutLoanRight =>
      intros
      rename_i h₀ h₁ _ ih σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .mutLoanRightOld rfl rfl ih
  case shrLoanRight =>
      intros
      rename_i h₀ h₁ _ ih σ hcompat
      subst h₀
      subst h₁
      simp only [Finset.image_insert] at ih
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .shrLoanRightOld rfl rfl ih
  case adt =>
      intros
      rename_i h₀ h₁ hd hlenα hlfts hlenτ _ ih σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Ty.substLifetimes, map_rename_map_ofOpt]
      refine .adtOld rfl rfl hd (by simpa)
        (fun i hi => ?_) (by simpa) (fun j hj => ?_)
      · have hlft := hlfts i (by simpa using hi)
        simpa only [List.getElem_map] using
          BC.LftComp.substLifetimesTight σ hlft
      · have harg := ih (σ := σ) j (by simpa using hj)
        simpa only [List.getElem_map] using harg
  case cons =>
      intros
      rename_i h₀ h₁ hlenτ hargs hlenυ hsubs ihυ σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Ty.substLifetimes]
      refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_)
        (by simpa) (fun k hk => ?_)
      · simpa only [List.getElem_map] using
          BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hfield := ihυ (σ := σ) k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  case consAdt =>
      intros
      rename_i h₀ h₁ hd hα hlenτ hargs hn hfields hlenυ hsubs ihυ harity σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Ty.substLifetimes, map_rename_map_ofOpt]
      refine .consAdtOld rfl rfl hd (by simpa using hα) (by simpa using hlenτ) ?_
        hn
        (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
        (by simpa) (fun k hk => ?_) (by simpa using harity)
      · intro j hj
        simpa only [List.getElem_map] using
          BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hfield := ihυ (σ := σ) k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  case adtStruct =>
      intros
      rename_i h₀ h₁ hd hα hone hlenτ hargs hfields hlenυ hsubs ihυ harity σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Ty.substLifetimes, map_rename_map_ofOpt]
      refine .adtStructOld rfl rfl hd (by simpa using hα) hone (by simpa using hlenτ) ?_
        (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
        (by simpa) (fun k hk => ?_) (by simpa using harity)
      · intro j hj
        simpa only [List.getElem_map] using
          BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hfield := ihυ (σ := σ) k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  case covariant =>
      intros
      rename_i ih σ hcompat
      exact .covariant ih
  case contravariant =>
      intros
      rename_i ih σ hcompat
      exact .contravariant ih
  case invariant =>
      intros
      rename_i ih ih' σ hcompat
      exact .invariant ih ih'
  case fvar =>
      intros
      rename_i hτ hconstraint σ hcompat
      subst hτ
      simp only [BC.Ty.substLifetimes]
      exact .var rfl hconstraint
  case fbox =>
      intros
      rename_i hτ _ ih σ hcompat
      subst hτ
      simp only [BC.Ty.substLifetimes]
      exact .box rfl ih
  case ftuple =>
      intros
      rename_i hτ _ ih σ hcompat
      subst hτ
      simp only [BC.Ty.substLifetimes]
      exact .tuple rfl (fun i hi => by
        have hcomponent := ih i (by simpa using hi) (σ := σ)
        simpa only [List.getElem_map] using hcomponent)
  case flit =>
      intros
      rename_i hτ σ hcompat
      subst hτ
      simp only [BC.Ty.substLifetimes]
      exact .lit rfl
  case fmutBorrow =>
      intros
      rename_i hτ _ _ ihsub ihinner σ hcompat
      subst hτ
      have ihsub := ihsub (σ := σ) (hcompat := inferInstance)
      rw [BC.LftCtx.substLifetimesTight_kill σ] at ihsub
      simp only [Finset.image_empty] at ihsub
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .mutBorrow rfl ihsub
        (ihinner (σ := σ) (hcompat := inferInstance)).change_alpha_inside
  case fshrBorrow =>
      intros
      rename_i hτ σ hcompat
      subst hτ
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .shrBorrow rfl
  case fmutLoan =>
      intros
      rename_i hτ _ hallow ih σ hcompat
      subst hτ
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .mutLoan rfl ih
        (hallow.imp_right (BC.LftDead.substLifetimesTight σ))
  case fshrLoan =>
      /- Forgettable-SharedLoan's third disjunct travels with the index: the
         subsuming lifetime `γ ∈ Α` becomes `γ.map σ ∈ Α.image (Option.map σ)`. -/
      intros
      rename_i hτ _ hallow ih σ hcompat
      subst hτ
      have ih := ih (σ := σ) (hcompat := inferInstance)
      rw [Finset.image_insert] at ih
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename]
      refine .shrLoanOld rfl ih ?_
      rcases hallow with hin | hdead | ⟨γ, hγ, hle⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl (BC.LftDead.substLifetimesTight σ hdead))
      · exact Or.inr (Or.inr
          ⟨γ.map σ,
            Finset.mem_image_of_mem (Option.map σ) hγ,
            BC.LftLe.substLifetimesTight σ hle⟩)
  case fadt =>
      intros
      rename_i hτ hd hlenα hlenτ hlft _ ih σ hcompat
      subst hτ
      simp only [BC.Ty.substLifetimes, map_rename_map_ofOpt]
      refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ)
        (BC.AdtLftForgettable.substLifetimes σ hlft)
        (fun j hj hC => ?_)
      have harg := ih (σ := σ) j (by simpa using hj) hC
      simp only [Finset.image_empty] at harg
      simpa only [List.getElem_map] using harg
  case fstruct =>
      intros
      rename_i hτ hd hlenα hlenτ hone hτf _ ih σ hcompat
      subst hτ
      simp only [BC.Ty.substLifetimes, map_rename_map_ofOpt]
      refine .structOld rfl hd (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ) hone
        (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hτf) (fun k hk => ?_)
      have hfield := ih (σ := σ) k (by simpa using hk)
      simpa only [List.getElem_map] using hfield
  case fcons =>
      intros
      rename_i hτ hd hlenτ hn hlenυ hfields ih σ hcompat
      subst hτ
      simp only [BC.Ty.substLifetimes]
      refine .cons rfl hd (by simpa only [List.length_map] using hlenτ) hn
        (by simpa only [List.length_map] using hlenυ) (fun k hk => ?_)
      have hfield := ih (σ := σ) k (by simpa using hk)
      simpa only [List.getElem_map] using hfield
  case fbot =>
      intros
      rename_i hτ σ hcompat
      subst hτ
      simp only [BC.Ty.substLifetimes]
      exact .bot rfl

  case fnPtr =>
      /- As `sFnPtr`. -/
      intro Γ Γ_fb Γ' Γ₃ Α _ v₀ v₁ γ δ n n' C C' τs τs' τ τ' βs ιs hγ hΓ_fb hv₀ hv₁
        hlen hfr hC' hΓ' hδ hΓ₃ hιlen hιlive hC hsat _ _ ihargs ihret σ hcompat
      subst hΓ_fb
      unfold BC.Ty.replaceDead at hv₀ hv₁
      subst hΓ' hΓ₃
      obtain ⟨γ', σγ, hcγ, hγ', hv₀', hv₁', hΓγ⟩ := hcompat.fnPtr_substDead_setup hγ
      -- after `replace_dead`, every lifetime (layout annotations included) is `γ` or live
      have hsub : ∀ v : BC.Ty, ∀ x ∈ (v.mapOptLifetimes (Γ.replaceDead γ)).fullLifetimes,
          x ∈ (Γ.freshBelow γ).lifetimes := fun v x hx => by
        rcases BC.Ty.mem_fullLifetimes_mapOpt_substDead hx with rfl | hx
        · exact BC.LftCtx.mem_lifetimes_freshBelow Γ x
        · exact BC.LftCtx.lifetimes_subset_freshBelow Γ γ (by
            simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl hx)
      have hsub₀ := hsub v₀
      have hsub₁ := hsub v₁
      rw [hv₀] at hsub₀ hv₀'
      rw [hv₁] at hsub₁ hv₁'
      rw [BC.Ty.substLifetimes_fnPtr] at hv₀' hv₁'
      have hcomp₀ := BC.Ty.fullLifetimes_fnPtr_components (n := n) (C := C) (τs := τs) (τ := τ)
      have hcomp₁ := BC.Ty.fullLifetimes_fnPtr_components (n := n') (C := C') (τs := τs')
        (τ := τ')
      let R := (BC.Ty.fnPtr n C τs τ).fullLifetimes ∪ (BC.Ty.fnPtr n' C' τs' τ').fullLifetimes
      have hR : ∀ x ∈ BC.LftVarConstraint.lifetimes C', x ∈ R :=
        fun x hx => Finset.mem_union_right _ (hcomp₁.1 x hx)
      have hRsub : ∀ x ∈ R, x ∈ (Γ.freshBelow γ).lifetimes ∪ v₀.lifetimes ∪ v₁.lifetimes := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hsub₀ x hx))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hsub₁ x hx))
      have hfrR : BC.Fresh n' βs ((Γ.freshBelow γ).lifetimes ∪ R) := by
        refine hfr.mono fun x hx => ?_
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
        · exact hRsub x hx
      obtain ⟨γs, σ', hγs, hmap, hagree, -, hc', hctx⟩ :=
        hcγ.fnPtr_renaming_avoid ((v₀.substLifetimes σ).lifetimes ∪
          (v₁.substLifetimes σ).lifetimes) hR hfrR
      rw [hΓγ] at hctx hγs
      -- `δ ↦ δ'`
      set Γ'' := (Γ.freshBelow γ).extend βs
        (BC.LftVarConstraint.openFree (βs.map some) C') with hΓ''
      set Γ''σ := ((BC.LftCtx.substLifetimes σ Γ).freshBelow γ').extend γs
        (BC.LftVarConstraint.openFree (γs.map some)
          (BC.LftVarConstraint.substLifetimes σγ C')) with hΓ''σ
      have hctx' : Γ''.substLifetimes σ' = Γ''σ := by rw [← hc'.tight_eq]; exact hctx
      obtain ⟨δ', hδ'⟩ := BC.Lifetime.exists_fresh (Γ''.lifetimes.image σ' ∪ R.image σ' ∪
        Γ''σ.lifetimes ∪ (v₀.substLifetimes σ).lifetimes ∪ (v₁.substLifetimes σ).lifetimes)
      simp only [Finset.mem_union, not_or] at hδ'
      obtain ⟨⟨⟨⟨hδ'Γ, hδ'R⟩, hδ'Γσ⟩, hδ'v₀⟩, hδ'v₁⟩ := hδ'
      simp only [Finset.mem_union, not_or] at hδ
      obtain ⟨⟨hδΓ'', hδv₀⟩, hδv₁⟩ := hδ
      have hδl : δ ∉ Γ''.live := fun h => hδΓ'' (by
        simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl h)
      have hδ'l : δ' ∉ Γ''.live.image σ' := fun h => hδ'Γ (by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_image_of_mem σ' (by
          simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl hy))
      obtain ⟨σδ, -, hagreeδ, hcδ, hctxδ⟩ := hc'.freshBelow_renaming hδl hδ'l
      have hδfr : δ ∉ (Γ.freshBelow γ).lifetimes ∧ δ ∉ βs := by
        obtain ⟨C₁, τs₁, τ₁, -, hC₁, -, -⟩ := BC.Ty.mapOptLifetimes_eq_fnPtr hv₁
        subst hC₁
        exact BC.fnPrem_δ_fresh hC' hδΓ''
      have hβlive : ∀ b ∈ βs, b ∈ Γ''.live := by
        obtain ⟨C₁, τs₁, τ₁, -, hC₁, -, -⟩ := BC.Ty.mapOptLifetimes_eq_fnPtr hv₁
        subst hC₁
        exact fun b hb => BC.LftCtx.mem_extend_replaced_live hC' (Or.inr hb)
      have hδR : ∀ x ∈ R, x ≠ δ := fun x hx he => by
        rcases Finset.mem_union.mp (hRsub x hx) with h | h
        · rcases Finset.mem_union.mp h with h | h
          · exact hδfr.1 (he ▸ h)
          · exact hδv₀ (he ▸ h)
        · exact hδv₁ (he ▸ h)
      have hagreeR : ∀ x ∈ R, σδ x = σγ x := fun x hx => by
        rw [hagreeδ x (hδR x hx) (fun he => hδ'R (he ▸ Finset.mem_image_of_mem σ' hx)),
          hagree x hx]
      have hmapδ : βs.map σδ = γs := by
        rw [← hmap]
        refine List.map_congr_left fun b hb => hagreeδ b (fun he => hδfr.2 (he ▸ hb))
          (fun he => hδ'Γ (he ▸ Finset.mem_image_of_mem σ' ?_))
        simp only [BC.LftCtx.lifetimes, Finset.mem_union]
        exact Or.inl (hβlive b hb)
      have hctxδ' : BC.LftCtx.substLifetimesTight σδ (Γ''.freshBelow δ) (hc := hcδ) =
          Γ''σ.freshBelow δ' := by
        rw [hcδ.tight_eq, hctxδ, hctx']
      have hCσ : ∀ D : List BC.LftVarConstraint, (∀ x ∈ BC.LftVarConstraint.lifetimes D, x ∈ R) →
          BC.LftVarConstraint.substLifetimes σγ D = BC.LftVarConstraint.substLifetimes σδ D := by
        intro D hD
        simp only [BC.LftVarConstraint.substLifetimes]
        exact (BC.LftVarConstraint.map_rename_congr D fun x hx => hagreeR x (hD x hx)).symm
      have hRC : ∀ x ∈ BC.LftVarConstraint.lifetimes C, x ∈ R :=
        fun x hx => Finset.mem_union_left _ (hcomp₀.1 x hx)
      have hopen : ∀ (l : List Lifetime) (x : BC.Ty), (∀ y ∈ x.fullLifetimes, y ∈ R) →
          (x.open (l.map some)).substLifetimes σδ =
            (x.substLifetimes σγ).open ((l.map σδ).map some) := fun l x hx => by
        rw [BC.Ty.substLifetimes_openBody,
          BC.Ty.substLifetimes_congr x fun y hy => hagreeR y (hx y hy)]
      have hfr' : BC.Fresh n' γs (((BC.LftCtx.substLifetimes σ Γ).freshBelow γ').lifetimes ∪
          (v₀.substLifetimes σ).lifetimes ∪ (v₁.substLifetimes σ).lifetimes) := by
        refine hγs.mono fun x hx => ?_
        simp only [Finset.mem_union] at hx ⊢
        rcases hx with (h | h) | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      rw [hcompat.tight_eq]
      refine .fnPtrOld (ιs := ιs.map σδ) hγ' rfl hv₀'.symm hv₁'.symm
        (by simpa only [List.length_map] using hlen) hfr' ?_ rfl
        (by simp only [Finset.mem_union, not_or]; exact ⟨⟨hδ'Γσ, hδ'v₀⟩, hδ'v₁⟩) rfl
        (by rw [List.length_map, hιlen]) ?_ ?_ ?_ ?_ ?_
      · rw [hCσ C' hR, ← hmapδ, ← BC.LftVarConstraint.substLifetimes_openBody,
          BC.LftVarConstraint.closed_substLifetimes_iff]
        exact hC'
      · intro ι' hι'
        obtain ⟨ι, hι, rfl⟩ := List.mem_map.mp hι'
        have h := hcδ.live_iff.mpr (hιlive ι hι)
        rw [hctxδ, hctx'] at h
        exact h
      · rw [hCσ C hRC, ← BC.LftVarConstraint.substLifetimes_openBody,
          BC.LftVarConstraint.closed_substLifetimes_iff]
        exact hC
      · intro c hc
        rw [hCσ C hRC, ← BC.LftVarConstraint.substLifetimes_openFree] at hc
        obtain ⟨c₀, hc₀, rfl⟩ := BC.LftOptConstraint.mem_substLifetimes.mp hc
        rw [← hctxδ']
        exact BC.LftLe.substLifetimesTight σδ (hc := hcδ) (hsat c₀ hc₀)
      · intro k hk
        have hk' : k < τs.length := by simpa only [List.length_map] using hk
        have ih := ihargs k hk' (σ := σδ) (hcompat := hcδ)
        rw [hctxδ', hopen _ _ (fun y hy => Finset.mem_union_right _
            (hcomp₁.2.1 _ (List.getElem_mem _) y hy)), hmapδ,
          hopen _ _ (fun y hy => Finset.mem_union_left _
            (hcomp₀.2.1 _ (List.getElem_mem _) y hy)), Finset.image_empty] at ih
        simpa only [List.getElem_map] using ih
      · have ih := ihret (σ := σδ) (hcompat := hcδ)
        rw [hctxδ', hopen _ _ (fun y hy => Finset.mem_union_left _ (hcomp₀.2.2 y hy)),
          hopen _ _ (fun y hy => Finset.mem_union_right _ (hcomp₁.2.2 y hy)), hmapδ, Finset.image_empty] at ih
        exact ih
  case ffnPtr =>
      intros
      rename_i hv σ hcompat
      subst hv
      simp only [BC.Ty.substLifetimes]
      exact .fnPtr rfl
  case sharedResLoan =>
      intros
      rename_i hv hw ha hb hp hc hf ihc ihf σ _
      subst_vars
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .sharedResLoan rfl rfl rfl (BC.LftLe.substLifetimesTight σ ha)
        (BC.LftLe.substLifetimesTight σ hb) (BC.Compat.substLifetimes σ hp)
        ((ihc (σ := σ)).shared_change_alpha _) ihf
  case sharedResLoanActivate =>
      intros
      rename_i hv hw hd hpc hcf σ _
      subst_vars
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .sharedResLoanActivate rfl rfl rfl (BC.LftDead.substLifetimesTight σ hd)
        (BC.Compat.substLifetimes σ hpc) (BC.Compat.substLifetimes σ hcf)
  case sharedBot =>
      intros
      rename_i h₀ h₁ hc σ _
      subst_vars
      simp only [BC.Ty.substLifetimes]
      exact .sharedBotOld rfl rfl rfl (BC.Compat.substLifetimes σ hc)
  case sharedShrLoanLeft =>
      intros
      rename_i h₀ h₁ _ ih σ _
      subst_vars
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .sharedShrLoanLeftOld rfl rfl rfl ih
  case sharedMutLoanRight =>
      intros
      rename_i h₀ h₁ _ ih σ _
      subst_vars
      have ih := ih (σ := σ) (hcompat := inferInstance)
      rw [BC.LftCtx.substLifetimesTight_kill σ] at ih
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .sharedMutLoanRightOld rfl rfl rfl ih
  case mutBorrowDeadRight =>
      intros
      rename_i h₀ h₁ hne hdead _ hpc hc ihf σ _
      subst_vars
      have hpc' := BC.Compat.substLifetimes σ hpc
      have hc' := BC.Compat.substLifetimes σ hc
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename] at hpc' hc' ⊢
      exact .mutBorrowDeadRightOld rfl rfl hne (BC.LftDead.substLifetimesTight σ hdead)
        (ihf (σ := σ) (hcompat := inferInstance)) hpc' hc'
  case shrBorrowDeadRight =>
      intros
      rename_i h₀ h₁ hne hdead _ hc ihf σ _
      subst_vars
      have hc' := BC.Compat.substLifetimes σ hc
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename] at hc' ⊢
      exact .shrBorrowDeadRightOld rfl rfl hne (BC.LftDead.substLifetimesTight σ hdead)
        (ihf (σ := σ) (hcompat := inferInstance)) hc'
  case sharedMutBorrowDeadRight =>
      intros
      rename_i h₀ h₁ hdead hc σ _
      subst_vars
      have hc' := BC.Compat.substLifetimes σ hc
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename] at hc' ⊢
      exact .sharedMutBorrowDeadRightOld rfl rfl rfl (BC.LftDead.substLifetimesTight σ hdead) hc'
  case sharedShrBorrowDeadRight =>
      intros
      rename_i h₀ h₁ hdead hc σ _
      subst_vars
      have hc' := BC.Compat.substLifetimes σ hc
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename] at hc' ⊢
      exact .sharedShrBorrowDeadRightOld rfl rfl rfl (BC.LftDead.substLifetimesTight σ hdead) hc'


private theorem BC.SharedSubtype.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {τ τ' : BC.Ty}
    [hcompat : LftSubstCompat σ Γ]
    (h : BC.SharedSubtype D Δ.toBC Γ τ τ') :
    BC.SharedSubtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
      (τ.substLifetimes σ) (τ'.substLifetimes σ) :=
  (BC.substLifetimesBlock (Δ := Δ)).1 h (σ := σ)

private theorem BC.substLifetimesBoth {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {τ τ' : BC.Ty}
    [hcompat : LftSubstCompat σ Γ]
    (h : BC.Subtype D Δ.toBC Γ Α τ τ') :
    BC.Subtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
      (Α.image (Option.map σ))
      (τ.substLifetimes σ) (τ'.substLifetimes σ) :=
  (BC.substLifetimesBlock (Δ := Δ)).2.1 h (σ := σ)

private theorem BC.Subtype.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {τ τ' : BC.Ty}
    [hcompat : LftSubstCompat σ Γ]
    (h : BC.Subtype D Δ.toBC Γ Α τ τ') :
    BC.Subtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
      (Α.image (Option.map σ))
      (τ.substLifetimes σ) (τ'.substLifetimes σ) :=
  BC.substLifetimesBoth σ h

private theorem BC.Forgettable.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    [hcompat : LftSubstCompat σ Γ]
    {τ : BC.Ty} (h : BC.Forgettable D Δ.toBC Γ Α inside τ) :
    BC.Forgettable D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
      (Α.image (Option.map σ)) inside (τ.substLifetimes σ) :=
  (BC.substLifetimesBlock (Δ := Δ)).2.2 h (σ := σ)

private theorem subtypeSequence.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {τ_f : BC.Ty} {τs : List BC.Ty}
    [hcompat : LftSubstCompat σ Γ]
    (h : subtypeSequence D Δ Γ Α τ_f τs) :
    subtypeSequence D Δ (BC.LftCtx.substLifetimesTight σ Γ)
      (Α.image (Option.map σ))
      (τ_f.substLifetimes σ)
      (τs.map (BC.Ty.substLifetimes σ)) := by
  induction τs generalizing τ_f with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨BC.Subtype.substLifetimes σ h.1,
        ih h.2⟩

private theorem CompatType.substLifetimes
    (σ : Lifetime → Lifetime) {v : Value} {τ : BC.Ty}
    (h : CompatType D v τ) :
    CompatType D (v.substLifetimes σ) (τ.substLifetimes σ) := by
  have he := ToBC.substLifetimes σ (v := v) rfl
  simpa only [CompatType, he] using BC.Compat.substLifetimes σ h

private theorem HasType.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value} {τ : BC.Ty}
    [hcompat : LftSubstCompat σ Γ]
    (h : HasType D Δ Γ Α v τ) :
    HasType D Δ (BC.LftCtx.substLifetimesTight σ Γ) (Α.image (Option.map σ))
      (v.substLifetimes σ) (τ.substLifetimes σ) := by
  have he := ToBC.substLifetimes σ (v := v) rfl
  simpa only [HasType, he] using BC.Subtype.substLifetimes σ h

private theorem Forgettable.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    [hcompat : LftSubstCompat σ Γ]
    {v : Value} (h : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ (BC.LftCtx.substLifetimesTight σ Γ) (Α.image (Option.map σ))
      inside (v.substLifetimes σ) := by
  apply Forgettable.rec (t := h)
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun Α inside v _ =>
      Forgettable D Δ (BC.LftCtx.substLifetimesTight σ Γ) (Α.image (Option.map σ))
        inside (v.substLifetimes σ))
  case fnPtr => intros; trivial
  case fnPtr =>
      intros
      rename_i hv
      subst hv
      simp only [Value.substLifetimes]
      exact .fnPtr rfl
  case literalValue | symbolicElim | symbolicSubtype | ifThenElse =>
    intros; trivial
  case ifThenElse =>
    intro Α inside source child s b τ_i_0 τ hv hc ht ih
    subst hv
    simp only [Value.substLifetimes]
    exact .ifThenElse rfl ih (BC.Forgettable.substLifetimes σ ht)
  case resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow
  | activatedResLoanLeft | activatedResBorrowLeft | activatedResLoanRight
  | activatedResBorrowRight =>
    intros; trivial
  case resLoan =>
    intro Α inside v c res vis ℓ a₀ b₀ α β p f ts hv ht hc hf ih
    subst hv
    have hf' := BC.Forgettable.substLifetimes σ hf
    have ht' := BC.Subtype.substLifetimes σ ht
    rw [BC.LftCtx.substLifetimesTight_kill σ, ← ToBC.substLifetimes σ (v := c) rfl] at ht'
    simp only [Value.substLifetimes]
    exact .resLoan rfl
      (by simpa only [Finset.image_empty, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.map_rename_ofOpt] using ht')
      ih.change_alpha_inside
      (by simpa only [BC.Ty.substLifetimes, latestFuture_substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftVar.map_rename_ofOpt] using hf')
  case resBorrow =>
    intro Α inside res_b v ℓ a₀ α b₀ β p f₀ f ts hv hf
    subst hv
    simp only [Value.substLifetimes]
    exact .resBorrow rfl (by
      simpa only [BC.Ty.substLifetimes, latestFuture_substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftVar.map_rename_ofOpt] using
        BC.Forgettable.substLifetimes σ hf)
  case cyclicResLoan =>
    intro Α inside v c vis ℓ A b₀ β f ts hv hf
    subst hv
    simp only [Value.substLifetimes]
    exact .cyclicResLoan rfl (by
      simpa only [BC.Ty.substLifetimes, latestFuture_substLifetimes, Option.map_some,
        BC.LftVar.rename] using
        BC.Forgettable.substLifetimes σ hf)
  case cyclicResBorrow =>
    intro Α inside v ℓ A b₀ β f₀ f p ts hv hf
    subst hv
    simp only [Value.substLifetimes]
    exact .cyclicResBorrow rfl (by
      simpa only [BC.Ty.substLifetimes, latestFuture_substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftVar.map_rename_ofOpt] using
        BC.Forgettable.substLifetimes σ hf)
  case activatedResLoan =>
    intro Α inside v c α β p t f hv hf hc ih
    subst hv
    simp only [Value.substLifetimes]
    exact .activatedResLoan rfl
      (by simpa only [BC.Ty.substLifetimes, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.map_rename_ofOpt] using
        BC.Forgettable.substLifetimes σ hf) ih
  case activatedResBorrow =>
    intro Α inside v c α β p f hv hf hc ih
    subst hv
    simp only [Value.substLifetimes]
    exact .activatedResBorrow rfl
      (by simpa only [BC.Ty.substLifetimes, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.map_rename_ofOpt] using
        BC.Forgettable.substLifetimes σ hf) ih
  case refl => intros; trivial
  case transRule => intros; trivial
  case adt => intros; trivial
  case variants => intros; trivial
  case consVariants | variantsCons | variantsAdt => intros; trivial
  case variants =>
    intro Α inside v T n τs vs V hv hf hbc ih
    subst hv
    rw [Value.substLifetimes_variants]
    refine .variants rfl (fun k hk => ?_) ?_
    · have hs := ih k (by simpa using hk)
      simpa only [List.getElem_map] using hs
    · simpa only [BC.Ty.substLifetimes_variants] using BC.Forgettable.substLifetimes σ hbc
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case mutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case virtualMutLoanDeadLeft => intros; trivial
  case fakeMutLoanDeadLeft => intros; trivial
  case shrLoan => intros; trivial
  case shrLoanDeadLeft => intros; trivial
  case box => intros; trivial
  case tuple => intros; trivial
  case bot => intros; trivial
  case botBotEmpty => intros; trivial
  case botBotValue => intros; trivial
  case deadMutBorrowValue => intros; trivial
  case deadShrBorrowValue => intros; trivial
  case mutBorrowDeadRight => intros; trivial
  case shrBorrowDeadRight => intros; trivial
  case virtualMutLoanRight => intros; trivial
  case fakeMutLoanRight => intros; trivial
  case shrLoanRight => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case cyclicMutLoan => intros; trivial
  case lit =>
    intro Α inside v q lv hv
    subst hv
    simp only [Value.substLifetimes]
    exact .lit rfl
  case var =>
    intro Α inside v v_inner name hv hconstraint
    subst hv
    simp only [Value.substLifetimes]
    exact .var rfl hconstraint
  case tuple =>
    intro Α inside v vs hv hcomponents ih
    subst hv
    simp only [Value.substLifetimes]
    exact .tuple rfl (fun i hi => by
      have hcomponent := ih i (by simpa using hi)
      simpa only [List.getElem_map] using hcomponent)
  case mutBorrow =>
    intro Α inside v v_c ℓ β₀ β τ_p_0 τ_p hv hsub
      _ ih
    subst hv
    have hsub' := BC.Subtype.substLifetimes σ hsub
    rw [BC.LftCtx.substLifetimesTight_kill σ] at hsub'
    rw [← ToBC.substLifetimes σ (v := v_c) rfl] at hsub'
    simp only [Value.substLifetimes]
    exact .mutBorrow rfl (by simpa only [Finset.image_empty, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.map_rename_ofOpt] using hsub') ih.change_alpha_inside
  case deadMutBorrow =>
    intro Α inside v β τ_p_0 τ_p τ_c_0 τ_c v? hv hforget
    subst hv
    have hforget' := BC.Forgettable.substLifetimes σ hforget
    cases v? with
    | none =>
        simp only [Value.substLifetimes]
        exact .deadMutBorrow rfl (by simpa only [BC.Ty.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftVar.map_rename_ofOpt] using hforget')
    | some w =>
        simp only [Value.substLifetimes]
        exact .deadMutBorrow rfl (by simpa only [BC.Ty.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftVar.map_rename_ofOpt] using hforget')
  case mutLoan =>
    intro Α inside v vis ℓ β₀ β τ_f τs hv hforget
    subst hv
    simp only [Value.substLifetimes]
    exact .mutLoan rfl (by
      simpa [BC.Ty.substLifetimes, BC.LftVar.rename,
        latestFuture_substLifetimes] using
        BC.Forgettable.substLifetimes σ hforget)
  case cyclicMutLoan =>
    intro Α inside v vis ℓ A β τ_f τs hv hforget
    subst hv
    simp only [Value.substLifetimes]
    exact .cyclicMutLoan rfl (by
      simpa [BC.Ty.substLifetimes, BC.LftVar.rename,
        latestFuture_substLifetimes] using
        BC.Forgettable.substLifetimes σ hforget)
  case cyclicMutBorrow =>
    intro Α inside v v_c ℓ A β τ_p_0 τ_p τ_c_0 τ_c hv hsub hforgetC
    subst hv
    have hsub' := BC.Subtype.substLifetimes σ hsub
    simp only [Finset.image_empty] at hsub'
    simp only [Value.substLifetimes]
    exact .cyclicMutBorrow rfl hsub'
      (BC.Forgettable.substLifetimes σ hforgetC).change_alpha_inside
  case virtualMutLoan =>
    intro Α inside v v_inner β₀ β τ_f τs hv hforget _ ih
    subst hv
    simp only [Value.substLifetimes]
    exact .virtualMutLoan rfl (by
      simpa [BC.Ty.substLifetimes, BC.LftVar.rename,
        latestFuture_substLifetimes] using
        BC.Forgettable.substLifetimes σ hforget) ih
  case fakeMutLoan =>
    intro Α inside v v_inner β hv hallow _ ih
    subst hv
    simp only [Value.substLifetimes]
    exact .fakeMutLoan rfl
      (hallow.imp_right (fun hd => by
        simpa only [BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.map_rename_ofOpt] using BC.LftDead.substLifetimesTight σ hd)) ih
  case shrLoan =>
    /- Forgettable-SharedLoan: the subsumption disjunct travels with the index,
       as in the BC-side case. -/
    intro Α inside v v_inner vis ℓ β hv hallow _ ih
    subst hv
    rw [apply_ite (Finset.image (Option.map σ)), Finset.image_insert] at ih
    simp only [Value.substLifetimes]
    refine .shrLoan rfl (fun hvis => ?_) ih
    rcases hallow hvis with hin | hdead | ⟨γ, hγ, hle⟩
    · exact Or.inl hin
    · exact Or.inr (Or.inl (by
        simpa only [BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.map_rename_ofOpt] using BC.LftDead.substLifetimesTight σ hdead))
    · exact Or.inr (Or.inr
        ⟨γ.map σ, Finset.mem_image_of_mem (Option.map σ) hγ,
          by simpa only [BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt] using BC.LftLe.substLifetimesTight σ hle⟩)
  case shrBorrow =>
    intro Α inside v ℓ β₀ τ₀ β τ hv
    subst hv
    simp only [Value.substLifetimes]
    exact .shrBorrow rfl
  case deadShrBorrow =>
    intro Α inside v β τ₀ τ v? hv
    subst hv
    cases v? with
    | none =>
        simp only [Value.substLifetimes]
        exact .deadShrBorrow rfl
    | some w =>
        simp only [Value.substLifetimes]
        exact .deadShrBorrow rfl
  case box =>
    intro Α inside v v_inner hv _ ih
    subst hv
    simp only [Value.substLifetimes]
    exact .box rfl ih
  case adt =>
    intro Α inside v T T_d n cns αs τs vs
      hv hd hshape hlenτ hm hlenvs hclause hfields ih
    subst hv
    simp only [Value.substLifetimes]
    refine .adt rfl hd (by simpa only [Option.map_eq_none_iff] using hshape)
      (by simpa using hlenτ) hm
      (by simpa using hlenvs)
      (fun hc => ?_) (fun k hk => by
      have hs := ih k (by simpa using hk)
      simpa only [List.getElem_map] using hs)
    obtain ⟨lfts, he, hα, hhead⟩ := hclause hc
    exact ⟨lfts.map (Option.map σ), by simp only [he, Option.map_some],
      by simpa only [List.length_map] using hα,
      by simpa [BC.Ty.substLifetimes, Function.comp_def, BC.LftVar.map_rename_ofOpt] using
        BC.Forgettable.substLifetimes σ hhead⟩
  case bot =>
    intro Α inside v v_inner τ hv
    subst hv
    cases v_inner with
    | none =>
        simp only [Value.substLifetimes]
        exact .bot rfl
    | some w =>
        simp only [Value.substLifetimes]
        exact .bot rfl

/-- Substituting lifetimes preserves deep frozenness: a frozen lifetime is
    fixed by `σ`, and bottom annotations are layout-only witnesses that
    `BCValueAllFrozenDeep` ignores. -/
private theorem BCValueAllFrozenDeep.substLifetimes
    {Γ : BC.LftCtx} {σ : Lifetime → Lifetime} {τ : BC.Ty}
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hfrozen : BCValueAllFrozenDeep Γ τ) :
    BCValueAllFrozenDeep Γ (τ.substLifetimes σ) := by
  rw [BC.Ty.substLifetimes_eq_mapOpt]
  refine BCValueAllFrozenDeep.mapOpt rfl (fun α hα => ?_) τ hfrozen
  rcases α with _ | a
  · exact hα.elim
  · change σ a ∈ Γ.frozen
    rw [hfixes a hα]
    exact hα

/-- The LLBCα counterpart of `BCValueAllFrozenDeep.substLifetimes`. It is stated
    as a `Frozen`-preservation rather than a syntactic equality because
    `frozen_value` puts no constraint on bottom annotations, which `subst` does
    rewrite. -/
private theorem Value.Frozen.substLifetimes
    {Γ : BC.LftCtx} {σ : Lifetime → Lifetime} {v : Value}
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hfrozen : v.Frozen Γ) :
    (v.substLifetimes σ).Frozen Γ := by
  have hopt : ∀ {α : Option Lifetime},
        BC.LftFrozenOpt Γ α → BC.LftFrozenOpt Γ (α.map σ) := by
    intro α hα
    cases α with
    | none => exact (hα : False).elim
    | some α =>
        have hα' : α ∈ Γ.frozen := hα
        change σ α ∈ Γ.frozen
        rw [hfixes α hα']
        exact hα'
  have hbc : ∀ {τs : List BC.Ty},
        (∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ) →
        ∀ ρ ∈ τs.map (BC.Ty.substLifetimes σ),
          BCValueAllFrozenDeep Γ ρ := by
    intro τs hall ρ hmem
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hmem
    exact BCValueAllFrozenDeep.substLifetimes hfixes (hall τ hτ)
  have hlft : ∀ {γs : List (Option Lifetime)},
        (∀ γ ∈ γs, BC.LftFrozenOpt Γ γ) →
        ∀ δ ∈ γs.map (Option.map σ), BC.LftFrozenOpt Γ δ := by
    intro γs hall δ hmem
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hmem
    exact hopt (hall γ hγ)
  have key : ∀ n, ∀ {v : Value}, sizeOf v < n →
        v.Frozen Γ → (v.substLifetimes σ).Frozen Γ := by
    intro n
    induction n with
    | zero =>
          intro v hsize
          omega
    | succ n ih =>
          have hvals : ∀ vs : List Value, Values.Frozen Γ vs →
              sizeOf vs < n →
              Values.Frozen Γ (vs.map (Value.substLifetimes σ)) := by
            intro vs
            induction vs with
            | nil => intro _ _; trivial
            | cons w ws ihTail =>
                intro hall hsizeList
                exact ⟨ih (by simp at hsizeList; omega) hall.1,
                  ihTail hall.2 (by simp at hsizeList ⊢; omega)⟩
          intro v hsize hfrozen
          cases v with
          | ifThenElse s b inner τ_i_0 τ =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimes, Value.Frozen]
              exact ⟨ih (by simp at hsize; omega) hfrozen.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2⟩
          | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
              simp only [Value.substLifetimes, Value.Frozen] at hfrozen ⊢
              exact ⟨by simpa only [hfixes a₀ hfrozen.1] using hfrozen.1,
                hopt hfrozen.2.1, by simpa only [hfixes b₀ hfrozen.2.2.1] using hfrozen.2.2.1,
                hopt hfrozen.2.2.2.1,
                ih (by simp at hsize; omega) hfrozen.2.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.2.2.2.2.1, hbc hfrozen.2.2.2.2.2.2.2⟩
          | resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f =>
              simp only [Value.substLifetimes, Value.Frozen] at hfrozen ⊢
              exact ⟨by simpa only [hfixes a₀ hfrozen.1] using hfrozen.1,
                by simpa only [hfixes α hfrozen.2.1] using hfrozen.2.1,
                by simpa only [hfixes b₀ hfrozen.2.2.1] using hfrozen.2.2.1, hopt hfrozen.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.2.2.2.2.1,
                hbc hfrozen.2.2.2.2.2.2.2⟩
          | activatedResLoan α p t β f c =>
              simp only [Value.substLifetimes, Value.Frozen] at hfrozen ⊢
              exact ⟨hopt hfrozen.1, hopt hfrozen.2.1, ih (by simp at hsize; omega) hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.2.2.2⟩
          | activatedResBorrow α p β f c =>
              simp only [Value.substLifetimes, Value.Frozen] at hfrozen ⊢
              exact ⟨hopt hfrozen.1, hopt hfrozen.2.1, ih (by simp at hsize; omega) hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.2.2⟩
          | cyclicResLoan vis ℓ Α_c b₀ β f ts c =>
              simp only [Value.substLifetimes, Value.Frozen] at hfrozen ⊢
              exact ⟨by simpa only [hfixes b₀ hfrozen.1] using hfrozen.1,
                by simpa only [hfixes β hfrozen.2.1] using hfrozen.2.1,
                ih (by simp at hsize; omega) hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.2.1, hbc hfrozen.2.2.2.2⟩
          | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
              simp only [Value.substLifetimes, Value.Frozen] at hfrozen ⊢
              exact ⟨by simpa only [hfixes b₀ hfrozen.1] using hfrozen.1, hopt hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.2.2.1,
                hbc hfrozen.2.2.2.2.2⟩
          | lit _ => simp only [Value.substLifetimes, Value.Frozen]
          | fnPtr f τs τ_fn τ_fn_0 =>
              simp only [Value.substLifetimes, Value.Frozen] at hfrozen ⊢
              refine ⟨fun ρ hmem => ?_, BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2⟩
              obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hmem
              exact BCValueAllFrozenDeep.substLifetimes hfixes (hfrozen.1 τ hτ)
          | var name inner =>
              change inner.Frozen Γ at hfrozen
              simp only [Value.substLifetimes]
              change (inner.substLifetimes σ).Frozen Γ
              apply ih ?_ hfrozen
              have hbound :
                  sizeOf inner + 1 ≤ sizeOf (Value.var name inner) := by
                simp only [Value.var.sizeOf_spec]
                omega
              omega
          | tuple vs =>
              simp only [Value.substLifetimes, Value.Frozen] at hfrozen ⊢
              exact hvals vs hfrozen (by simp at hsize ⊢; omega)
          | mutLoan _ _ α₀ α τ_f τs =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimes, Value.Frozen]
              refine ⟨by simpa [hfixes α₀ hfrozen.1] using hfrozen.1,
                by simpa [hfixes α hfrozen.2.1] using hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.1,
                hbc hfrozen.2.2.2⟩
          | mutBorrow _ α₀ α τ_p_0 τ_p inner =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimes, Value.Frozen]
              exact ⟨by simpa [hfixes α₀ hfrozen.1] using hfrozen.1,
                hopt hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.2.1,
                ih (by simp_all; omega) hfrozen.2.2.2.2⟩
          | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
              cases ov with
              | none =>
                  simp only [Value.Frozen] at hfrozen
                  simp only [Value.substLifetimes, Value.Frozen]
                  exact ⟨hopt hfrozen.1,
                    BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.1,
                    BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.1,
                    BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.2.1,
                    BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.2.2⟩
              | some inner =>
                  simp only [Value.Frozen] at hfrozen
                  simp only [Value.substLifetimes, Value.Frozen]
                  exact ⟨hopt hfrozen.1,
                    BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.1,
                    BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.1,
                    BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.2.1,
                    BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.2.2.1,
                    ih (by simp_all; omega) hfrozen.2.2.2.2.2⟩
          | cyclicMutLoan _ _ _ α τ_f τs =>
              -- `Value.Frozen` of a cyclic mutable loan is `False`.
              simp only [Value.Frozen] at hfrozen
          | cyclicMutBorrow _ _ β τ_p_0 τ_p τ_c_0 τ_c inner =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimes, Value.Frozen]
              exact ⟨hopt hfrozen.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.2.2.1,
                ih (by simp_all; omega) hfrozen.2.2.2.2.2⟩
          | virtualMutLoan α₀ α inner τ_f τs =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimes, Value.Frozen]
              exact ⟨by simpa [hfixes α₀ hfrozen.1] using hfrozen.1,
                by simpa [hfixes α hfrozen.2.1] using hfrozen.2.1,
                ih (by simp_all; omega) hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.2.1,
                hbc hfrozen.2.2.2.2⟩
          | fakeMutLoan α inner =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimes, Value.Frozen]
              exact ⟨hopt hfrozen.1, ih (by simp_all; omega) hfrozen.2⟩
          | shrLoan _ _ α inner =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimes, Value.Frozen]
              exact ⟨hfrozen.1.imp id hopt, ih (by simp_all; omega) hfrozen.2⟩
          | shrBorrow _ α₀ τ₀ α τ =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimes, Value.Frozen]
              exact ⟨by simpa [hfixes α₀ hfrozen.1] using hfrozen.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.1,
                hopt hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.2⟩
          | deadShrBorrow α τ₀ τ ov =>
              cases ov with
              | none =>
                  simp only [Value.Frozen] at hfrozen
                  simp only [Value.substLifetimes, Value.Frozen]
                  exact ⟨hopt hfrozen.1,
                    BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.1,
                    BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2⟩
              | some inner =>
                  simp only [Value.Frozen] at hfrozen
                  simp only [Value.substLifetimes, Value.Frozen]
                  exact ⟨hopt hfrozen.1,
                    BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.1,
                    BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.1,
                    ih (by simp_all; omega) hfrozen.2.2.2⟩
          | box inner =>
              change inner.Frozen Γ at hfrozen
              simp only [Value.substLifetimes]
              change (inner.substLifetimes σ).Frozen Γ
              exact ih (by simp_all; omega) hfrozen
          | bot inner τ =>
              cases inner with
              | none =>
                  simp only [Value.substLifetimes, Value.Frozen]
              | some inner =>
                  simp only [Value.Frozen] at hfrozen
                  simp only [Value.substLifetimes, Value.Frozen]
                  exact ih (by simp_all; omega) hfrozen
          | adt T nn cns αs τs vs =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimes, Value.Frozen]
              refine ⟨hvals vs hfrozen.1 (by simp at hsize ⊢; omega), ?_⟩
              intro hc
              obtain ⟨lfts, he, hl, ht⟩ := hfrozen.2 hc
              exact ⟨lfts.map (Option.map σ), by simp only [he, Option.map_some],
                hlft hl, hbc ht⟩
          | variants T nn τs vs V =>
              simp only [Value.Frozen] at hfrozen
              rw [Value.substLifetimes_variants]
              simp only [Value.Frozen]
              refine ⟨hvals vs hfrozen.1 (by simp at hsize ⊢; omega), ?_⟩
              simpa only [BC.Ty.substLifetimes_variants] using
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2
  exact key (sizeOf v + 1) (Nat.lt_succ_self _) hfrozen

private theorem BC.Ty.AllFrozen.substCtx_fixed
    {Γ : BC.LftCtx} {σ : Lifetime → Lifetime} {τ : BC.Ty}
    (hcompat : LftSubstCompat σ Γ)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hfrozenLive : Γ.frozen ⊆ Γ.live)
    (hfrozen : τ.AllFrozen Γ) :
    τ.AllFrozen (BC.LftCtx.substLifetimesTight σ Γ) := by
  have hopt : ∀ {α : Option BC.LftVar},
      BC.LftFrozenOptOrBound Γ α →
      BC.LftFrozenOptOrBound (BC.LftCtx.substLifetimesTight σ Γ) α := by
    intro α hfrozen
    rcases α with _ | (α | k)
    · exact hfrozen
    · exact hcompat.mem_frozen hfixes hfrozenLive hfrozen
    · exact hfrozen
  induction τ using BC.Ty.induct with
  | symbolic => simp only [BC.Ty.AllFrozen]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Ty.AllFrozen] at hfrozen ⊢
      exact ⟨ih₀ hfrozen.1, ih₁ hfrozen.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Ty.AllFrozen] at hfrozen ⊢
      exact ⟨hopt hfrozen.1, hopt hfrozen.2.1, ihp hfrozen.2.2.1, ihc hfrozen.2.2.2.1, ihf hfrozen.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Ty.AllFrozen] at hfrozen ⊢
      exact ⟨hopt hfrozen.1, hopt hfrozen.2.1, ihp hfrozen.2.2.1, ihf hfrozen.2.2.2⟩
  | lit => simp only [BC.Ty.AllFrozen]
  | fnPtr m C τs τ ihs ih =>
      simp only [BC.Ty.AllFrozen] at hfrozen ⊢
      exact ⟨fun α hα => hcompat.mem_frozen hfixes hfrozenLive (hfrozen.1 α hα),
        fun τ hτ => ihs τ hτ (hfrozen.2.1 τ hτ), ih hfrozen.2.2⟩
  | var => simp only [BC.Ty.AllFrozen]
  | tuple τs ihs =>
      simp only [BC.Ty.AllFrozen] at hfrozen ⊢
      intro τ hmem
      exact ihs τ hmem (hfrozen τ hmem)
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BC.Ty.AllFrozen] at hfrozen ⊢
      exact ⟨hopt hfrozen.1, ihp hfrozen.2.1, ihc hfrozen.2.2⟩
  | shrBorrow α τ ih
  | mutLoan α τ ih
  | shrLoan α τ ih =>
      simp only [BC.Ty.AllFrozen] at hfrozen ⊢
      exact ⟨hopt hfrozen.1, ih hfrozen.2⟩
  | box τ ih =>
      simp only [BC.Ty.AllFrozen] at hfrozen ⊢
      exact ih hfrozen
  | bot => simp only [BC.Ty.AllFrozen]
  | adt T αs τs ihs =>
      simp only [BC.Ty.AllFrozen] at hfrozen ⊢
      exact ⟨fun α hα => hopt (hfrozen.1 α hα),
        fun τ hτ => ihs τ hτ (hfrozen.2 τ hτ)⟩
  | cons T n τs υs ihτ ihυ =>
      simp only [BC.Ty.AllFrozen] at hfrozen ⊢
      exact fun υ hυ => ihυ υ hυ (hfrozen υ hυ)
  | variants T τs V _ ihV =>
      simp only [BC.Ty.AllFrozen] at hfrozen ⊢
      exact fun υs hυs υ hυ => ihV υs hυs υ hυ (hfrozen υs hυs υ hυ)

private theorem BC.Ty.shape_substLifetimes
    (σ : Lifetime → Lifetime) (τ : BC.Ty) :
    (τ.substLifetimes σ).shape = τ.shape := by
  induction τ using BC.Ty.induct with
  | symbolic => simp only [BC.Ty.substLifetimes, BC.Ty.shape]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Ty.substLifetimes, BC.Ty.shape, ih₀]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Ty.substLifetimes, BC.Ty.shape, ihc]
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Ty.substLifetimes, BC.Ty.shape, ihp, ihf]
  | lit => simp only [BC.Ty.substLifetimes, BC.Ty.shape]
  | fnPtr m C τs τ ihs ih =>
      simp only [BC.Ty.substLifetimes, BC.Ty.shape, BC.Shape.fnPtr.injEq, ih, and_true]
      apply List.ext_getElem
      · simp
      · intro i hiMap hiSource
        have hi : i < τs.length := by simpa using hiSource
        simpa only [List.getElem_map] using ihs τs[i] (List.getElem_mem hi)
  | var => simp only [BC.Ty.substLifetimes, BC.Ty.shape]
  | tuple τs ihs =>
      simp only [BC.Ty.substLifetimes, BC.Ty.shape,
        BC.Shape.tuple.injEq]
      apply List.ext_getElem
      · simp
      · intro i hiMap hiSource
        have hi : i < τs.length := by simpa using hiSource
        simpa only [List.getElem_map] using
          ihs τs[i] (List.getElem_mem hi)
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BC.Ty.substLifetimes, BC.Ty.shape]
      rw [ihp, ihc]
  | shrBorrow α τ ih
  | box τ ih =>
      simp only [BC.Ty.substLifetimes, BC.Ty.shape]
      rw [ih]
  | mutLoan α τ ih
  | shrLoan α τ ih
  | bot τ ih =>
      simp only [BC.Ty.substLifetimes, BC.Ty.shape]
      exact ih
  | adt T αs τs ihs =>
      simp only [BC.Ty.substLifetimes, BC.Ty.shape,
        BC.Shape.adt.injEq]
      refine ⟨trivial, ?_⟩
      apply List.ext_getElem
      · simp
      · intro j hjMap hjSource
        have hj : j < τs.length := by simpa using hjSource
        simpa only [List.getElem_map] using ihs τs[j] (List.getElem_mem hj)
  | cons T n τs υs ihτ ihυ =>
      simp only [BC.Ty.substLifetimes, BC.Ty.shape,
        BC.Shape.adt.injEq]
      refine ⟨trivial, ?_⟩
      apply List.ext_getElem
      · simp
      · intro j hjMap hjSource
        have hj : j < τs.length := by simpa using hjSource
        simpa only [List.getElem_map] using ihτ τs[j] (List.getElem_mem hj)
  | variants T τs V ihτ _ =>
      simp only [BC.Ty.substLifetimes_variants, BC.Ty.shape, BC.Shape.adt.injEq]
      refine ⟨trivial, ?_⟩
      apply List.ext_getElem
      · simp
      · intro j hjMap hjSource
        have hj : j < τs.length := by simpa using hjSource
        simpa only [List.getElem_map] using ihτ τs[j] (List.getElem_mem hj)

private theorem BC.LftFrozenOptOrBound.mem_free {Γ : BC.LftCtx} {α : Option BC.LftVar}
    (h : BC.LftFrozenOptOrBound Γ α) : ∀ x ∈ BC.LftVar.freeLifetimes α, x ∈ Γ.frozen := by
  intro x hx
  rcases α with _ | (a | b)
  · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hx
  · simp only [BC.LftVar.freeLifetimes, BC.LftVar.toFree?, Option.toList_some,
      List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hx
    subst hx
    exact h
  · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hx

/-- The lifetimes of an all-frozen value outside its layout annotations are frozen. -/
private theorem BC.Ty.AllFrozen.frozen_of_mem {Γ : BC.LftCtx} :
    ∀ τ : BC.Ty, τ.AllFrozen Γ → ∀ x ∈ τ.lifetimes, x ∈ Γ.frozen := by
  have hlist : ∀ τs : List BC.Ty,
      (∀ τ ∈ τs, τ.AllFrozen Γ → ∀ x ∈ τ.lifetimes, x ∈ Γ.frozen) →
      (∀ τ ∈ τs, τ.AllFrozen Γ) →
      ∀ x ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅, x ∈ Γ.frozen := by
    intro τs ih h x hx
    rcases (mem_foldl_union _ _ _ _).mp hx with hx | ⟨τ, hτ, hx⟩
    · simp at hx
    · exact ih τ hτ (h τ hτ) x hx
  intro τ
  induction τ using BC.Ty.induct with
  | lit | var | symbolic => intro _ x hx; simp [BC.Ty.lifetimes] at hx
  | bot τ _ => intro _ x hx; simp [BC.Ty.lifetimes] at hx
  | tuple τs ih =>
      intro h x hx
      simp only [BC.Ty.AllFrozen] at h
      simp only [BC.Ty.lifetimes] at hx
      exact hlist τs ih h x hx
  | mutBorrow α p c ihp ihc =>
      intro h x hx
      simp only [BC.Ty.AllFrozen] at h
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hx
      rcases hx with (hx | hx) | hx
      · exact BC.LftFrozenOptOrBound.mem_free h.1 x hx
      · exact ihp h.2.1 x hx
      · exact ihc h.2.2 x hx
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      intro h x hx
      simp only [BC.Ty.AllFrozen] at h
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hx
      rcases hx with hx | hx
      · exact BC.LftFrozenOptOrBound.mem_free h.1 x hx
      · exact ih h.2 x hx
  | box τ ih =>
      intro h x hx
      simp only [BC.Ty.AllFrozen] at h
      simp only [BC.Ty.lifetimes] at hx
      exact ih h x hx
  | resBorrow α p β f ihp ihf =>
      intro h x hx
      simp only [BC.Ty.AllFrozen] at h
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hx
      rcases hx with ((hx | hx) | hx) | hx
      · exact BC.LftFrozenOptOrBound.mem_free h.1 x hx
      · exact ihp h.2.2.1 x hx
      · exact BC.LftFrozenOptOrBound.mem_free h.2.1 x hx
      · exact ihf h.2.2.2 x hx
  | resLoan α p c β f ihp ihc ihf =>
      intro h x hx
      simp only [BC.Ty.AllFrozen] at h
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hx
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · exact BC.LftFrozenOptOrBound.mem_free h.1 x hx
      · exact ihp h.2.2.1 x hx
      · exact ihc h.2.2.2.1 x hx
      · exact BC.LftFrozenOptOrBound.mem_free h.2.1 x hx
      · exact ihf h.2.2.2.2 x hx
  | adt T αs τs ih =>
      intro h x hx
      simp only [BC.Ty.AllFrozen] at h
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hx
      rcases hx with hx | hx
      · simp only [List.mem_toFinset, List.mem_flatMap] at hx
        obtain ⟨α, hα, hx⟩ := hx
        exact BC.LftFrozenOptOrBound.mem_free (h.1 α hα) x
          (by simpa [BC.LftVar.freeLifetimes] using hx)
      · exact hlist τs ih h.2 x hx
  | cons T n τs υs _ ihυ =>
      intro h x hx
      simp only [BC.Ty.AllFrozen] at h
      simp only [BC.Ty.lifetimes] at hx
      exact hlist υs ihυ h x hx
  | variants T τs V _ ihV =>
      intro h x hx
      simp only [BC.Ty.AllFrozen] at h
      obtain ⟨υs, hυs, υ, hυ, hx⟩ := BC.Ty.mem_lifetimes_variants.mp hx
      exact ihV υs hυs υ hυ (h υs hυs υ hυ) x hx
  | fnPtr m C τs τ ihs ih =>
      intro h x hx
      simp only [BC.Ty.AllFrozen] at h
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hx
      rcases hx with (hx | hx) | hx
      · exact h.1 x hx
      · exact hlist τs ihs h.2.1 x hx
      · exact ih h.2.2 x hx
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h x hx
      simp only [BC.Ty.AllFrozen] at h
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hx
      rcases hx with hx | hx
      · exact ih₀ h.1 x hx
      · exact ih₁ h.2 x hx

/-- A renaming fixing the frozen lifetimes only changes, in a value whose
    inspected lifetimes are all frozen, the uninspected layout annotations
    (`⊥` contents and constructor type arguments). Bound lifetimes are never
    renamed, so this holds under binders too. -/
private theorem BC.Ty.AllFrozen.layoutEquiv_subst {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {σ : Lifetime → Lifetime} (hD : D.WellFormed)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α) :
    ∀ τ : BC.Ty, τ.AllFrozen Γ → τ.WellFormed D Δ →
      BC.Ty.LayoutEquivalent D (τ.substLifetimes σ) τ := by
  intro τ hfrozen hwf
  rw [BC.Ty.substLifetimes_eq_mapOpt]
  exact (BC.Ty.layoutEquivalent_mapOptLifetimes hD (k := Option.map σ) rfl τ hwf.toL
    (hwf.closed _)
    (fun x hx => by
      simp only [Option.map_some, hfixes x (BC.Ty.AllFrozen.frozen_of_mem τ hfrozen x hx)])).symm

private theorem BC.Ty.AllFrozen.substEquiv {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {σ : Lifetime → Lifetime} {τ : BC.Ty}
    [hcompat : LftSubstCompat σ Γ]
    (hD : D.WellFormed)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hfrozen : τ.AllFrozen Γ)
    (hwf : BC.Ty.WellFormed D Δ.toBC τ) :
    let Γ' := BC.LftCtx.substLifetimesTight σ Γ
    BC.Subtype D Δ.toBC Γ' ∅ (τ.substLifetimes σ) τ ∧
    BC.Subtype D Δ.toBC Γ' ∅ τ (τ.substLifetimes σ) ∧
    BC.SharedSubtype D Δ.toBC Γ' (τ.substLifetimes σ) τ ∧
    BC.SharedSubtype D Δ.toBC Γ' τ (τ.substLifetimes σ) := by
  intro Γ'
  have hle := BC.Ty.AllFrozen.layoutEquiv_subst hD hfixes _ hfrozen hwf
  have hwf' := BC.Ty.WellFormed.substLifetimes σ hwf
  have hsub := hle.subtypeRecCS hD .regular Δ.toBC Γ' ∅ (hwf'.closed _) (hwf.closed _) hwf'.toL
    hwf.toL
  exact ⟨hsub.1, hsub.2, BC.Subtype.toSharedRec hsub.1,
    BC.Subtype.toSharedRec hsub.2⟩

private theorem BC.Ctx.Le.frozenOnly_subst_fixed
    {Γ : BC.LftCtx} {σ : Lifetime → Lifetime}
    (hcompat : LftSubstCompat σ Γ)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hfrozenLive : Γ.frozen ⊆ Γ.live) :
    BC.Ctx.Le Γ.frozenOnly
      (BC.LftCtx.substLifetimesTight σ Γ).frozenOnly := by
  constructor
  · intro c hc
    have hc := BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mp hc
    refine BC.LftLe.assum
      (BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mpr ⟨?_, ?_, ?_⟩)
    · exact hcompat.mem_frozen hfixes hfrozenLive hc.1
    · exact hcompat.mem_frozen hfixes hfrozenLive hc.2.1
    · simpa [BC.LftVar.rename, hfixes c.shorter hc.1,
        hfixes c.longer hc.2.1] using
        BC.LftLe.substLifetimesTight σ hc.2.2
  · intro α hnot
    exact BC.LftDead.dead rfl (fun hlive =>
      hnot (BC.LftCtx.mem_frozen_of_substLifetimesTight hfixes hlive))

/-- A lifetime substitution transports the coverage conjunct of the cyclic clauses,
    as it does the hidden shared loan's justification. -/
private theorem CyclicCover.substLifetimes (σ : Lifetime → Lifetime) {Γ : BC.LftCtx}
    [hc : LftSubstCompat σ Γ] {Α Α_c : BC.LftSet} {allowDead : Bool}
    (h : CyclicCover Γ Α Α_c allowDead) :
    CyclicCover (BC.LftCtx.substLifetimesTight σ Γ) (Α.image (Option.map σ))
      (Α_c.image (Option.map σ)) allowDead := by
  intro g' hg'
  obtain ⟨γ, hγ, heq⟩ := Finset.mem_image.mp hg'
  cases γ with
  | none => cases heq
  | some g =>
      rw [← heq]
      rcases h g hγ with ⟨had, hdead⟩ | ⟨x, hx, hle, hnd⟩
      · exact Or.inl ⟨had, BC.LftDead.substLifetimesTight σ hdead⟩
      · exact Or.inr ⟨x.map σ, Finset.mem_image_of_mem (Option.map σ) hx,
          BC.LftLe.substLifetimesTight σ hle,
          fun hd => hnd (BC.LftDead.substLifetimesTight_inv hc hd)⟩

/-- Lifetime renaming preserves the well-formedness of a function pointer whose
    lifetimes are valid. The signature witness is renamed along `σ` modified to send
    the bound lifetimes `β⃗` to fresh `γ⃗` (`FunDecl.sig_substLifetimes_fresh`);
    the forget clauses through the modified renaming of the opened context
    (`LftSubstCompat.fnPtr_renaming`); the `γ`-instances from those at a lifetime `γ₀`
    fresh for everything, renamed along `σ` extended by `γ₀ ↦ γ`
    (`LftSubstCompat.freshBelow_renaming`). The validity of the pointer's lifetimes is
    needed: a dead lifetime of the type arguments or of the pinned type could be
    identified with others (investigation report, item 6). -/
private theorem Value.WellFormed.fnPtr_substLifetimes {Δ : TyVarCtx} (hD : D.WellFormed)
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx}
    (hcompat : LftSubstCompat σ Γ)
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead)
    (hvv : (Value.fnPtr f τs τ_fn τ_fn_0).AllValidLifetimes Γ) :
    ((Value.fnPtr f τs τ_fn τ_fn_0).substLifetimes σ).WellFormed D Δ
      (BC.LftCtx.substLifetimesTight σ Γ) (Α.image (Option.map σ))
      allowDead := by
  obtain ⟨-, -, hv₀⟩ := hvv
  obtain ⟨f_d, hf, hlτ, n, C₀, τs_fn, τ', heq, hsigP, hwτ, hwfs, hsym, hvalid, hmove, hforget,
    hγ, hpin, hw₀, hshape⟩ := h
  subst heq
  have hpinT := BC.SharedSubtype.substLifetimes (Δ := Δ) σ (hcompat := hcompat) hpin
  rw [hcompat.tight_eq] at hpinT ⊢
  simp only [Value.substLifetimes]
  have hliveT : ∀ a, BC.LftLive Γ a → BC.LftLive (Γ.substLifetimes σ) (σ a) :=
    fun a ha => hcompat.live_iff.mpr ha
  have hliveOpt : ∀ a : Option Lifetime, BC.LftValid Γ a →
      BC.LftValid (Γ.substLifetimes σ) (a.map σ) := by
    rintro (_ | a) ha
    · trivial
    · exact (BC.LftValid_some.mpr (hliveT a (BC.LftValid_some.mp ha)))
  have hτσ : ∀ τ : BC.Ty, τ.substLifetimes σ = τ.mapOptLifetimes (Option.map σ) :=
    BC.Ty.substLifetimes_eq_mapOpt σ
  -- ending the dead lifetimes commutes with the renaming
  have hendσ : ∀ τ : BC.Ty, (τ.substLifetimes σ).endDeadLifetimes (Γ.substLifetimes σ) =
      (τ.endDeadLifetimes Γ).substLifetimes σ := by
    intro τ
    rw [hτσ, hτσ]
    unfold BC.Ty.endDeadLifetimes
    refine BC.Ty.mapOptLifetimesNoLayout_mapOpt (fun α => ?_) τ
    by_cases hd : BC.LftDead Γ α
    · rw [if_pos hd, if_pos (hcompat.dead_iff.mpr hd)]
      rfl
    · rw [if_neg hd, if_neg (fun h' => hd (hcompat.dead_iff.mp h'))]
  have hendLft : ∀ κ : Option Lifetime,
      (Γ.substLifetimes σ).endLft (κ.map σ) = (Γ.endLft κ).map σ := by
    intro κ
    by_cases hd : BC.LftDead Γ κ
    · rw [show Γ.endLft κ = none from if_pos hd,
        show (Γ.substLifetimes σ).endLft (κ.map σ) = none from if_pos (hcompat.dead_iff.mpr hd)]
      rfl
    · rw [show Γ.endLft κ = κ from if_neg hd,
        show (Γ.substLifetimes σ).endLft (κ.map σ) = κ.map σ from
          if_neg (fun h' => hd (hcompat.dead_iff.mp h'))]
  let S := if allowDead then τs.map (BC.Ty.endDeadLifetimes Γ) else τs
  have hS : (if allowDead then (τs.map (BC.Ty.substLifetimes σ)).map
        (BC.Ty.endDeadLifetimes (Γ.substLifetimes σ))
      else τs.map (BC.Ty.substLifetimes σ)) = S.map (BC.Ty.substLifetimes σ) := by
    cases allowDead with
    | false => rfl
    | true =>
        simp only [if_true, S, List.map_map, Function.comp_def, hendσ]
  have hmapGet : ∀ (τs₀ : List BC.Ty) (j : Nat) (τ_j : BC.Ty),
      (τs₀.map (BC.Ty.substLifetimes σ))[j]? = some τ_j →
      ∃ τ₀ : BC.Ty, τs₀[j]? = some τ₀ ∧ τ_j = τ₀.substLifetimes σ := by
    intro τs₀ j τ_j hj
    rw [List.getElem?_map] at hj
    cases hτ₀ : τs₀[j]? with
    | none => simp [hτ₀] at hj
    | some τ₀ =>
        simp only [hτ₀, Option.map_some, Option.some.injEq] at hj
        exact ⟨τ₀, rfl, hj.symm⟩
  have hallMap : ∀ (τs₀ : List BC.Ty) (x : Lifetime),
      x ∈ BC.Tys.lifetimes (τs₀.map (BC.Ty.substLifetimes σ)) →
      x ∈ (BC.Tys.lifetimes τs₀).image σ := by
    intro τs₀ x hx
    rcases BC.Tys.mem_foldl_lifetimes_iff.mp hx with hx | ⟨v, hv, hxv⟩
    · simp at hx
    · obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hv
      rw [BC.Ty.lifetimes_substLifetimes] at hxv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxv
      exact Finset.mem_image_of_mem σ
        (BC.Tys.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨τ, hτ, hy⟩))
  have hSsub : ∀ τ ∈ S, ∀ x ∈ τ.lifetimes, x ∈ BC.Tys.lifetimes τs := by
    intro τ hτ x hx
    by_cases had : allowDead = true
    · simp only [S, had, if_true] at hτ
      obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
      by_contra hn
      exact not_mem_lifetimes_endDead (fun h' => hn
        (BC.Tys.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨τ₀, hτ₀, h'⟩))) hx
    · simp only [S, had, if_false, Bool.false_eq_true] at hτ
      exact BC.Tys.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨τ, hτ, hx⟩)
  obtain ⟨hCv, -, -⟩ := BC.Ty.lifetimes_fnPtr_components (n := n) (C := C₀)
    (τs := τs_fn) (τ := τ')
  -- the lifetimes of the constraints are live
  have hClive : ∀ x ∈ BC.LftVarConstraint.lifetimes C₀, BC.LftLive Γ x := fun x hx =>
    BC.Ty.lifetimes_allLive hv₀ x (by
      simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact Or.inl (Or.inl hx))
  -- the signature condition
  -- re-choose `β⃗` fresh for every lifetime of the type arguments (layout annotations
  -- included), which closing the signature could otherwise capture
  obtain ⟨n₁, C₁, τs₁, τ₁, heq₁, βs, κs, hfrβF, hlenκ, hsub, hvalsig⟩ :=
    FnPtrSig.rechoose hD hf hlτ hwfs (BC.Tys.fullLifetimes S)
      (⟨n, C₀, τs_fn, τ', rfl, hsigP⟩ : FnPtrSig D Δ Γ allowDead f_d τs _)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := BC.Ty.fnPtr.inj heq₁
  have hfrβ : BC.Fresh n βs (Γ.lifetimes ∪ BC.Tys.lifetimes τs) := hfrβF.mono fun x hx => by
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (BC.Tys.lifetimes_subset_fullLifetimes τs hx))
  have hτsc : ∀ τ ∈ τs, τ.Closed := fun τ hτ => (hwfs τ hτ).closed
  have hSc : ∀ τ ∈ S, τ.Closed := by
    intro τ hτ
    by_cases had : allowDead = true
    · simp only [S, had, if_true] at hτ
      obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
      exact (BC.Ty.wellFormed_mapOptLifetimesNoLayout hD _ (hwfs τ₀ hτ₀)).closed
    · simp only [S, had, if_false, Bool.false_eq_true] at hτ
      exact hτsc τ hτ
  let κm := if allowDead then κs.map Γ.endLft else κs
  let Rs := (f_d.sig βs κs τs).fullLifetimes ∪ (f_d.sig βs κm S).fullLifetimes ∪
    BC.Tys.lifetimes τs
  obtain ⟨γs, hγs⟩ := BC.Fresh.exists ((Γ.substLifetimes σ).lifetimes ∪ Rs.image σ) n
  have hlenβγ : βs.length = γs.length := by rw [hfrβ.1, hγs.1]
  obtain ⟨σs, hσsout, hσsmap⟩ := BC.Lifetime.exists_renaming_list hfrβ.2.1 hlenβγ σ
  have hβτs : ∀ x ∈ βs, ∀ τ ∈ τs, x ∉ τ.fullLifetimes := fun x hx τ hτ hm =>
    hfrβF.not_mem hx (Finset.mem_union_left _ (Finset.mem_union_right _
      (BC.Tys.mem_foldl_fullLifetimes_iff.mpr (Or.inr ⟨τ, hτ, hm⟩))))
  have hβS : ∀ x ∈ βs, ∀ τ ∈ S, x ∉ τ.fullLifetimes := fun x hx τ hτ hm =>
    hfrβF.not_mem hx (Finset.mem_union_right _
      (BC.Tys.mem_foldl_fullLifetimes_iff.mpr (Or.inr ⟨τ, hτ, hm⟩)))
  have hsigσ : ∀ (κs₀ : List (Option Lifetime)) (τs₀ : List BC.Ty),
      (∀ τ ∈ τs₀, τ.Closed) → (∀ x ∈ βs, ∀ τ ∈ τs₀, x ∉ τ.fullLifetimes) →
      (∀ x ∈ (f_d.sig βs κs₀ τs₀).fullLifetimes, x ∈ Rs) →
      (f_d.sig βs κs₀ τs₀).substLifetimes σ =
        f_d.sig γs (κs₀.map (Option.map σs)) (τs₀.map (BC.Ty.substLifetimes σ)) := by
    intro κs₀ τs₀ hc₀ hβ₀f hR₀
    have hnotβ : ∀ x ∈ (f_d.sig βs κs₀ τs₀).fullLifetimes, x ∉ βs := fun x hx hβ =>
      BC.FunDecl.not_mem_fullLifetimes_sig f_d βs κs₀ τs₀ (Or.inl hβ) hx
    rw [BC.Ty.substLifetimes_congr (f := σ) (g := σs) _ fun x hx =>
        (hσsout x (hnotβ x hx)).symm,
      BC.FunDecl.sig_substLifetimes_fresh hD hf hc₀ σs hσsmap hγs.2.1 ?_]
    · congr 1
      exact List.map_congr_left fun τ hτ => BC.Ty.substLifetimes_congr τ fun x hx =>
        hσsout x fun hβ => hβ₀f x hβ τ hτ hx
    · intro x hx hm
      rw [BC.Ty.fullLifetimes_substLifetimes] at hm
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hm
      rw [hσsout y (hnotβ y hy)] at hx
      exact hγs.not_mem hx (Finset.mem_union_right _ (Finset.mem_image_of_mem σ (hR₀ y hy)))
  have hsigT : BC.SharedSubtype D Δ.toBC (Γ.substLifetimes σ)
      (f_d.sig γs (κs.map (Option.map σs)) (τs.map (BC.Ty.substLifetimes σ)))
      ((BC.Ty.fnPtr n C₀ τs_fn τ').substLifetimes σ) := by
    have h' := BC.SharedSubtype.substLifetimes (Δ := Δ) σ (hcompat := hcompat) hsub
    rw [hcompat.tight_eq, hsigσ κs τs hτsc hβτs fun x hx =>
      Finset.mem_union_left _ (Finset.mem_union_left _ hx)] at h'
    exact h'
  have hκm : κm.map (Option.map σs) =
      if allowDead then (κs.map (Option.map σs)).map (Γ.substLifetimes σ).endLft
      else κs.map (Option.map σs) := by
    cases allowDead with
    | false => rfl
    | true =>
        simp only [κm, if_true, List.map_map, Function.comp_def]
        refine List.map_congr_left fun κ _ => ?_
        rcases κ with _ | x
        · simp [BC.LftCtx.endLft, BC.LftDead.emptyDead]
        · by_cases hxβ : x ∈ βs
          · have hdΓ : BC.LftDead Γ (some x) := .dead rfl fun hl => hfrβ.not_mem hxβ
              (Finset.mem_union_left _ ((BC.LftCtx.mem_lifetimes_iff_live _).mpr hl))
            have hσx : σs x ∈ γs := hσsmap ▸ List.mem_map_of_mem hxβ
            have hdT : BC.LftDead (Γ.substLifetimes σ) (some (σs x)) := .dead rfl fun hl =>
              hγs.not_mem hσx (Finset.mem_union_left _
                ((BC.LftCtx.mem_lifetimes_iff_live _).mpr hl))
            rw [show Γ.endLft (some x) = none from if_pos hdΓ]
            exact (if_pos hdT).symm
          · have hσx := hσsout x hxβ
            have hend := hendLft (some x)
            by_cases hd : BC.LftDead Γ (some x)
            · rw [show Γ.endLft (some x) = none from if_pos hd] at hend ⊢
              simp only [Option.map_some, Option.map_none, hσx] at hend ⊢
              exact hend.symm
            · rw [show Γ.endLft (some x) = some x from if_neg hd] at hend ⊢
              simp only [Option.map_some, hσx] at hend ⊢
              exact hend.symm
  have hvalT : (f_d.sig γs (if allowDead then (κs.map (Option.map σs)).map
        (Γ.substLifetimes σ).endLft else κs.map (Option.map σs))
      (if allowDead then (τs.map (BC.Ty.substLifetimes σ)).map
        (BC.Ty.endDeadLifetimes (Γ.substLifetimes σ))
      else τs.map (BC.Ty.substLifetimes σ))).ValidLifetimes (Γ.substLifetimes σ) := by
    have h' := BC.Ty.ValidLifetimes.mapOpt hliveOpt _ hvalsig
    rw [← hτσ, hsigσ κm S hSc hβS fun x hx =>
      Finset.mem_union_left _ (Finset.mem_union_right _ hx), hκm, ← hS] at h'
    exact h'
  have hfrT : BC.Fresh n γs ((Γ.substLifetimes σ).lifetimes ∪
      BC.Tys.lifetimes (τs.map (BC.Ty.substLifetimes σ))) := by
    refine hγs.mono fun x hx => ?_
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_left _ hx
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hallMap τs x hx)
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem σ (Finset.mem_union_right _ hy))
  rw [BC.Ty.substLifetimes_fnPtr] at hpinT hsigT ⊢
  refine ⟨f_d, hf, by simpa using hlτ, n, BC.LftVarConstraint.substLifetimes σ C₀,
    τs_fn.map (BC.Ty.substLifetimes σ), τ'.substLifetimes σ, rfl,
    ⟨γs, κs.map (Option.map σs), hfrT, by simpa using hlenκ, hsigT, hvalT⟩,
    BC.Ty.WellFormed.renameLifetimes σ hwτ, ?_, ?_, ?_, ?_, ?_, ?_, hpinT, ?_, ?_⟩
  · -- the type arguments are well formed
    intro τ hτ
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact BC.Ty.WellFormed.renameLifetimes σ (hwfs τ₀ hτ₀)
  · -- symbolic ids
    intro τ hτ
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    rw [hτσ, BC.Ty.symbolicIds_mapOptLifetimes]
    exact hsym τ₀ hτ₀
  · -- validity of the instantiation of the mode
    rw [hS]
    intro τ hτ
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    rw [hτσ]
    exact BC.Ty.ValidLifetimes.mapOpt hliveOpt τ₀ (hvalid τ₀ hτ₀)
  · -- move clauses
    intro j τ_j hj hm
    obtain ⟨τ₀, hτ₀, rfl⟩ := hmapGet τs j τ_j hj
    rw [hτσ]
    exact BC.Ty.Moveable.mapOpt rfl τ₀ (hmove j τ₀ hτ₀ hm)
  · -- forget clauses
    intro j τ_j hj hc
    obtain ⟨τ₀, hτ₀, rfl⟩ := hmapGet τs j τ_j hj
    have hτ₀mem : τ₀ ∈ τs := List.mem_of_getElem? hτ₀
    obtain ⟨βs', hfr', hF⟩ := hforget j τ₀ hτ₀ hc
    let R := (BC.Ty.fnPtr n C₀ τs_fn τ').lifetimes ∪ BC.Tys.lifetimes τs
    obtain ⟨γs₂, σ', hγs₂, -, hagree₂, hc', hctx⟩ := hcompat.fnPtr_renaming (C' := C₀) (R := R)
      (fun x hx => Finset.mem_union_left _ (hCv x hx)) (by rwa [← Finset.union_assoc])
    have hF₀ := BC.Forgettable.substLifetimes (Δ := Δ) σ' (hcompat := hc') hF
    rw [hctx, Finset.image_empty, BC.Ty.substLifetimes_eq_mapOpt] at hF₀
    -- `σ'` agrees with `σ` on the lifetimes of `τ₀` outside its layout annotations
    have hF' := forgettable_mapOpt_agree (k₁ := Option.map σ') (k₂ := Option.map σ) hD
      (hwfs τ₀ hτ₀mem) (fun x hx => by
        rw [Option.map_some, Option.map_some, hagree₂ x (Finset.mem_union_right _
          (BC.Tys.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨τ₀, hτ₀mem, hx⟩)))])
      (Or.inl rfl) hF₀
    rw [← BC.Ty.substLifetimes_eq_mapOpt] at hF'
    refine ⟨γs₂, hγs₂.mono fun x hx => ?_, hF'⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ hx
      · rw [← BC.Ty.substLifetimes_fnPtr, BC.Ty.lifetimes_substLifetimes] at hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem σ (Finset.mem_union_left _ hy))
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hallMap τs x hx)
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem σ (Finset.mem_union_right _ hy))
  · -- the `γ`-instances
    rw [hS]
    intro γ hγT j τ_j hj
    obtain ⟨τ₀, hτ₀, rfl⟩ := hmapGet S j τ_j hj
    have hτ₀mem : τ₀ ∈ S := List.mem_of_getElem? hτ₀
    have hlive₀ := BC.Ty.lifetimes_allLive (hvalid τ₀ hτ₀mem)
    have hγT' : γ ∉ (Γ.substLifetimes σ).live := hγT
    obtain ⟨γs₀, hγs₀⟩ := BC.Fresh.exists (Γ.lifetimes ∪
      (BC.Ty.fnPtr n C₀ τs_fn τ').lifetimes ∪ τ₀.lifetimes) 1
    obtain ⟨γ₀, rfl⟩ := List.length_eq_one_iff.mp hγs₀.1
    have hγ₀X := hγs₀.not_mem (List.mem_singleton_self γ₀)
    simp only [Finset.mem_union, not_or, BC.LftCtx.mem_lifetimes_iff_live] at hγ₀X
    obtain ⟨⟨hγ₀Γ, hγ₀C⟩, hγ₀τ⟩ := hγ₀X
    obtain ⟨βs₀', τ'₀, hfr₀', hinst₀, hw', hmv, hcp, hfg₀⟩ :=
      hγ γ₀ hγ₀Γ j τ₀ hτ₀
    -- re-choose the opened lifetimes away from the layout lifetimes of the type argument
    obtain ⟨βs₀, τ'₀, hfr₀, hinst, -, hw', hmv, hcp, hfg⟩ := gammaClause_rechoose hD
      (Δ := Δ.toBC) (Γ := Γ)
      (γ := γ₀) (X := (BC.Ty.fnPtr n C₀ τs_fn τ').lifetimes ∪ τ'₀.lifetimes)
      (τ₀.fullLifetimes ∪ τ'₀.fullLifetimes) (P := f_d.varIsForget j = true)
      (fun x hx => Finset.mem_union_right _ hx) (fun x hx => Finset.mem_union_left _ (hCv x hx))
      (by rwa [← Finset.union_assoc]) hinst₀ hw' hmv hcp hfg₀
    obtain ⟨ωs, hωs⟩ := BC.Fresh.exists (Γ.live.image σ ∪ {γ}) 1
    obtain ⟨ω, rfl⟩ := List.length_eq_one_iff.mp hωs.1
    have hω := hωs.not_mem (List.mem_singleton_self ω)
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hω
    obtain ⟨σγ, hσγ₀, hagreeγ, -, -, hωγ⟩ := hcompat.freshBelow_renaming_at hγ₀Γ hγT' hω.1 hω.2
    obtain ⟨γs₃, σ', hγs₃, hmap₃, hagree₃, hΓ₃, hc'', hctx₃⟩ :=
      hcompat.fnPtr_renaming_avoid (C' := C₀)
        (R := {γ₀} ∪ (BC.Ty.fnPtr n C₀ τs_fn τ').lifetimes ∪ τ'₀.fullLifetimes ∪
          τ₀.fullLifetimes) {γ, ω}
        (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (hCv x hx))))
        (hfr₀.mono fun x hx => by
          rcases Finset.mem_union.mp hx with hx | hx
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
          · rcases Finset.mem_union.mp hx with hx | hx
            · rcases Finset.mem_union.mp hx with hx | hx
              · rcases Finset.mem_union.mp hx with hx | hx
                · exact Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_union_right _ hx))
                · exact Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_union_left _ hx))
              · rw [hinst, BC.Ty.replaceDead] at hx
                rcases Finset.mem_insert.mp
                  (BC.Ty.fullLifetimes_mapOpt_substDead_subset _ γ₀ τ₀ hx) with hx | hx
                · exact Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_union_right _ (Finset.mem_singleton.mpr hx)))
                · exact Finset.mem_union_right _ (Finset.mem_union_left _ hx)
            · exact Finset.mem_union_right _ (Finset.mem_union_left _ hx))
    have hEsub : ∀ x ∈ (Γ.extend βs₀ (BC.LftVarConstraint.openFree (βs₀.map some) C₀)).live,
        x ∈ Γ.live ∨ x ∈ βs₀ := by
      intro x hx
      rcases Classical.em (x ∈ Γ.live) with h | h
      · exact Or.inl h
      · rcases Classical.em (x ∈ βs₀) with h' | h'
        · exact Or.inr h'
        · exact absurd hx (BC.LftCtx.not_mem_extend_live h h')
    have hγ₀E : γ₀ ∉ (Γ.extend βs₀ (BC.LftVarConstraint.openFree (βs₀.map some) C₀)).live :=
      fun h => (hEsub γ₀ h).elim hγ₀Γ fun h' => hfr₀.not_mem h' (by simp)
    have hnotE : ∀ y, y ∉ Γ.live.image σ → y ∉ γs₃ →
        y ∉ (Γ.extend βs₀ (BC.LftVarConstraint.openFree (βs₀.map some) C₀)).live.image σ' := by
      intro y hyΓ hyγs hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases hEsub x hx with hx | hx
      · exact hyΓ (hΓ₃ x hx ▸ Finset.mem_image_of_mem σ hx)
      · exact hyγs (hmap₃ ▸ List.mem_map_of_mem hx)
    have hγγs : γ ∉ γs₃ := fun h => hγs₃.not_mem h (by simp)
    have hωγs : ω ∉ γs₃ := fun h => hγs₃.not_mem h (by simp)
    obtain ⟨σγ', hσγ'₀, hagreeγ', hcγ', himg', hωγ'⟩ :=
      hc''.freshBelow_renaming_at hγ₀E (hnotE γ hγT' hγγs) (hnotE ω hω.1 hωγs) hω.2
    have hτσ : τ'₀.substLifetimes σγ' = τ'₀.substLifetimes σγ := by
      refine BC.Ty.substLifetimes_congr τ'₀ fun x hx => ?_
      by_cases hx₀ : x = γ₀
      · rw [hx₀, hσγ'₀, hσγ₀]
      · have hxR : x ∈ {γ₀} ∪ (BC.Ty.fnPtr n C₀ τs_fn τ').lifetimes ∪
            τ'₀.fullLifetimes ∪ τ₀.fullLifetimes :=
          Finset.mem_union_left _ (Finset.mem_union_right _ hx)
        by_cases hxγ : σ x = γ
        · rw [hωγ' x hx₀ (by rw [hagree₃ x hxR]; exact hxγ), hωγ x hx₀ hxγ]
        · rw [hagreeγ' x hx₀ (by rw [hagree₃ x hxR]; exact hxγ), hagree₃ x hxR,
            hagreeγ x hx₀ hxγ]
    have hσγlive : ∀ a, BC.LftLive (Γ.extend βs₀
        (BC.LftVarConstraint.openFree (βs₀.map some) C₀)) a → σγ' a = σ' a := fun a ha =>
      hagreeγ' a (fun he => hγ₀E (he ▸ ha))
        (fun he => hnotE γ hγT' hγγs (he ▸ Finset.mem_image_of_mem σ' ha))
    refine ⟨γs₃, τ'₀.substLifetimes σγ, ?_, ?_, BC.Ty.WellFormed.renameLifetimes σγ hw', ?_,
      ?_, ?_⟩
    · -- freshness
      refine hγs₃.mono fun x hx => ?_
      rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_union.mp hx with hx | hx
        · rcases Finset.mem_union.mp hx with hx | hx
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
          · rw [Finset.mem_singleton] at hx
            subst hx
            exact Finset.mem_union_right _ (by simp)
        · rw [← BC.Ty.substLifetimes_fnPtr, BC.Ty.lifetimes_substLifetimes] at hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem σ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ hy)))))
      · rw [BC.Ty.lifetimes_substLifetimes] at hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        by_cases hy₀ : y = γ₀
        · rw [hy₀, hσγ₀]
          exact Finset.mem_union_right _ (by simp)
        · by_cases hyγ : σ y = γ
          · rw [hωγ y hy₀ hyγ]
            exact Finset.mem_union_right _ (by simp)
          · rw [hagreeγ y hy₀ hyγ]
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem σ (Finset.mem_union_left _ (Finset.mem_union_right _
                (BC.Ty.lifetimes_subset_fullLifetimes _ hy)))))
    · -- the renamed `γ₀`-instance is the `replace_dead` instance at `γ` in the target
      rw [← hctx₃, hc''.tight_eq, ← BC.Ty.substLifetimes_congr τ₀
        (fun x hx => hagree₃ x (Finset.mem_union_right _ hx)), ← hτσ, hinst,
        BC.Ty.substLifetimes_eq_mapOpt, BC.Ty.substLifetimes_eq_mapOpt]
      simp only [BC.Ty.replaceDead]
      rw [BC.Ty.mapOptLifetimes_comp, BC.Ty.mapOptLifetimes_comp]
      refine BC.Ty.mapOptLifetimes_congr ?_ τ₀ (fun x _ => ?_)
      · simp only [BC.LftCtx.replaceDead, if_pos (BC.LftDead.emptyDead rfl), Option.map_some, hσγ'₀,
          Option.map_none]
      · by_cases hd : BC.LftDead (Γ.extend βs₀
            (BC.LftVarConstraint.openFree (βs₀.map some) C₀)) (some x)
        · have hd' := hc''.dead_iff.mpr hd
          rw [Option.map_some] at hd'
          simp only [BC.LftCtx.replaceDead, if_pos hd, Option.map_some, hσγ'₀, if_pos hd']
        · have hd' : ¬ BC.LftDead (BC.LftCtx.substLifetimes σ' (Γ.extend βs₀
              (BC.LftVarConstraint.openFree (βs₀.map some) C₀))) (some (σ' x)) := fun h' =>
            hd (hc''.dead_iff.mp (by rw [Option.map_some]; exact h'))
          simp only [BC.LftCtx.replaceDead, if_neg hd, Option.map_some, if_neg hd',
            hσγlive x (BC.LftDead.some_iff.not_left.mp hd)]
    · intro hm
      rw [BC.Ty.substLifetimes_eq_mapOpt]
      exact BC.Ty.Moveable.mapOpt rfl τ'₀ (hmv hm)
    · intro hc
      rw [BC.Ty.substLifetimes_eq_mapOpt]
      exact BC.Copyable.mapOpt (hcp hc) (fun _ _ => ⟨_, rfl⟩)
    · intro hc
      have hF₁ := BC.Forgettable.substLifetimes (Δ := Δ) σγ' (hcompat := hcγ') (hfg hc)
      rw [hcγ'.tight_eq, himg', ← hc''.tight_eq, hctx₃, Finset.image_empty, hτσ] at hF₁
      exact hF₁
  · rw [← BC.Ty.substLifetimes_fnPtr]
    exact BC.Ty.WellFormed.renameLifetimes σ hw₀
  · obtain ⟨n₂, C₂, τs₂, τ₂, rfl⟩ := hshape
    exact ⟨_, _, _, _, BC.Ty.substLifetimes_fnPtr σ n₂ C₂ τs₂ τ₂⟩

private theorem Value.WellFormed.substLifetimes (hD : D.WellFormed) {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx}
    (hcompat : LftSubstCompat σ Γ)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hfrozenLive : Γ.frozen ⊆ Γ.live)
    (htyFrozen : ∀ {name : String} {τ : BC.Ty},
      Δ.types name = some τ → τ.AllFrozen Γ)
    {Α : BC.LftSet} {allowDead : Bool}
    {v : Value} (h : v.WellFormed D Δ Γ Α allowDead) (hval : v.AllValidLifetimes Γ) :
    (v.substLifetimes σ).WellFormed D Δ
      (BC.LftCtx.substLifetimesTight σ Γ) (Α.image (Option.map σ)) allowDead := by
  have key : ∀ n (v : Value) (Α : BC.LftSet) (allowDead : Bool), sizeOf v < n →
      Value.AllValidLifetimes Γ v → Value.WellFormed D Δ Γ Α v allowDead →
      Value.WellFormed D Δ (BC.LftCtx.substLifetimesTight σ Γ)
        (Α.image (Option.map σ)) (v.substLifetimes σ) allowDead
        := by
    intro n
    induction n with
    | zero =>
        intro v Α allowDead hsize
        omega
    | succ n ih =>
        intro v Α allowDead hsize hval h
        cases v with
        | ifThenElse s b inner τ_i_0 τ =>
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            exact ⟨ih inner Α allowDead (by simp at hsize; omega) hval.1 h.1,
              BC.Ty.WellFormed.renameLifetimes σ h.2.1,
              CompatType.substLifetimes σ h.2.2.1,
              BC.SharedSubtype.substLifetimes σ h.2.2.2.1,
              BC.Ty.WellFormed.renameLifetimes σ h.2.2.2.2⟩
        | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
            simp only [Value.substLifetimes, Value.WellFormed,
              ] at h ⊢
            refine ⟨BC.LftLe.substLifetimesTight σ h.1,
              BC.LftLe.substLifetimesTight σ h.2.1,
              BC.LftLe.substLifetimesTight σ h.2.2.1, ?_,
              CompatType.substLifetimes σ h.2.2.2.2.1,
              BC.Compat.substLifetimes σ h.2.2.2.2.2.1,
              subtypeSequence.substLifetimes σ h.2.2.2.2.2.2.1, ?_,
              (fun hv => BC.LftDead.substLifetimesTight σ (h.2.2.2.2.2.2.2.2.1 hv)),
              BC.Ty.WellFormed.renameLifetimes σ h.2.2.2.2.2.2.2.2.2.1,
              BC.Ty.WellFormed.renameLifetimes σ h.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
            · exact (ih c _ allowDead (by simp at hsize; omega) hval.2.2.2.2.1 h.2.2.2.1).change_alpha
                (BC.LftSet.filterLe_image_subst_retarget σ)
            · intro he
              obtain ⟨hd, ht, hf⟩ := h.2.2.2.2.2.2.2.1 he
              refine ⟨BC.LftDead.substLifetimesTight σ hd, ?_, ?_⟩
              · simpa only [Finset.image_empty] using HasType.substLifetimes σ ht
              · simpa only [Finset.image_empty] using Forgettable.substLifetimes σ hf
            · intro t ht
              obtain ⟨t, hmem, rfl⟩ := List.mem_map.mp ht
              exact BC.Ty.WellFormed.renameLifetimes σ (h.2.2.2.2.2.2.2.2.2.2.2 t hmem)
        | resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f =>
            simp only [Value.substLifetimes, Value.WellFormed,
              ] at h ⊢
            refine ⟨BC.LftLe.substLifetimesTight σ h.1,
              BC.LftLe.substLifetimesTight σ h.2.1,
              BC.LftLe.substLifetimesTight σ h.2.2.1,
              fun hr => BC.LftDead.substLifetimesTight σ (h.2.2.2.1 hr), ?_, ?_, ?_,
              BC.Ty.WellFormed.renameLifetimes σ h.2.2.2.2.2.2.2.1,
              BC.Ty.WellFormed.renameLifetimes σ h.2.2.2.2.2.2.2.2.1, ?_⟩
            · exact (subtypeSequence.substLifetimes σ h.2.2.2.2.1).retarget_alpha
                (BC.LftSet.filterLe_image_subst_retarget σ)
            · simpa only [latestFuture_substLifetimes] using
                BC.Compat.substLifetimes σ h.2.2.2.2.2.1
            · simpa only [Finset.image_empty] using
                BC.Subtype.substLifetimes σ h.2.2.2.2.2.2.1
            · intro t ht
              obtain ⟨t, hmem, rfl⟩ := List.mem_map.mp ht
              exact BC.Ty.WellFormed.renameLifetimes σ (h.2.2.2.2.2.2.2.2.2 t hmem)
        | activatedResLoan α p c β f l =>
            simp only [Value.substLifetimes, Value.WellFormed, BC.LftVar.monadLift_eq_ofOpt,
              ← BC.LftVar.map_rename_ofOpt] at h ⊢
            refine ⟨BC.LftDead.substLifetimesTight σ h.1, ?_,
              ih l Α allowDead (by simp at hsize; omega) hval.2.2.1 h.2.2.1,
              ?_⟩
            · simpa only [BC.Ty.substLifetimes] using
                BC.Ty.WellFormed.renameLifetimes σ h.2.1
            · simpa only [BC.Ty.substLifetimes] using
                HasType.substLifetimes σ h.2.2.2
        | activatedResBorrow α p β f b =>
            simp only [Value.substLifetimes, Value.WellFormed, BC.LftVar.monadLift_eq_ofOpt,
              ← BC.LftVar.map_rename_ofOpt] at h ⊢
            refine ⟨?_, ih b Α allowDead (by simp at hsize; omega) hval.2.2.1 h.2.1,
              ?_⟩
            · simpa only [BC.Ty.substLifetimes] using
                BC.Ty.WellFormed.renameLifetimes σ h.1
            · simpa only [BC.Ty.substLifetimes] using
                HasType.substLifetimes σ h.2.2
        | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            refine ⟨BC.LftLe.substLifetimesTight σ h.1,
              fun he => BC.LftDead.substLifetimesTight σ (h.2.1 he),
              subtypeSequence.substLifetimes σ h.2.2.1, ?_, ?_,
              BC.Ty.WellFormed.renameLifetimes σ h.2.2.2.2.2.1, ?_⟩
            · exact ih c Α_c true (by simp at hsize; omega) hval.2.2.2.1 h.2.2.2.1
            · simpa only [Finset.image_empty] using
                Forgettable.substLifetimes σ h.2.2.2.2.1
            · intro t ht
              obtain ⟨t, hmem, rfl⟩ := List.mem_map.mp ht
              exact BC.Ty.WellFormed.renameLifetimes σ (h.2.2.2.2.2.2 t hmem)
        | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
            simp only [Value.substLifetimes, Value.WellFormed,
              ] at h ⊢
            refine ⟨BC.LftLe.substLifetimesTight σ h.1,
              (CyclicCover.substLifetimes σ h.2.1).retarget
                (BC.LftSet.filterLe_image_subst_retarget σ), ?_, ?_, ?_,
              BC.Ty.WellFormed.renameLifetimes σ h.2.2.2.2.2.1,
              BC.Ty.WellFormed.renameLifetimes σ h.2.2.2.2.2.2.1, ?_⟩
            · simpa only [latestFuture_substLifetimes] using
                BC.Compat.substLifetimes σ h.2.2.1
            · simpa only [Finset.image_empty] using
                BC.Subtype.substLifetimes σ h.2.2.2.1
            · exact (subtypeSequence.substLifetimes σ h.2.2.2.2.1).retarget_alpha
                (BC.LftSet.filterLe_image_subst_retarget σ)
            · intro t ht
              obtain ⟨t, hmem, rfl⟩ := List.mem_map.mp ht
              exact BC.Ty.WellFormed.renameLifetimes σ (h.2.2.2.2.2.2.2 t hmem)
        | lit =>
            simp only [Value.substLifetimes, Value.WellFormed]
        | fnPtr f τs τ_fn τ_fn_0 =>
            exact Value.WellFormed.fnPtr_substLifetimes hD σ hcompat h hval
        | var name inner =>
            obtain ⟨τ, hlookup, hwfInner, htype, hfrozen, hwfτ, hforget, hcopy⟩ := h
            have hfrozenSub :=
              Value.Frozen.substLifetimes hfixes hfrozen
            simp only [Value.substLifetimes]
            have hwfInner' :=
              ih inner Α _ (by
                have hbound :
                    sizeOf inner + 1 ≤
                      sizeOf (Value.var name inner) := by
                  simp only [Value.var.sizeOf_spec]
                  omega
                omega) hval hwfInner
            have htypeSub :=
              HasType.substLifetimes σ htype
            have htype' :
                HasType D Δ (BC.LftCtx.substLifetimesTight σ Γ)
                  (Α.image (Option.map σ)) (inner.substLifetimes σ) τ :=
              BC.Subtype.trans htypeSub
                (BC.Ty.AllFrozen.substEquiv hD hfixes
                  (htyFrozen hlookup) hwfτ).1.of_empty_alpha
            have hfrozen' :
                (inner.substLifetimes σ).Frozen
                  (BC.LftCtx.substLifetimesTight σ Γ) :=
              hfrozenSub.mono (fun _ hα =>
                hcompat.mem_frozen hfixes hfrozenLive hα)
            refine ⟨τ, hlookup, hwfInner', htype', hfrozen', hwfτ,
              fun hconstraint => ?_, hcopy⟩
            have hf :=
              Forgettable.substLifetimes σ (hforget hconstraint)
            simpa only [Finset.image_empty] using hf
        | tuple vs =>
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            have listKey : ∀ vs : List Value, Values.AllValidLifetimes Γ vs →
                Values.WellFormed D Δ Γ Α vs allowDead →
                sizeOf (Value.tuple vs) < n + 1 →
                Values.WellFormed D Δ (BC.LftCtx.substLifetimesTight σ Γ)
                  (Α.image (Option.map σ))
                  (vs.map (Value.substLifetimes σ)) allowDead := by
              intro vs
              induction vs with
              | nil =>
                  intro _ hwf hsize
                  trivial
              | cons v vs ihTail =>
                  intro hv hwf hsize
                  exact ⟨ih v Α _ (by simp at hsize; omega) hv.1 hwf.1,
                    ihTail hv.2 hwf.2 (by simp at hsize ⊢; omega)⟩
            exact listKey vs hval h hsize
        | mutLoan vis ℓ α₀ α τ_f τs =>
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            refine ⟨BC.LftLe.substLifetimesTight σ h.1,
              fun hhidden =>
                BC.LftDead.substLifetimesTight σ (h.2.1 hhidden),
              subtypeSequence.substLifetimes σ h.2.2.1,
              BC.Ty.WellFormed.renameLifetimes σ h.2.2.2.1, ?_⟩
            intro υ hυ
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ
            exact BC.Ty.WellFormed.renameLifetimes σ (h.2.2.2.2 w hw)
        | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
            simp only [Value.substLifetimes, Value.WellFormed,
              ] at h ⊢
            have hinner := (ih v _ _ (by simp_all; omega) hval.2.2.2.2 h.2.2.2.1).change_alpha
              (BC.LftSet.filterLe_image_subst_retarget σ)
            exact ⟨BC.LftLe.substLifetimesTight σ h.1,
              CompatType.substLifetimes σ h.2.1,
              by simpa only [Finset.image_empty] using
                BC.Subtype.substLifetimes σ h.2.2.1,
              hinner,
              BC.Ty.WellFormed.renameLifetimes σ h.2.2.2.2⟩
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
            cases ov with
            | none =>
                simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
                exact ⟨BC.Compat.substLifetimes σ h.1,
                  BC.LftDead.substLifetimesTight σ h.2.1,
                  BC.Ty.WellFormed.renameLifetimes σ h.2.2.1,
                  BC.Ty.WellFormed.renameLifetimes σ h.2.2.2.1,
                  by simpa only [Finset.image_empty] using
                    BC.Subtype.substLifetimes σ h.2.2.2.2.1,
                  BC.SharedSubtype.substLifetimes σ h.2.2.2.2.2.1,
                  BC.Ty.WellFormed.renameLifetimes σ h.2.2.2.2.2.2.1, trivial⟩
            | some w =>
                simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
                exact ⟨BC.Compat.substLifetimes σ h.1,
                  BC.LftDead.substLifetimesTight σ h.2.1,
                  BC.Ty.WellFormed.renameLifetimes σ h.2.2.1,
                  BC.Ty.WellFormed.renameLifetimes σ h.2.2.2.1,
                  by simpa only [Finset.image_empty] using
                    BC.Subtype.substLifetimes σ h.2.2.2.2.1,
                  BC.SharedSubtype.substLifetimes σ h.2.2.2.2.2.1,
                  BC.Ty.WellFormed.renameLifetimes σ h.2.2.2.2.2.2.1,
                  Forgettable.substLifetimes σ h.2.2.2.2.2.2.2.1,
                  by simpa [BC.Ty.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                    BC.LftVar.map_rename_ofOpt] using
                    CompatType.substLifetimes σ h.2.2.2.2.2.2.2.2.1,
                  ih w Α _ (by simp_all; omega) hval.2.2.2.2.2 h.2.2.2.2.2.2.2.2.2⟩
        | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
            simp only [Value.substLifetimes, Value.WellFormed,
              ] at h ⊢
            refine ⟨fun hhidden =>
                BC.LftDead.substLifetimesTight σ (h.1 hhidden),
              CyclicCover.substLifetimes σ h.2.1,
              subtypeSequence.substLifetimes σ h.2.2.1,
              BC.Ty.WellFormed.renameLifetimes σ h.2.2.2.1, ?_⟩
            intro υ hυ
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ
            exact BC.Ty.WellFormed.renameLifetimes σ (h.2.2.2.2 w hw)
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
            simp only [Value.substLifetimes, Value.WellFormed,
              ] at h ⊢
            have hty := HasType.substLifetimes σ h.2.2.1
            have hinner := ih v Α_c _ (by simp_all; omega) hval.2.2.2.2.2.2 h.2.2.2.1
            simp only [Finset.image_empty] at hty
            exact ⟨BC.Compat.substLifetimes σ h.1,
              BC.LftDead.substLifetimesTight σ h.2.1,
              hty,
              hinner,
              BC.Ty.WellFormed.renameLifetimes σ h.2.2.2.2.1,
              BC.Ty.WellFormed.renameLifetimes σ h.2.2.2.2.2.1,
              by simpa only [Finset.image_empty] using
                BC.Subtype.substLifetimes σ h.2.2.2.2.2.2.1,
              BC.SharedSubtype.substLifetimes σ h.2.2.2.2.2.2.2.1,
              BC.Ty.WellFormed.renameLifetimes σ h.2.2.2.2.2.2.2.2⟩
        | virtualMutLoan α₀ α v τ_f τs =>
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            have hty :=
              HasType.substLifetimes σ h.2.2.1
            rw [BC.LftCtx.substLifetimesTight_kill σ] at hty
            have hforgetInner :=
              Forgettable.substLifetimes σ h.2.2.2.2.1
            simp only [Finset.image_empty] at hforgetInner
            refine ⟨ih v Α _ (by simp_all; omega) hval.2.2.1 h.1,
              BC.LftLe.substLifetimesTight σ h.2.1,
              hty,
              subtypeSequence.substLifetimes σ
                h.2.2.2.1,
              hforgetInner,
              BC.Ty.WellFormed.renameLifetimes σ h.2.2.2.2.2.1, ?_⟩
            intro υ hυ
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ
            exact BC.Ty.WellFormed.renameLifetimes σ
              (h.2.2.2.2.2.2 w hw)
        | fakeMutLoan α v =>
            simp only [Value.substLifetimes]
            exact ih v Α _ (by simp_all; omega) hval.2 h
        | shrLoan vis ℓ α v =>
            /- The hidden-loan justification travels with the index; the payload
               index grows by the loan's lifetime exactly when it is visible. -/
            simp only [Value.substLifetimes, Value.WellFormed,
              ] at h ⊢
            have hinner := ih v (if vis then insert α Α else Α) allowDead
              (by simp_all; omega) hval.2 h.2
            refine ⟨fun hhidden => ?_, ?_⟩
            · rcases h.1 hhidden with ⟨had, hdead⟩ | ⟨γ, hγ, hle, hnd⟩
              · exact Or.inl ⟨had, BC.LftDead.substLifetimesTight σ hdead⟩
              · exact Or.inr ⟨γ.map σ,
                  Finset.mem_image_of_mem (Option.map σ) hγ,
                  BC.LftLe.substLifetimesTight σ hle,
                  fun hd =>
                    hnd (BC.LftDead.substLifetimesTight_inv hcompat hd)⟩
            · cases vis with
              | false => simpa using hinner
              | true => simpa [Finset.image_insert] using hinner
        | shrBorrow ℓ α₀ τ₀ α τ =>
            simp only [Value.substLifetimes, Value.WellFormed,
              ] at h ⊢
            exact ⟨BC.LftLe.substLifetimesTight σ h.1,
              BC.SharedSubtype.substLifetimes σ h.2.1,
              BC.Ty.WellFormed.renameLifetimes σ h.2.2.1,
              BC.Ty.WellFormed.renameLifetimes σ h.2.2.2⟩
        | deadShrBorrow α τ₀ τ ov =>
            cases ov with
            | none =>
                simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
                exact ⟨BC.LftDead.substLifetimesTight σ h.1,
                  BC.Ty.WellFormed.renameLifetimes σ h.2.1,
                  BC.SharedSubtype.substLifetimes σ h.2.2.1,
                  BC.Ty.WellFormed.renameLifetimes σ h.2.2.2.1, trivial⟩
            | some w =>
                simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
                exact ⟨BC.LftDead.substLifetimesTight σ h.1,
                  BC.Ty.WellFormed.renameLifetimes σ h.2.1,
                  BC.SharedSubtype.substLifetimes σ h.2.2.1,
                  BC.Ty.WellFormed.renameLifetimes σ h.2.2.2.1,
                  Forgettable.substLifetimes σ h.2.2.2.2.1,
                  by simpa [BC.Ty.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                    BC.LftVar.map_rename_ofOpt] using
                    CompatType.substLifetimes σ h.2.2.2.2.2.1,
                  ih w Α _ (by simp_all; omega) hval.2.2.2 h.2.2.2.2.2.2⟩
        | box v =>
            simp only [Value.substLifetimes]
            exact ih v Α _ (by simp_all; omega) hval h
        | bot inner τ =>
            cases inner with
            | none =>
                simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
                exact BC.Ty.WellFormed.renameLifetimes σ h
            | some v =>
                simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
                exact ⟨Forgettable.substLifetimes σ h.1,
                  CompatType.substLifetimes σ h.2.1,
                  ih v Α _ (by simp_all; omega) hval h.2.2.1,
                  BC.Ty.WellFormed.renameLifetimes σ h.2.2.2⟩
        | adt T nn cns αs τs vs =>
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            obtain ⟨⟨T_d, hd, hshape, hlenα, hlenτ, hnlt, hf⟩,
              hvals⟩ := h
            have hvalues : ∀ vs : List Value, Values.AllValidLifetimes Γ vs →
                Values.WellFormed D Δ Γ Α vs allowDead → sizeOf vs < n →
                Values.WellFormed D Δ (BC.LftCtx.substLifetimesTight σ Γ)
                  (Α.image (Option.map σ))
                  (vs.map (Value.substLifetimes σ)) allowDead := by
              intro vs
              induction vs with
              | nil => intro _ _ _; trivial
              | cons w ws ihTail =>
                  intro hv hall hsizeList
                  exact ⟨ih w Α _ (by simp at hsizeList; omega) hv.1 hall.1,
                    ihTail hv.2 hall.2 (by simp at hsizeList ⊢; omega)⟩
            have hvalVs : Values.AllValidLifetimes Γ vs := by
              cases αs with
              | none => exact hval
              | some _ => exact hval.2.2
            have hlfts :
                (αs.map (List.map (Option.map σ))).getD (List.replicate T_d.lifetimes.length none) =
                (αs.getD (List.replicate T_d.lifetimes.length none)).map (Option.map σ) := by
              cases αs with
              | none => simp
              | some lfts => rfl
            refine ⟨⟨T_d, hd, by simpa only [Option.map_eq_none_iff] using hshape,
              ?_, by simpa using hlenτ, hnlt, ?_⟩,
              hvalues vs hvalVs hvals.1 (by simp at hsize ⊢; omega),
              ?_⟩
            · intro lfts he
              cases αs with
              | none => simp at he
              | some sourceLfts =>
                  have he' := Option.some.inj he
                  subst lfts
                  simpa only [List.length_map] using hlenα sourceLfts rfl
            · intro τf₂ hτf₂
              have hcomm := BC.TypeDecl.fieldTypes_substLifetimes
                (T_d := T_d) (n := nn)
                (αs := αs.getD (List.replicate T_d.lifetimes.length none)) (τs := τs)
                (σ := σ) rfl
              obtain ⟨hlenvs, hcompat, htyped⟩ :=
                hf (T_d.fieldTypes nn (αs.getD (List.replicate T_d.lifetimes.length none)) τs) rfl
              subst hτf₂
              rw [hlfts, hcomm]
              refine ⟨by simpa using hlenvs, ?_, ?_⟩
              · intro k hk hk'
                have hck := CompatType.substLifetimes σ
                  (hcompat k (by simpa using hk) (by simpa using hk'))
                simpa only [List.getElem_map] using hck
              · intro hcns k hk hk'
                have htk := HasType.substLifetimes σ
                  (htyped hcns k (by simpa using hk) (by simpa using hk'))
                simpa only [List.getElem_map] using htk
            · intro τ hτ
              obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
              exact BC.Ty.WellFormed.renameLifetimes σ (hvals.2 τ₀ hτ₀)
        | variants T nn τs vs V =>
            rw [Value.substLifetimes_variants]
            simp only [Value.WellFormed] at h ⊢
            obtain ⟨hVn, ⟨T_d, hd, hnlt, hbc, hf⟩, hvals⟩ := h
            have hcomm := BC.TypeDecl.fieldTypes_substLifetimes
              (T_d := T_d) (n := nn) (αs := T_d.emptyLftArgs) (τs := τs) (σ := σ) rfl
            have hemp : T_d.emptyLftArgs.map (Option.map σ) = T_d.emptyLftArgs := by
              simp [BC.TypeDecl.emptyLftArgs]
            rw [hemp] at hcomm
            have hvalues : ∀ vs : List Value, Values.AllValidLifetimes Γ vs →
                Values.WellFormed D Δ Γ Α vs allowDead → sizeOf vs < n →
                Values.WellFormed D Δ (BC.LftCtx.substLifetimesTight σ Γ)
                  (Α.image (Option.map σ))
                  (vs.map (Value.substLifetimes σ)) allowDead := by
              intro vs
              induction vs with
              | nil => intro _ _ _; trivial
              | cons w ws ihTail =>
                  intro hv hall hsizeList
                  exact ⟨ih w Α _ (by simp at hsizeList; omega) hv.1 hall.1,
                    ihTail hv.2 hall.2 (by simp at hsizeList ⊢; omega)⟩
            refine ⟨?_, ⟨T_d, hd, hnlt, ?_, ?_⟩,
              hvalues vs hval.1 hvals (by simp at hsize ⊢; omega)⟩
            · rw [BC.Variants.lookup_map_optMap_eq_none]
              exact hVn
            · rw [hcomm]
              simpa only [BC.Ty.substLifetimes_variants, List.map_set, Option.map_some] using
                BC.Ty.WellFormed.renameLifetimes σ hbc
            · intro τf₂ hτf₂
              obtain ⟨hlenvs, hcompat⟩ := hf _ rfl
              subst hτf₂
              rw [hcomm]
              refine ⟨by simpa using hlenvs, fun k hk hk' => ?_⟩
              simpa only [List.getElem_map] using CompatType.substLifetimes σ
                (hcompat k (by simpa using hk) (by simpa using hk'))
  exact key (sizeOf v + 1) v Α allowDead (Nat.lt_succ_self _) hval h

/-- Renaming the lifetimes of the arguments of `T_d` renames the instantiated
    declared field types. -/
private theorem BC.Ty.subst_substParams_substLifetimes {T_d : BC.TypeDecl} {n k : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {σ : Lifetime → Lifetime}
    (hk : k < (T_d.ctor n).fields.length) :
    BC.Ty.subst (T_d.substParams (αs.map (Option.map σ)) (τs.map (BC.Ty.substLifetimes σ)))
        (T_d.ctor n).fields[k].type =
      (BC.Ty.subst (T_d.substParams αs τs) (T_d.ctor n).fields[k].type).substLifetimes σ := by
  have h := congrArg (·[k]?)
    (BC.TypeDecl.fieldTypes_substLifetimes (T_d := T_d) (n := n) (αs := αs) (τs := τs)
      (σ := σ) rfl)
  simpa [BC.TypeDecl.fieldTypes, BC.Constructor.types, hk] using h

private theorem SharedSubtypeVT.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {v : Value} {τ : BC.Ty}
    [hcompat : LftSubstCompat σ Γ]
    (h : SharedSubtypeVT D Δ Γ v τ) :
    SharedSubtypeVT D Δ (BC.LftCtx.substLifetimesTight σ Γ)
      (v.substLifetimes σ) (τ.substLifetimes σ) := by
  induction h generalizing hcompat with
  | symbolicElim hv ht hs ih =>
      subst hv; subst ht
      simp only [Value.substLifetimes, BC.Ty.substLifetimes] at ih ⊢
      exact .symbolicElim rfl rfl ih
  | symbolicSubtype hv ht hs ih =>
      subst hv; subst ht
      simp only [Value.substLifetimes, BC.Ty.substLifetimes] at ih ⊢
      exact .symbolicSubtype rfl rfl ih
  | ifThenElseTrue hv ht hc hi ih =>
      subst hv; subst ht
      simp only [Value.substLifetimes, BC.Ty.substLifetimes]
      exact .ifThenElseTrue rfl rfl ih (BC.SharedSubtype.substLifetimes σ hi)
  | ifThenElseFalse hv ht hi hc ih =>
      subst hv; subst ht
      simp only [Value.substLifetimes, BC.Ty.substLifetimes]
      exact .ifThenElseFalse rfl rfl (BC.SharedSubtype.substLifetimes σ hi) ih
  | resLoan hv ha hb hp hc hm hs ih =>
      subst hv
      simp only [Value.substLifetimes]
      have hs' := BC.SharedSubtype.substLifetimes σ hs
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename] at hs'
      exact .resLoan rfl (BC.LftLe.substLifetimesTight σ ha)
        (BC.LftLe.substLifetimesTight σ hb) (BC.Compat.substLifetimes σ hp)
        ih (List.mem_map.mpr ⟨_, hm, rfl⟩) hs'
  | resBorrow hv ha hb hm hf hs =>
      subst hv
      simp only [Value.substLifetimes]
      have hs' := BC.SharedSubtype.substLifetimes σ hs
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename] at hs'
      exact .resBorrow rfl (BC.LftLe.substLifetimesTight σ ha)
        (BC.LftLe.substLifetimesTight σ hb) (List.mem_map.mpr ⟨_, hm, rfl⟩)
        (BC.SharedSubtype.substLifetimes σ hf) hs'
  | cyclicResLoan hv hb hm hs =>
      subst hv
      simp only [Value.substLifetimes]
      have hs' := BC.SharedSubtype.substLifetimes σ hs
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename] at hs'
      exact .cyclicResLoan rfl (BC.LftLe.substLifetimesTight σ hb)
        (List.mem_map.mpr ⟨_, hm, rfl⟩) hs'
  | cyclicResBorrow hv ht hb hm hf hc =>
      subst hv; subst ht
      simp only [Value.substLifetimes, BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .cyclicResBorrow rfl rfl (BC.LftLe.substLifetimesTight σ hb)
        (List.mem_map.mpr ⟨_, hm, rfl⟩) (BC.SharedSubtype.substLifetimes σ hf)
        (BC.SharedSubtype.substLifetimes σ hc)
  | activatedResLoan hv ht hd hp hc hi ih =>
      subst hv; subst ht
      simp only [Value.substLifetimes, BC.Ty.substLifetimes, ← bindFree_map_rename]
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename] at ih
      exact .activatedResLoan rfl rfl (BC.LftDead.substLifetimesTight σ hd)
        (BC.Compat.substLifetimes σ hp) (BC.SharedSubtype.substLifetimes σ hc) ih
  | activatedResBorrow hv ht hi ih =>
      subst hv; subst ht
      simp only [Value.substLifetimes, BC.Ty.substLifetimes, ← bindFree_map_rename]
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename] at ih
      exact .activatedResBorrow rfl rfl ih
  | activatedResLoanSkip hv hi ih =>
      subst hv
      simp only [Value.substLifetimes]
      exact .activatedResLoanSkip rfl ih
  | activatedResBorrowSkip hv hi ih =>
      subst hv
      simp only [Value.substLifetimes]
      exact .activatedResBorrowSkip rfl ih
  | resLoanDeadRight ht hd hp hf hi ih =>
      subst ht
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename]
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename] at ih
      exact .resLoanDeadRight rfl (BC.LftDead.substLifetimesTight σ hd)
        (BC.Compat.substLifetimes σ hp) (BC.Compat.substLifetimes σ hf) ih
  | resBorrowRight ht hi ih =>
      subst ht
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename]
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename] at ih
      exact .resBorrowRight rfl ih
  | lit hv hτ hs =>
      subst_vars
      simp only [Value.substLifetimes, BC.Ty.substLifetimes]
      exact .lit rfl rfl (by simpa only [BC.Ty.substLifetimes] using
        BC.SharedSubtype.substLifetimes σ hs)
  | fnPtr hv hτ hs =>
      subst_vars
      simp only [Value.substLifetimes]
      have hs' := BC.SharedSubtype.substLifetimes (Δ := Δ) σ hs
      exact .fnPtr rfl (by simp only [BC.Ty.substLifetimes]; exact rfl) hs'
  | var hv hτ hcontains =>
      subst_vars
      simp only [Value.substLifetimes, BC.Ty.substLifetimes]
      exact .var rfl rfl hcontains
  | tuple hv hτ hlen hcomponents ih =>
      subst_vars
      simp only [Value.substLifetimes, BC.Ty.substLifetimes]
      exact .tuple rfl rfl (by simpa) (fun i hi => by
        have hcomponent := ih i (by simpa using hi)
        simpa only [List.getElem_map] using hcomponent)
  | mutBorrow hv hτ hle hc _ ih =>
      subst_vars
      simp only [Value.substLifetimes, BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .mutBorrow rfl rfl
        (BC.LftLe.substLifetimesTight σ hle)
        (BC.SharedSubtype.substLifetimes σ hc) ih
  | deadMutBorrow hv hτ hle hp hc =>
      subst_vars
      rename_i ov
      cases ov with
      | none =>
          simp only [Value.substLifetimes, BC.Ty.substLifetimes, ← bindFree_map_rename]
          exact .deadMutBorrow rfl rfl
            (BC.LftLe.substLifetimesTight σ hle)
            (BC.SharedSubtype.substLifetimes σ hp)
            (BC.SharedSubtype.substLifetimes σ hc)
      | some w =>
          simp only [Value.substLifetimes, BC.Ty.substLifetimes, ← bindFree_map_rename]
          exact .deadMutBorrow rfl rfl
            (BC.LftLe.substLifetimesTight σ hle)
            (BC.SharedSubtype.substLifetimes σ hp)
            (BC.SharedSubtype.substLifetimes σ hc)
  | shrBorrow hv hτ hle hshared =>
      subst_vars
      simp only [Value.substLifetimes, BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .shrBorrow rfl rfl
        (BC.LftLe.substLifetimesTight σ hle)
        (BC.SharedSubtype.substLifetimes σ hshared)
  | deadShrBorrow hv hτ hle hshared =>
      subst_vars
      rename_i ov
      cases ov with
      | none =>
          simp only [Value.substLifetimes, BC.Ty.substLifetimes, ← bindFree_map_rename]
          exact .deadShrBorrow rfl rfl
            (BC.LftLe.substLifetimesTight σ hle)
            (BC.SharedSubtype.substLifetimes σ hshared)
      | some w =>
          simp only [Value.substLifetimes, BC.Ty.substLifetimes, ← bindFree_map_rename]
          exact .deadShrBorrow rfl rfl
            (BC.LftLe.substLifetimesTight σ hle)
            (BC.SharedSubtype.substLifetimes σ hshared)
  | mutLoan hv hle hmem hshared =>
      subst_vars
      have hshared' :=
        BC.SharedSubtype.substLifetimes σ hshared
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename] at hshared'
      simp only [Value.substLifetimes]
      exact .mutLoan rfl
        (BC.LftLe.substLifetimesTight σ hle)
        (List.mem_map.mpr ⟨_, hmem, rfl⟩)
        hshared'
  | virtualMutLoan hv hle hmem hshared =>
      subst_vars
      have hshared' :=
        BC.SharedSubtype.substLifetimes σ hshared
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename] at hshared'
      simp only [Value.substLifetimes]
      exact .virtualMutLoan rfl
        (BC.LftLe.substLifetimesTight σ hle)
        (List.mem_map.mpr ⟨_, hmem, rfl⟩)
        hshared'
  | cyclicMutLoan hv hmem hshared =>
      subst_vars
      have hshared' :=
        BC.SharedSubtype.substLifetimes σ hshared
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename] at hshared'
      simp only [Value.substLifetimes]
      exact .cyclicMutLoan rfl
        (List.mem_map.mpr ⟨_, hmem, rfl⟩)
        hshared'
  | cyclicMutBorrow hv hτ hge hp hc =>
      subst_vars
      simp only [Value.substLifetimes, BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .cyclicMutBorrow rfl rfl
        (BC.LftLe.substLifetimesTight σ hge)
        (BC.SharedSubtype.substLifetimes σ hp)
        (BC.SharedSubtype.substLifetimes σ hc)
  | fakeMutLoan hv hτ hle _ ih =>
      subst_vars
      simp only [Value.substLifetimes, BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .fakeMutLoan rfl rfl
        (BC.LftLe.substLifetimesTight σ hle) ih
  | virtualMutLoanSkip hv _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .virtualMutLoanSkip rfl ih
  | fakeMutLoanSkip hv _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .fakeMutLoanSkip rfl ih
  | shrLoan hv hτ _ ih =>
      subst_vars
      simp only [Value.substLifetimes, BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .shrLoan rfl rfl ih
  | box hv hτ _ ih =>
      subst_vars
      simp only [Value.substLifetimes, BC.Ty.substLifetimes]
      exact .box rfl rfl ih
  | botBot hv hτ hc =>
      subst_vars
      rename_i v_inner τ₀ τ_b
      cases v_inner with
      | none =>
          simp only [Value.substLifetimes, BC.Ty.substLifetimes]
          exact .botBot rfl rfl (BC.Compat.substLifetimes σ hc)
      | some w =>
          simp only [Value.substLifetimes, BC.Ty.substLifetimes]
          exact .botBot rfl rfl (BC.Compat.substLifetimes σ hc)
  | botEnter hv _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .botEnter rfl ih
  | bot hτ hc =>
      subst_vars
      simp only [BC.Ty.substLifetimes]
      exact .bot rfl (CompatType.substLifetimes σ hc)
  | deadMutBorrowEnter hv _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .deadMutBorrowEnter rfl ih
  | deadShrBorrowEnter hv _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .deadShrBorrowEnter rfl ih
  | mutBorrowDeadRight hτ hd hc =>
      subst_vars
      have hc' := CompatType.substLifetimes σ hc
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename] at hc' ⊢
      exact .mutBorrowDeadRight rfl (BC.LftDead.substLifetimesTight σ hd) hc'
  | shrBorrowDeadRight hτ hd hc =>
      subst_vars
      have hc' := CompatType.substLifetimes σ hc
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename] at hc' ⊢
      exact .shrBorrowDeadRight rfl (BC.LftDead.substLifetimesTight σ hd) hc'
  | shrLoanLeft hv _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .shrLoanLeft rfl ih
  | mutLoanRight hτ _ ih =>
      subst_vars
      have ih := ih (hcompat := inferInstance)
      rw [BC.LftCtx.substLifetimesTight_kill σ] at ih
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .mutLoanRight rfl ih
  | shrLoanRight hτ _ ih =>
      subst_vars
      simp only [BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .shrLoanRight rfl ih
  | adt hv hτ hd hα hlenτ hargs hm hfield hlen _ ih =>
      subst hv
      subst hτ
      subst hfield
      simp only [Value.substLifetimes, BC.Ty.substLifetimes, map_rename_map_ofOpt]
      /- `SharedSubtype-Adt`'s header premise is a context-free `BC.Compat`,
         and substituting the lifetimes of the target arguments substitutes them
         in the declared field types (`subst_substParams_substLifetimes`). -/
      refine .adt rfl rfl hd (by simpa using hα) (by simpa using hlenτ)
        (fun j hj => ?_)
        hm rfl
        (by simpa using hlen) (fun k hk => ?_)
      · simpa only [List.getElem_map] using
          BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hf := ih k (by simpa using hk)
        rw [BC.Ty.subst_substParams_substLifetimes]
        simpa only [List.getElem_map] using hf
  | cons hv hτ hlenτ hargs hlen _ ih =>
      subst_vars
      simp only [Value.substLifetimes, BC.Ty.substLifetimes]
      refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_)
        (by simpa) (fun k hk => ?_)
      · simpa only [List.getElem_map] using
          BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hf := ih k (by simpa using hk)
        simpa only [List.getElem_map] using hf
  | variants hv hτ hd hlenτ hargs hV' hlk hlen _ hσd hlenm hcm ih =>
      subst hv hτ hσd
      rw [Value.substLifetimes_variants, BC.Ty.substLifetimes_variants]
      refine .variants rfl rfl hd (by simpa using hlenτ) (fun j hj => ?_) (by simpa using hV')
        (by rw [BC.Variants.lookup_map_optMap, hlk]; rfl) (by simpa using hlen) (fun k hk => ?_)
        rfl (fun m μs' h => ?_) (fun m μs' h l hl hl' => ?_)
      · simpa only [List.getElem_map] using
          BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hf := ih k (by simpa using hk)
        simpa only [List.getElem_map] using hf
      · obtain ⟨hm, h'⟩ := h
        obtain ⟨μs₀, h₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp h'
        simpa using hlenm m μs₀ ⟨hm, h₀⟩
      · obtain ⟨hm, h'⟩ := h
        obtain ⟨μs₀, h₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp h'
        rw [BC.TypeDecl.subst_field_substLifetimes_empty hl']
        simpa only [List.getElem_map] using
          BC.Compat.substLifetimes σ (hcm m μs₀ ⟨hm, h₀⟩ l (by simpa using hl) hl')
  | consVariants hv hτ hd hlenτ hargs hV' hlk hlen _ hσd hlenm hcm ih =>
      subst hv hτ hσd
      rw [BC.Ty.substLifetimes_variants]
      simp only [Value.substLifetimes]
      refine .consVariants rfl rfl hd (by simpa using hlenτ) (fun j hj => ?_) (by simpa using hV')
        (by rw [BC.Variants.lookup_map_optMap, hlk]; rfl) (by simpa using hlen) (fun k hk => ?_)
        rfl (fun m μs' h => ?_) (fun m μs' h l hl hl' => ?_)
      · simpa only [List.getElem_map] using
          BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hf := ih k (by simpa using hk)
        simpa only [List.getElem_map] using hf
      · obtain ⟨hm, h'⟩ := h
        obtain ⟨μs₀, h₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp h'
        simpa using hlenm m μs₀ ⟨hm, h₀⟩
      · obtain ⟨hm, h'⟩ := h
        obtain ⟨μs₀, h₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp h'
        rw [BC.TypeDecl.subst_field_substLifetimes_empty hl']
        simpa only [List.getElem_map] using
          BC.Compat.substLifetimes σ (hcm m μs₀ ⟨hm, h₀⟩ l (by simpa using hl) hl')
  | variantsAdt hv hτ hd hα hlenτ hargs hm hσd hlen _ ih =>
      subst hv hτ hσd
      rw [Value.substLifetimes_variants]
      simp only [BC.Ty.substLifetimes, map_rename_map_ofOpt]
      refine .variantsAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ)
        (fun j hj => ?_) hm rfl (by simpa using hlen) (fun k hk => ?_)
      · simpa only [List.getElem_map] using
          BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hf := ih k (by simpa using hk)
        rw [BC.Ty.subst_substParams_substLifetimes]
        simpa only [List.getElem_map] using hf
  | variantsCons hv hτ hlenτ hargs hlen _ ih =>
      subst hv hτ
      rw [Value.substLifetimes_variants]
      simp only [BC.Ty.substLifetimes]
      refine .variantsCons rfl rfl (by simpa using hlenτ) (fun j hj => ?_)
        (by simpa) (fun k hk => ?_)
      · simpa only [List.getElem_map] using
          BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hf := ih k (by simpa using hk)
        simpa only [List.getElem_map] using hf

private theorem Read.substLifetimes
    (σ : Lifetime → Lifetime) {v v' : Value}
    {P : PathElems} (h : Read v P v') :
    Read (v.substLifetimes σ) P (v'.substLifetimes σ) := by
  induction h with
  | ifThenElse hv hp hi ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .ifThenElse rfl rfl ih
  | resLoan hv hP hi ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .resLoan rfl rfl ih
  | cyclicResLoan hv hP hi ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .cyclicResLoan rfl rfl ih
  | activatedResLoan hv hP hi ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .activatedResLoan rfl rfl ih
  | activatedResBorrow hv hP hi ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .activatedResBorrow rfl rfl ih
  | base hP hv =>
      subst_vars
      exact .base rfl rfl
  | var hv hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .var rfl rfl ih
  | derefBox hv hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .derefBox rfl rfl ih
  | derefMutBorrow hv hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .derefMutBorrow rfl rfl ih
  | cyclicMutBorrow hv hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .cyclicMutBorrow rfl rfl ih
  | virtualMutLoan hv hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .virtualMutLoan rfl rfl ih
  | fakeMutLoan hv hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .fakeMutLoan rfl rfl ih
  | bot hv hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .bot rfl rfl ih
  | deadMutBorrow hv hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .deadMutBorrow rfl rfl ih
  | deadShrBorrow hv hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .deadShrBorrow rfl rfl ih
  | shrLoan hv hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .shrLoan rfl rfl ih
  | fieldTuple hv hlookup hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .fieldTuple rfl (by
        simp [List.getElem?_map, hlookup]) rfl ih
  | fieldAdt hv hlookup hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .fieldAdt rfl (by
        simp [List.getElem?_map, hlookup]) rfl ih
  | fieldVariants hv hlookup hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .fieldVariants rfl (by
        simp [List.getElem?_map, hlookup]) rfl ih

private theorem Env.lookup_substLifetimes
    (σ : Lifetime → Lifetime) (Ω : Env) (i : Nat) :
    (Ω.substLifetimes σ).lookup i =
      (Ω.lookup i).map (Value.substLifetimes σ) := by
  unfold Env.lookup
  rw [Env.bindings_substLifetimes]
  simp [List.getElem?_map, Function.comp_def]

private theorem EnvRead.substLifetimes
    (σ : Lifetime → Lifetime) {Ω : Env}
    {π : Path} {v : Value} (h : EnvRead Ω π v) :
    EnvRead (Ω.substLifetimes σ) π (v.substLifetimes σ) := by
  cases h with
  | base hlook hread =>
      exact .base (by
        rw [Env.lookup_substLifetimes, hlook]
        rfl) (Read.substLifetimes σ hread)

/-! ### Inverting a read along a lifetime substitution

`Reorg-SubstLifetimes` used to invert a read by applying the inverse renaming to
the whole environment. A *collapsing* `σ` has no inverse, so the inversion is
done structurally instead: substitution never changes a value's constructor, so
it commutes with the single projection step `Read` performs at a time, and a
read in `Ω.substLifetimes σ` is exactly the `σ`-image of a read in `Ω`. -/

/-- One projection step of `Read`, as a function. `Read` is a chain of these. -/
private def stepValue (v : Value) (p : PathElem) : Option Value :=
  match v with
  | .lit .. => none
  | .fnPtr .. => none
  | .var _ inner => match p with | .var => some inner | _ => none
  | .tuple vs => match p with | .field i => vs[i]? | _ => none
  | .mutLoan _ _ _ _ _ _ => none
  | .mutBorrow _ _ _ _ _ v_c => match p with | .deref => some v_c | _ => none
  | .deadMutBorrow _ _ _ _ _ none => none
  | .deadMutBorrow _ _ _ _ _ (some v_i) => match p with | .bot => some v_i | _ => none
  | .cyclicMutLoan _ _ _ _ _ _ => none
  | .cyclicMutBorrow _ _ _ _ _ _ _ v_c =>
      match p with | .cycle => some v_c | _ => none
  | .virtualMutLoan _ _ v_i _ _ =>
      match p with | .loan => some v_i | _ => none
  | .fakeMutLoan _ v_i => match p with | .loan => some v_i | _ => none
  | .shrLoan _ _ _ v_i => match p with | .loan => some v_i | _ => none
  | .shrBorrow _ _ _ _ _ => none
  | .deadShrBorrow _ _ _ none => none
  | .deadShrBorrow _ _ _ (some v_i) => match p with | .bot => some v_i | _ => none
  | .box v₀ => match p with | .deref => some v₀ | _ => none
  | .adt _ _ _ _ _ υs => match p with | .field f => υs[f]? | _ => none
  | .variants _ _ _ υs _ => match p with | .field f => υs[f]? | _ => none
  | .bot none _ => none
  | .bot (some v_i) _ => match p with | .bot => some v_i | _ => none
  | .resLoan _ _ _ _ _ c _ _ _ _ _ => match p with | .loan => some c | _ => none
  | .resBorrow .. => none
  | .activatedResLoan _ _ _ _ _ c => match p with | .loan => some c | _ => none
  | .activatedResBorrow _ _ _ _ c => match p with | .loan => some c | _ => none
  | .cyclicResLoan _ _ _ _ _ _ _ c => match p with | .loan => some c | _ => none
  | .cyclicResBorrow .. => none
  | .ifThenElse _ _ v _ _ => match p with | .ifThenElse => some v | _ => none

private theorem stepValue_eq_childAt (v : Value) (p : PathElem) :
    stepValue v p = v.childAt p := by
  cases v with
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
      cases p with
      | var | deref | loan | bot | cycle | field | ifThenElse => rfl
  | var | tuple | mutBorrow | cyclicMutBorrow | virtualMutLoan | fakeMutLoan
  | shrLoan | box | adt | variants | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
  | ifThenElse =>
      cases p with
      | var | deref | loan | bot | cycle | field | ifThenElse => rfl
  | deadMutBorrow _ _ _ _ _ opt | deadShrBorrow _ _ _ opt | bot opt t =>
      cases opt with
      | none =>
          cases p with
          | var | deref | loan | bot | cycle | field | ifThenElse => rfl
      | some v =>
          cases p with
          | var | deref | loan | bot | cycle | field | ifThenElse => rfl

private theorem stepValue_substLifetimes (σ : Lifetime → Lifetime)
    (v : Value) (p : PathElem) :
    stepValue (v.substLifetimes σ) p =
      (stepValue v p).map (Value.substLifetimes σ) := by
  cases v with
  | ifThenElse s b v τ_i_0 τ =>
      cases p with
      | var | deref | loan | bot | cycle | field | ifThenElse =>
          simp [Value.substLifetimes, stepValue]
  | resBorrow | cyclicResBorrow => simp [Value.substLifetimes, stepValue]
  | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan | fnPtr =>
      cases p with
      | deref => simp [Value.substLifetimes, stepValue]
      | loan => simp [Value.substLifetimes, stepValue]
      | bot => simp [Value.substLifetimes, stepValue]
      | var => simp [Value.substLifetimes, stepValue]
      | cycle => simp [Value.substLifetimes, stepValue]
      | field | ifThenElse => simp [Value.substLifetimes, stepValue]
  | lit => simp [Value.substLifetimes, stepValue]
  | var name inner =>
      cases p with
      | deref => simp [Value.substLifetimes, stepValue]
      | loan => simp [Value.substLifetimes, stepValue]
      | bot => simp [Value.substLifetimes, stepValue]
      | var => simp [Value.substLifetimes, stepValue]
      | cycle => simp [Value.substLifetimes, stepValue]
      | field | ifThenElse => simp [Value.substLifetimes, stepValue]
  | tuple vs =>
      cases p with
      | ifThenElse => simp [Value.substLifetimes, stepValue]
      | deref => simp [Value.substLifetimes, stepValue]
      | loan => simp [Value.substLifetimes, stepValue]
      | bot => simp [Value.substLifetimes, stepValue]
      | var => simp [Value.substLifetimes, stepValue]
      | cycle => simp [Value.substLifetimes, stepValue]
      | field i =>
          simp [Value.substLifetimes, stepValue, List.getElem?_map]
  | mutLoan => simp [Value.substLifetimes, stepValue]
  | mutBorrow ℓ α₀ α τ_p_0 τ_p v_c =>
      cases p with
      | deref => simp [Value.substLifetimes, stepValue]
      | loan => simp [Value.substLifetimes, stepValue]
      | bot => simp [Value.substLifetimes, stepValue]
      | var => simp [Value.substLifetimes, stepValue]
      | cycle => simp [Value.substLifetimes, stepValue]
      | field | ifThenElse => simp [Value.substLifetimes, stepValue]
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c inner =>
      cases inner with
      | none => simp [Value.substLifetimes, stepValue]
      | some v_i =>
          cases p with
          | deref => simp [Value.substLifetimes, stepValue]
          | loan => simp [Value.substLifetimes, stepValue]
          | bot => simp [Value.substLifetimes, stepValue]
          | var => simp [Value.substLifetimes, stepValue]
          | cycle => simp [Value.substLifetimes, stepValue]
          | field | ifThenElse => simp [Value.substLifetimes, stepValue]
  | cyclicMutLoan => simp [Value.substLifetimes, stepValue]
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c =>
      cases p with
      | deref => simp [Value.substLifetimes, stepValue]
      | loan => simp [Value.substLifetimes, stepValue]
      | bot => simp [Value.substLifetimes, stepValue]
      | var => simp [Value.substLifetimes, stepValue]
      | cycle => simp [Value.substLifetimes, stepValue]
      | field | ifThenElse => simp [Value.substLifetimes, stepValue]
  | virtualMutLoan α₀ α v_i τ_f τs =>
      cases p with
      | deref => simp [Value.substLifetimes, stepValue]
      | loan => simp [Value.substLifetimes, stepValue]
      | bot => simp [Value.substLifetimes, stepValue]
      | var => simp [Value.substLifetimes, stepValue]
      | cycle => simp [Value.substLifetimes, stepValue]
      | field | ifThenElse => simp [Value.substLifetimes, stepValue]
  | fakeMutLoan α v_i =>
      cases p with
      | deref => simp [Value.substLifetimes, stepValue]
      | loan => simp [Value.substLifetimes, stepValue]
      | bot => simp [Value.substLifetimes, stepValue]
      | var => simp [Value.substLifetimes, stepValue]
      | cycle => simp [Value.substLifetimes, stepValue]
      | field | ifThenElse => simp [Value.substLifetimes, stepValue]
  | shrLoan vis ℓ α v_i =>
      cases p with
      | deref => simp [Value.substLifetimes, stepValue]
      | loan => simp [Value.substLifetimes, stepValue]
      | bot => simp [Value.substLifetimes, stepValue]
      | var => simp [Value.substLifetimes, stepValue]
      | cycle => simp [Value.substLifetimes, stepValue]
      | field | ifThenElse => simp [Value.substLifetimes, stepValue]
  | shrBorrow => simp [Value.substLifetimes, stepValue]
  | deadShrBorrow α τ₀ τ inner =>
      cases inner with
      | none => simp [Value.substLifetimes, stepValue]
      | some v_i =>
          cases p with
          | deref => simp [Value.substLifetimes, stepValue]
          | loan => simp [Value.substLifetimes, stepValue]
          | bot => simp [Value.substLifetimes, stepValue]
          | var => simp [Value.substLifetimes, stepValue]
          | cycle => simp [Value.substLifetimes, stepValue]
          | field | ifThenElse => simp [Value.substLifetimes, stepValue]
  | box v₀ =>
      cases p with
      | deref => simp [Value.substLifetimes, stepValue]
      | loan => simp [Value.substLifetimes, stepValue]
      | bot => simp [Value.substLifetimes, stepValue]
      | var => simp [Value.substLifetimes, stepValue]
      | cycle => simp [Value.substLifetimes, stepValue]
      | field | ifThenElse => simp [Value.substLifetimes, stepValue]
  | adt T n? cns αs τs υs =>
      cases p with
      | ifThenElse => simp [Value.substLifetimes, stepValue]
      | deref => simp [Value.substLifetimes, stepValue]
      | loan => simp [Value.substLifetimes, stepValue]
      | bot => simp [Value.substLifetimes, stepValue]
      | var => simp [Value.substLifetimes, stepValue]
      | cycle => simp [Value.substLifetimes, stepValue]
      | field f =>
          simp [Value.substLifetimes, stepValue, List.getElem?_map]
  | variants T n? τs υs V =>
      cases p with
      | ifThenElse => simp [Value.substLifetimes, stepValue]
      | deref => simp [Value.substLifetimes, stepValue]
      | loan => simp [Value.substLifetimes, stepValue]
      | bot => simp [Value.substLifetimes, stepValue]
      | var => simp [Value.substLifetimes, stepValue]
      | cycle => simp [Value.substLifetimes, stepValue]
      | field f =>
          simp [Value.substLifetimes, stepValue, List.getElem?_map]
  | bot inner τ =>
      cases inner with
      | none => simp [Value.substLifetimes, stepValue]
      | some v_i =>
          cases p with
          | deref => simp [Value.substLifetimes, stepValue]
          | loan => simp [Value.substLifetimes, stepValue]
          | bot => simp [Value.substLifetimes, stepValue]
          | var => simp [Value.substLifetimes, stepValue]
          | cycle => simp [Value.substLifetimes, stepValue]
          | field | ifThenElse => simp [Value.substLifetimes, stepValue]

/-- Reading along the empty path returns the value itself. -/
private theorem Read.eq_of_nil {v w : Value} (h : Read v [] w) : w = v := by
  exact h.det (.base rfl rfl)

/-- Every read along a non-empty path takes a `stepValue` step first. -/
private theorem Read.step_of_cons {v w : Value} {p : PathElem}
    {Pi : PathElems} (h : Read v (p :: Pi) w) :
    ∃ u, stepValue v p = some u ∧ Read u Pi w := by
  cases h with
  | ifThenElse hv hp hi =>
      subst hv
      cases hp
      exact ⟨_, rfl, hi⟩
  | resLoan hv hP hread | cyclicResLoan hv hP hread
  | activatedResLoan hv hP hread | activatedResBorrow hv hP hread =>
      subst hv
      injection hP with hp hPi
      subst hp
      subst hPi
      exact ⟨_, rfl, hread⟩
  | base hP _ => simp at hP
  | var hv hP hread =>
      subst hv
      injection hP with hp hPi
      subst hp
      subst hPi
      exact ⟨_, rfl, hread⟩
  | derefBox hv hP hread =>
      subst hv
      injection hP with hp hPi
      subst hp
      subst hPi
      exact ⟨_, rfl, hread⟩
  | derefMutBorrow hv hP hread =>
      subst hv
      injection hP with hp hPi
      subst hp
      subst hPi
      exact ⟨_, rfl, hread⟩
  | cyclicMutBorrow hv hP hread =>
      subst hv
      injection hP with hp hPi
      subst hp
      subst hPi
      exact ⟨_, rfl, hread⟩
  | virtualMutLoan hv hP hread =>
      subst hv
      injection hP with hp hPi
      subst hp
      subst hPi
      exact ⟨_, rfl, hread⟩
  | fakeMutLoan hv hP hread =>
      subst hv
      injection hP with hp hPi
      subst hp
      subst hPi
      exact ⟨_, rfl, hread⟩
  | bot hv hP hread | deadMutBorrow hv hP hread
  | deadShrBorrow hv hP hread =>
      subst hv
      injection hP with hp hPi
      subst hp
      subst hPi
      exact ⟨_, rfl, hread⟩
  | shrLoan hv hP hread =>
      subst hv
      injection hP with hp hPi
      subst hp
      subst hPi
      exact ⟨_, rfl, hread⟩
  | fieldTuple hv hlookup hP hread =>
      subst hv
      injection hP with hp hPi
      subst hp
      subst hPi
      exact ⟨_, hlookup, hread⟩
  | fieldAdt hv hlookup hP hread =>
      subst hv
      injection hP with hp hPi
      subst hp
      subst hPi
      exact ⟨_, hlookup, hread⟩
  | fieldVariants hv hlookup hP hread =>
      subst hv
      injection hP with hp hPi
      subst hp
      subst hPi
      exact ⟨_, hlookup, hread⟩

/-- The converse of `Read.step_of_cons`: a `stepValue` step prefixes a read. -/
private theorem Read.cons_of_step {v u w : Value} {p : PathElem}
    {Pi : PathElems} (hstep : stepValue v p = some u) (h : Read u Pi w) :
    Read v (p :: Pi) w := by
  cases v with
  | ifThenElse s b v τ_i_0 τ =>
      cases p with
      | ifThenElse =>
          simp only [stepValue, Option.some.injEq] at hstep
          subst u
          exact .ifThenElse rfl rfl h
      | var | deref | loan | bot | cycle | field => simp [stepValue] at hstep
  | resBorrow | cyclicResBorrow => simp [stepValue] at hstep
  | resLoan res ℓ α₀ α tp c vis β₀ β f ts =>
      cases p with
      | deref | bot | var | cycle | field | ifThenElse => simp [stepValue] at hstep
      | loan =>
          simp only [stepValue, Option.some.injEq] at hstep
          subst u
          exact .resLoan rfl rfl h
  | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
      cases p with
      | deref | bot | var | cycle | field | ifThenElse => simp [stepValue] at hstep
      | loan =>
          simp only [stepValue, Option.some.injEq] at hstep
          subst u
          exact .cyclicResLoan rfl rfl h
  | activatedResLoan α tp tc β f c =>
      cases p with
      | deref | bot | var | cycle | field | ifThenElse => simp [stepValue] at hstep
      | loan =>
          simp only [stepValue, Option.some.injEq] at hstep
          subst u
          exact .activatedResLoan rfl rfl h
  | activatedResBorrow α tp β f c =>
      cases p with
      | deref | bot | var | cycle | field | ifThenElse => simp [stepValue] at hstep
      | loan =>
          simp only [stepValue, Option.some.injEq] at hstep
          subst u
          exact .activatedResBorrow rfl rfl h
  | lit => simp [stepValue] at hstep
  | fnPtr => simp [stepValue] at hstep
  | var name inner =>
      cases p with
      | deref => simp [stepValue] at hstep
      | loan => simp [stepValue] at hstep
      | bot => simp [stepValue] at hstep
      | cycle => simp [stepValue] at hstep
      | field | ifThenElse => simp [stepValue] at hstep
      | var =>
          simp only [stepValue, Option.some.injEq] at hstep
          subst hstep
          exact .var rfl rfl h
  | tuple vs =>
      cases p with
      | ifThenElse => simp [stepValue] at hstep
      | deref => simp [stepValue] at hstep
      | loan => simp [stepValue] at hstep
      | bot => simp [stepValue] at hstep
      | cycle => simp [stepValue] at hstep
      | var => simp [stepValue] at hstep
      | field i => exact .fieldTuple rfl (by simpa [stepValue] using hstep) rfl h
  | mutLoan => simp [stepValue] at hstep
  | mutBorrow ℓ α₀ α τ_p_0 τ_p v_c =>
      cases p with
      | loan => simp [stepValue] at hstep
      | bot => simp [stepValue] at hstep
      | cycle => simp [stepValue] at hstep
      | var => simp [stepValue] at hstep
      | field | ifThenElse => simp [stepValue] at hstep
      | deref =>
          simp only [stepValue, Option.some.injEq] at hstep
          subst hstep
          exact .derefMutBorrow rfl rfl h
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c inner =>
      cases inner with
      | none => simp [stepValue] at hstep
      | some v_i =>
          cases p with
          | deref => simp [stepValue] at hstep
          | loan => simp [stepValue] at hstep
          | cycle => simp [stepValue] at hstep
          | var => simp [stepValue] at hstep
          | field | ifThenElse => simp [stepValue] at hstep
          | bot =>
              simp only [stepValue, Option.some.injEq] at hstep
              subst hstep
              exact .deadMutBorrow rfl rfl h
  | cyclicMutLoan => simp [stepValue] at hstep
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c =>
      cases p with
      | deref => simp [stepValue] at hstep
      | loan => simp [stepValue] at hstep
      | bot => simp [stepValue] at hstep
      | var => simp [stepValue] at hstep
      | field | ifThenElse => simp [stepValue] at hstep
      | cycle =>
          simp only [stepValue, Option.some.injEq] at hstep
          subst hstep
          exact .cyclicMutBorrow rfl rfl h
  | virtualMutLoan α₀ α v_i τ_f τs =>
      cases p with
      | deref => simp [stepValue] at hstep
      | bot => simp [stepValue] at hstep
      | cycle => simp [stepValue] at hstep
      | var => simp [stepValue] at hstep
      | field | ifThenElse => simp [stepValue] at hstep
      | loan =>
          simp only [stepValue, Option.some.injEq] at hstep
          subst hstep
          exact .virtualMutLoan rfl rfl h
  | fakeMutLoan α v_i =>
      cases p with
      | deref => simp [stepValue] at hstep
      | bot => simp [stepValue] at hstep
      | cycle => simp [stepValue] at hstep
      | var => simp [stepValue] at hstep
      | field | ifThenElse => simp [stepValue] at hstep
      | loan =>
          simp only [stepValue, Option.some.injEq] at hstep
          subst hstep
          exact .fakeMutLoan rfl rfl h
  | shrLoan vis ℓ α v_i =>
      cases p with
      | deref => simp [stepValue] at hstep
      | bot => simp [stepValue] at hstep
      | cycle => simp [stepValue] at hstep
      | var => simp [stepValue] at hstep
      | field | ifThenElse => simp [stepValue] at hstep
      | loan =>
          simp only [stepValue, Option.some.injEq] at hstep
          subst hstep
          exact .shrLoan rfl rfl h
  | shrBorrow => simp [stepValue] at hstep
  | deadShrBorrow α τ₀ τ inner =>
      cases inner with
      | none => simp [stepValue] at hstep
      | some v_i =>
          cases p with
          | deref => simp [stepValue] at hstep
          | loan => simp [stepValue] at hstep
          | cycle => simp [stepValue] at hstep
          | var => simp [stepValue] at hstep
          | field | ifThenElse => simp [stepValue] at hstep
          | bot =>
              simp only [stepValue, Option.some.injEq] at hstep
              subst hstep
              exact .deadShrBorrow rfl rfl h
  | box v₀ =>
      cases p with
      | loan => simp [stepValue] at hstep
      | bot => simp [stepValue] at hstep
      | cycle => simp [stepValue] at hstep
      | var => simp [stepValue] at hstep
      | field | ifThenElse => simp [stepValue] at hstep
      | deref =>
          simp only [stepValue, Option.some.injEq] at hstep
          subst hstep
          exact .derefBox rfl rfl h
  | adt T n? cns αs τs υs =>
      cases p with
      | ifThenElse => simp [stepValue] at hstep
      | deref => simp [stepValue] at hstep
      | loan => simp [stepValue] at hstep
      | bot => simp [stepValue] at hstep
      | cycle => simp [stepValue] at hstep
      | var => simp [stepValue] at hstep
      | field f => exact .fieldAdt rfl (by simpa [stepValue] using hstep) rfl h
  | variants T n? τs υs V =>
      cases p with
      | ifThenElse => simp [stepValue] at hstep
      | deref => simp [stepValue] at hstep
      | loan => simp [stepValue] at hstep
      | bot => simp [stepValue] at hstep
      | cycle => simp [stepValue] at hstep
      | var => simp [stepValue] at hstep
      | field f => exact .fieldVariants rfl (by simpa [stepValue] using hstep) rfl h
  | bot inner τ =>
      cases inner with
      | none => simp [stepValue] at hstep
      | some v_i =>
          cases p with
          | deref => simp [stepValue] at hstep
          | loan => simp [stepValue] at hstep
          | cycle => simp [stepValue] at hstep
          | var => simp [stepValue] at hstep
          | field | ifThenElse => simp [stepValue] at hstep
          | bot =>
              simp only [stepValue, Option.some.injEq] at hstep
              subst hstep
              exact .bot rfl rfl h

private theorem Read.substLifetimes_inv (σ : Lifetime → Lifetime) :
    ∀ (P : PathElems) {v₀ w : Value},
      Read (v₀.substLifetimes σ) P w →
      ∃ w₀, Read v₀ P w₀ ∧ w₀.substLifetimes σ = w := by
  intro P
  induction P with
  | nil =>
      intro v₀ w h
      exact ⟨v₀, .base rfl rfl, (Read.eq_of_nil h).symm⟩
  | cons p Pi ih =>
      intro v₀ w h
      obtain ⟨u, hstep, hread⟩ := Read.step_of_cons h
      rw [stepValue_substLifetimes] at hstep
      obtain ⟨u₀, hstep₀, rfl⟩ := Option.map_eq_some_iff.mp hstep
      obtain ⟨w₀, hread₀, hw⟩ := ih hread
      exact ⟨w₀, Read.cons_of_step hstep₀ hread₀, hw⟩

private theorem EnvRead.substLifetimes_inv (σ : Lifetime → Lifetime)
    {Ω : Env} {π : Path} {v : Value}
    (h : EnvRead (Ω.substLifetimes σ) π v) :
    ∃ v₀, EnvRead Ω π v₀ ∧ v₀.substLifetimes σ = v := by
  cases h with
  | base hlook hread =>
      rw [Env.lookup_substLifetimes] at hlook
      obtain ⟨u₀, hlook₀, rfl⟩ := Option.map_eq_some_iff.mp hlook
      obtain ⟨w₀, hread₀, hw⟩ := Read.substLifetimes_inv σ _ hread
      exact ⟨w₀, .base hlook₀ hread₀, hw⟩

/-! #### Inverting the value shapes the environment invariant reads -/

private theorem Value.substLifetimes_eq_mutLoan {σ : Lifetime → Lifetime}
    {v : Value} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : v.substLifetimes σ = .mutLoan vis ℓ α₀ α τ_f τs) :
    ∃ α₀' α' τ_f' τs', v = .mutLoan vis ℓ α₀' α' τ_f' τs' ∧
      σ α₀' = α₀ ∧ σ α' = α ∧ τ_f'.substLifetimes σ = τ_f ∧
      τs'.map (BC.Ty.substLifetimes σ) = τs := by
  cases v with
  | ifThenElse => simp [Value.substLifetimes] at h
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | fnPtr => simp [Value.substLifetimes] at h
  | lit => simp [Value.substLifetimes] at h
  | var => simp [Value.substLifetimes] at h
  | tuple => simp [Value.substLifetimes] at h
  | mutBorrow => simp [Value.substLifetimes] at h
  | deadMutBorrow _ _ _ _ _ ov =>
      cases ov with
      | none => simp [Value.substLifetimes] at h
      | some _ => simp [Value.substLifetimes] at h
  | cyclicMutLoan => simp [Value.substLifetimes] at h
  | cyclicMutBorrow => simp [Value.substLifetimes] at h
  | virtualMutLoan => simp [Value.substLifetimes] at h
  | fakeMutLoan => simp [Value.substLifetimes] at h
  | shrLoan => simp [Value.substLifetimes] at h
  | shrBorrow => simp [Value.substLifetimes] at h
  | deadShrBorrow _ _ _ ov =>
      cases ov with
      | none => simp [Value.substLifetimes] at h
      | some _ => simp [Value.substLifetimes] at h
  | box => simp [Value.substLifetimes] at h
  | adt | variants => simp [Value.substLifetimes] at h
  | bot inner =>
      cases inner with
      | none => simp [Value.substLifetimes] at h
      | some => simp [Value.substLifetimes] at h
  | mutLoan vis' ℓ' α₀' α' τ_f' τs' =>
      simp only [Value.substLifetimes, Value.mutLoan.injEq] at h
      obtain ⟨hvis, hℓ, hα₀, hα, hτ_f, hτs⟩ := h
      subst hvis
      subst hℓ
      exact ⟨α₀', α', τ_f', τs', rfl, hα₀, hα, hτ_f, hτs⟩

private theorem Value.substLifetimes_eq_mutBorrow {σ : Lifetime → Lifetime}
    {v : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (h : v.substLifetimes σ = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) :
    ∃ α₀' α' τ_p_0' τ_p' v_c', v = .mutBorrow ℓ α₀' α' τ_p_0' τ_p' v_c' ∧
      σ α₀' = α₀ ∧ α'.map σ = α ∧ τ_p_0'.substLifetimes σ = τ_p_0 ∧
      τ_p'.substLifetimes σ = τ_p ∧
      v_c'.substLifetimes σ = v_c := by
  cases v with
  | ifThenElse => simp [Value.substLifetimes] at h
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | fnPtr => simp [Value.substLifetimes] at h
  | lit => simp [Value.substLifetimes] at h
  | var => simp [Value.substLifetimes] at h
  | tuple => simp [Value.substLifetimes] at h
  | mutLoan => simp [Value.substLifetimes] at h
  | deadMutBorrow _ _ _ _ _ ov =>
      cases ov with
      | none => simp [Value.substLifetimes] at h
      | some _ => simp [Value.substLifetimes] at h
  | cyclicMutLoan => simp [Value.substLifetimes] at h
  | cyclicMutBorrow => simp [Value.substLifetimes] at h
  | virtualMutLoan => simp [Value.substLifetimes] at h
  | fakeMutLoan => simp [Value.substLifetimes] at h
  | shrLoan => simp [Value.substLifetimes] at h
  | shrBorrow => simp [Value.substLifetimes] at h
  | deadShrBorrow _ _ _ ov =>
      cases ov with
      | none => simp [Value.substLifetimes] at h
      | some _ => simp [Value.substLifetimes] at h
  | box => simp [Value.substLifetimes] at h
  | adt | variants => simp [Value.substLifetimes] at h
  | bot inner =>
      cases inner with
      | none => simp [Value.substLifetimes] at h
      | some => simp [Value.substLifetimes] at h
  | mutBorrow ℓ' α₀' α' τ_p_0' τ_p' v_c' =>
      simp only [Value.substLifetimes, Value.mutBorrow.injEq] at h
      obtain ⟨hℓ, hα₀, hα, hτ_p_0, hτ_p, hv_c⟩ := h
      subst hℓ
      exact ⟨α₀', α', τ_p_0', τ_p', v_c', rfl, hα₀, hα, hτ_p_0, hτ_p, hv_c⟩

private theorem Value.substLifetimes_eq_cyclicMutLoan
    {σ : Lifetime → Lifetime} {v : Value} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : v.substLifetimes σ = .cyclicMutLoan vis ℓ Α_c α τ_f τs) :
    ∃ Α_c' α' τ_f' τs', v = .cyclicMutLoan vis ℓ Α_c' α' τ_f' τs' ∧
      Α_c'.image (Option.map σ) = Α_c ∧ α'.map σ = α ∧ τ_f'.substLifetimes σ = τ_f ∧
      τs'.map (BC.Ty.substLifetimes σ) = τs := by
  cases v with
  | ifThenElse => simp [Value.substLifetimes] at h
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | fnPtr => simp [Value.substLifetimes] at h
  | lit => simp [Value.substLifetimes] at h
  | var => simp [Value.substLifetimes] at h
  | tuple => simp [Value.substLifetimes] at h
  | mutLoan => simp [Value.substLifetimes] at h
  | mutBorrow => simp [Value.substLifetimes] at h
  | deadMutBorrow _ _ _ _ _ ov =>
      cases ov with
      | none => simp [Value.substLifetimes] at h
      | some _ => simp [Value.substLifetimes] at h
  | cyclicMutBorrow => simp [Value.substLifetimes] at h
  | virtualMutLoan => simp [Value.substLifetimes] at h
  | fakeMutLoan => simp [Value.substLifetimes] at h
  | shrLoan => simp [Value.substLifetimes] at h
  | shrBorrow => simp [Value.substLifetimes] at h
  | deadShrBorrow _ _ _ ov =>
      cases ov with
      | none => simp [Value.substLifetimes] at h
      | some _ => simp [Value.substLifetimes] at h
  | box => simp [Value.substLifetimes] at h
  | adt | variants => simp [Value.substLifetimes] at h
  | bot inner =>
      cases inner with
      | none => simp [Value.substLifetimes] at h
      | some => simp [Value.substLifetimes] at h
  | cyclicMutLoan vis' ℓ' Α_c α' τ_f' τs' =>
      simp only [Value.substLifetimes, Value.cyclicMutLoan.injEq] at h
      obtain ⟨hvis, hℓ, hA, hα, hτ_f, hτs⟩ := h
      subst hvis
      subst hℓ
      exact ⟨Α_c, α', τ_f', τs', rfl, hA, hα, hτ_f, hτs⟩

private theorem Value.substLifetimes_eq_cyclicMutBorrow
    {σ : Lifetime → Lifetime} {v : Value} {ℓ : LoanId}
    {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value}
    (h : v.substLifetimes σ = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) :
    ∃ Α_c' β' τ_p'_0 τ_p' τ_c'_0 τ_c' v_c', v = .cyclicMutBorrow ℓ Α_c' β' τ_p'_0 τ_p' τ_c'_0 τ_c' v_c' ∧
      Α_c'.image (Option.map σ) = Α_c ∧ β'.map σ = β ∧ τ_p'_0.substLifetimes σ = τ_p_0 ∧
      τ_p'.substLifetimes σ = τ_p ∧ τ_c'_0.substLifetimes σ = τ_c_0 ∧
      τ_c'.substLifetimes σ = τ_c ∧ v_c'.substLifetimes σ = v_c := by
  cases v with
  | ifThenElse => simp [Value.substLifetimes] at h
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | fnPtr => simp [Value.substLifetimes] at h
  | lit => simp [Value.substLifetimes] at h
  | var => simp [Value.substLifetimes] at h
  | tuple => simp [Value.substLifetimes] at h
  | mutLoan => simp [Value.substLifetimes] at h
  | mutBorrow => simp [Value.substLifetimes] at h
  | deadMutBorrow _ _ _ _ _ ov =>
      cases ov with
      | none => simp [Value.substLifetimes] at h
      | some _ => simp [Value.substLifetimes] at h
  | cyclicMutLoan => simp [Value.substLifetimes] at h
  | virtualMutLoan => simp [Value.substLifetimes] at h
  | fakeMutLoan => simp [Value.substLifetimes] at h
  | shrLoan => simp [Value.substLifetimes] at h
  | shrBorrow => simp [Value.substLifetimes] at h
  | deadShrBorrow _ _ _ ov =>
      cases ov with
      | none => simp [Value.substLifetimes] at h
      | some _ => simp [Value.substLifetimes] at h
  | box => simp [Value.substLifetimes] at h
  | adt | variants => simp [Value.substLifetimes] at h
  | bot inner =>
      cases inner with
      | none => simp [Value.substLifetimes] at h
      | some => simp [Value.substLifetimes] at h
  | cyclicMutBorrow ℓ' Α_c β' τ'_p_0 τ_p' τ'_c_0 τ_c' v_c' =>
      simp only [Value.substLifetimes, Value.cyclicMutBorrow.injEq] at h
      obtain ⟨hℓ, hA, hβ, hτ_p_0, hτ_p, hτ_c_0, hτ_c, hv_c⟩ := h
      subst hℓ
      exact ⟨Α_c, β', τ'_p_0, τ_p', τ'_c_0, τ_c', v_c', rfl, hA, hβ, hτ_p_0, hτ_p, hτ_c_0,
        hτ_c, hv_c⟩

private theorem Value.substLifetimes_eq_shrBorrow {σ : Lifetime → Lifetime}
    {v : Value} {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Ty}
    {α : Option Lifetime} {τ : BC.Ty}
    (h : v.substLifetimes σ = .shrBorrow ℓ α₀ τ₀ α τ) :
    ∃ α₀' τ₀' α' τ', v = .shrBorrow ℓ α₀' τ₀' α' τ' ∧
      σ α₀' = α₀ ∧ τ₀'.substLifetimes σ = τ₀ ∧ α'.map σ = α ∧
      τ'.substLifetimes σ = τ := by
  cases v with
  | ifThenElse => simp [Value.substLifetimes] at h
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | fnPtr => simp [Value.substLifetimes] at h
  | lit => simp [Value.substLifetimes] at h
  | var => simp [Value.substLifetimes] at h
  | tuple => simp [Value.substLifetimes] at h
  | mutLoan => simp [Value.substLifetimes] at h
  | mutBorrow => simp [Value.substLifetimes] at h
  | deadMutBorrow _ _ _ _ _ ov =>
      cases ov with
      | none => simp [Value.substLifetimes] at h
      | some _ => simp [Value.substLifetimes] at h
  | cyclicMutLoan => simp [Value.substLifetimes] at h
  | cyclicMutBorrow => simp [Value.substLifetimes] at h
  | virtualMutLoan => simp [Value.substLifetimes] at h
  | fakeMutLoan => simp [Value.substLifetimes] at h
  | shrLoan => simp [Value.substLifetimes] at h
  | deadShrBorrow _ _ _ ov =>
      cases ov with
      | none => simp [Value.substLifetimes] at h
      | some _ => simp [Value.substLifetimes] at h
  | box => simp [Value.substLifetimes] at h
  | adt | variants => simp [Value.substLifetimes] at h
  | bot inner =>
      cases inner with
      | none => simp [Value.substLifetimes] at h
      | some => simp [Value.substLifetimes] at h
  | shrBorrow ℓ' α₀' τ₀' α' τ' =>
      simp only [Value.substLifetimes, Value.shrBorrow.injEq] at h
      obtain ⟨hℓ, hα₀, hτ₀, hα, hτ⟩ := h
      subst hℓ
      exact ⟨α₀', τ₀', α', τ', rfl, hα₀, hτ₀, hα, hτ⟩

private theorem BC.LftValid.substLive
    {σ : Lifetime → Lifetime} {Γ Γ' : BC.LftCtx}
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' (σ α))
    {α : Option Lifetime} (h : BC.LftValid Γ α) :
    BC.LftValid Γ' (α.map σ) := by
  rcases α with _ | α
  · trivial
  · exact (BC.LftValid_some.mpr (hlive α (BC.LftValid_some.mp h)))

private theorem BC.LftSet.liveOpt_substLive
    {σ : Lifetime → Lifetime} {Γ Γ' : BC.LftCtx}
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' (σ α))
    {Α : BC.LftSet} (h : ∀ γ ∈ Α, BC.LftValid Γ γ) :
    ∀ γ ∈ Α.image (Option.map σ), BC.LftValid Γ' γ := by
  intro γ hγ
  obtain ⟨γ₀, hm, rfl⟩ := Finset.mem_image.mp hγ
  exact BC.LftValid.substLive hlive (h γ₀ hm)

/-- **Transporting `all_valid_lifetimes` along a lifetime substitution.**
    The only thing the transport needs of `σ` and of the target context is that
    the image of a valid lifetime is valid; the tight image
    (`BC.LftCtx.substLifetimesTight`) is the instance the reorganization rules
    use, and the *frozen* context is the instance the *outer frames are frozen*
    invariant uses. -/
private theorem BC.Ty.ValidLifetimes.substLive
    {σ : Lifetime → Lifetime} {Γ Γ' : BC.LftCtx}
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' (σ α)) :
    ∀ {τ : BC.Ty}, BC.Ty.ValidLifetimes Γ τ →
      BC.Ty.ValidLifetimes (Γ')
        (τ.substLifetimes σ) := by
  intro τ h
  rw [BC.Ty.substLifetimes_eq_mapOpt]
  refine BC.Ty.ValidLifetimes.mapOpt (fun a ha => ?_) τ h
  cases a with
  | none => trivial
  | some a => exact (BC.LftValid_some.mpr (hlive a (BC.LftValid_some.mp ha)))

/-- Lifetime substitution commutes with erasing hidden-loan lifetimes. -/
theorem Value.eraseHidden_substLifetimes (σ : Lifetime → Lifetime) (v : Value) :
    (v.substLifetimes σ).eraseHiddenLoanLifetimes =
      v.eraseHiddenLoanLifetimes.substLifetimes σ := by
  have key : ∀ n (v : Value), sizeOf v < n →
      (v.substLifetimes σ).eraseHiddenLoanLifetimes =
        v.eraseHiddenLoanLifetimes.substLifetimes σ := by
    intro n
    induction n with
    | zero =>
        intro v hsize
        omega
    | succ n ih =>
        intro v hsize
        have hlist : ∀ vs : List Value, sizeOf vs < n →
            Values.eraseHiddenLoanLifetimes (vs.map (Value.substLifetimes σ)) =
              (Values.eraseHiddenLoanLifetimes vs).map (Value.substLifetimes σ) := by
          intro vs hvs
          simp only [Values.eraseHiddenLoanLifetimes_eq_map, List.map_map]
          refine List.map_congr_left fun w hw => ?_
          have hw' : sizeOf w < sizeOf vs := List.sizeOf_lt_of_mem hw
          exact ih w (by omega)
        cases v with
        | lit q l =>
            simp only [Value.substLifetimes, Value.eraseHiddenLoanLifetimes]
        | fnPtr f τs τ_fn τ_fn_0 =>
            simp only [Value.substLifetimes, Value.eraseHiddenLoanLifetimes]
        | var a w =>
            simp only [Value.substLifetimes, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | tuple vs =>
            simp only [Value.substLifetimes, Value.eraseHiddenLoanLifetimes,
              hlist vs (by simp at hsize; omega)]
        | mutLoan =>
            simp only [Value.substLifetimes, Value.eraseHiddenLoanLifetimes]
        | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
            simp only [Value.substLifetimes, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c inner =>
            cases inner with
            | none => simp only [Value.substLifetimes, Value.eraseHiddenLoanLifetimes]
            | some w =>
                simp only [Value.substLifetimes, Value.eraseHiddenLoanLifetimes,
                  ih w (by simp at hsize; omega)]
        | cyclicMutLoan =>
            simp only [Value.substLifetimes, Value.eraseHiddenLoanLifetimes]
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w =>
            simp only [Value.substLifetimes, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | virtualMutLoan α₀ α w τ_f τs =>
            simp only [Value.substLifetimes, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | fakeMutLoan α w =>
            simp only [Value.substLifetimes, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | shrLoan vis ℓ α w =>
            cases vis with
            | false =>
                simp only [Value.substLifetimes, Value.eraseHiddenLoanLifetimes,
                  Bool.false_eq_true, ↓reduceIte, Option.map_none,
                  ih w (by simp at hsize; omega)]
            | true =>
                simp only [Value.substLifetimes, Value.eraseHiddenLoanLifetimes,
                  ↓reduceIte, ih w (by simp at hsize; omega)]
        | shrBorrow =>
            simp only [Value.substLifetimes, Value.eraseHiddenLoanLifetimes]
        | deadShrBorrow α τ₀ τ inner =>
            cases inner with
            | none => simp only [Value.substLifetimes, Value.eraseHiddenLoanLifetimes]
            | some w =>
                simp only [Value.substLifetimes, Value.eraseHiddenLoanLifetimes,
                  ih w (by simp at hsize; omega)]
        | resBorrow =>
            simp only [Value.substLifetimes, Value.eraseHiddenLoanLifetimes]
        | activatedResBorrow α τ_p β τ_f w =>
            simp only [Value.substLifetimes, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | cyclicResBorrow =>
            simp only [Value.substLifetimes, Value.eraseHiddenLoanLifetimes]
        | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs =>
            simp only [Value.substLifetimes, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | activatedResLoan α τ_p τ_c β τ_f w =>
            simp only [Value.substLifetimes, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs w =>
            simp only [Value.substLifetimes, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | box w =>
            simp only [Value.substLifetimes, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | adt T k cons αs τs vs =>
            simp only [Value.substLifetimes, Value.eraseHiddenLoanLifetimes,
              hlist vs (by simp at hsize; omega)]
        | variants T k τs vs V =>
            simp only [Value.substLifetimes_variants, Value.eraseHiddenLoanLifetimes,
              hlist vs (by simp at hsize; omega)]
        | bot inner τ =>
            cases inner with
            | none => simp only [Value.substLifetimes, Value.eraseHiddenLoanLifetimes]
            | some w =>
                simp only [Value.substLifetimes, Value.eraseHiddenLoanLifetimes,
                  ih w (by simp at hsize; omega)]
        | ifThenElse s b w τ_i_0 τ =>
            simp only [Value.substLifetimes, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
  exact key _ v (Nat.lt_succ_self _)

/-- Lifetime substitution commutes with erasing stored cyclic sets. -/
theorem Value.eraseCyclicSets_substLifetimes (σ : Lifetime → Lifetime) (v : Value) :
    (v.substLifetimes σ).eraseCyclicSets =
      v.eraseCyclicSets.substLifetimes σ := by
  have key : ∀ n (v : Value), sizeOf v < n →
      (v.substLifetimes σ).eraseCyclicSets =
        v.eraseCyclicSets.substLifetimes σ := by
    intro n
    induction n with
    | zero =>
        intro v hsize
        omega
    | succ n ih =>
        intro v hsize
        have hlist : ∀ vs : List Value, sizeOf vs < n →
            Values.eraseCyclicSets (vs.map (Value.substLifetimes σ)) =
              (Values.eraseCyclicSets vs).map (Value.substLifetimes σ) := by
          intro vs hvs
          simp only [Values.eraseCyclicSets_eq_map, List.map_map]
          refine List.map_congr_left fun w hw => ?_
          have hw' : sizeOf w < sizeOf vs := List.sizeOf_lt_of_mem hw
          exact ih w (by omega)
        cases v with
        | lit q l =>
            simp only [Value.substLifetimes, Value.eraseCyclicSets]
        | fnPtr f τs τ_fn τ_fn_0 =>
            simp only [Value.substLifetimes, Value.eraseCyclicSets]
        | var a w =>
            simp only [Value.substLifetimes, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
        | tuple vs =>
            simp only [Value.substLifetimes, Value.eraseCyclicSets,
              hlist vs (by simp at hsize; omega)]
        | mutLoan =>
            simp only [Value.substLifetimes, Value.eraseCyclicSets]
        | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
            simp only [Value.substLifetimes, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c inner =>
            cases inner with
            | none => simp only [Value.substLifetimes, Value.eraseCyclicSets]
            | some w =>
                simp only [Value.substLifetimes, Value.eraseCyclicSets,
                  ih w (by simp at hsize; omega)]
        | cyclicMutLoan =>
            simp only [Value.substLifetimes, Value.eraseCyclicSets, Finset.image_empty]
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w =>
            simp only [Value.substLifetimes, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega), Finset.image_empty]
        | virtualMutLoan α₀ α w τ_f τs =>
            simp only [Value.substLifetimes, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
        | fakeMutLoan α w =>
            simp only [Value.substLifetimes, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
        | shrLoan vis ℓ α w =>
            simp only [Value.substLifetimes, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
        | shrBorrow =>
            simp only [Value.substLifetimes, Value.eraseCyclicSets]
        | deadShrBorrow α τ₀ τ inner =>
            cases inner with
            | none => simp only [Value.substLifetimes, Value.eraseCyclicSets]
            | some w =>
                simp only [Value.substLifetimes, Value.eraseCyclicSets,
                  ih w (by simp at hsize; omega)]
        | resBorrow =>
            simp only [Value.substLifetimes, Value.eraseCyclicSets]
        | activatedResBorrow α τ_p β τ_f w =>
            simp only [Value.substLifetimes, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
        | cyclicResBorrow =>
            simp only [Value.substLifetimes, Value.eraseCyclicSets, Finset.image_empty]
        | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs =>
            simp only [Value.substLifetimes, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
        | activatedResLoan α τ_p τ_c β τ_f w =>
            simp only [Value.substLifetimes, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
        | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs w =>
            simp only [Value.substLifetimes, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega), Finset.image_empty]
        | box w =>
            simp only [Value.substLifetimes, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
        | adt T k cons αs τs vs =>
            simp only [Value.substLifetimes, Value.eraseCyclicSets,
              hlist vs (by simp at hsize; omega)]
        | variants T k τs vs V =>
            simp only [Value.substLifetimes_variants, Value.eraseCyclicSets,
              hlist vs (by simp at hsize; omega)]
        | bot inner τ =>
            cases inner with
            | none => simp only [Value.substLifetimes, Value.eraseCyclicSets]
            | some w =>
                simp only [Value.substLifetimes, Value.eraseCyclicSets,
                  ih w (by simp at hsize; omega)]
        | ifThenElse s b w τ_i_0 τ =>
            simp only [Value.substLifetimes, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
  exact key _ v (Nat.lt_succ_self _)

/-- The LLBCα counterpart of `BC.Ty.ValidLifetimes.substLive`. -/
private theorem Value.AllValidLifetimes.substLive
    {σ : Lifetime → Lifetime} {Γ Γ' : BC.LftCtx} {v : Value}
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' (σ α))
    (h : Value.AllValidLifetimes Γ v) :
    Value.AllValidLifetimes (Γ')
      (v.substLifetimes σ) := by
  have key : ∀ n (v : Value), sizeOf v < n →
      Value.AllValidLifetimes Γ v →
      Value.AllValidLifetimes (Γ')
        (v.substLifetimes σ) := by
    intro n
    induction n with
    | zero =>
        intro v hsize
        omega
    | succ n ih =>
        intro v hsize h
        cases v with
        | ifThenElse s b inner τ_i_0 τ =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            exact ⟨ih inner (by simp at hsize; omega) h.1,
              BC.Ty.ValidLifetimes.substLive hlive h.2.1, BC.Ty.ValidLifetimes.substLive hlive h.2.2⟩
        | fnPtr f τs τ_fn τ_fn_0 =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            refine ⟨fun t ht => ?_, BC.Ty.ValidLifetimes.substLive hlive h.2.1,
              BC.Ty.ValidLifetimes.substLive hlive h.2.2⟩
            obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
            exact BC.Ty.ValidLifetimes.substLive hlive (h.1 t hm)
        | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            refine ⟨hlive _ h.1, BC.LftValid.substLive hlive h.2.1,
              hlive _ h.2.2.1, BC.LftValid.substLive hlive h.2.2.2.1,
              ih c (by simp at hsize; omega) h.2.2.2.2.1,
              BC.Ty.ValidLifetimes.substLive hlive h.2.2.2.2.2.1,
              BC.Ty.ValidLifetimes.substLive hlive h.2.2.2.2.2.2.1, ?_⟩
            intro t ht
            obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
            exact BC.Ty.ValidLifetimes.substLive hlive (h.2.2.2.2.2.2.2 t hm)
        | resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            refine ⟨hlive _ h.1, hlive _ h.2.1, hlive _ h.2.2.1,
              BC.LftValid.substLive hlive h.2.2.2.1,
              BC.Ty.ValidLifetimes.substLive hlive h.2.2.2.2.1,
              BC.Ty.ValidLifetimes.substLive hlive h.2.2.2.2.2.1,
              BC.Ty.ValidLifetimes.substLive hlive h.2.2.2.2.2.2.1, ?_⟩
            intro t ht
            obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
            exact BC.Ty.ValidLifetimes.substLive hlive (h.2.2.2.2.2.2.2 t hm)
        | activatedResLoan α p c β f l =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            exact ⟨BC.LftValid.substLive hlive h.1, BC.LftValid.substLive hlive h.2.1,
              ih l (by simp at hsize; omega) h.2.2.1,
              BC.Ty.ValidLifetimes.substLive hlive h.2.2.2.1,
              BC.Ty.ValidLifetimes.substLive hlive h.2.2.2.2.1,
              BC.Ty.ValidLifetimes.substLive hlive h.2.2.2.2.2⟩
        | activatedResBorrow α p β f b =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            exact ⟨BC.LftValid.substLive hlive h.1, BC.LftValid.substLive hlive h.2.1,
              ih b (by simp at hsize; omega) h.2.2.1,
              BC.Ty.ValidLifetimes.substLive hlive h.2.2.2.1,
              BC.Ty.ValidLifetimes.substLive hlive h.2.2.2.2⟩
        | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            refine ⟨hlive _ h.1, hlive _ h.2.1,
              BC.LftSet.liveOpt_substLive hlive h.2.2.1,
              ih c (by simp at hsize; omega) h.2.2.2.1,
              BC.Ty.ValidLifetimes.substLive hlive h.2.2.2.2.1, ?_⟩
            intro t ht
            obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
            exact BC.Ty.ValidLifetimes.substLive hlive (h.2.2.2.2.2 t hm)
        | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            refine ⟨hlive _ h.1, BC.LftValid.substLive hlive h.2.1,
              BC.LftSet.liveOpt_substLive hlive h.2.2.1,
              BC.Ty.ValidLifetimes.substLive hlive h.2.2.2.1,
              BC.Ty.ValidLifetimes.substLive hlive h.2.2.2.2.1,
              BC.Ty.ValidLifetimes.substLive hlive h.2.2.2.2.2.1, ?_⟩
            intro t ht
            obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
            exact BC.Ty.ValidLifetimes.substLive hlive (h.2.2.2.2.2.2 t hm)
        | lit =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes]
        | var name v =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes]
            exact ih v (by
              simp only [Value.var.sizeOf_spec] at hsize
              omega) h
        | tuple vs =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            have listKey : ∀ vs : List Value,
                Values.AllValidLifetimes Γ vs →
                sizeOf (Value.tuple vs) < n + 1 →
                Values.AllValidLifetimes
                  (Γ')
                  (vs.map (Value.substLifetimes σ)) := by
              intro vs
              induction vs with
              | nil =>
                  intro hall hsize
                  trivial
              | cons v vs ihTail =>
                  intro hall hsize
                  exact ⟨ih v (by simp at hsize; omega) hall.1,
                    ihTail hall.2 (by simp at hsize ⊢; omega)⟩
            exact listKey vs h hsize
        | mutLoan ℓ α₀ α τ_f τs =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            exact ⟨hlive _ h.1,
              hlive _ h.2.1,
              BC.Ty.ValidLifetimes.substLive hlive h.2.2.1,
              fun τ hτ => by
                obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
                exact BC.Ty.ValidLifetimes.substLive hlive
                  (h.2.2.2 τ₀ hτ₀)⟩
        | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            refine ⟨hlive _ h.1, ?_,
              BC.Ty.ValidLifetimes.substLive hlive h.2.2.1,
              BC.Ty.ValidLifetimes.substLive hlive h.2.2.2.1,
              ih v (by simp_all; omega) h.2.2.2.2⟩
            cases α with
            | none => exact Or.inl rfl
            | some α => exact (BC.LftValid_some.mpr (hlive _ (BC.LftValid_some.mp h.2.1)))
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c inner =>
            cases inner with
            | none =>
                simp only [Value.substLifetimes,
                  Value.AllValidLifetimes] at h ⊢
                refine ⟨?_,
                  BC.Ty.ValidLifetimes.substLive hlive h.2.1,
                  BC.Ty.ValidLifetimes.substLive hlive h.2.2.1,
                  BC.Ty.ValidLifetimes.substLive hlive h.2.2.2.1,
                  BC.Ty.ValidLifetimes.substLive hlive h.2.2.2.2⟩
                cases α with
                | none => exact Or.inl rfl
                | some α =>
                    exact (BC.LftValid_some.mpr (hlive _ (BC.LftValid_some.mp h.1)))
            | some w =>
                simp only [Value.substLifetimes,
                  Value.AllValidLifetimes] at h ⊢
                refine ⟨?_,
                  BC.Ty.ValidLifetimes.substLive hlive h.2.1,
                  BC.Ty.ValidLifetimes.substLive hlive h.2.2.1,
                  BC.Ty.ValidLifetimes.substLive hlive h.2.2.2.1,
                  BC.Ty.ValidLifetimes.substLive hlive h.2.2.2.2.1,
                  ih w (by simp_all; omega) h.2.2.2.2.2⟩
                cases α with
                | none => exact Or.inl rfl
                | some α =>
                    exact (BC.LftValid_some.mpr (hlive _ (BC.LftValid_some.mp h.1)))
        | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            refine ⟨?_,
              BC.LftSet.liveOpt_substLive hlive h.2.1,
              BC.Ty.ValidLifetimes.substLive hlive h.2.2.1,
              fun τ hτ => by
                obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
                exact BC.Ty.ValidLifetimes.substLive hlive (h.2.2.2 τ₀ hτ₀)⟩
            cases α with
            | none => exact Or.inl rfl
            | some α => exact (BC.LftValid_some.mpr (hlive _ (BC.LftValid_some.mp h.1)))
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            refine ⟨?_,
              BC.LftSet.liveOpt_substLive hlive h.2.1,
              BC.Ty.ValidLifetimes.substLive hlive h.2.2.1,
              BC.Ty.ValidLifetimes.substLive hlive h.2.2.2.1,
              BC.Ty.ValidLifetimes.substLive hlive h.2.2.2.2.1,
              BC.Ty.ValidLifetimes.substLive hlive h.2.2.2.2.2.1,
              ih v (by simp_all; omega) h.2.2.2.2.2.2⟩
            cases β with
            | none => exact Or.inl rfl
            | some β => exact (BC.LftValid_some.mpr (hlive _ (BC.LftValid_some.mp h.1)))
        | virtualMutLoan α₀ α v τ_f τs =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            exact ⟨hlive _ h.1,
              hlive _ h.2.1,
              ih v (by simp_all; omega) h.2.2.1,
              BC.Ty.ValidLifetimes.substLive hlive h.2.2.2.1,
              fun τ hτ => by
                obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
                exact BC.Ty.ValidLifetimes.substLive hlive
                  (h.2.2.2.2 τ₀ hτ₀)⟩
        | fakeMutLoan α v =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            refine ⟨?_, ih v (by simp_all; omega) h.2⟩
            cases α with
            | none => exact Or.inl rfl
            | some α => exact (BC.LftValid_some.mpr (hlive _ (BC.LftValid_some.mp h.1)))
        | shrLoan vis ℓ α v =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            refine ⟨?_, ih v (by simp_all; omega) h.2⟩
            cases α with
            | none => exact Or.inl rfl
            | some α => exact (BC.LftValid_some.mpr (hlive _ (BC.LftValid_some.mp h.1)))
        | shrBorrow ℓ α₀ τ₀ α τ =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            refine ⟨hlive _ h.1,
              BC.Ty.ValidLifetimes.substLive hlive h.2.1,
              ?_, BC.Ty.ValidLifetimes.substLive hlive h.2.2.2⟩
            cases α with
            | none => exact Or.inl rfl
            | some α =>
                exact (BC.LftValid_some.mpr (hlive _ (BC.LftValid_some.mp h.2.2.1)))
        | deadShrBorrow α τ₀ τ inner =>
            cases inner with
            | none =>
                simp only [Value.substLifetimes,
                  Value.AllValidLifetimes] at h ⊢
                refine ⟨?_,
                  BC.Ty.ValidLifetimes.substLive hlive h.2.1,
                  BC.Ty.ValidLifetimes.substLive hlive h.2.2⟩
                cases α with
                | none => exact Or.inl rfl
                | some α =>
                    exact (BC.LftValid_some.mpr (hlive _ (BC.LftValid_some.mp h.1)))
            | some w =>
                simp only [Value.substLifetimes,
                  Value.AllValidLifetimes] at h ⊢
                refine ⟨?_,
                  BC.Ty.ValidLifetimes.substLive hlive h.2.1,
                  BC.Ty.ValidLifetimes.substLive hlive h.2.2.1,
                  ih w (by simp_all; omega) h.2.2.2⟩
                cases α with
                | none => exact Or.inl rfl
                | some α =>
                    exact (BC.LftValid_some.mpr (hlive _ (BC.LftValid_some.mp h.1)))
        | box v =>
            simp only [Value.substLifetimes]
            exact ih v (by simp_all; omega) h
        | bot inner τ =>
            cases inner with
            | none =>
                simp only [Value.substLifetimes,
                  Value.AllValidLifetimes]
            | some v =>
                simp only [Value.substLifetimes,
                  Value.AllValidLifetimes] at h ⊢
                exact ih v (by simp_all; omega) h
        | adt T n? cns αs τs vs =>
            simp only [Value.substLifetimes]
            have hlft : ∀ γs : List (Option Lifetime),
                (∀ α ∈ γs, BC.LftValid Γ α) →
                ∀ α ∈ γs.map (Option.map σ),
                  BC.LftValid (Γ') α := by
              intro γs hall α hα
              obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
              exact BC.LftValid.substLive hlive (hall β hβ)
            have hvals : ∀ vs : List Value,
                Values.AllValidLifetimes Γ vs →
                sizeOf vs < n →
                Values.AllValidLifetimes (Γ')
                  (vs.map (Value.substLifetimes σ)) := by
              intro vs
              induction vs with
              | nil => intro _ _; trivial
              | cons w ws ihTail =>
                  intro hall hsizeList
                  exact ⟨ih w (by simp at hsizeList; omega) hall.1,
                    ihTail hall.2 (by simp at hsizeList ⊢; omega)⟩
            cases αs with
            | none =>
                simpa only [Option.map_none, Value.AllValidLifetimes] using
                  hvals vs h (by simp at hsize ⊢; omega)
            | some lfts =>
                simp only [Option.map_some, Value.AllValidLifetimes] at h ⊢
                refine ⟨hlft lfts h.1, ?_,
                  hvals vs h.2.2 (by simp at hsize ⊢; omega)⟩
                intro τ hτ
                obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
                exact BC.Ty.ValidLifetimes.substLive hlive (h.2.1 τ₀ hτ₀)
        | variants T n? τs vs V =>
            rw [Value.substLifetimes_variants]
            simp only [Value.AllValidLifetimes] at h ⊢
            have hvals : ∀ vs : List Value,
                Values.AllValidLifetimes Γ vs →
                sizeOf vs < n →
                Values.AllValidLifetimes (Γ')
                  (vs.map (Value.substLifetimes σ)) := by
              intro vs
              induction vs with
              | nil => intro _ _; trivial
              | cons w ws ihTail =>
                  intro hall hsizeList
                  exact ⟨ih w (by simp at hsizeList; omega) hall.1,
                    ihTail hall.2 (by simp at hsizeList ⊢; omega)⟩
            refine ⟨hvals vs h.1 (by simp at hsize ⊢; omega), ?_⟩
            simpa only [BC.Ty.substLifetimes_variants] using
              BC.Ty.ValidLifetimes.substLive hlive h.2
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _) h


private theorem BC.Ty.ValidLifetimes.substLifetimes
    {σ : Lifetime → Lifetime} {Γ : BC.LftCtx}
    (hcompat : LftSubstCompat σ Γ) :
    ∀ {τ : BC.Ty}, BC.Ty.ValidLifetimes Γ τ →
      BC.Ty.ValidLifetimes (BC.LftCtx.substLifetimesTight σ Γ)
        (τ.substLifetimes σ) :=
  BC.Ty.ValidLifetimes.substLive
    (fun _ hα => BC.LftLive.substLifetimesTight hcompat hα)

private theorem Value.AllValidLifetimes.substLifetimes
    {σ : Lifetime → Lifetime} {Γ : BC.LftCtx} {v : Value}
    (hcompat : LftSubstCompat σ Γ)
    (h : Value.AllValidLifetimes Γ v) :
    Value.AllValidLifetimes (BC.LftCtx.substLifetimesTight σ Γ)
      (v.substLifetimes σ) :=
  Value.AllValidLifetimes.substLive
    (fun _ hα => BC.LftLive.substLifetimesTight hcompat hα) h
private theorem Value.loans_substLifetimes
    (σ : Lifetime → Lifetime) :
    ∀ v : Value, (v.substLifetimes σ).loans = v.loans := by
  intro v
  have key : ∀ n (v : Value), sizeOf v < n →
      (v.substLifetimes σ).loans = v.loans := by
    intro n
    induction n with
    | zero =>
        intro v hsize
        omega
    | succ n ih =>
        intro v hsize
        cases v with
        | ifThenElse s b inner τ_i_0 τ =>
            simp only [Value.substLifetimes, Value.loans]
            exact ih inner (by simp at hsize; omega)
        | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
            simp [Value.substLifetimes, Value.loans, ih c (by simp at hsize; omega)]
        | resBorrow | cyclicResBorrow => simp [Value.substLifetimes, Value.loans]
        | activatedResLoan α p c β f l =>
            simp [Value.substLifetimes, Value.loans, ih l (by simp at hsize; omega)]
        | activatedResBorrow α p β f b =>
            simp [Value.substLifetimes, Value.loans, ih b (by simp at hsize; omega)]
        | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
            simp [Value.substLifetimes, Value.loans, ih c (by simp at hsize; omega)]
        | lit =>
            simp [Value.substLifetimes, Value.loans]
        | fnPtr =>
            simp [Value.substLifetimes, Value.loans]
        | var name v =>
            simp only [Value.substLifetimes, Value.loans]
            exact ih v (by
              simp only [Value.var.sizeOf_spec] at hsize
              omega)
        | tuple vs =>
            have hvs : ∀ vs : List Value,
                sizeOf (Value.tuple vs) < n + 1 →
                Values.loans (vs.map (Value.substLifetimes σ)) =
                  Values.loans vs := by
              intro vs
              induction vs with
              | nil =>
                  intro hsize
                  rfl
              | cons v vs ihTail =>
                  intro hsize
                  simp [Values.loans,
                    ih v (by simp at hsize; omega),
                    ihTail (by simp at hsize ⊢; omega)]
            simp only [Value.substLifetimes, Value.loans]
            exact hvs vs hsize
        | mutLoan =>
            simp [Value.substLifetimes, Value.loans]
        | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
            simp [Value.substLifetimes, Value.loans,
              ih v (by simp_all; omega)]
        | cyclicMutLoan =>
            simp [Value.substLifetimes, Value.loans]
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
            simp [Value.substLifetimes, Value.loans,
              ih v (by simp_all; omega)]
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c inner =>
            cases inner with
            | none =>
                simp [Value.substLifetimes, Value.loans]
            | some v =>
                simp [Value.substLifetimes, Value.loans,
                  ih v (by simp_all; omega)]
        | virtualMutLoan α₀ α v τ_f τs =>
            simp [Value.substLifetimes, Value.loans,
              ih v (by simp_all; omega)]
        | fakeMutLoan α v =>
            simp [Value.substLifetimes, Value.loans,
              ih v (by simp_all; omega)]
        | shrLoan vis ℓ α v =>
            simp [Value.substLifetimes, Value.loans,
              ih v (by simp_all; omega)]
        | shrBorrow =>
            simp [Value.substLifetimes, Value.loans]
        | deadShrBorrow α τ₀ τ inner =>
            cases inner with
            | none =>
                simp [Value.substLifetimes, Value.loans]
            | some v =>
                simp [Value.substLifetimes, Value.loans,
                  ih v (by simp_all; omega)]
        | box v =>
            simp [Value.substLifetimes, Value.loans,
              ih v (by simp_all; omega)]
        | bot inner τ =>
            cases inner with
            | none =>
                simp [Value.substLifetimes, Value.loans]
            | some v =>
                simp [Value.substLifetimes, Value.loans,
                  ih v (by simp_all; omega)]
        | adt T n? cns αs τs vs =>
            have hvals : ∀ vs : List Value, sizeOf vs < n →
                Values.loans (vs.map (Value.substLifetimes σ))
                  = Values.loans vs := by
              intro vs
              induction vs with
              | nil => intro _; rfl
              | cons w ws ihTail =>
                  intro hsizeList
                  simp only [List.map_cons, Values.loans]
                  rw [ih w (by simp at hsizeList; omega),
                    ihTail (by simp at hsizeList ⊢; omega)]
            simp only [Value.substLifetimes, Value.loans]
            exact hvals vs (by simp at hsize ⊢; omega)
        | variants T n? τs vs V =>
            have hvals : ∀ vs : List Value, sizeOf vs < n →
                Values.loans (vs.map (Value.substLifetimes σ))
                  = Values.loans vs := by
              intro vs
              induction vs with
              | nil => intro _; rfl
              | cons w ws ihTail =>
                  intro hsizeList
                  simp only [List.map_cons, Values.loans]
                  rw [ih w (by simp at hsizeList; omega),
                    ihTail (by simp at hsizeList ⊢; omega)]
            simp only [Value.substLifetimes_variants, Value.loans]
            exact hvals vs (by simp at hsize ⊢; omega)
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _)

private theorem Env.loanSet_substLifetimes
    (σ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimes σ).loanSet = Ω.loanSet := by
  unfold Env.loanSet Env.loans
  rw [Env.bindings_substLifetimes]
  congr 1
  generalize Ω.bindings = bl
  induction bl with
  | nil => rfl
  | cons p bindings ih =>
      obtain ⟨b, v⟩ := p
      simp [Value.loans_substLifetimes, ih]

private theorem Value.loanId_substLifetimes (σ : Lifetime → Lifetime) (v : Value) :
    (v.substLifetimes σ).loanId = v.loanId := by
  cases v with
  | deadMutBorrow _ _ _ _ _ ov =>
      cases ov with
      | none => simp [Value.substLifetimes, Value.loanId]
      | some _ => simp [Value.substLifetimes, Value.loanId]
  | deadShrBorrow _ _ _ ov =>
      cases ov with
      | none => simp [Value.substLifetimes, Value.loanId]
      | some _ => simp [Value.substLifetimes, Value.loanId]
  | bot inner _ =>
      cases inner with
      | none => simp [Value.substLifetimes, Value.loanId]
      | some v => simp [Value.substLifetimes, Value.loanId]
  | _ => simp [Value.substLifetimes, Value.loanId]

private theorem Value.mutBorrowId_substLifetimes (σ : Lifetime → Lifetime) (v : Value) :
    (v.substLifetimes σ).mutBorrowId = v.mutBorrowId := by
  cases v with
  | deadMutBorrow _ _ _ _ _ ov =>
      cases ov with
      | none => simp [Value.substLifetimes, Value.mutBorrowId]
      | some _ => simp [Value.substLifetimes, Value.mutBorrowId]
  | deadShrBorrow _ _ _ ov =>
      cases ov with
      | none => simp [Value.substLifetimes, Value.mutBorrowId]
      | some _ => simp [Value.substLifetimes, Value.mutBorrowId]
  | bot inner _ =>
      cases inner with
      | none => simp [Value.substLifetimes, Value.mutBorrowId]
      | some v => simp [Value.substLifetimes, Value.mutBorrowId]
  | _ => simp [Value.substLifetimes, Value.mutBorrowId]

private theorem relatedMutb.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {α_l₀ α_b₀ : Lifetime}
    [hcompat : LftSubstCompat σ Γ]
    {τ_f τ_p : BC.Ty}
    (h : relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p) :
    relatedMutb D Δ (BC.LftCtx.substLifetimesTight σ Γ)
      (σ α_l₀) (σ α_b₀)
      (τ_f.substLifetimes σ) (τ_p.substLifetimes σ) :=
  ⟨congrArg σ h.1,
    BC.Subtype.substLifetimes σ h.2⟩

def Capa.substLifetimes (σ : Lifetime → Lifetime) : Capa → Capa
  | .mut => .mut
  | .immut => .immut
  | .noShrDeref => .noShrDeref
  | .deref α => .deref (σ α)

private theorem Capa.substLifetimes_ne_mut
    (σ : Lifetime → Lifetime) {k : Capa} (h : k ≠ .mut) :
    k.substLifetimes σ ≠ .mut := by
  cases k with
  | «mut» => exact (h rfl).elim
  | immut => simp [Capa.substLifetimes]
  | noShrDeref => simp [Capa.substLifetimes]
  | deref α => simp [Capa.substLifetimes]

private theorem PlaceEval.substLifetimes
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {Ω : Env} {π π' : Path}
    [hcompat : LftSubstCompat σ Γ]
    {v v' : Value} {P : Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π') :
    PlaceEval (BC.LftCtx.substLifetimesTight σ Γ)
      (Ω.substLifetimes σ) π (v.substLifetimes σ) P
      (k.substLifetimes σ) (v'.substLifetimes σ) π' := by
  induction h with
  | ifThenElse hv hi ih =>
      subst hv
      simp only [Value.substLifetimes]
      exact .ifThenElse rfl ih
  | enterReservedLoan hv hk hi ih =>
      subst_vars
      simp only [Value.substLifetimes]
      refine .enterReservedLoan rfl ?_ ih
      rcases hk with hm | hi | hn | ⟨γ, hγ, hle⟩
      · exact Or.inl (congrArg (Capa.substLifetimes σ) hm)
      · exact Or.inr (Or.inl (congrArg (Capa.substLifetimes σ) hi))
      · exact Or.inr (Or.inr (Or.inl (congrArg (Capa.substLifetimes σ) hn)))
      · exact Or.inr (Or.inr (Or.inr ⟨σ γ, congrArg (Capa.substLifetimes σ) hγ,
          BC.LftLe.substLifetimesTight σ hle⟩))
  | enterActivatedResLoan hv hi ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .enterActivatedResLoan rfl ih
  | enterActivatedResBorrow hv hi ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .enterActivatedResBorrow rfl ih
  | cyclicResBorrow hv hP hk hloan hi ih =>
      subst_vars
      have hloan' := EnvRead.substLifetimes σ hloan
      simp only [Value.substLifetimes] at hloan' ⊢
      refine .cyclicResBorrow rfl rfl ?_ hloan' ih
      rcases hk with hm | hi | hn | ⟨γ, he, hle⟩
      · exact Or.inl (congrArg (Capa.substLifetimes σ) hm)
      · exact Or.inr (Or.inl (congrArg (Capa.substLifetimes σ) hi))
      · exact Or.inr (Or.inr (Or.inl (congrArg (Capa.substLifetimes σ) hn)))
      · exact Or.inr (Or.inr (Or.inr ⟨σ γ,
          congrArg (Capa.substLifetimes σ) he, BC.LftLe.substLifetimesTight σ hle⟩))
  | base hP hv =>
      subst_vars
      exact .base rfl rfl
  | derefBox hv hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .derefBox rfl rfl ih
  | derefMutBorrow hv hP hallow _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .derefMutBorrow rfl rfl (by
        rcases hallow with h | h | h
        · exact Or.inl (congrArg (Capa.substLifetimes σ) h)
        · exact Or.inr (Or.inl
            (congrArg (Capa.substLifetimes σ) h))
        · exact Or.inr (Or.inr
            (congrArg (Capa.substLifetimes σ) h))) ih
  | derefMutBorrowDerefCapa hv hP hk hle _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .derefMutBorrowDerefCapa rfl rfl
        rfl
        (BC.LftLe.substLifetimesTight σ hle) ih
  | derefShrBorrow hv hread hallow _ ih =>
      subst_vars
      have hread' := EnvRead.substLifetimes σ hread
      simp only [Value.substLifetimes] at hread'
      simp only [Value.substLifetimes]
      exact .derefShrBorrow rfl hread'
        (by
          rcases hallow with h | ⟨γ, hk, hle⟩
          · exact Or.inl (congrArg (Capa.substLifetimes σ) h)
          · exact Or.inr ⟨σ γ,
              congrArg (Capa.substLifetimes σ) hk,
              BC.LftLe.substLifetimesTight σ hle⟩) ih
  | enterSharedLoan hv hk _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .enterSharedLoan rfl
        (Capa.substLifetimes_ne_mut σ hk) ih
  | enterVirtualMutLoan hv hallow _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .enterVirtualMutLoan rfl (by
        rcases hallow with h | ⟨β, h⟩
        · exact Or.inl (congrArg (Capa.substLifetimes σ) h)
        · exact Or.inr ⟨σ β,
            congrArg (Capa.substLifetimes σ) h⟩) ih
  | enterFakeMutLoan hv _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .enterFakeMutLoan rfl ih
  | cyclicMutLoan hv hborrow _ ih =>
      subst_vars
      have hborrow' := EnvRead.substLifetimes σ hborrow
      simp only [Value.substLifetimes] at hborrow'
      simp only [Value.substLifetimes]
      exact .cyclicMutLoan rfl hborrow' ih
  | enterVirtualBottom hv _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .enterVirtualBottom rfl ih
  | enterDeadMutBorrow hv _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .enterDeadMutBorrow rfl ih
  | enterDeadShrBorrow hv _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .enterDeadShrBorrow rfl ih
  | fieldTuple hv hlookup hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .fieldTuple rfl (by
        simp [List.getElem?_map, hlookup]) rfl ih
  | fieldAdt hv hlookup hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .fieldAdt rfl (by
        simp [List.getElem?_map, hlookup]) rfl ih
  | fieldVariants hv hlookup hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .fieldVariants rfl (by
        simp [List.getElem?_map, hlookup]) rfl ih

private theorem Value.substLifetimes_eq_symbolic {σ : Lifetime → Lifetime}
    {v : Value} {s : SymbolicId} {vis : Bool} {lv : Literal}
    (h : v.substLifetimes σ = .lit (some (s, vis)) lv) :
    v = .lit (some (s, vis)) lv := by
  cases v with
  | lit q lv' =>
      simpa only [Value.substLifetimes] using h
  | deadMutBorrow _ _ _ _ _ opt | deadShrBorrow _ _ _ opt | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some v => simp only [Value.substLifetimes, reduceCtorEq] at h
  | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resLoan | resBorrow
  | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow
  | box | adt | variants | ifThenElse | fnPtr => simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_ifThenElse {σ : Lifetime → Lifetime}
    {v inner : Value} {s : SymbolicId} {b : Bool} {τ_i_0 τ : BC.Ty}
    (h : v.substLifetimes σ = .ifThenElse s b inner τ_i_0 τ) :
    ∃ inner₀ τ₀_i_0 τ₀, v = .ifThenElse s b inner₀ τ₀_i_0 τ₀ ∧
      inner₀.substLifetimes σ = inner ∧ τ₀_i_0.substLifetimes σ = τ_i_0 ∧
      τ₀.substLifetimes σ = τ := by
  cases v with
  | ifThenElse s' b' inner₀ τ'_i_0 τ₀ =>
      simp only [Value.substLifetimes, Value.ifThenElse.injEq] at h
      obtain ⟨rfl, rfl, hi, hi₀, ht⟩ := h
      exact ⟨inner₀, τ'_i_0, τ₀, rfl, hi, hi₀, ht⟩
  | deadMutBorrow _ _ _ _ _ opt | deadShrBorrow _ _ _ opt | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some v => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resLoan | resBorrow
  | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow
  | box | adt | variants | fnPtr => simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_box {σ : Lifetime → Lifetime}
    {v : Value} {w : Value}
    (h : v.substLifetimes σ = .box w) :
    ∃ w₀, v = .box w₀ ∧ w₀.substLifetimes σ = w := by
  cases v with
  | box w₀ =>
      simp only [Value.substLifetimes, Value.box.injEq] at h
      exact ⟨w₀, rfl, h⟩
  | deadMutBorrow _ _ _ _ _ opt | deadShrBorrow _ _ _ opt | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resLoan | resBorrow
  | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | adt | variants
  | ifThenElse | fnPtr =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_bot {σ : Lifetime → Lifetime}
    {v : Value} {τ : BC.Ty} {w : Value}
    (h : v.substLifetimes σ = .bot (some w) τ) :
    ∃ τ' w₀, v = .bot (some w₀) τ' ∧ w₀.substLifetimes σ = w := by
  cases v with
  | bot opt τ' =>
      cases opt with
      | none => simp [Value.substLifetimes] at h
      | some w₀ =>
          simp only [Value.substLifetimes, Value.bot.injEq, Option.some.injEq] at h
          exact ⟨τ', w₀, rfl, h.1⟩
  | deadMutBorrow _ _ _ _ _ opt | deadShrBorrow _ _ _ opt =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resLoan | resBorrow
  | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box | adt | variants
  | ifThenElse | fnPtr =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_deadMutBorrowSome {σ : Lifetime → Lifetime}
    {v : Value} {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {w : Value}
    (h : v.substLifetimes σ = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some w)) :
    ∃ α' τ'_p_0 τ'_p τ'_c_0 τ'_c w₀,
      v = .deadMutBorrow α' τ'_p_0 τ'_p τ'_c_0 τ'_c (some w₀) ∧ w₀.substLifetimes σ = w := by
  cases v with
  | deadMutBorrow α' a b c d opt =>
      cases opt with
      | none => simp [Value.substLifetimes] at h
      | some w₀ =>
          simp only [Value.substLifetimes, Value.deadMutBorrow.injEq, Option.some.injEq] at h
          exact ⟨α', a, b, c, d, w₀, rfl, h.2.2.2.2.2⟩
  | deadShrBorrow _ _ _ opt | bot opt _ =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resLoan | resBorrow
  | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box | adt | variants
  | ifThenElse | fnPtr =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_deadShrBorrowSome {σ : Lifetime → Lifetime}
    {v : Value} {α : Option Lifetime} {τ₀ τ : BC.Ty} {w : Value}
    (h : v.substLifetimes σ = .deadShrBorrow α τ₀ τ (some w)) :
    ∃ α' τ'₀ τ' w₀, v = .deadShrBorrow α' τ'₀ τ' (some w₀) ∧ w₀.substLifetimes σ = w := by
  cases v with
  | deadShrBorrow α' a b opt =>
      cases opt with
      | none => simp [Value.substLifetimes] at h
      | some w₀ =>
          simp only [Value.substLifetimes, Value.deadShrBorrow.injEq, Option.some.injEq] at h
          exact ⟨α', a, b, w₀, rfl, h.2.2.2⟩
  | deadMutBorrow _ _ _ _ _ opt | bot opt _ =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resLoan | resBorrow
  | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box | adt | variants
  | ifThenElse | fnPtr =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_shrLoan {σ : Lifetime → Lifetime}
    {v : Value} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {w : Value}
    (h : v.substLifetimes σ = .shrLoan vis ℓ α w) :
    ∃ α' w₀, v = .shrLoan vis ℓ α' w₀ ∧ α'.map σ = α ∧ w₀.substLifetimes σ = w := by
  cases v with
  | shrLoan vis' ℓ' α' w₀ =>
      simp only [Value.substLifetimes, Value.shrLoan.injEq] at h
      obtain ⟨rfl, rfl, hα, hw⟩ := h
      exact ⟨α', w₀, rfl, hα, hw⟩
  | deadMutBorrow _ _ _ _ _ opt | deadShrBorrow _ _ _ opt | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrBorrow | resLoan | resBorrow | activatedResLoan
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box | adt | variants | ifThenElse
  | fnPtr =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_virtualMutLoan {σ : Lifetime → Lifetime}
    {v : Value} {α₀ α : Lifetime} {w : Value} {τ_f : BC.Ty}
    {τs : List BC.Ty}
    (h : v.substLifetimes σ = .virtualMutLoan α₀ α w τ_f τs) :
    ∃ α₀' α' w₀ τ_f' τs', v = .virtualMutLoan α₀' α' w₀ τ_f' τs' ∧
      w₀.substLifetimes σ = w := by
  cases v with
  | virtualMutLoan α₀' α' w₀ τ_f' τs' =>
      simp only [Value.substLifetimes, Value.virtualMutLoan.injEq] at h
      exact ⟨α₀', α', w₀, τ_f', τs', rfl, h.2.2.1⟩
  | deadMutBorrow _ _ _ _ _ opt | deadShrBorrow _ _ _ opt | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | fakeMutLoan | shrLoan | shrBorrow | resLoan | resBorrow | activatedResLoan
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box | adt | variants | ifThenElse
  | fnPtr =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_fakeMutLoan {σ : Lifetime → Lifetime}
    {v : Value} {α : Option Lifetime} {w : Value}
    (h : v.substLifetimes σ = .fakeMutLoan α w) :
    ∃ α' w₀, v = .fakeMutLoan α' w₀ ∧ w₀.substLifetimes σ = w := by
  cases v with
  | fakeMutLoan α' w₀ =>
      simp only [Value.substLifetimes, Value.fakeMutLoan.injEq] at h
      exact ⟨α', w₀, rfl, h.2⟩
  | deadMutBorrow _ _ _ _ _ opt | deadShrBorrow _ _ _ opt | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | shrLoan | shrBorrow | resLoan | resBorrow | activatedResLoan
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box | adt | variants | ifThenElse
  | fnPtr =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_activatedResBorrow {σ : Lifetime → Lifetime}
    {v : Value} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {w : Value}
    (h : v.substLifetimes σ = .activatedResBorrow α τ_p β τ_f w) :
    ∃ α' τ_p' β' τ_f' w₀, v = .activatedResBorrow α' τ_p' β' τ_f' w₀ ∧
      w₀.substLifetimes σ = w := by
  cases v with
  | activatedResBorrow α' τ_p' β' τ_f' w₀ =>
      simp only [Value.substLifetimes, Value.activatedResBorrow.injEq] at h
      exact ⟨α', τ_p', β', τ_f', w₀, rfl, h.2.2.2.2⟩
  | deadMutBorrow _ _ _ _ _ opt | deadShrBorrow _ _ _ opt | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resLoan | resBorrow
  | activatedResLoan | cyclicResLoan | cyclicResBorrow | box | adt | variants | ifThenElse
  | fnPtr =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_activatedResLoan {σ : Lifetime → Lifetime}
    {v : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} {w : Value}
    (h : v.substLifetimes σ = .activatedResLoan α τ_p τ_c β τ_f w) :
    ∃ α' τ_p' τ_c' β' τ_f' w₀, v = .activatedResLoan α' τ_p' τ_c' β' τ_f' w₀ ∧
      w₀.substLifetimes σ = w := by
  cases v with
  | activatedResLoan α' τ_p' τ_c' β' τ_f' w₀ =>
      simp only [Value.substLifetimes, Value.activatedResLoan.injEq] at h
      exact ⟨α', τ_p', τ_c', β', τ_f', w₀, rfl, h.2.2.2.2.2⟩
  | deadMutBorrow _ _ _ _ _ opt | deadShrBorrow _ _ _ opt | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resLoan | resBorrow
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box | adt | variants | ifThenElse
  | fnPtr =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_cyclicResBorrow {σ : Lifetime → Lifetime}
    {v : Value} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
    {β : Option Lifetime} {τ_f_0 τ_f τ_p : BC.Ty} {τs : List BC.Ty}
    (h : v.substLifetimes σ = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs) :
    ∃ Α_c' β₀' β' τ_f_0' τ_f' τ_p' τs',
      v = .cyclicResBorrow ℓ Α_c' β₀' β' τ_f_0' τ_f' τ_p' τs' ∧
      Α_c'.image (Option.map σ) = Α_c ∧ σ β₀' = β₀ := by
  cases v with
  | cyclicResBorrow ℓ' Α_c' β₀' β' τ_f_0' τ_f' τ_p' τs' =>
      simp only [Value.substLifetimes, Value.cyclicResBorrow.injEq] at h
      obtain ⟨rfl, hA, hβ₀, -⟩ := h
      exact ⟨Α_c', β₀', β', τ_f_0', τ_f', τ_p', τs', rfl, hA, hβ₀⟩
  | deadMutBorrow _ _ _ _ _ opt | deadShrBorrow _ _ _ opt | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resLoan | resBorrow
  | activatedResLoan | activatedResBorrow | cyclicResLoan | box | adt | variants | ifThenElse
  | fnPtr =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_cyclicResLoan {σ : Lifetime → Lifetime}
    {v : Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty} {w : Value}
    (h : v.substLifetimes σ = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs w) :
    ∃ Α_c' β₀' β' τ_f' τs' w₀, v = .cyclicResLoan vis ℓ Α_c' β₀' β' τ_f' τs' w₀ ∧
      Α_c'.image (Option.map σ) = Α_c ∧ σ β₀' = β₀ ∧ w₀.substLifetimes σ = w := by
  cases v with
  | cyclicResLoan vis' ℓ' Α_c' β₀' β' τ_f' τs' w₀ =>
      simp only [Value.substLifetimes, Value.cyclicResLoan.injEq] at h
      obtain ⟨rfl, rfl, hA, hβ₀, -, -, -, hw⟩ := h
      exact ⟨Α_c', β₀', β', τ_f', τs', w₀, rfl, hA, hβ₀, hw⟩
  | deadMutBorrow _ _ _ _ _ opt | deadShrBorrow _ _ _ opt | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resLoan | resBorrow
  | activatedResLoan | activatedResBorrow | cyclicResBorrow | box | adt | variants | ifThenElse
  | fnPtr =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_resLoan {σ : Lifetime → Lifetime}
    {v : Value} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {w : Value}
    (h : v.substLifetimes σ = .resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs) :
    ∃ α₀' α' τ_p' w₀ β₀' β' τ_f' τs',
      v = .resLoan res ℓ α₀' α' τ_p' w₀ vis β₀' β' τ_f' τs' ∧
      σ α₀' = α₀ ∧ w₀.substLifetimes σ = w := by
  cases v with
  | resLoan res' ℓ' α₀' α' τ_p' w₀ vis' β₀' β' τ_f' τs' =>
      simp only [Value.substLifetimes, Value.resLoan.injEq] at h
      obtain ⟨rfl, rfl, hα₀, -, -, hw, rfl, -⟩ := h
      exact ⟨α₀', α', τ_p', w₀, β₀', β', τ_f', τs', rfl, hα₀, hw⟩
  | deadMutBorrow _ _ _ _ _ opt | deadShrBorrow _ _ _ opt | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResLoan
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box | adt | variants | ifThenElse
  | fnPtr =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_tuple {σ : Lifetime → Lifetime}
    {v : Value} {ws : List Value}
    (h : v.substLifetimes σ = .tuple ws) :
    ∃ ws₀, v = .tuple ws₀ ∧ ws₀.map (Value.substLifetimes σ) = ws := by
  cases v with
  | tuple ws₀ =>
      simp only [Value.substLifetimes, Value.tuple.injEq] at h
      exact ⟨ws₀, rfl, h⟩
  | deadMutBorrow _ _ _ _ _ opt | deadShrBorrow _ _ _ opt | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | resLoan | resBorrow | activatedResLoan
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box | adt | variants | ifThenElse
  | fnPtr =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_adt {σ : Lifetime → Lifetime}
    {v : Value} {T : String} {n : Nat} {cons : Bool}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Ty} {ws : List Value}
    (h : v.substLifetimes σ = .adt T n cons αs? τs ws) :
    ∃ αs?' τs' ws₀, v = .adt T n cons αs?' τs' ws₀ ∧
      ws₀.map (Value.substLifetimes σ) = ws := by
  cases v with
  | adt T' n' cons' αs?' τs' ws₀ =>
      simp only [Value.substLifetimes, Value.adt.injEq] at h
      obtain ⟨rfl, rfl, rfl, -, -, hw⟩ := h
      exact ⟨αs?', τs', ws₀, rfl, hw⟩
  | deadMutBorrow _ _ _ _ _ opt | deadShrBorrow _ _ _ opt | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resLoan | resBorrow
  | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box
  | ifThenElse | fnPtr | variants =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_variants {σ : Lifetime → Lifetime}
    {v : Value} {T : String} {n : Nat} {τs : List BC.Ty} {ws : List Value}
    {V : List (Option (List BC.Ty))}
    (h : v.substLifetimes σ = .variants T n τs ws V) :
    ∃ τs' ws₀ V', v = .variants T n τs' ws₀ V' ∧
      ws₀.map (Value.substLifetimes σ) = ws := by
  cases v with
  | variants T' n' τs' ws₀ V' =>
      simp only [Value.substLifetimes, Value.variants.injEq] at h
      obtain ⟨rfl, rfl, -, hw, -⟩ := h
      exact ⟨τs', ws₀, V', rfl, hw⟩
  | deadMutBorrow _ _ _ _ _ opt | deadShrBorrow _ _ _ opt | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resLoan | resBorrow
  | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box
  | ifThenElse | fnPtr | adt =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

/-- Reflecting a capability-`deref` place evaluation of a substituted
    environment back to the original environment, for the preimage of the
    starting value. The cyclic jumps use the WF pairing of cyclic halves and
    the uniqueness of loans/borrows to recover the original stored sets. -/
private theorem PlaceEval.substLifetimes_inv
    (σ : Lifetime → Lifetime) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    [hcompat : LftSubstCompat σ Γ] {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) {g : Lifetime}
    {π π' : Path} {v v' : Value} {P : Projs} {k : Capa}
    (h : PlaceEval (BC.LftCtx.substLifetimesTight σ Γ) (Ω.substLifetimes σ)
      π v P k v' π')
    (hk : k = .deref (σ g)) {v₀ : Value} (hv₀ : v₀.substLifetimes σ = v)
    (hr : EnvRead Ω π v₀) :
    ∃ w, PlaceEval Γ Ω π v₀ P (.deref g) w π' := by
  induction h generalizing v₀ with
  | base hP hv =>
      subst hP
      exact ⟨v₀, .base rfl rfl⟩
  | ifThenElse hsrc _ ih =>
      subst hsrc
      obtain ⟨i₀, _, _, rfl, hi, -, -⟩ := Value.substLifetimes_eq_ifThenElse hv₀
      have hr' := PlaceEval.read_endpoint (Γ := Γ) (P := []) (k := .immut)
        (.ifThenElse rfl (.base rfl rfl)) hr
      obtain ⟨w, hw⟩ := ih hk hi hr'
      exact ⟨w, .ifThenElse rfl hw⟩
  | derefBox hv hP _ ih =>
      subst hv hP
      obtain ⟨w₀, rfl, hw₀⟩ := Value.substLifetimes_eq_box hv₀
      have hr' := PlaceEval.read_endpoint (Γ := Γ) (k := .immut)
        (.derefBox rfl rfl (.base rfl rfl)) hr
      obtain ⟨w, hw⟩ := ih hk hw₀ hr'
      exact ⟨w, .derefBox rfl rfl hw⟩
  | derefMutBorrow hv hP hallow _ ih =>
      subst hk
      rcases hallow with hm | hm | hm
      · cases hm
      · cases hm
      · cases hm
  | derefMutBorrowDerefCapa hv hP hk' hle _ ih =>
      subst hv hP hk
      obtain ⟨α₀', α', τ_p_0', τ_p', v_c', rfl, hα₀, -, -, -, hv_c⟩ :=
        Value.substLifetimes_eq_mutBorrow hv₀
      injection hk' with hγ
      subst hγ hα₀
      have hr' := PlaceEval.read_endpoint (Γ := Γ) (k := .mut)
        (.derefMutBorrow rfl rfl (Or.inl rfl) (.base rfl rfl)) hr
      obtain ⟨w, hw⟩ := ih rfl hv_c hr'
      exact ⟨w, .derefMutBorrowDerefCapa rfl rfl rfl
        (BC.LftLe.substLifetimesTight_inv hle) hw⟩
  | derefShrBorrow hv hread hallow _ ih =>
      subst hv hk
      obtain ⟨α₀', τ₀', α', τ', rfl, hα₀, -, -, -⟩ :=
        Value.substLifetimes_eq_shrBorrow hv₀
      obtain ⟨l₀, hl₀, hl⟩ := EnvRead.substLifetimes_inv σ hread
      obtain ⟨β', vl₀, rfl, -, hvl⟩ := Value.substLifetimes_eq_shrLoan hl
      have hr' := PlaceEval.read_endpoint (Γ := Γ) (P := []) (k := .immut)
        (.enterSharedLoan rfl (fun hm => by cases hm) (.base rfl rfl)) hl₀
      obtain ⟨w, hw⟩ := ih rfl hvl hr'
      refine ⟨w, .derefShrBorrow rfl hl₀ ?_ hw⟩
      rcases hallow with hm | ⟨γ, hγ, hle⟩
      · cases hm
      · injection hγ with hγ
        subst hγ hα₀
        exact Or.inr ⟨g, rfl, BC.LftLe.substLifetimesTight_inv hle⟩
  | enterSharedLoan hv _ _ ih =>
      subst hv
      obtain ⟨α', w₀, rfl, -, hw₀⟩ := Value.substLifetimes_eq_shrLoan hv₀
      have hr' := PlaceEval.read_endpoint (Γ := Γ) (P := []) (k := .immut)
        (.enterSharedLoan rfl (fun hm => by cases hm) (.base rfl rfl)) hr
      obtain ⟨w, hw⟩ := ih hk hw₀ hr'
      exact ⟨w, .enterSharedLoan rfl (fun hm => by cases hm) hw⟩
  | enterVirtualMutLoan hv _ _ ih =>
      subst hv
      obtain ⟨α₀', α', w₀, τ_f', τs', rfl, hw₀⟩ := Value.substLifetimes_eq_virtualMutLoan hv₀
      have hr' := PlaceEval.read_endpoint (Γ := Γ) (P := []) (k := .immut)
        (.enterVirtualMutLoan rfl (Or.inl rfl) (.base rfl rfl)) hr
      obtain ⟨w, hw⟩ := ih hk hw₀ hr'
      exact ⟨w, .enterVirtualMutLoan rfl (Or.inr ⟨g, rfl⟩) hw⟩
  | enterFakeMutLoan hv _ ih =>
      subst hv
      obtain ⟨α', w₀, rfl, hw₀⟩ := Value.substLifetimes_eq_fakeMutLoan hv₀
      have hr' := PlaceEval.read_endpoint (Γ := Γ) (P := []) (k := .immut)
        (.enterFakeMutLoan rfl (.base rfl rfl)) hr
      obtain ⟨w, hw⟩ := ih hk hw₀ hr'
      exact ⟨w, .enterFakeMutLoan rfl hw⟩
  | cyclicMutLoan hv hborrow _ ih =>
      subst hv
      obtain ⟨Α₀, α', τ_f', τs', rfl, -, -, -, -⟩ :=
        Value.substLifetimes_eq_cyclicMutLoan hv₀
      obtain ⟨b₀, hb₀, hb⟩ := EnvRead.substLifetimes_inv σ hborrow
      obtain ⟨Α₁, β', τ_p'_0, τ_p', τ_c'_0, τ_c', v_c₀, rfl, -, -, -, -, -, -, hv_c⟩ :=
        Value.substLifetimes_eq_cyclicMutBorrow hb
      obtain ⟨π_b', β'', τ_p''_0, τ_p'', τ_c''_0, τ_c'', v_c', hb', -⟩ := hwf.cmlToCmb hr
      obtain rfl := hwf.cmbUnique hb₀ hb'
      cases EnvRead.det hb₀ hb'
      have hr' := PlaceEval.read_endpoint (Γ := Γ) (P := []) (k := .immut)
        (.cyclicMutLoan rfl hb₀ (.base rfl rfl)) hr
      obtain ⟨w, hw⟩ := ih hk hv_c hr'
      exact ⟨w, .cyclicMutLoan rfl hb₀ hw⟩
  | enterVirtualBottom hv _ ih =>
      subst hv
      obtain ⟨τ', w₀, rfl, hw₀⟩ := Value.substLifetimes_eq_bot hv₀
      have hr' := PlaceEval.read_endpoint (Γ := Γ) (P := []) (k := .immut)
        (.enterVirtualBottom rfl (.base rfl rfl)) hr
      obtain ⟨w, hw⟩ := ih hk hw₀ hr'
      exact ⟨w, .enterVirtualBottom rfl hw⟩
  | enterDeadMutBorrow hv _ ih =>
      subst hv
      obtain ⟨α', a, b, c, d, w₀, rfl, hw₀⟩ := Value.substLifetimes_eq_deadMutBorrowSome hv₀
      have hr' := PlaceEval.read_endpoint (Γ := Γ) (P := []) (k := .immut)
        (.enterDeadMutBorrow rfl (.base rfl rfl)) hr
      obtain ⟨w, hw⟩ := ih hk hw₀ hr'
      exact ⟨w, .enterDeadMutBorrow rfl hw⟩
  | enterDeadShrBorrow hv _ ih =>
      subst hv
      obtain ⟨α', a, b, w₀, rfl, hw₀⟩ := Value.substLifetimes_eq_deadShrBorrowSome hv₀
      have hr' := PlaceEval.read_endpoint (Γ := Γ) (P := []) (k := .immut)
        (.enterDeadShrBorrow rfl (.base rfl rfl)) hr
      obtain ⟨w, hw⟩ := ih hk hw₀ hr'
      exact ⟨w, .enterDeadShrBorrow rfl hw⟩
  | enterActivatedResBorrow hv _ ih =>
      subst hv
      obtain ⟨α', τ_p', β', τ_f', w₀, rfl, hw₀⟩ :=
        Value.substLifetimes_eq_activatedResBorrow hv₀
      have hr' := PlaceEval.read_endpoint (Γ := Γ) (P := []) (k := .immut)
        (.enterActivatedResBorrow rfl (.base rfl rfl)) hr
      obtain ⟨w, hw⟩ := ih hk hw₀ hr'
      exact ⟨w, .enterActivatedResBorrow rfl hw⟩
  | cyclicResBorrow hv hP hk' hloan _ ih =>
      subst hv hP hk
      obtain ⟨Α₀, β₀', β', τ_f_0', τ_f', τ_p', τs', rfl, -, hβ₀⟩ :=
        Value.substLifetimes_eq_cyclicResBorrow hv₀
      obtain ⟨l₀, hl₀, hl⟩ := EnvRead.substLifetimes_inv σ hloan
      obtain ⟨Α₁, β₀'', β'', τ_f'', τs'', v_c₀, rfl, -, -, hv_c⟩ :=
        Value.substLifetimes_eq_cyclicResLoan hl
      obtain ⟨π_l', vis', β_l, τ_f_l, τ_s_l, v_c', hl', -⟩ := hwf.crbToCrl hr
      obtain rfl := hwf.loanUnique hl₀ hl' rfl rfl
      cases EnvRead.det hl₀ hl'
      have hr' := PlaceEval.read_endpoint (Γ := Γ) (k := .mut)
        (.cyclicResBorrow rfl rfl (Or.inl rfl) hl₀ (.base rfl rfl)) hr
      obtain ⟨w, hw⟩ := ih rfl hv_c hr'
      refine ⟨w, .cyclicResBorrow rfl rfl ?_ hl₀ hw⟩
      rcases hk' with hm | hm | hm | ⟨γ, hγ, hle⟩
      · cases hm
      · cases hm
      · cases hm
      · injection hγ with hγ
        subst hγ hβ₀
        exact Or.inr (Or.inr (Or.inr ⟨g, rfl, BC.LftLe.substLifetimesTight_inv hle⟩))
  | enterReservedLoan hv hk' _ ih =>
      subst hv hk
      obtain ⟨α₀', α', τ_p', w₀, β₀', β', τ_f', τs', rfl, hα₀, hw₀⟩ :=
        Value.substLifetimes_eq_resLoan hv₀
      have hr' := PlaceEval.read_endpoint (Γ := Γ) (P := []) (k := .mut)
        (.enterReservedLoan rfl (Or.inl rfl) (.base rfl rfl)) hr
      obtain ⟨w, hw⟩ := ih rfl hw₀ hr'
      refine ⟨w, .enterReservedLoan rfl ?_ hw⟩
      rcases hk' with hm | hm | hm | ⟨γ, hγ, hle⟩
      · cases hm
      · cases hm
      · cases hm
      · injection hγ with hγ
        subst hγ hα₀
        exact Or.inr (Or.inr (Or.inr ⟨g, rfl, BC.LftLe.substLifetimesTight_inv hle⟩))
  | enterActivatedResLoan hv _ ih =>
      subst hv
      obtain ⟨α', τ_p', τ_c', β', τ_f', w₀, rfl, hw₀⟩ :=
        Value.substLifetimes_eq_activatedResLoan hv₀
      have hr' := PlaceEval.read_endpoint (Γ := Γ) (P := []) (k := .immut)
        (.enterActivatedResLoan rfl (.base rfl rfl)) hr
      obtain ⟨w, hw⟩ := ih hk hw₀ hr'
      exact ⟨w, .enterActivatedResLoan rfl hw⟩
  | fieldTuple hv hlookup hP _ ih =>
      subst hv hP
      obtain ⟨ws₀, rfl, hws⟩ := Value.substLifetimes_eq_tuple hv₀
      subst hws
      rw [List.getElem?_map] at hlookup
      obtain ⟨w₀, hget, hw₀⟩ := Option.map_eq_some_iff.mp hlookup
      have hr' := PlaceEval.read_endpoint (Γ := Γ) (k := .immut)
        (.fieldTuple rfl hget rfl (.base rfl rfl)) hr
      obtain ⟨w, hw⟩ := ih hk hw₀ hr'
      exact ⟨w, .fieldTuple rfl hget rfl hw⟩
  | fieldAdt hv hlookup hP _ ih =>
      subst hv hP
      obtain ⟨αs?', τs', ws₀, rfl, hws⟩ := Value.substLifetimes_eq_adt hv₀
      subst hws
      rw [List.getElem?_map] at hlookup
      obtain ⟨w₀, hget, hw₀⟩ := Option.map_eq_some_iff.mp hlookup
      have hr' := PlaceEval.read_endpoint (Γ := Γ) (k := .immut)
        (.fieldAdt rfl hget rfl (.base rfl rfl)) hr
      obtain ⟨w, hw⟩ := ih hk hw₀ hr'
      exact ⟨w, .fieldAdt rfl hget rfl hw⟩
  | fieldVariants hv hlookup hP _ ih =>
      subst hv hP
      obtain ⟨τs', ws₀, V', rfl, hws⟩ := Value.substLifetimes_eq_variants hv₀
      subst hws
      rw [List.getElem?_map] at hlookup
      obtain ⟨w₀, hget, hw₀⟩ := Option.map_eq_some_iff.mp hlookup
      have hr' := PlaceEval.read_endpoint (Γ := Γ) (k := .immut)
        (.fieldVariants rfl hget rfl (.base rfl rfl)) hr
      obtain ⟨w, hw⟩ := ih hk hw₀ hr'
      exact ⟨w, .fieldVariants rfl hget rfl hw⟩

private theorem Env.WellFormedAndLive.substLifetimes {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime)
    (hcompat : LftSubstCompat σ Γ)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (h : Env.WellFormedAndLive D Δ Γ Ω) :
    Env.WellFormedAndLive D Δ (BC.LftCtx.substLifetimesTight σ Γ)
      (Ω.substLifetimes σ) := by
  refine
    { declsWf := h.declsWf
      tyVarsWf := h.tyVarsWf.withLifetimes (by
        intro name τ hlookup
        exact BC.Ty.AllFrozen.substCtx_fixed hcompat hfixes Γ.frozenLive
          (h.tyVarsWf.frozen hlookup)) (by
        intro name hconstraint
        obtain ⟨τ, hlookup, hforget⟩ :=
          h.tyVarsWf.forget hconstraint
        exact ⟨τ, hlookup, hforget.mono
          (BC.Ctx.Le.frozenOnly_subst_fixed hcompat hfixes Γ.frozenLive)⟩)
      bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      cmlToCmb := ?_
      cmbToCml := ?_
      rlToRb := by
        intro π res vis ℓ a₀ b₀ β α p f ts c hr
        obtain ⟨v₀, hr₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
        cases v₀ with
        | resLoan res₀ ℓ₀ a₀₀ a p₀ c₀ vis₀ b₀₀ b f₀ ts₀ =>
            simp only [Value.substLifetimes, Value.resLoan.injEq] at hv
            rcases hv with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            obtain ⟨ρ, res_b, ab, bb, pb, fb₀, fb, tsb, hb, hp, hf⟩ := h.rlToRb hr₀
            refine ⟨ρ, res_b, σ ab, bb.map σ, pb.substLifetimes σ, fb₀.substLifetimes σ,
              fb.substLifetimes σ,
              tsb.map (BC.Ty.substLifetimes σ), ?_, ?_, ?_⟩
            · simpa only [Value.substLifetimes] using EnvRead.substLifetimes σ hb
            · simpa only [Finset.image_empty] using BC.Subtype.substLifetimes σ hp
            · simpa only [Finset.image_empty] using BC.Subtype.substLifetimes σ hf
        | deadMutBorrow _ _ _ _ _ opt | deadShrBorrow _ _ _ opt =>
            cases opt with
            | none => simp [Value.substLifetimes] at hv
            | some => simp [Value.substLifetimes] at hv
        | bot opt _ =>
            cases opt with
            | none => simp [Value.substLifetimes] at hv
            | some => simp [Value.substLifetimes] at hv
        | lit | var | tuple | box | adt | variants | mutLoan | mutBorrow | shrLoan | shrBorrow
        | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | resBorrow
        | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | ifThenElse
        | fnPtr =>
            simp [Value.substLifetimes] at hv
      rbToRl := by
        intro π res_b ℓ a₀ a b₀ b p f_0 f ts hr
        obtain ⟨v₀, hr₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
        cases v₀ with
        | resBorrow res_b₀ ℓ₀ a₀₀ a₁ p₀ ts₀ b₀₀ b₁ f₀₀ f₀ =>
            simp only [Value.substLifetimes, Value.resBorrow.injEq] at hv
            rcases hv with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            obtain ⟨ρ, res, vis, al, bl, pl, fl, tsl, c, hl, hp, hf⟩ := h.rbToRl hr₀
            refine ⟨ρ, res, vis, al.map σ, bl.map σ, pl.substLifetimes σ, fl.substLifetimes σ,
              tsl.map (BC.Ty.substLifetimes σ), c.substLifetimes σ, ?_, ?_, ?_⟩
            · simpa only [Value.substLifetimes] using EnvRead.substLifetimes σ hl
            · simpa only [Finset.image_empty] using BC.Subtype.substLifetimes σ hp
            · simpa only [Finset.image_empty] using BC.Subtype.substLifetimes σ hf
        | deadMutBorrow _ _ _ _ _ opt | deadShrBorrow _ _ _ opt =>
            cases opt with
            | none => simp [Value.substLifetimes] at hv
            | some => simp [Value.substLifetimes] at hv
        | bot opt _ =>
            cases opt with
            | none => simp [Value.substLifetimes] at hv
            | some => simp [Value.substLifetimes] at hv
        | lit | var | tuple | box | adt | variants | mutLoan | mutBorrow | shrLoan | shrBorrow
        | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | resLoan
        | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | ifThenElse
        | fnPtr =>
            simp [Value.substLifetimes] at hv
      crlToCrb := by
        intro π vis ℓ A b₀ b f ts c hr
        obtain ⟨v₀, hr₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
        cases v₀ with
        | cyclicResLoan vis₀ ℓ₀ Α_c b₀₀ b₁ f₀ ts₀ c₀ =>
            simp only [Value.substLifetimes, Value.cyclicResLoan.injEq] at hv
            rcases hv with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            obtain ⟨ρ, bb, fb₀, fb, p, tsb, hb, ht, hf⟩ := h.crlToCrb hr₀
            refine ⟨ρ, bb.map σ, fb₀.substLifetimes σ, fb.substLifetimes σ, p.substLifetimes σ,
              tsb.map (BC.Ty.substLifetimes σ), ?_, ?_, ?_⟩
            · simpa only [Value.substLifetimes] using EnvRead.substLifetimes σ hb
            · simpa only [Finset.image_empty] using HasType.substLifetimes σ ht
            · simpa only [Finset.image_empty] using BC.Subtype.substLifetimes σ hf
        | deadMutBorrow _ _ _ _ _ opt | deadShrBorrow _ _ _ opt =>
            cases opt with
            | none => simp [Value.substLifetimes] at hv
            | some => simp [Value.substLifetimes] at hv
        | bot opt _ =>
            cases opt with
            | none => simp [Value.substLifetimes] at hv
            | some => simp [Value.substLifetimes] at hv
        | lit | var | tuple | box | adt | variants | mutLoan | mutBorrow | shrLoan | shrBorrow
        | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | resLoan
        | activatedResLoan | activatedResBorrow | resBorrow | cyclicResBorrow | ifThenElse
        | fnPtr =>
            simp [Value.substLifetimes] at hv
      crbToCrl := by
        intro π ℓ A b₀ b f_0 f p ts hr
        obtain ⟨v₀, hr₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
        cases v₀ with
        | cyclicResBorrow ℓ₀ Α_c b₀₀ b₁ f₀₀ f₀ p₀ ts₀ =>
            simp only [Value.substLifetimes, Value.cyclicResBorrow.injEq] at hv
            rcases hv with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            obtain ⟨ρ, vis, bl, fl, tsl, c, hl, ht, hf⟩ := h.crbToCrl hr₀
            refine ⟨ρ, vis, σ bl, fl.substLifetimes σ,
              tsl.map (BC.Ty.substLifetimes σ), c.substLifetimes σ, ?_, ?_, ?_⟩
            · simpa only [Value.substLifetimes] using EnvRead.substLifetimes σ hl
            · simpa only [Finset.image_empty] using HasType.substLifetimes σ ht
            · simpa only [Finset.image_empty] using BC.Subtype.substLifetimes σ hf
        | deadMutBorrow _ _ _ _ _ opt | deadShrBorrow _ _ _ opt =>
            cases opt with
            | none => simp [Value.substLifetimes] at hv
            | some => simp [Value.substLifetimes] at hv
        | bot opt _ =>
            cases opt with
            | none => simp [Value.substLifetimes] at hv
            | some => simp [Value.substLifetimes] at hv
        | lit | var | tuple | box | adt | variants | mutLoan | mutBorrow | shrLoan | shrBorrow
        | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | resLoan
        | activatedResLoan | activatedResBorrow | resBorrow | cyclicResLoan | ifThenElse | fnPtr =>
            simp [Value.substLifetimes] at hv
      loanUnique := ?_
      borrowUnique := ?_
      symbolicAgreement := fun hr hr' => by
        obtain ⟨v₀, h₀, he₀⟩ := EnvRead.substLifetimes_inv σ hr
        obtain ⟨v₁, h₁, he₁⟩ := EnvRead.substLifetimes_inv σ hr'
        rw [Value.substLifetimes_eq_symbolic he₀] at h₀
        rw [Value.substLifetimes_eq_symbolic he₁] at h₁
        exact h.symbolicAgreement h₀ h₁
      symbolicConditionalAgreement := fun hr hr' => by
        obtain ⟨v₀, h₀, he₀⟩ := EnvRead.substLifetimes_inv σ hr
        obtain ⟨v₁, h₁, he₁⟩ := EnvRead.substLifetimes_inv σ hr'
        rw [Value.substLifetimes_eq_symbolic he₀] at h₀
        obtain ⟨_, _, _, hv, -, -, -⟩ := Value.substLifetimes_eq_ifThenElse he₁
        rw [hv] at h₁
        exact h.symbolicConditionalAgreement h₀ h₁
      conditionalAgreement := fun hr hr' => by
        obtain ⟨v₀, h₀, he₀⟩ := EnvRead.substLifetimes_inv σ hr
        obtain ⟨v₁, h₁, he₁⟩ := EnvRead.substLifetimes_inv σ hr'
        obtain ⟨_, _, _, hv₀, -, -, -⟩ :=
          Value.substLifetimes_eq_ifThenElse he₀
        obtain ⟨_, _, _, hv₁, -, -, -⟩ :=
          Value.substLifetimes_eq_ifThenElse he₁
        rw [hv₀] at h₀
        rw [hv₁] at h₁
        exact h.conditionalAgreement h₀ h₁
      sbToSl := ?_
      allLive := ?_ }
  · intro p hp
    rw [Env.bindings_substLifetimes] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨b, v⟩ := q
    exact Value.WellFormed.substLifetimes h.declsWf σ hcompat hfixes
      Γ.frozenLive h.tyVarsWf.frozen
      (h.bindingsWf (b, v) hq) (h.allLive (b, v) hq)
  · intro π_l vis ℓ α_l₀ α_l τ_f τs hread
    obtain ⟨v₀, hread₀, hv₀⟩ := EnvRead.substLifetimes_inv σ hread
    obtain ⟨α_l₀', α_l', τ_f', τs', rfl, hα_l₀, hα_l, hτ_f, hτs⟩ :=
      Value.substLifetimes_eq_mutLoan hv₀
    obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur,
      hborrow, hrel⟩ := h.mlToMb hread₀
    have hborrow' := EnvRead.substLifetimes σ hborrow
    simp only [Value.substLifetimes] at hborrow'
    refine ⟨π_b, σ α_b₀, α_b.map σ,
      τ_p_0.substLifetimes σ, τ_p.substLifetimes σ, v_cur.substLifetimes σ,
      hborrow', ?_⟩
    simpa only [hα_l₀, hτ_f] using
      relatedMutb.substLifetimes σ hrel
  · intro π_b ℓ α_b₀ α_b τ_p_0 τ_p v_cur hread
    obtain ⟨v₀, hread₀, hv₀⟩ := EnvRead.substLifetimes_inv σ hread
    obtain ⟨α_b₀', α_b', τ_p_0', τ_p', v_cur', rfl, hα_b₀, hα_b, hτ_p_0, hτ_p, hv_cur⟩ :=
      Value.substLifetimes_eq_mutBorrow hv₀
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrel⟩ := h.mbToMl hread₀
    have hloan' := EnvRead.substLifetimes σ hloan
    simp only [Value.substLifetimes] at hloan'
    refine ⟨π_l, vis, σ α_l₀, σ α_l,
      τ_f.substLifetimes σ,
      τs.map (BC.Ty.substLifetimes σ),
      hloan', ?_⟩
    simpa only [hα_b₀, hτ_p] using
      relatedMutb.substLifetimes σ hrel
  · intro π_l vis ℓ A α τ_f τs hread
    obtain ⟨v₀, hread₀, hv₀⟩ := EnvRead.substLifetimes_inv σ hread
    obtain ⟨A', α', τ_f', τs', rfl, rfl, hα, hτ_f, hτs⟩ :=
      Value.substLifetimes_eq_cyclicMutLoan hv₀
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, htype⟩ := h.cmlToCmb hread₀
    have hborrow' := EnvRead.substLifetimes σ hborrow
    simp only [Value.substLifetimes] at hborrow'
    refine ⟨π_b, β.map σ, τ_p_0.substLifetimes σ, τ_p.substLifetimes σ,
      τ_c_0.substLifetimes σ, τ_c.substLifetimes σ,
      v_c.substLifetimes σ, hborrow', ?_⟩
    simpa only [hτ_f, Finset.image_empty] using
      HasType.substLifetimes σ htype
  · intro π_b ℓ A β τ_p_0 τ_p τ_c_0 τ_c v_c hread
    obtain ⟨v₀, hread₀, hv₀⟩ := EnvRead.substLifetimes_inv σ hread
    obtain ⟨A', β', τ_p'_0, τ_p', τ_c'_0, τ_c', v_c', rfl, rfl, hβ, hτ_p_0, hτ_p, hτ_c_0, hτ_c,
      hv_c⟩ :=
      Value.substLifetimes_eq_cyclicMutBorrow hv₀
    obtain ⟨π_l, vis, α, τ_f, τs, hloan, htype⟩ := h.cmbToCml hread₀
    have hloan' := EnvRead.substLifetimes σ hloan
    simp only [Value.substLifetimes] at hloan'
    refine ⟨π_l, vis, α.map σ,
      τ_f.substLifetimes σ,
      τs.map (BC.Ty.substLifetimes σ),
      hloan', ?_⟩
    simpa only [hv_c, Finset.image_empty] using
      HasType.substLifetimes σ htype
  · intro π π' ℓ v v' hread hread' hid hid'
    obtain ⟨v₀, hread₀, rfl⟩ := EnvRead.substLifetimes_inv σ hread
    obtain ⟨v₀', hread₀', rfl⟩ := EnvRead.substLifetimes_inv σ hread'
    rw [Value.loanId_substLifetimes] at hid hid'
    exact h.loanUnique hread₀ hread₀' hid hid'
  · intro π π' ℓ v v' hread hread' hid hid'
    obtain ⟨v₀, hread₀, rfl⟩ := EnvRead.substLifetimes_inv σ hread
    obtain ⟨v₀', hread₀', rfl⟩ := EnvRead.substLifetimes_inv σ hread'
    rw [Value.mutBorrowId_substLifetimes] at hid hid'
    exact h.borrowUnique hread₀ hread₀' hid hid'
  · intro π_b ℓ α₀ τ₀ α τ hread
    obtain ⟨v₀, hread₀, hv₀⟩ := EnvRead.substLifetimes_inv σ hread
    obtain ⟨α₀', τ₀', α', τ', rfl, hα₀, hτ₀, hα, hτ⟩ :=
      Value.substLifetimes_eq_shrBorrow hv₀
    obtain ⟨π_l, vis, β, v_l, hloan, hle, hsub⟩ := h.sbToSl hread₀
    have hloan' := EnvRead.substLifetimes σ hloan
    simp only [Value.substLifetimes] at hloan'
    refine ⟨π_l, vis, β.map σ, v_l.substLifetimes σ, hloan', ?_, ?_⟩
    · simpa only [Option.map_some, hα₀] using
        BC.LftLe.substLifetimesTight σ hle
    · simpa only [hτ₀] using
        SharedSubtypeVT.substLifetimes σ hsub
  · intro p hp
    rw [Env.bindings_substLifetimes] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨b, v⟩ := q
    exact Value.AllValidLifetimes.substLifetimes hcompat
      (h.allLive (b, v) hq)

private theorem Env.AnonDroppable.substLifetimes {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime)
    [hcompat : LftSubstCompat σ Γ]
    (h : Env.AnonDroppable D Δ Γ Ω) :
    Env.AnonDroppable D Δ (BC.LftCtx.substLifetimesTight σ Γ)
      (Ω.substLifetimes σ) := by
  intro b v hmem hb
  rw [Env.bindings_substLifetimes] at hmem
  obtain ⟨q, hq, heq⟩ := List.mem_map.mp hmem
  obtain ⟨b₀, v₀⟩ := q
  simp only [Prod.mk.injEq] at heq
  obtain ⟨hbinder, hv⟩ := heq
  subst b
  subst v
  simpa using (Forgettable.substLifetimes σ
    (inside := false) (h hq hbinder))

private theorem Env.WellFormedAndLive.mono {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Ω : Env}
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hfrozen : Γ.frozen ⊆ Γ'.frozen)
    (hDeadBack : ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α)
    (htyVarsFrozen : ∀ {name : String} {τ : BC.Ty},
      Δ.types name = some τ → τ.AllFrozen Γ')
    (htyVarsForget : ∀ {name : String},
      TyVarForget Δ name →
      ∃ τ, Δ.types name = some τ ∧
        BC.Forgettable D BC.TyVarCtx.empty Γ'.frozenOnly ∅ false τ)
    (h : Env.WellFormedAndLive D Δ Γ Ω) :
    Env.WellFormedAndLive D Δ Γ' Ω := by
  refine
    { declsWf := h.declsWf
      tyVarsWf := h.tyVarsWf.withLifetimes htyVarsFrozen htyVarsForget
      bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      cmlToCmb := ?_
      cmbToCml := ?_
      rlToRb := by
        intro π res vis ℓ a₀ b₀ β α p f ts c hr
        obtain ⟨ρ, res_b, a, b, p', f₀', f', ts', hb, hp, hf⟩ := h.rlToRb hr
        exact ⟨ρ, res_b, a, b, p', f₀', f', ts', hb, hp.mono hΓΓ', hf.mono hΓΓ'⟩
      rbToRl := by
        intro π res_b ℓ a₀ a b₀ b p f_0 f ts hr
        obtain ⟨ρ, res, vis, α, β, p', f', ts', c, hl, hp, hf⟩ := h.rbToRl hr
        exact ⟨ρ, res, vis, α, β, p', f', ts', c, hl, hp.mono hΓΓ', hf.mono hΓΓ'⟩
      crlToCrb := by
        intro π vis ℓ A b₀ b f ts c hr
        obtain ⟨ρ, β, f₀', f', p, ts', hb, ht, hf⟩ := h.crlToCrb hr
        exact ⟨ρ, β, f₀', f', p, ts', hb, ht.mono hΓΓ', hf.mono hΓΓ'⟩
      crbToCrl := by
        intro π ℓ A b₀ β f_0 f p ts hr
        obtain ⟨ρ, vis, b, f', ts', c, hl, ht, hf⟩ := h.crbToCrl hr
        exact ⟨ρ, vis, b, f', ts', c, hl, ht.mono hΓΓ', hf.mono hΓΓ'⟩
      loanUnique := h.loanUnique
      borrowUnique := h.borrowUnique
      symbolicAgreement := fun hr hr' => h.symbolicAgreement hr hr'
      symbolicConditionalAgreement := fun hr hr' => h.symbolicConditionalAgreement hr hr'
      conditionalAgreement := fun hr hr' => h.conditionalAgreement hr hr'
      sbToSl := ?_
      allLive := ?_ }
  · have hDeadBack' : ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α := by
      intro α hd
      cases hd with
      | dead hα hn =>
          subst hα
          exact hDeadBack (some _) (.dead rfl hn)
      | emptyDead hempty₀ =>
          subst hempty₀
          exact (.emptyDead rfl)
    intro p hp
    exact (h.bindingsWf p hp).mono h.declsWf hΓΓ' hfrozen (fun _ => hDeadBack')
  · intro π_l vis ℓ α_l₀ α_l τ_f τs hread
    obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur,
      hborrow, hrel⟩ := h.mlToMb hread
    exact ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur,
      hborrow, hrel.mono hΓΓ'⟩
  · intro π_b ℓ α_b₀ α_b τ_p_0 τ_p v_cur hread
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrel⟩ := h.mbToMl hread
    exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrel.mono hΓΓ'⟩
  · intro π_l vis ℓ A α τ_f τs hread
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, htype⟩ := h.cmlToCmb hread
    exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, htype.mono hΓΓ'⟩
  · intro π_b ℓ A β τ_p_0 τ_p τ_c_0 τ_c v_c hread
    obtain ⟨π_l, vis, α, τ_f, τs, hloan, htype⟩ := h.cmbToCml hread
    exact ⟨π_l, vis, α, τ_f, τs, hloan, htype.mono hΓΓ'⟩
  · intro π_b ℓ α₀ τ₀ α τ hread
    obtain ⟨π_l, vis, β, v_l, hloan, hle, hsub⟩ := h.sbToSl hread
    exact ⟨π_l, vis, β, v_l, hloan, hΓΓ'.lftLe hle, hsub.mono hΓΓ'⟩
  · intro p hp
    exact Value.AllValidLifetimes.monoLive hlive
      (h.allLive p hp)

private theorem allFrozen_freeze {Γ : BC.LftCtx} {τ : BC.Ty}
    (h : τ.AllFrozen Γ) : τ.AllFrozen Γ.freeze := by
  have hop : ∀ α, BC.LftFrozenOptOrBound Γ α → BC.LftFrozenOptOrBound Γ.freeze α := by
    intro α ha
    rcases α with _ | (α | k)
    · exact ha
    · exact Finset.mem_union_right _ ha
    · trivial
  induction τ using BC.Ty.induct with
  | symbolic => simp only [BC.Ty.AllFrozen]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact ⟨hop α h.1, hop β h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact ⟨hop α h.1, hop β h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | lit l => simp only [BC.Ty.AllFrozen]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact ⟨fun α ha => Finset.mem_union_right _ (h.1 α ha),
        fun τ ht => ihs τ ht (h.2.1 τ ht), ih h.2.2⟩
  | var a => simp only [BC.Ty.AllFrozen]
  | bot τ ih => simp only [BC.Ty.AllFrozen]
  | tuple τs ih =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact fun τ ht => ih τ ht (h τ ht)
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact ⟨hop α h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact ⟨hop α h.1, ih h.2⟩
  | mutLoan α τ ih =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact ⟨hop α h.1, ih h.2⟩
  | shrLoan α τ ih =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact ⟨hop α h.1, ih h.2⟩
  | box τ ih =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact ih h
  | adt T αs τs ih =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact ⟨fun α ha => hop α (h.1 α ha), fun τ ht => ih τ ht (h.2 τ ht)⟩
  | cons T n τs υs iht ihv =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact fun v hv => ihv v hv (h v hv)
  | variants T τs V _ ihV =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact fun υs hυs υ hυ => ihV υs hυs υ hυ (h υs hυs υ hυ)

/-- Freezing transports the complete strict environment invariant, including
    the concretization's frozen-context forget constraints. It imposes no
    droppability requirement on held argument values. -/
theorem Env.WellFormedAndLive.freeze {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.WellFormedAndLive D Δ Γ Ω) :
    Env.WellFormedAndLive D Δ Γ.freeze Ω := by
  have hΓ : BC.Ctx.Le Γ Γ.freeze :=
    ⟨fun _ hc => .assum hc, fun _ hn => .dead rfl hn⟩
  have hfr : Γ.frozen ⊆ Γ.freeze.frozen :=
    fun _ ha => Finset.mem_union_right _ ha
  have hle : Γ.Le Γ.freeze := ⟨fun _ ha => ha, hfr, fun _ _ ha => hΓ.lftLe ha⟩
  have hdead : ∀ α, BC.LftDead Γ.freeze α → BC.LftDead Γ α := by
    intro α hd
    cases hd with
    | dead hα hn => exact .dead hα hn
    | emptyDead hempty₀ =>
        subst hempty₀
        exact (.emptyDead rfl)
  have hforget : ∀ {name : String},
      TyVarForget Δ name →
      ∃ τ, Δ.types name = some τ ∧
        BC.Forgettable D BC.TyVarCtx.empty Γ.freeze.frozenOnly ∅ false τ := by
    intro name hf
    obtain ⟨τ, ht, hforget⟩ := h.tyVarsWf.forget hf
    exact ⟨τ, ht, FrozenForget.forget_frozenOnly_mono h.declsWf hle
      (h.tyVarsWf.typesWf ht) (h.tyVarsWf.frozen ht) hforget⟩
  exact h.mono hΓ hfr (fun _ hd => hdead _ hd) (fun _ ha => ha)
    (fun ht => allFrozen_freeze (h.tyVarsWf.frozen ht)) hforget

theorem Env.SimInvariant.mono {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Ω : Env}
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hfrozen : Γ.frozen ⊆ Γ'.frozen)
    (hDeadBack : ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α)
    (htyVarsFrozen : ∀ {name : String} {τ : BC.Ty},
      Δ.types name = some τ → τ.AllFrozen Γ')
    (htyVarsForget : ∀ {name : String},
      TyVarForget Δ name →
      ∃ τ, Δ.types name = some τ ∧
        BC.Forgettable D BC.TyVarCtx.empty Γ'.frozenOnly ∅ false τ)
    (h : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ Γ' [] Ω := by
  exact ⟨⟨h.core.wellFormedAndLive.mono hΓΓ' hfrozen hDeadBack hlive
      htyVarsFrozen htyVarsForget,
    Env.AnonDroppable.mono hΓΓ' h.core.anonDroppable,
    Env.OuterFramesFrozen.mono hfrozen h.core.outerFrozen⟩, h.closedCycles,
    h.borrowDepAcyclic⟩

theorem BC.Ctx.Le.addConstraint {Γ : BC.LftCtx}
    (c : BC.LftConstraint)
    (hα : c.shorter ∈ Γ.live := by grind)
    (hβ : c.longer ∈ Γ.live := by grind) :
    BC.Ctx.Le Γ (Γ.addConstraint c hα hβ) := by
  exact ⟨fun _ hd => BC.LftLe.assum (Finset.mem_insert_of_mem hd),
    fun _ hdead => BC.LftDead.dead rfl hdead⟩

private theorem Env.ClosedCycles.substLifetimes
    (σ : Lifetime → Lifetime)
    {Ω : Env} (h : Env.ClosedCycles Ω) :
    Env.ClosedCycles (Ω.substLifetimes σ) := by
  constructor
  · intro π_l vis ℓ A α τ_f τs hread
    obtain ⟨v₀, hread₀, hv₀⟩ := EnvRead.substLifetimes_inv σ hread
    obtain ⟨A', α', τ_f', τs', rfl, rfl, hα, hτ_f, hτs⟩ :=
      Value.substLifetimes_eq_cyclicMutLoan hv₀
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, hcontain⟩ := h.1 hread₀
    have hborrow' := EnvRead.substLifetimes σ hborrow
    simp only [Value.substLifetimes] at hborrow'
    exact ⟨π_b, β.map σ, τ_p_0.substLifetimes σ, τ_p.substLifetimes σ,
      τ_c_0.substLifetimes σ, τ_c.substLifetimes σ, v_c.substLifetimes σ, hborrow', hcontain⟩
  · intro π ℓ A b₀ b f_0 f p ts hr
    obtain ⟨v₀, hr₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
    cases v₀ with
    | cyclicResBorrow ℓ₀ Α_c b₀₀ b₁ f₀₀ f₀ p₀ ts₀ =>
        simp only [Value.substLifetimes, Value.cyclicResBorrow.injEq] at hv
        rcases hv with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨ρ, vis, bl, fl, tsl, c, hl, hp⟩ := h.2 hr₀
        refine ⟨ρ, vis, σ bl, fl.substLifetimes σ,
          tsl.map (BC.Ty.substLifetimes σ), c.substLifetimes σ, ?_, hp⟩
        simpa only [Value.substLifetimes] using EnvRead.substLifetimes σ hl
    | deadMutBorrow _ _ _ _ _ opt | deadShrBorrow _ _ _ opt =>
        cases opt with
        | none => simp [Value.substLifetimes] at hv
        | some => simp [Value.substLifetimes] at hv
    | bot opt _ =>
        cases opt with
        | none => simp [Value.substLifetimes] at hv
        | some => simp [Value.substLifetimes] at hv
    | lit | var | tuple | box | adt | variants | mutLoan | mutBorrow | shrLoan | shrBorrow
    | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | resLoan
    | activatedResLoan | activatedResBorrow | resBorrow | cyclicResLoan | ifThenElse | fnPtr =>
        simp [Value.substLifetimes] at hv

/-- The simulation invariant is preserved by a lifetime substitution. Both
    `Reorg-SubstLifetimes` and `Reorg-CollapseLifetimes` go through this: the
    only thing they need of `σ` is `LftSubstCompat`, and the tight image of `Γ`
    agrees with `LftCtx.substLifetimes σ Γ` under exactly that hypothesis. -/
theorem Env.SimInvariant.substLifetimes {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime)
    (hcompat : LftSubstCompat σ Γ)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ (BC.LftCtx.substLifetimes σ Γ) []
      (Ω.substLifetimes σ) := by
  /- **The frozen lifetimes are carried through.** The tight image keeps the
     `σ`-image of a frozen lifetime frozen: it is in `σ '' Γ.frozen` by
     construction, and every one of its `σ`-preimages is live by
     `LftSubstCompat.live`, which is what `BC.LftCtx.substSet` asks. This is the
     reference's argument for `Reorg-CollapseLifetimes` and
     `Reorg-SubstLifetimes` (`doc/Proofs/llbca.typ`, § Environments), and it
     does not even need their `∀ α ∈ Γ.frozen, σ(α) = α` premise: the invariant
     follows the renaming. -/
  have hfrozenLive : Γ.frozen ⊆ Γ.live := Γ.frozenLive
  have hlive : ∀ α : Lifetime,
      BC.LftLive Γ.frozenOnly α →
      BC.LftLive
        (BC.LftCtx.substLifetimesTight σ Γ).frozenOnly (σ α) := by
    intro α hα
    refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨α, hα, rfl⟩,
      (BC.LftCtx.mem_substSet _ _ _).mpr ⟨⟨α, hfrozenLive hα, rfl⟩, ?_⟩⟩
    intro γ hγ
    exact hcompat.live γ α hγ (hfrozenLive hα)
  have hfrozen :
      Env.OuterFramesFrozen (BC.LftCtx.substLifetimesTight σ Γ)
        (Ω.substLifetimes σ) := by
    intro p hp
    rw [Env.outFrames_bindings_substLifetimes] at hp
    obtain ⟨q, hq, hpq⟩ := List.mem_map.mp hp
    subst hpq
    change Value.AllValidLifetimes _ (Value.eraseHiddenLoanLifetimes _).eraseCyclicSets
    rw [Value.eraseHidden_substLifetimes, Value.eraseCyclicSets_substLifetimes]
    exact Value.AllValidLifetimes.substLive hlive (hinv.core.outerFrozen q hq)
  rw [← BC.LftCtx.substLifetimesTight_eq hcompat hfrozenLive]
  have hbound : (Ω.substLifetimes σ).BorrowBound (fun a b => BorrowDep Ω a b 0) :=
    Env.BorrowBound.substLifetimes Ω.borrowBound_self σ
  exact ⟨⟨Env.WellFormedAndLive.substLifetimes
      σ hcompat hfixes hinv.core.wellFormedAndLive,
    Env.AnonDroppable.substLifetimes σ hinv.core.anonDroppable,
    hfrozen⟩,
    Env.ClosedCycles.substLifetimes σ hinv.closedCycles,
    hbound.acyclic_of_origin hinv.borrowDepAcyclic⟩


theorem Value.toBC_renameLifetimes (σ : Lifetime → Lifetime) (v : Value) :
    (v.substLifetimes σ).toBC = v.toBC.substLifetimes σ :=
  Value.toBC_substLifetimes σ v

theorem Value.AllValidLifetimes.renameLive
    {σ : Lifetime → Lifetime} {Γ Γ' : BC.LftCtx} {v : Value}
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' (σ α))
    (h : Value.AllValidLifetimes Γ v) :
    Value.AllValidLifetimes Γ' (v.substLifetimes σ) :=
  Value.AllValidLifetimes.substLive hlive h

theorem Value.Frozen.renameFixed
    {Γ : BC.LftCtx} {σ : Lifetime → Lifetime} {v : Value}
    (hfixed : ∀ α ∈ Γ.frozen, σ α = α) (hfrozen : v.Frozen Γ) :
    (v.substLifetimes σ).Frozen Γ :=
  Value.Frozen.substLifetimes hfixed hfrozen

/-- Original-context provenance follows the actual inverse read and the
functional image of its payload; it does not rely on ambient WF after rename. -/
theorem Value.renameLifetimes_var_frozen
    {Γ₀ : BC.LftCtx} {σ : Lifetime → Lifetime} {v : Value}
    (hfixed : ∀ α ∈ Γ₀.frozen, σ α = α)
    (hvars : ∀ {P name w}, Read v P (.var name w) → w.Frozen Γ₀) :
    ∀ {P name w}, Read (v.substLifetimes σ) P (.var name w) → w.Frozen Γ₀ := by
  intro P name w hr
  obtain ⟨root, hroot, he⟩ := Read.substLifetimes_inv σ P hr
  cases root with
  | ifThenElse => simp only [Value.substLifetimes, reduceCtorEq] at he
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | fnPtr => simp only [Value.substLifetimes, reduceCtorEq] at he
  | var name' payload =>
      simp only [Value.substLifetimes, Value.var.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact Value.Frozen.substLifetimes hfixed (hvars hroot)
  | lit l => simp only [Value.substLifetimes, reduceCtorEq] at he
  | tuple vs => simp only [Value.substLifetimes, reduceCtorEq] at he
  | mutLoan vis ℓ α₀ α τf τs => simp only [Value.substLifetimes, reduceCtorEq] at he
  | mutBorrow ℓ α₀ α τp_0 τp v => simp only [Value.substLifetimes, reduceCtorEq] at he
  | deadMutBorrow α τ_p_0 τp τ_c_0 τc ov =>
      cases ov with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at he
      | some v => simp only [Value.substLifetimes, reduceCtorEq] at he
  | cyclicMutLoan vis ℓ Α_c α τf τs => simp only [Value.substLifetimes, reduceCtorEq] at he
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τp τ_c_0 τc v => simp only [Value.substLifetimes, reduceCtorEq] at he
  | virtualMutLoan α₀ α v τf τs => simp only [Value.substLifetimes, reduceCtorEq] at he
  | fakeMutLoan α v => simp only [Value.substLifetimes, reduceCtorEq] at he
  | shrLoan vis ℓ α v => simp only [Value.substLifetimes, reduceCtorEq] at he
  | shrBorrow ℓ α₀ τ₀ α τ => simp only [Value.substLifetimes, reduceCtorEq] at he
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at he
      | some v => simp only [Value.substLifetimes, reduceCtorEq] at he
  | box v => simp only [Value.substLifetimes, reduceCtorEq] at he
  | adt T n cons αs τs vs => simp only [Value.substLifetimes, reduceCtorEq] at he
  | variants T n τs vs V => simp only [Value.substLifetimes, reduceCtorEq] at he
  | bot v τ =>
      cases v with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at he
      | some v => simp only [Value.substLifetimes, reduceCtorEq] at he

theorem TyVarCtx.WellFormed.renameLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} (h : TyVarCtx.WellFormed D Δ Γ) (σ : Lifetime → Lifetime)
    (hcompat : LftSubstCompat σ Γ) (hfixes : ∀ α ∈ Γ.frozen, σ α = α) :
    TyVarCtx.WellFormed D Δ (BC.LftCtx.substLifetimes σ Γ) := by
  rw [← BC.LftCtx.substLifetimesTight_eq hcompat Γ.frozenLive]
  apply h.withLifetimes
  · intro name τ ht
    exact BC.Ty.AllFrozen.substCtx_fixed hcompat hfixes Γ.frozenLive (h.frozen ht)
  · intro name hc
    obtain ⟨τ, ht, hf⟩ := h.forget hc
    exact ⟨τ, ht, hf.mono (BC.Ctx.Le.frozenOnly_subst_fixed hcompat hfixes Γ.frozenLive)⟩

theorem BC.Compat.renameLifetimes (σ : Lifetime → Lifetime) {τ τ' : BC.Ty}
    (h : BC.Compat D τ τ') :
    BC.Compat D (τ.substLifetimes σ) (τ'.substLifetimes σ) :=
  BC.Compat.substLifetimes σ h

theorem BC.Ty.shape_renameLifetimes (σ : Lifetime → Lifetime) (τ : BC.Ty) :
    (τ.substLifetimes σ).shape = τ.shape :=
  BC.Ty.shape_substLifetimes σ τ

private theorem weak_rename_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v : Value} (σ : Lifetime → Lifetime) (h : v.WeakWellFormed D Δ) :
    BC.Compat D (v.substLifetimes σ).toBC v.toBC := by
  rw [Value.toBC_substLifetimes]
  exact BC.Compat.ofShapeRec (BC.Ty.WellFormedL.substLifetimes σ h.toBC)
    h.toBC (BC.Ty.ClosedIn.substLifetimes σ _ h.toBC_closed) h.toBC_closed
    (BC.Ty.shape_substLifetimes σ v.toBC)

mutual

theorem Value.WeakWellFormed.renameLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) (σ : Lifetime → Lifetime) {v : Value}
    (hw : v.WeakWellFormed D Δ) : (v.substLifetimes σ).WeakWellFormed D Δ := by
  cases v with
  | ifThenElse s b inner τ_i_0 τ =>
      simp only [Value.substLifetimes, Value.WeakWellFormed] at hw ⊢
      exact ⟨Value.WeakWellFormed.renameLifetimes hD σ hw.1,
        BC.Ty.WellFormed.renameLifetimes σ hw.2.1, CompatType.substLifetimes σ hw.2.2.1,
        BC.Compat.substLifetimes σ hw.2.2.2.1, BC.Ty.WellFormed.renameLifetimes σ hw.2.2.2.2⟩
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      refine ⟨Value.WeakWellFormed.renameLifetimes hD σ hw.1,
        CompatType.substLifetimes σ hw.2.1, BC.Compat.substLifetimes σ hw.2.2.1,
        BC.Ty.WellFormed.renameLifetimes σ hw.2.2.2.1,
        BC.Ty.WellFormed.renameLifetimes σ hw.2.2.2.2.1, ?_⟩
      intro t ht
      obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
      exact ⟨BC.Ty.WellFormed.renameLifetimes σ (hw.2.2.2.2.2 t hm).1,
        BC.Compat.substLifetimes σ (hw.2.2.2.2.2 t hm).2⟩
  | resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      refine ⟨BC.Compat.substLifetimes σ hw.1,
        BC.Ty.WellFormed.renameLifetimes σ hw.2.1,
        BC.Ty.WellFormed.renameLifetimes σ hw.2.2.1,
        BC.Compat.substLifetimes σ hw.2.2.2.1,
        BC.Ty.WellFormed.renameLifetimes σ hw.2.2.2.2.1, ?_⟩
      intro t ht
      obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
      exact ⟨BC.Ty.WellFormed.renameLifetimes σ (hw.2.2.2.2.2 t hm).1,
        BC.Compat.substLifetimes σ (hw.2.2.2.2.2 t hm).2⟩
  | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      refine ⟨BC.Compat.substLifetimes σ hw.1,
        BC.Ty.WellFormed.renameLifetimes σ hw.2.1,
        BC.Compat.substLifetimes σ hw.2.2.1,
        BC.Ty.WellFormed.renameLifetimes σ hw.2.2.2.1,
        BC.Ty.WellFormed.renameLifetimes σ hw.2.2.2.2.1, ?_⟩
      intro t ht
      obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
      exact ⟨BC.Ty.WellFormed.renameLifetimes σ (hw.2.2.2.2.2 t hm).1,
        BC.Compat.substLifetimes σ (hw.2.2.2.2.2 t hm).2⟩
  | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      refine ⟨Value.WeakWellFormed.renameLifetimes hD σ hw.1,
        BC.Ty.WellFormed.renameLifetimes σ hw.2.1, ?_⟩
      intro t ht
      obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
      exact ⟨BC.Ty.WellFormed.renameLifetimes σ (hw.2.2 t hm).1,
        BC.Compat.substLifetimes σ (hw.2.2 t hm).2⟩
  | activatedResLoan α p c β f l | activatedResBorrow α p β f l =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      refine ⟨?_, Value.WeakWellFormed.renameLifetimes hD σ hw.2.1, ?_⟩
      · simpa only [BC.Ty.substLifetimes, bindFree_map_rename] using
          BC.Ty.WellFormed.renameLifetimes σ hw.1
      · simpa only [BC.Ty.substLifetimes, bindFree_map_rename] using
          CompatType.substLifetimes σ hw.2.2
  | lit lv => simp [Value.substLifetimes, Value.WeakWellFormed]
  | fnPtr f τs τ_fn τ_fn_0 =>
      -- the instantiated signature is compared by shapes, which renaming keeps
      simp only [Value.substLifetimes, Value.WeakWellFormed] at hw ⊢
      obtain ⟨hwτs, hwfn, f_d, hf, ⟨βs, κs, hκ, hsig⟩, hlτ, hfn₀, hwfn₀⟩ := hw
      have hwτs' : ∀ τ ∈ τs.map (BC.Ty.substLifetimes σ),
          BC.Ty.WellFormed D Δ.toBC τ := by
        intro τ hτ
        obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
        exact BC.Ty.WellFormed.renameLifetimes σ (hwτs τ₀ hτ₀)
      have hshape : (τs.map (BC.Ty.substLifetimes σ)).map BC.Ty.shape =
          τs.map BC.Ty.shape := by
        simp only [List.map_map, Function.comp_def, BC.Ty.substLifetimes_eq_mapOpt,
          BC.Ty.shape_mapOptLifetimes]
      refine ⟨hwτs', BC.Ty.WellFormed.renameLifetimes σ hwfn, f_d, hf, ⟨βs, κs, hκ, ?_⟩,
        by simpa only [List.length_map] using hlτ, BC.Compat.substLifetimes σ hfn₀,
        BC.Ty.WellFormed.renameLifetimes σ hwfn₀⟩
      refine BC.FunDecl.sig_compat_of_shape hD hf βs κs
        (by simpa only [List.length_map] using hlτ) (fun τ hτ => (hwτs' τ hτ).toLayout)
        (BC.Ty.WellFormed.renameLifetimes σ hwfn) ?_
      rw [f_d.sig_shape βs βs κs κs hshape, BC.Compat.toShape hsig,
        BC.Ty.substLifetimes_eq_mapOpt, BC.Ty.shape_mapOptLifetimes]
  | var a v =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      obtain ⟨τ, hl, ht, hc, hv⟩ := hw
      exact ⟨τ, hl, ht, (weak_rename_compat σ hv).trans hc,
        Value.WeakWellFormed.renameLifetimes hD σ hv⟩
  | tuple vs =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      exact Values.WeakWellFormed.renameLifetimes hD σ hw
  | box v | fakeMutLoan α v | shrLoan vis ℓ α v =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      exact Value.WeakWellFormed.renameLifetimes hD σ (v := v) hw
  | mutLoan vis ℓ α₀ α τ ts | cyclicMutLoan vis ℓ Α_c α τ ts =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      refine ⟨BC.Ty.WellFormed.renameLifetimes σ hw.1, ?_⟩
      intro t ht
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
      exact ⟨BC.Ty.WellFormed.renameLifetimes σ (hw.2 t₀ ht₀).1,
        BC.Compat.substLifetimes σ (hw.2 t₀ ht₀).2⟩
  | mutBorrow ℓ α₀ α τ_0 τ v =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      exact ⟨CompatType.substLifetimes σ hw.1,
        Value.WeakWellFormed.renameLifetimes hD σ hw.2.1,
        BC.Ty.WellFormed.renameLifetimes σ hw.2.2.1,
        BC.Compat.substLifetimes σ hw.2.2.2.1,
        BC.Ty.WellFormed.renameLifetimes σ hw.2.2.2.2⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 tp τ_c_0 tc v =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      refine ⟨BC.Compat.substLifetimes σ hw.1, ?_,
        Value.WeakWellFormed.renameLifetimes hD σ hw.2.2.1,
        BC.Ty.WellFormed.renameLifetimes σ hw.2.2.2.1,
        BC.Ty.WellFormed.renameLifetimes σ hw.2.2.2.2.1,
        BC.Compat.substLifetimes σ hw.2.2.2.2.2.1,
        BC.Ty.WellFormed.renameLifetimes σ hw.2.2.2.2.2.2.1,
        BC.Compat.substLifetimes σ hw.2.2.2.2.2.2.2.1,
        BC.Ty.WellFormed.renameLifetimes σ hw.2.2.2.2.2.2.2.2⟩
      simpa only [BC.Ty.substLifetimes] using CompatType.substLifetimes σ hw.2.1
  | virtualMutLoan α₀ α v τ ts =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      refine ⟨Value.WeakWellFormed.renameLifetimes hD σ hw.1,
        CompatType.substLifetimes σ hw.2.1,
        BC.Ty.WellFormed.renameLifetimes σ hw.2.2.1, ?_⟩
      intro t ht
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
      exact ⟨BC.Ty.WellFormed.renameLifetimes σ (hw.2.2.2 t₀ ht₀).1,
        BC.Compat.substLifetimes σ (hw.2.2.2 t₀ ht₀).2⟩
  | deadMutBorrow α τ_p_0 tp τ_c_0 tc ov =>
      cases ov with
      | none =>
          simp only [Value.substLifetimes, Value.WeakWellFormed]
          exact ⟨BC.Compat.substLifetimes σ hw.1,
            BC.Ty.WellFormed.renameLifetimes σ hw.2.1,
            BC.Ty.WellFormed.renameLifetimes σ hw.2.2.1,
            BC.Compat.substLifetimes σ hw.2.2.2.1,
            BC.Ty.WellFormed.renameLifetimes σ hw.2.2.2.2.1,
            BC.Compat.substLifetimes σ hw.2.2.2.2.2.1,
            BC.Ty.WellFormed.renameLifetimes σ hw.2.2.2.2.2.2⟩
      | some v =>
          simp only [Value.substLifetimes, Value.WeakWellFormed]
          exact ⟨BC.Compat.substLifetimes σ hw.1,
            BC.Ty.WellFormed.renameLifetimes σ hw.2.1,
            BC.Ty.WellFormed.renameLifetimes σ hw.2.2.1,
            BC.Compat.substLifetimes σ hw.2.2.2.1,
            BC.Ty.WellFormed.renameLifetimes σ hw.2.2.2.2.1,
            BC.Compat.substLifetimes σ hw.2.2.2.2.2.1,
            BC.Ty.WellFormed.renameLifetimes σ hw.2.2.2.2.2.2.1,
            by simpa [BC.Ty.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt] using CompatType.substLifetimes σ hw.2.2.2.2.2.2.2.1,
            Value.WeakWellFormed.renameLifetimes hD σ hw.2.2.2.2.2.2.2.2⟩
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none =>
          simp only [Value.substLifetimes, Value.WeakWellFormed]
          exact ⟨BC.Ty.WellFormed.renameLifetimes σ hw.1,
            BC.Compat.substLifetimes σ hw.2.1, BC.Ty.WellFormed.renameLifetimes σ hw.2.2⟩
      | some v =>
          simp only [Value.substLifetimes, Value.WeakWellFormed]
          exact ⟨BC.Ty.WellFormed.renameLifetimes σ hw.1,
            BC.Compat.substLifetimes σ hw.2.1, BC.Ty.WellFormed.renameLifetimes σ hw.2.2.1,
            by simpa [BC.Ty.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt] using CompatType.substLifetimes σ hw.2.2.2.1,
            Value.WeakWellFormed.renameLifetimes hD σ hw.2.2.2.2⟩
  | bot ov τ =>
      cases ov with
      | none =>
          simp only [Value.substLifetimes, Value.WeakWellFormed]
          exact BC.Ty.WellFormed.renameLifetimes σ hw
      | some v =>
          simp only [Value.substLifetimes, Value.WeakWellFormed]
          exact ⟨CompatType.substLifetimes σ hw.1,
            Value.WeakWellFormed.renameLifetimes hD σ hw.2.1,
            BC.Ty.WellFormed.renameLifetimes σ hw.2.2⟩
  | shrBorrow ℓ α₀ τ₀ α τ =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      exact ⟨BC.Compat.substLifetimes σ hw.1,
        BC.Ty.WellFormed.renameLifetimes σ hw.2.1,
        BC.Ty.WellFormed.renameLifetimes σ hw.2.2⟩
  | adt T n cons αs ts vs =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      obtain ⟨⟨Td, hd, hshape, hα, ht, hn, hf⟩, hvs, hargs⟩ := hw
      have hlfts :
          (αs.map (List.map (Option.map σ))).getD (List.replicate Td.lifetimes.length none) =
          (αs.getD (List.replicate Td.lifetimes.length none)).map (Option.map σ) := by
        cases αs with
        | none => simp
        | some lfts => rfl
      refine ⟨⟨Td, hd, by simpa only [Option.map_eq_none_iff] using hshape,
        ?_, by simpa using ht, hn, ?_⟩,
        Values.WeakWellFormed.renameLifetimes hD σ hvs, ?_⟩
      · intro lfts he
        cases αs with
        | none => simp at he
        | some sourceLfts =>
            have he' := Option.some.inj he
            subst lfts
            simpa only [List.length_map] using hα sourceLfts rfl
      · intro fields he
        subst fields
        have hcomm := BC.TypeDecl.fieldTypes_substLifetimes
          (T_d := Td) (n := n)
          (αs := αs.getD (List.replicate Td.lifetimes.length none)) (τs := ts) (σ := σ) rfl
        rw [hlfts, hcomm]
        obtain ⟨hlen, hfields⟩ :=
          hf (Td.fieldTypes n (αs.getD (List.replicate Td.lifetimes.length none)) ts) rfl
        refine ⟨by simpa using hlen, ?_⟩
        intro i hi hif
        have hc := CompatType.substLifetimes σ
          (hfields i (by simpa using hi) (by simpa using hif))
        simpa only [List.getElem_map] using hc
      · intro τ hτ
        obtain ⟨sourceTy, hsourceTy, rfl⟩ := List.mem_map.mp hτ
        exact BC.Ty.WellFormed.renameLifetimes σ (hargs sourceTy hsourceTy)
  | variants T n ts vs V =>
      rw [Value.substLifetimes_variants]
      simp only [Value.WeakWellFormed] at hw ⊢
      obtain ⟨hVn, ⟨Td, hd, hn, hbc, hf⟩, hvs⟩ := hw
      have hcomm := BC.TypeDecl.fieldTypes_substLifetimes
        (T_d := Td) (n := n) (αs := Td.emptyLftArgs) (τs := ts) (σ := σ) rfl
      have hemp : Td.emptyLftArgs.map (Option.map σ) = Td.emptyLftArgs := by
        simp [BC.TypeDecl.emptyLftArgs]
      rw [hemp] at hcomm
      refine ⟨by rw [BC.Variants.lookup_map_optMap_eq_none]; exact hVn,
        ⟨Td, hd, hn, by
          rw [hcomm]
          simpa only [BC.Ty.substLifetimes_variants, List.map_set, Option.map_some] using
            BC.Ty.WellFormed.renameLifetimes σ hbc, fun fields he => ?_⟩,
        Values.WeakWellFormed.renameLifetimes hD σ hvs⟩
      subst fields
      rw [hcomm]
      obtain ⟨hlen, hfields⟩ := hf (Td.fieldTypes n Td.emptyLftArgs ts) rfl
      refine ⟨by simpa using hlen, ?_⟩
      intro i hi hif
      have hc := CompatType.substLifetimes σ
        (hfields i (by simpa using hi) (by simpa using hif))
      simpa only [List.getElem_map] using hc
termination_by sizeOf v

theorem Values.WeakWellFormed.renameLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) (σ : Lifetime → Lifetime) {vs : List Value}
    (hw : Values.WeakWellFormed D Δ vs) :
    Values.WeakWellFormed D Δ (vs.map (Value.substLifetimes σ)) := by
  cases vs with
  | nil => trivial
  | cons v vs =>
      exact ⟨Value.WeakWellFormed.renameLifetimes hD σ hw.1,
        Values.WeakWellFormed.renameLifetimes hD σ hw.2⟩
termination_by sizeOf vs

end

theorem Env.WeakWellFormed.renameLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime)
    (hcompat : LftSubstCompat σ Γ) (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (h : Env.WeakWellFormed D Δ Γ Ω) (hclosed : Ω.ClosedCycles) :
    Env.WeakWellFormed D Δ (BC.LftCtx.substLifetimes σ Γ) (Ω.substLifetimes σ) := by
  refine ⟨h.declsWf, h.tyVarsWf.renameLifetimes σ hcompat hfixes,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [Env.bindings_substLifetimes] at hp
    obtain ⟨⟨b, v⟩, hv, rfl⟩ := List.mem_map.mp hp
    exact Value.WeakWellFormed.renameLifetimes h.declsWf σ (h.bindingsWf (b, v) hv)
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨v₀, h₀, rfl⟩ := EnvRead.substLifetimes_inv σ hr
    obtain ⟨v₁, h₁, rfl⟩ := EnvRead.substLifetimes_inv σ hr'
    rw [Value.loanId_substLifetimes] at hid hid'
    exact h.loanUnique h₀ h₁ hid hid'
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨v₀, h₀, rfl⟩ := EnvRead.substLifetimes_inv σ hr
    obtain ⟨v₁, h₁, rfl⟩ := EnvRead.substLifetimes_inv σ hr'
    rw [Value.mutBorrowId_substLifetimes] at hid hid'
    exact h.borrowUnique h₀ h₁ hid hid'
  · intro π vis ℓ α₀ α tf ts hr
    obtain ⟨v₀, h₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
    obtain ⟨α₀', α', tf', ts', rfl, ha₀, ha, htf, hts⟩ := Value.substLifetimes_eq_mutLoan hv
    obtain ⟨π_b, β₀, β, tp₀, tp, vc, hb, hc⟩ := h.mlToMb h₀
    have hb' := EnvRead.substLifetimes σ hb
    simp only [Value.substLifetimes] at hb'
    refine ⟨π_b, σ β₀, β.map σ, tp₀.substLifetimes σ, tp.substLifetimes σ,
      vc.substLifetimes σ, hb', ?_⟩
    simpa only [htf] using BC.Compat.substLifetimes σ hc
  · intro π ℓ β₀ β tp₀ tp vc hr
    obtain ⟨v₀, h₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
    obtain ⟨β₀', β', tp₀', tp', vc', rfl, hb₀, hb, htp₀, htp, hvc⟩ :=
      Value.substLifetimes_eq_mutBorrow hv
    obtain ⟨π_l, vis, α₀, α, tf, ts, hl, hc⟩ := h.mbToMl h₀
    have hl' := EnvRead.substLifetimes σ hl
    simp only [Value.substLifetimes] at hl'
    refine ⟨π_l, vis, σ α₀, σ α, tf.substLifetimes σ,
      ts.map (BC.Ty.substLifetimes σ), hl', ?_⟩
    simpa only [htp] using BC.Compat.substLifetimes σ hc
  · intro π vis ℓ A α tf ts hr
    obtain ⟨v₀, h₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
    obtain ⟨A', α', tf', ts', rfl, rfl, ha, htf, hts⟩ :=
      Value.substLifetimes_eq_cyclicMutLoan hv
    obtain ⟨π_b, β, tp₀, tp, tc₀, tc, vc, hb, hc⟩ := h.cmlToCmb h₀
    have hb' := EnvRead.substLifetimes σ hb
    simp only [Value.substLifetimes] at hb'
    refine ⟨π_b, β.map σ, tp₀.substLifetimes σ, tp.substLifetimes σ,
      tc₀.substLifetimes σ, tc.substLifetimes σ, vc.substLifetimes σ, hb', ?_⟩
    simpa only [htf] using CompatType.substLifetimes σ hc
  · intro π ℓ A β tp₀ tp tc₀ tc vc hr
    obtain ⟨v₀, h₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
    obtain ⟨A', β', tp'₀, tp', tc'₀, tc', vc', rfl, rfl, hb, htp₀, htp, htc₀, htc, hvc⟩ :=
      Value.substLifetimes_eq_cyclicMutBorrow hv
    obtain ⟨π_l, vis, α, tf, ts, hl, hc⟩ := h.cmbToCml h₀
    have hl' := EnvRead.substLifetimes σ hl
    simp only [Value.substLifetimes] at hl'
    refine ⟨π_l, vis, α.map σ, tf.substLifetimes σ,
      ts.map (BC.Ty.substLifetimes σ), hl', ?_⟩
    simpa only [hvc] using CompatType.substLifetimes σ hc

  · intro π_l π_b res res_b vis ℓ α_l₀ α_b₀ α_b β_l₀ β_b₀ α_l β_b β_l
      p_l p_b f_l f_b₀ f_b ts_l ts_b vc hl hb
    obtain ⟨vl, hl₀, hvl⟩ := EnvRead.substLifetimes_inv σ hl
    obtain ⟨vb, hb₀, hvb⟩ := EnvRead.substLifetimes_inv σ hb
    cases vl with
    | resLoan res₀ ℓ₀ a₀ a p c vis₀ b₀ b f ts =>
        simp only [Value.substLifetimes, Value.resLoan.injEq] at hvl
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hvl
        cases vb with
        | resBorrow res_b₁ ℓ₁ a₁ a' p' ts' b₁ b' f₀' f' =>
            simp only [Value.substLifetimes, Value.resBorrow.injEq] at hvb
            obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hvb
            exact BC.Compat.substLifetimes σ (h.rlRbCompat hl₀ hb₀)
        | deadMutBorrow _ _ _ _ _ opt | deadShrBorrow _ _ _ opt =>
            cases opt with
            | none => simp only [Value.substLifetimes, reduceCtorEq] at hvb
            | some => simp only [Value.substLifetimes, reduceCtorEq] at hvb
        | bot ov tp =>
            cases ov with
            | none => simp only [Value.substLifetimes, reduceCtorEq] at hvb
            | some v => simp only [Value.substLifetimes, reduceCtorEq] at hvb
        | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan
        | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
        | activatedResBorrow | cyclicResBorrow | resLoan
        | activatedResLoan | cyclicResLoan | box | adt | variants | ifThenElse | fnPtr =>
            simp only [Value.substLifetimes, reduceCtorEq] at hvb
    | deadMutBorrow _ _ _ _ _ opt | deadShrBorrow _ _ _ opt =>
        cases opt with
        | none => simp only [Value.substLifetimes, reduceCtorEq] at hvl
        | some => simp only [Value.substLifetimes, reduceCtorEq] at hvl
    | bot ov tp =>
        cases ov with
        | none => simp only [Value.substLifetimes, reduceCtorEq] at hvl
        | some v => simp only [Value.substLifetimes, reduceCtorEq] at hvl
    | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan
    | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
    | resBorrow | activatedResBorrow | cyclicResBorrow
    | activatedResLoan | cyclicResLoan | box | adt | variants | ifThenElse | fnPtr =>
        simp only [Value.substLifetimes, reduceCtorEq] at hvl
  · intro π_l π_b vis ℓ A β_l₀ β_b₀ β_l β_b f_l f_b₀ f_b p ts_l ts_b vc hl hb
    obtain ⟨vl, hl₀, hvl⟩ := EnvRead.substLifetimes_inv σ hl
    obtain ⟨vb, hb₀, hvb⟩ := EnvRead.substLifetimes_inv σ hb
    cases vl with
    | cyclicResLoan vis₀ ℓ₀ Α_l b₀ b f ts c =>
        simp only [Value.substLifetimes, Value.cyclicResLoan.injEq] at hvl
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hvl
        cases vb with
        | cyclicResBorrow ℓ₁ Α_b b₁ b' f₀' f' p' ts' =>
            simp only [Value.substLifetimes, Value.cyclicResBorrow.injEq] at hvb
            obtain ⟨rfl, hA, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hvb
            by_cases hAe : Α_b = Α_l
            · subst hAe
              exact BC.Compat.substLifetimes σ (h.crlCrbCompat hl₀ hb₀)
            · exfalso
              obtain ⟨π_l', _, _, _, _, _, hl₁, _⟩ := hclosed.2 hb₀
              have hπ := h.loanUnique hl₀ hl₁ rfl rfl
              subst hπ
              have hv := EnvRead.det hl₀ hl₁
              simp only [Value.cyclicResLoan.injEq] at hv
              exact hAe hv.2.2.1.symm
        | deadMutBorrow _ _ _ _ _ opt | deadShrBorrow _ _ _ opt =>
            cases opt with
            | none => simp only [Value.substLifetimes, reduceCtorEq] at hvb
            | some => simp only [Value.substLifetimes, reduceCtorEq] at hvb
        | bot ov tp =>
            cases ov with
            | none => simp only [Value.substLifetimes, reduceCtorEq] at hvb
            | some v => simp only [Value.substLifetimes, reduceCtorEq] at hvb
        | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan
        | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
        | resBorrow | activatedResBorrow | resLoan
        | activatedResLoan | cyclicResLoan | box | adt | variants | ifThenElse | fnPtr =>
            simp only [Value.substLifetimes, reduceCtorEq] at hvb
    | deadMutBorrow _ _ _ _ _ opt | deadShrBorrow _ _ _ opt =>
        cases opt with
        | none => simp only [Value.substLifetimes, reduceCtorEq] at hvl
        | some => simp only [Value.substLifetimes, reduceCtorEq] at hvl
    | bot ov tp =>
        cases ov with
        | none => simp only [Value.substLifetimes, reduceCtorEq] at hvl
        | some v => simp only [Value.substLifetimes, reduceCtorEq] at hvl
    | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan
    | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
    | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan
    | activatedResLoan | box | adt | variants | ifThenElse | fnPtr =>
        simp only [Value.substLifetimes, reduceCtorEq] at hvl

theorem Env.ClosedCycles.renameLifetimes (σ : Lifetime → Lifetime)
    {Ω : Env} (h : Ω.ClosedCycles) : (Ω.substLifetimes σ).ClosedCycles :=
  Env.ClosedCycles.substLifetimes σ h

end BorrowCheck.LLBCA

end
