module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbHiddenEqInv418
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.VarFrozen
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitBase
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorsContained
public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstCompat
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstExtend
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstFnPtr
public import BorrowCheck.BC.Proofs.HR.Ctx
public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Fresh
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenExtMaps
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.OpenBinders
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.ReorgBorrowGraph
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FksV2Transport
public import BorrowCheck.LLBCA.Proofs.ProtWP2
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
public import BorrowCheck.LLBCA.Proofs.BCFieldTypesExists
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.MembersUnexposedBasic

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
  cases υs? with
  | none => rfl
  | some => rfl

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
      | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c inner =>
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
              | some hdr =>
                  obtain ⟨lfts, θ₀⟩ := hdr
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

/-- `Value.toBC_substLifetimes`, public (round m167B: the anchor carry of a renaming). -/
theorem Value.toBC_substLifetimes_m167B (σ : Lifetime → Lifetime) (v : Value) :
    (v.substLifetimes σ).toBC = v.toBC.substLifetimes σ :=
  Value.toBC_substLifetimes σ v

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
  | mk elems _ =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame =>
              simpa [Env.substLifetimes, Env.outFrames] using
                Env.bindings_substLifetimes σ ⟨rest, ∅⟩
          | binding b v => exact ih

private theorem Env.curFrame_bindings_substLifetimes
    (σ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimes σ).curFrame.bindings =
      Ω.curFrame.bindings.map (fun (b, v) =>
        (b, v.substLifetimes σ)) := by
  cases Ω with
  | mk elems _ =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame => rfl
          | binding b v => simpa [Env.substLifetimes, Env.curFrame, Env.bindings] using ih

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
            obtain ⟨hargs, ⟨T_d, hd, hlenτ, hlenV, hflen, hfcomp⟩, hυs⟩ :=
              BC.Ty.WellFormedL.variants_iff.mp h
            rw [BC.Ty.substLifetimes_variants]
            refine BC.Ty.WellFormedL.variants_iff.mpr
              ⟨listKey τs hargs (by simp only [BC.Ty.size] at hsize; omega),
                ⟨T_d, hd, by simpa using hlenτ, by simpa using hlenV, ?_, ?_⟩, ?_⟩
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
      intro _ _ _ _ _ _ _ _ _ _ _ _ h₀ h₁ hd hlenτ harity hargs hV hV' hnone hlenυ _ hσd hlen'
        hcomp ih σ hcompat
      subst h₀ h₁ hσd
      rw [BC.Ty.substLifetimes_variants, BC.Ty.substLifetimes_variants]
      refine .variants rfl rfl hd (by simpa using hlenτ) (by simpa using harity)
        (fun j hj => ?_) (by simpa using hV) (by simpa using hV')
        (fun n hn => ?_)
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
      intro _ _ _ _ _ _ _ _ _ _ _ _ h₀ h₁ hd hα hlenτ harity hargs hV hex hσd hlen _ ih σ hcompat
      subst h₀ h₁ hσd
      rw [BC.Ty.substLifetimes_variants]
      simp only [BC.Ty.substLifetimes, map_rename_map_ofOpt]
      refine .variantsAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ)
        (by simpa using harity) (fun j hj => ?_) (by simpa using hV)
        (fun n υs h => ?_) rfl (fun n υs h => ?_)
        (fun n υs h k hk hk' => ?_)
      · simpa only [List.getElem_map] using
          BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
      · obtain ⟨υs₀, h₀, -⟩ := BC.Variants.lookup_map_optMap_eq_some.mp h
        exact hex n υs₀ h₀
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
      rename_i h₀ h₁ hd hα hlenτ hargs hn hfields hlenυ hsubs ihυ harity hex σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Ty.substLifetimes, map_rename_map_ofOpt]
      refine .consAdtOld rfl rfl hd (by simpa using hα) (by simpa using hlenτ) ?_
        hn
        (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
        (by simpa) (fun k hk => ?_) (by simpa using harity) hex
      · intro j hj
        simpa only [List.getElem_map] using
          BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hfield := ihυ (σ := σ) k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  case adtStruct =>
      intros
      rename_i h₀ h₁ hd hα hone hlenτ hargs hfields hlenυ hsubs ihυ harity hex σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Ty.substLifetimes, map_rename_map_ofOpt]
      refine .adtStructOld rfl rfl hd (by simpa using hα) hone (by simpa using hlenτ) ?_
        (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
        (by simpa) (fun k hk => ?_) (by simpa using harity) hex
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
      rename_i hτ hd hlenα hlenτ hone hτf _ ih hex σ hcompat
      subst hτ
      simp only [BC.Ty.substLifetimes, map_rename_map_ofOpt]
      refine .structOld rfl hd (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ) hone
        (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hτf) (fun k hk => ?_) hex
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

/-- `σ` keeps the lifetimes `L` apart: no other lifetime has the image of one of them. It
    holds for an injective `σ`, and for a collapse fixing `L` whose target is not in `L`. -/
def LftSubstSep (σ : Lifetime → Lifetime) (L : List Lifetime) : Prop :=
  ∀ η ∈ L, ∀ y, σ y = σ η → y = η

theorem LftSubstSep.mono {σ : Lifetime → Lifetime} {L L' : List Lifetime}
    (h : LftSubstSep σ L') (hs : ∀ x ∈ L, x ∈ L') : LftSubstSep σ L :=
  fun η hη => h η (hs η hη)

theorem LftSubstSep.of_injective {σ : Lifetime → Lifetime} (hinj : Function.Injective σ)
    (L : List Lifetime) : LftSubstSep σ L :=
  fun _ _ _ he => hinj he

/-- Lifetime inclusion survives an extension, as long as the shorter side is not one of the
    lifetimes the extension makes live. -/
private theorem BC.LftLe.extendPre_of_notNew {Γ : BC.LftCtx} {ηs : List Lifetime}
    {C : List BC.LftOptConstraint} {α β : Option Lifetime} (h : BC.LftLe Γ α β)
    (hα : ∀ a, α = some a → a ∈ ηs → a ∈ Γ.live) :
    BC.LftLe (Γ.extendPre ηs C) α β := by
  have hdead : ∀ {γ : Option Lifetime}, BC.LftDead Γ γ →
      (∀ a, γ = some a → a ∈ ηs → a ∈ Γ.live) → BC.LftDead (Γ.extendPre ηs C) γ := by
    intro γ hd hγ
    cases hd with
    | emptyDead hdeq => cases hdeq; exact .emptyDead rfl
    | dead hdeq hn =>
        cases hdeq
        exact .dead rfl fun hl => (BC.LftCtx.mem_extendPre_live.mp hl).elim hn
          (fun hm => hn (hγ _ rfl hm))
  revert hα
  induction h with
  | refl heq => exact fun _ => .reflOld heq
  | assum hc =>
      refine fun _ => .assum ?_
      simp only [BC.LftCtx.extendPre]
      exact Finset.mem_union_left _ hc
  | @trans a m b h₁ _ ih₁ ih₂ =>
      intro hα
      by_cases hm : ∀ x, m = some x → x ∈ ηs → x ∈ Γ.live
      · exact .trans (ih₁ hα) (ih₂ hm)
      · obtain ⟨x, rfl, -, hx⟩ : ∃ x, m = some x ∧ x ∈ ηs ∧ x ∉ Γ.live := by
          by_contra hne
          exact hm fun x hx hmem => by
            by_contra hl
            exact hne ⟨x, hx, hmem, hl⟩
        have hda : BC.LftDead Γ a := (BC.LftDead.dead rfl hx).leDead h₁
        exact .deadLe (hdead hda hα)
  | deadLe hd => exact fun hα => .deadLe (hdead hd hα)

/-- A substitution compatible with `Γ` that keeps the lifetimes `η⃗` apart is compatible with
    `Γ` extended with `η⃗` and constraints whose longer side is among them. -/
theorem LftSubstCompat.extend_sep {σ : Lifetime → Lifetime} {Γ : BC.LftCtx}
    [hc : LftSubstCompat σ Γ] {ηs : List Lifetime} {C : List BC.LftOptConstraint}
    (hC : ∀ c ∈ C, ∃ η ∈ ηs, c.longer = some η) (hsep : LftSubstSep σ ηs) :
    LftSubstCompat σ (Γ.extend ηs C) := by
  rw [BC.LftCtx.extend_eq_extendPre_of_longer hC]
  refine ⟨fun γ δ he hδ => ?_, fun γ δ he => ?_⟩
  · rcases BC.LftCtx.mem_extendPre_live.mp hδ with hδ | hδ
    · exact BC.LftCtx.mem_extendPre_live.mpr (Or.inl (hc.live γ δ he hδ))
    · exact BC.LftCtx.mem_extendPre_live.mpr (Or.inr ((hsep δ hδ γ he) ▸ hδ))
  · by_cases hγ : γ ∈ ηs
    · exact .reflOld (congrArg some (hsep γ hγ δ he.symm).symm)
    · exact BC.LftLe.extendPre_of_notNew (hc.lftLe γ δ he)
        (fun a ha hm => absurd (Option.some.inj ha ▸ hm) hγ)

/-- The image of such an extended context is the extension of the image. -/
theorem LftSubstCompat.tight_extend_sep {σ : Lifetime → Lifetime} {Γ : BC.LftCtx}
    [hc : LftSubstCompat σ Γ] {ηs : List Lifetime} {C : List BC.LftOptConstraint}
    (hC : ∀ c ∈ C, ∃ η ∈ ηs, c.longer = some η) (hsep : LftSubstSep σ ηs) :
    @BC.LftCtx.substLifetimesTight σ (Γ.extend ηs C) (LftSubstCompat.extend_sep hC hsep) =
      (BC.LftCtx.substLifetimesTight σ Γ).extend (ηs.map σ)
        (BC.LftOptConstraint.substLifetimes σ C) := by
  have hext : LftSubstCompat σ (Γ.extend ηs C) := LftSubstCompat.extend_sep hC hsep
  have hpre : LftSubstCompat σ (Γ.extendPre ηs C) :=
    (BC.LftCtx.extend_eq_extendPre_of_longer hC) ▸ hext
  rw [hext.tight_eq, hc.tight_eq, hpre.extend_subst]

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

theorem HasType.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value} {τ : BC.Ty}
    [hcompat : LftSubstCompat σ Γ]
    (h : HasType D Δ Γ Α v τ) :
    HasType D Δ (BC.LftCtx.substLifetimesTight σ Γ) (Α.image (Option.map σ))
      (v.substLifetimes σ) (τ.substLifetimes σ) := by
  have he := ToBC.substLifetimes σ (v := v) rfl
  simpa only [HasType, he] using BC.Subtype.substLifetimes σ h

private theorem Forgettable.substLifetimes_aux {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {v : Value} (h : Forgettable D Δ Γ Α inside v) :
    ∀ [LftSubstCompat σ Γ], LftSubstSep σ v.hidden →
    Forgettable D Δ (BC.LftCtx.substLifetimesTight σ Γ) (Α.image (Option.map σ))
      inside (v.substLifetimes σ) := by
  induction h
  case fnPtr =>
      intro _ _
      rename_i hv _ _
      subst hv
      simp only [Value.substLifetimes]
      exact .fnPtr rfl
  case ifThenElse Γ Α inside source child s b τ_i_0 τ hv hc ht ih =>
    intro _ hH
    subst hv
    have ih := ih (by simpa only [Value.hidden] using hH)
    simp only [Value.substLifetimes]
    exact .ifThenElse rfl ih (BC.Forgettable.substLifetimes σ ht)
  case resLoan Γ Α inside v c res vis ℓ a₀ b₀ α β p f ts hv ht hc hf ih =>
    intro _ hH
    subst hv
    have ih := ih (by simpa only [Value.hidden] using hH)
    have hf' := BC.Forgettable.substLifetimes σ hf
    have ht' := BC.Subtype.substLifetimes σ ht
    rw [BC.LftCtx.substLifetimesTight_kill σ, ← ToBC.substLifetimes σ (v := c) rfl] at ht'
    simp only [Value.substLifetimes]
    exact .resLoan rfl
      (by simpa only [Finset.image_empty, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.map_rename_ofOpt] using ht')
      ih.change_alpha_inside
      (by simpa only [BC.Ty.substLifetimes, latestFuture_substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftVar.map_rename_ofOpt] using hf')
  case resBorrow Γ Α inside res_b v ℓ a₀ α b₀ β p f₀ f ts hv hf =>
    intro _ hH
    subst hv
    simp only [Value.substLifetimes]
    exact .resBorrow rfl (by
      simpa only [BC.Ty.substLifetimes, latestFuture_substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftVar.map_rename_ofOpt] using
        BC.Forgettable.substLifetimes σ hf)
  case cyclicResLoan Γ Α inside v c vis ℓ A b₀ β f ts hv hf =>
    intro _ hH
    subst hv
    simp only [Value.substLifetimes]
    exact .cyclicResLoan rfl (by
      simpa only [BC.Ty.substLifetimes, latestFuture_substLifetimes, Option.map_some,
        BC.LftVar.rename] using
        BC.Forgettable.substLifetimes σ hf)
  case cyclicResBorrow Γ Α inside v ℓ A b₀ β f₀ f p ts hv hf =>
    intro _ hH
    subst hv
    simp only [Value.substLifetimes]
    exact .cyclicResBorrow rfl (by
      simpa only [BC.Ty.substLifetimes, latestFuture_substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftVar.map_rename_ofOpt] using
        BC.Forgettable.substLifetimes σ hf)
  case activatedResLoan Γ Α inside v c α β p t f hv hf hc ih =>
    intro _ hH
    subst hv
    have ih := ih (by simpa only [Value.hidden] using hH)
    simp only [Value.substLifetimes]
    have hsub' := BC.Subtype.substLifetimes σ hf
    rw [BC.LftCtx.substLifetimesTight_kill σ] at hsub'
    exact .activatedResLoan rfl
      (by simpa only [Finset.image_empty, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.map_rename_ofOpt] using hsub') ih
  case activatedResBorrow Γ Α inside v c α β p f hv hf hc ih =>
    intro _ hH
    subst hv
    have ih := ih (by simpa only [Value.hidden] using hH)
    simp only [Value.substLifetimes]
    exact .activatedResBorrow rfl
      (by simpa only [BC.Ty.substLifetimes, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.map_rename_ofOpt] using
        BC.Forgettable.substLifetimes σ hf) ih
  case lit Γ Α inside v q lv hv =>
    intro _ hH
    subst hv
    simp only [Value.substLifetimes]
    exact .lit rfl
  case var Γ Α inside v v_inner name hv hconstraint =>
    intro _ hH
    subst hv
    simp only [Value.substLifetimes]
    exact .var rfl hconstraint
  case tuple Γ Α inside v vs hv hcomponents ih =>
    intro _ hH
    subst hv
    have ih := fun i hi => ih i hi (hH.mono fun x hx => by
      simp only [Value.hidden, Values.hidden_eq_flatMap]
      exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hi, hx⟩)
    simp only [Value.substLifetimes]
    exact .tuple rfl (fun i hi => by
      have hcomponent := ih i (by simpa using hi)
      simpa only [List.getElem_map] using hcomponent)
  case mutBorrow Γ Α inside v v_c ℓ β₀ β τ_p_0 τ_p hv hsub _ ih =>
    intro _ hH
    subst hv
    have ih := ih (by simpa only [Value.hidden] using hH)
    have hsub' := BC.Subtype.substLifetimes σ hsub
    rw [BC.LftCtx.substLifetimesTight_kill σ] at hsub'
    rw [← ToBC.substLifetimes σ (v := v_c) rfl] at hsub'
    simp only [Value.substLifetimes]
    exact .mutBorrow rfl (by simpa only [Finset.image_empty, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.map_rename_ofOpt] using hsub') ih.change_alpha_inside
  case deadMutBorrow Γ Α inside v β τ_p_0 τ_p τ_c_0 τ_c v? hv hsub =>
    intro _ hH
    subst hv
    have hsub' := BC.Subtype.substLifetimes σ hsub
    rw [BC.LftCtx.substLifetimesTight_kill σ] at hsub'
    cases v? with
    | none =>
        simp only [Value.substLifetimes]
        exact .deadMutBorrow rfl (by simpa only [Finset.image_empty, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.map_rename_ofOpt] using hsub')
    | some w =>
        simp only [Value.substLifetimes]
        exact .deadMutBorrow rfl (by simpa only [Finset.image_empty, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.map_rename_ofOpt] using hsub')
  case mutLoan Γ Α inside v vis ℓ β₀ β τ_f τs hv hforget =>
    intro _ hH
    subst hv
    simp only [Value.substLifetimes]
    exact .mutLoan rfl (by
      simpa [BC.Ty.substLifetimes, BC.LftVar.rename,
        latestFuture_substLifetimes] using
        BC.Forgettable.substLifetimes σ hforget)
  case cyclicMutLoan Γ Α inside v vis ℓ A β τ_f τs hv hforget =>
    intro _ hH
    subst hv
    simp only [Value.substLifetimes]
    exact .cyclicMutLoan rfl (by
      simpa [BC.Ty.substLifetimes, BC.LftVar.rename,
        latestFuture_substLifetimes] using
        BC.Forgettable.substLifetimes σ hforget)
  case cyclicMutBorrow Γ Α inside v v_c ℓ A β τ_p_0 τ_p τ_c_0 τ_c hv hsub _ ih =>
    intro _ hH
    subst hv
    have ih := ih (by simpa only [Value.hidden] using hH)
    have hsub' := BC.Subtype.substLifetimes σ hsub
    simp only [Finset.image_empty] at hsub'
    simp only [Value.substLifetimes]
    exact .cyclicMutBorrow rfl hsub' ih.change_alpha_inside
  case pinnedMutBorrow Γ Α inside v v_c ℓ α₀ _ τ_p_0 τ_p τ_c hv hsub _ ih =>
    intro _ hH
    subst hv
    have ih := ih (by simpa only [Value.hidden] using hH)
    have hsub' := BC.Subtype.substLifetimes σ hsub
    rw [BC.LftCtx.substLifetimesTight_kill σ] at hsub'
    simp only [Value.substLifetimes]
    exact .pinnedMutBorrow rfl (by simpa only [Finset.image_empty, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.map_rename_ofOpt] using hsub')
      ih.change_alpha_inside
  case virtualMutLoan Γ Α inside v v_inner β₀ β τ_f τs hv hforget _ ih =>
    intro _ hH
    subst hv
    have ih := ih (by simpa only [Value.hidden] using hH)
    simp only [Value.substLifetimes]
    exact .virtualMutLoan rfl (by
      simpa [BC.Ty.substLifetimes, BC.LftVar.rename,
        latestFuture_substLifetimes] using
        BC.Forgettable.substLifetimes σ hforget) ih
  case fakeMutLoan Γ Α inside v v_inner β hv hallow _ ih =>
    intro _ hH
    subst hv
    have ih := ih (by simpa only [Value.hidden] using hH)
    simp only [Value.substLifetimes]
    exact .fakeMutLoan rfl
      (hallow.imp_right (fun hd => by
        simpa only [BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.map_rename_ofOpt] using BC.LftDead.substLifetimesTight σ hd)) ih
  case shrLoan Γ Α inside v v_inner vis ℓ β hv hallow _ ih =>
    /- Forgettable-SharedLoan: the subsumption disjunct travels with the index,
       as in the BC-side case. -/
    intro _ hH
    subst hv
    have ih := ih (by simpa only [Value.hidden] using hH)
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
  case shrBorrow Γ Α inside v ℓ β₀ τ₀ β τ hv =>
    intro _ hH
    subst hv
    simp only [Value.substLifetimes]
    exact .shrBorrow rfl
  case deadShrBorrow Γ Α inside v β τ₀ τ v? hv =>
    intro _ hH
    subst hv
    cases v? with
    | none =>
        simp only [Value.substLifetimes]
        exact .deadShrBorrow rfl
    | some w =>
        simp only [Value.substLifetimes]
        exact .deadShrBorrow rfl
  case box Γ Α inside v v_inner hv _ ih =>
    intro _ hH
    subst hv
    have ih := ih (by simpa only [Value.hidden] using hH)
    simp only [Value.substLifetimes]
    exact .box rfl ih
  case adt Γ Α inside v T T_d n cns αs τs vs ηs ζ φ Γ_h hv hd hshape hlenτ hm hlenvs
      hclause hΓh _ ih =>
    intro _ hH
    subst hv
    subst hΓh
    have hHv : LftSubstSep σ (ηs ++ vs.flatMap Value.hidden) := by
      simpa only [Value.hidden, Values.hidden_eq_flatMap] using hH
    have hsepη : LftSubstSep σ ηs := hHv.mono fun _ hx => List.mem_append_left _ hx
    have hC : ∀ c ∈ (ζ.toList.flatMap fun ζ =>
        ηs.map fun η => (⟨some ζ, some η⟩ : BC.LftOptConstraint)),
        ∃ η ∈ ηs, c.longer = some η := by
      intro c hc
      simp only [List.mem_flatMap, List.mem_map] at hc
      obtain ⟨_, _, η, hη, rfl⟩ := hc
      exact ⟨η, hη, rfl⟩
    have : LftSubstCompat σ (Γ.extend ηs (ζ.toList.flatMap fun ζ =>
        ηs.map fun η => (⟨some ζ, some η⟩ : BC.LftOptConstraint))) :=
      LftSubstCompat.extend_sep hC hsepη
    have hctx := LftSubstCompat.tight_extend_sep (Γ := Γ) hC hsepη
    have hCσ : BC.LftOptConstraint.substLifetimes σ (ζ.toList.flatMap fun ζ =>
          ηs.map fun η => (⟨some ζ, some η⟩ : BC.LftOptConstraint)) =
        ((ζ.map σ).toList.flatMap fun ζ =>
          (ηs.map σ).map fun η => (⟨some ζ, some η⟩ : BC.LftOptConstraint)) := by
      cases ζ with
      | none => rfl
      | some z => simp [BC.LftOptConstraint.substLifetimes, Function.comp_def]
    simp only [Value.substLifetimes]
    refine .adt rfl hd (by simpa only [Option.map_eq_none_iff] using hshape)
      (by simpa using hlenτ) hm
      (by simpa using hlenvs)
      (fun hc => ?_) rfl (fun k hk => ?_)
    · obtain ⟨lfts, θ₀, he, hα, hhead⟩ := hclause hc
      exact ⟨lfts.map (Option.map σ), θ₀.substLifetimes σ, by simp only [he, Option.map_some],
        by simpa only [List.length_map] using hα,
        by simpa [BC.Ty.substLifetimes, Function.comp_def, BC.LftVar.map_rename_ofOpt] using
          BC.Forgettable.substLifetimes σ hhead⟩
    · have hk' : k < vs.length := by simpa using hk
      have hs := ih k hk' (hHv.mono fun _ hx =>
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hk', hx⟩))
      rw [hctx, hCσ] at hs
      simpa only [List.getElem_map] using hs
  case variants Γ Α inside v T n τs vs V hv _ hbc ih =>
    intro _ hH
    subst hv
    have ih := fun i hi => ih i hi (hH.mono fun x hx => by
      simp only [Value.hidden, Values.hidden_eq_flatMap]
      exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hi, hx⟩)
    rw [Value.substLifetimes_variants]
    refine .variants rfl (fun k hk => ?_) ?_
    · have hs := ih k (by simpa using hk)
      simpa only [List.getElem_map] using hs
    · simpa only [BC.Ty.substLifetimes_variants] using BC.Forgettable.substLifetimes σ hbc
  case bot Γ Α inside v v_inner τ hv =>
    intro _ hH
    subst hv
    cases v_inner with
    | none =>
        simp only [Value.substLifetimes]
        exact .bot rfl
    | some w =>
        simp only [Value.substLifetimes]
        exact .bot rfl

theorem Forgettable.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    [hcompat : LftSubstCompat σ Γ]
    {v : Value} (hsep : LftSubstSep σ v.hidden) (h : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ (BC.LftCtx.substLifetimesTight σ Γ) (Α.image (Option.map σ))
      inside (v.substLifetimes σ) :=
  Forgettable.substLifetimes_aux σ h hsep

private theorem BC.LftFrozenOpt.toFree_mapFree_to {Γ Γ' : BC.LftCtx}
    {g : Option Lifetime → Option Lifetime}
    (hg : ∀ α : Option Lifetime, BC.LftFrozenOpt Γ α → BC.LftFrozenOpt Γ' (g α))
    {x : Option BC.LftVar} (hx : BC.LftFrozenOpt Γ (BC.LftVar.toFree? x)) :
    BC.LftFrozenOpt Γ' (BC.LftVar.toFree? (BC.LftVar.mapFree g x)) := by
  rcases x with _ | (a | b)
  · exact hx.elim
  · simp only [BC.LftVar.mapFree, BC.LftVar.toFree?_ofOpt]
    exact hg (some a) hx
  · exact hx.elim


private theorem BCValueAllFrozenDeep.mapOpt_to {Γ Γ' : BC.LftCtx}
    {g : Option Lifetime → Option Lifetime} (hg0 : g none = none)
    (hg : ∀ α : Option Lifetime, BC.LftFrozenOpt Γ α → BC.LftFrozenOpt Γ' (g α)) :
    ∀ (τ : BC.Ty), BCValueAllFrozenDeep Γ τ →
      BCValueAllFrozenDeep Γ' (τ.mapOptLifetimes g) := by
  suffices H : ∀ (τ : BC.Ty) (Γ Γ' : BC.LftCtx) (g : Option Lifetime → Option Lifetime),
      g none = none → (∀ α : Option Lifetime, BC.LftFrozenOpt Γ α → BC.LftFrozenOpt Γ' (g α)) →
      BCValueAllFrozenDeep Γ τ → BCValueAllFrozenDeep Γ' (τ.mapOptLifetimes g) from
    fun τ => H τ Γ Γ' g hg0 hg
  refine BC.Ty.induct_open ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants
  case variants =>
    intro T τs V _ ihV Γ Γ' g hg0 hg h
    rw [BC.Ty.mapOptLifetimes_variants]
    simp only [BCValueAllFrozenDeep] at h ⊢
    exact BC.Variants.forall_mem_map_optMap.mpr fun υs hυs υ hυ =>
      ihV υs hυs υ hυ Γ Γ' g hg0 hg (h υs hυs υ hυ)
  case lit => intros; simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep]
  case var => intros; simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep]
  case bot => intros; simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep]
  case symbolic => intros; simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep]
  case tuple =>
    intro τs ih Γ Γ' g hg0 hg h
    simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ
    exact ih σ hσ Γ Γ' g hg0 hg (h σ hσ)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ Γ' g hg0 hg h
    simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨BC.LftFrozenOpt.toFree_mapFree_to hg h.1, ihp Γ Γ' g hg0 hg h.2.1, ihc Γ Γ' g hg0 hg h.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ Γ' g hg0 hg h
    simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨BC.LftFrozenOpt.toFree_mapFree_to hg h.1, ih Γ Γ' g hg0 hg h.2⟩
  case mutLoan =>
    intro α τ ih Γ Γ' g hg0 hg h
    simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨BC.LftFrozenOpt.toFree_mapFree_to hg h.1, ih Γ Γ' g hg0 hg h.2⟩
  case shrLoan =>
    intro α τ ih Γ Γ' g hg0 hg h
    simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨BC.LftFrozenOpt.toFree_mapFree_to hg h.1, ih Γ Γ' g hg0 hg h.2⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ Γ' g hg0 hg h
    simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨BC.LftFrozenOpt.toFree_mapFree_to hg h.1, BC.LftFrozenOpt.toFree_mapFree_to hg h.2.1,
      ihp Γ Γ' g hg0 hg h.2.2.1, ihc Γ Γ' g hg0 hg h.2.2.2.1, ihf Γ Γ' g hg0 hg h.2.2.2.2⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ Γ' g hg0 hg h
    simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨BC.LftFrozenOpt.toFree_mapFree_to hg h.1, BC.LftFrozenOpt.toFree_mapFree_to hg h.2.1,
      ihp Γ Γ' g hg0 hg h.2.2.1, ihf Γ Γ' g hg0 hg h.2.2.2⟩
  case box =>
    intro τ ih Γ Γ' g hg0 hg h
    simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ih Γ Γ' g hg0 hg h
  case adt =>
    intro T αs τs ih Γ Γ' g hg0 hg h
    simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    refine ⟨fun α hα => ?_, fun τ hτ => ?_⟩
    · obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
      exact BC.LftFrozenOpt.toFree_mapFree_to hg (h.1 β hβ)
    · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ
      exact ih σ hσ Γ Γ' g hg0 hg (h.2 σ hσ)
  case cons =>
    intro T n τs υs _ ihυ Γ Γ' g hg0 hg h
    simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    intro υ hυ
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hυ
    exact ihυ σ hσ Γ Γ' g hg0 hg (h σ hσ)
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ Γ' g hg0 hg h
    simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨ih₀ Γ Γ' g hg0 hg h.1, ih₁ Γ Γ' g hg0 hg h.2⟩
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ Γ' g hg0 hg h
    obtain ⟨βs, hfr⟩ := BC.Fresh.exists ((Γ.lifetimes ∪ Γ'.lifetimes) ∪
      (BC.Ty.fnPtr n C τs τ).fullLifetimes ∪
      ((BC.Ty.fnPtr n C τs τ).mapOptLifetimes g).lifetimes) n
    obtain ⟨hC, hfz, hτs, hτ⟩ := h.fnPtr_forall (hfr.mono fun x hx => by
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (BC.Ty.lifetimes_subset_fullLifetimes _ hx)))
    have hfr' : BC.Fresh n βs (Γ'.lifetimes ∪
        ((BC.Ty.fnPtr n C τs τ).mapOptLifetimes g).lifetimes) :=
      hfr.mono fun x hx => by
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
        · exact Finset.mem_union_right _ hx
    obtain ⟨hlC, hlτs, hlτ⟩ := BC.Ty.fullLifetimes_fnPtr_components (n := n) (C := C)
      (τs := τs) (τ := τ)
    have hnot : ∀ x, x ∈ (BC.Ty.fnPtr n C τs τ).fullLifetimes → ∀ β ∈ βs, β ≠ x :=
      fun x hx β hβ hβx => hfr.not_mem hβ (hβx ▸ Finset.mem_union_left _
        (Finset.mem_union_right _ hx))
    have hg' : ∀ α : Option Lifetime, BC.LftFrozenOpt (Γ.addFrozen βs) α →
        BC.LftFrozenOpt (Γ'.addFrozen βs) (BC.Lifetime.fixOn βs g α) := by
      intro α hα
      rcases α with _ | b
      · exact hα.elim
      · by_cases hb : b ∈ βs
        · simp only [BC.Lifetime.fixOn, hb, if_true]
          exact Finset.mem_union_right _ (List.mem_toFinset.mpr hb)
        · rw [BC.Lifetime.fixOn_of_not_mem g hb]
          have hbΓ : b ∈ Γ.frozen := by
            rcases Finset.mem_union.mp hα with h' | h'
            · exact h'
            · exact absurd (List.mem_toFinset.mp h') hb
          have := hg (some b) hbΓ
          rcases hgb : g (some b) with _ | c
          · rw [hgb] at this; exact this.elim
          · rw [hgb] at this; exact Finset.mem_union_left _ this
    have hg0' : BC.Lifetime.fixOn βs g none = none := hg0
    have hcomp : ∀ v : BC.Ty,
        (∀ x ∈ v.fullLifetimes, x ∈ (BC.Ty.fnPtr n C τs τ).fullLifetimes) →
        BCValueAllFrozenDeep (Γ'.addFrozen βs)
          ((v.open (βs.map some)).mapOptLifetimes (BC.Lifetime.fixOn βs g)) →
        BCValueAllFrozenDeep (Γ'.addFrozen βs)
          ((v.mapOptLifetimes g).open (βs.map some)) := by
      intro v hv hval
      have hfix := BC.Ty.mapOptLifetimes_fixOn g (τ := v)
        fun β hβ hx => hnot _ (hv _ hx) β hβ rfl
      rw [← hfix]
      have h' := BC.Ty.mapOptLifetimes_openLft (BC.Lifetime.fixOn βs g) (βs.map some) v 0
      rw [BC.Lifetime.fixOn_map βs g] at h'
      rw [← h']
      exact hval
    have hCeq : BC.LftVarConstraint.open (βs.map some) 0 (BC.LftVarConstraint.mapFree g C) =
        BC.LftVarConstraint.mapFree (BC.Lifetime.fixOn βs g)
          (BC.LftVarConstraint.open (βs.map some) 0 C) := by
      rw [← BC.LftVarConstraint.mapFree_fixOn g (C := C) fun β hβ hx => hnot _ (hlC _ hx) β hβ rfl,
        ← BC.LftVarConstraint.mapFree_openBody _ (BC.Lifetime.fixOn_map βs g)]
    simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep]
    refine ⟨βs, _, ?_, (BC.LftVarConstraint.map_toFree_toVar_of_closed ?_).symm, ?_, ?_, ?_⟩
    · simpa only [BC.Ty.mapOptLifetimes] using hfr'
    · rw [hCeq]
      exact BC.LftVarConstraint.LC_mapFree hC
    · intro α hα
      rw [hCeq, BC.LftVarConstraint.mem_lifetimes_iff] at hα
      obtain ⟨c, hc, hα⟩ := hα
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      have hend : ∀ e : Option BC.LftVar,
          (∀ a ∈ BC.LftVar.freeLifetimes e, a ∈ BC.LftVarConstraint.lifetimes
            (BC.LftVarConstraint.open (βs.map some) 0 C)) →
          α ∈ BC.LftVar.freeLifetimes (BC.LftVar.mapFree (BC.Lifetime.fixOn βs g) e) →
          α ∈ (Γ'.addFrozen βs).frozen := by
        intro e he hαe
        rcases e with _ | (a | b)
        · exfalso
          simp only [BC.LftVar.mapFree] at hαe
          rw [hg0', BC.LftVar.ofOpt_none] at hαe
          simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hαe
        · have ha := hg' (some a) (hfz a (he a (by
            simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?])))
          simp only [BC.LftVar.mapFree] at hαe
          rcases hfa : BC.Lifetime.fixOn βs g (some a) with _ | x
          · rw [hfa] at ha; exact ha.elim
          · rw [hfa] at ha hαe
            simp [BC.LftVar.freeLifetimes, BC.LftVar.ofOpt, BC.LftVar.toFree?] at hαe
            exact hαe ▸ ha
        · simp [BC.LftVar.mapFree, BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hαe
      rcases hα with hα | hα
      · exact hend _ (fun a ha => BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inl ha⟩) hα
      · exact hend _ (fun a ha => BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inr ha⟩) hα
    · intro x hx
      obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hx
      exact hcomp τ' (hlτs τ' hτ')
        ((ihop 0 (βs.map some)).1 τ' hτ' _ _ _ hg0' hg' (hτs τ' hτ'))
    · exact hcomp τ hlτ ((ihop 0 (βs.map some)).2 _ _ _ hg0' hg' hτ)

/-- Substituting lifetimes maps deep frozenness in `Γ` to deep frozenness in `Γ'` when `σ` maps
    the frozen lifetimes of `Γ` to frozen lifetimes of `Γ'`. -/
private theorem BCValueAllFrozenDeep.substLifetimes_to
    {Γ Γ' : BC.LftCtx} {σ : Lifetime → Lifetime} {τ : BC.Ty}
    (hmap : ∀ α ∈ Γ.frozen, σ α ∈ Γ'.frozen)
    (hfrozen : BCValueAllFrozenDeep Γ τ) :
    BCValueAllFrozenDeep Γ' (τ.substLifetimes σ) := by
  rw [BC.Ty.substLifetimes_eq_mapOpt]
  refine BCValueAllFrozenDeep.mapOpt_to rfl (fun α hα => ?_) τ hfrozen
  rcases α with _ | a
  · exact hα.elim
  · exact hmap a hα

/-- The LLBCα counterpart of `BCValueAllFrozenDeep.substLifetimes`. It is stated
    as a `Frozen`-preservation rather than a syntactic equality because
    `frozen_value` puts no constraint on bottom annotations, which `subst` does
    rewrite. -/
private theorem Value.Frozen.substLifetimes_to
    {Γ Γ' : BC.LftCtx} {σ : Lifetime → Lifetime} {v : Value}
    (hmap : ∀ α ∈ Γ.frozen, σ α ∈ Γ'.frozen)
    (hfrozen : v.Frozen Γ) :
    (v.substLifetimes σ).Frozen Γ' := by
  have hopt : ∀ {α : Option Lifetime},
        BC.LftFrozenOpt Γ α → BC.LftFrozenOpt Γ' (α.map σ) := by
    intro α hα
    cases α with
    | none => exact (hα : False).elim
    | some α => exact hmap α hα
  have hbc : ∀ {τs : List BC.Ty},
        (∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ) →
        ∀ ρ ∈ τs.map (BC.Ty.substLifetimes σ),
          BCValueAllFrozenDeep Γ' ρ := by
    intro τs hall ρ hmem
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hmem
    exact BCValueAllFrozenDeep.substLifetimes_to hmap (hall τ hτ)
  have hlft : ∀ {γs : List (Option Lifetime)},
        (∀ γ ∈ γs, BC.LftFrozenOpt Γ γ) →
        ∀ δ ∈ γs.map (Option.map σ), BC.LftFrozenOpt Γ' δ := by
    intro γs hall δ hmem
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hmem
    exact hopt (hall γ hγ)
  have key : ∀ n, ∀ {v : Value}, sizeOf v < n →
        v.Frozen Γ → (v.substLifetimes σ).Frozen Γ' := by
    intro n
    induction n with
    | zero =>
          intro v hsize
          omega
    | succ n ih =>
          have hvals : ∀ vs : List Value, Values.Frozen Γ vs →
              sizeOf vs < n →
              Values.Frozen Γ' (vs.map (Value.substLifetimes σ)) := by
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
                BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2⟩
          | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
              simp only [Value.substLifetimes, Value.Frozen] at hfrozen ⊢
              exact ⟨hmap a₀ hfrozen.1,
                hopt hfrozen.2.1, hmap b₀ hfrozen.2.2.1,
                hopt hfrozen.2.2.2.1,
                ih (by simp at hsize; omega) hfrozen.2.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2.2.2.2.2.1, hbc hfrozen.2.2.2.2.2.2.2⟩
          | resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f =>
              simp only [Value.substLifetimes, Value.Frozen] at hfrozen ⊢
              exact ⟨hmap a₀ hfrozen.1,
                hmap α hfrozen.2.1,
                hmap b₀ hfrozen.2.2.1, hopt hfrozen.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2.2.2.2.2.1,
                hbc hfrozen.2.2.2.2.2.2.2⟩
          | activatedResLoan α p t β f c =>
              simp only [Value.substLifetimes, Value.Frozen] at hfrozen ⊢
              exact ⟨hopt hfrozen.1, hopt hfrozen.2.1, ih (by simp at hsize; omega) hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2.2.2.2⟩
          | activatedResBorrow α p β f c =>
              simp only [Value.substLifetimes, Value.Frozen] at hfrozen ⊢
              exact ⟨hopt hfrozen.1, hopt hfrozen.2.1, ih (by simp at hsize; omega) hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2.2.2⟩
          | cyclicResLoan vis ℓ Α_c b₀ β f ts c =>
              simp only [Value.substLifetimes, Value.Frozen] at hfrozen ⊢
              exact ⟨hmap b₀ hfrozen.1,
                hmap β hfrozen.2.1,
                ih (by simp at hsize; omega) hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2.2.1, hbc hfrozen.2.2.2.2⟩
          | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
              simp only [Value.substLifetimes, Value.Frozen] at hfrozen ⊢
              exact ⟨hmap b₀ hfrozen.1, hopt hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2.2.2.1,
                hbc hfrozen.2.2.2.2.2⟩
          | lit _ => simp only [Value.substLifetimes, Value.Frozen]
          | fnPtr f τs τ_fn τ_fn_0 =>
              simp only [Value.substLifetimes, Value.Frozen] at hfrozen ⊢
              refine ⟨fun ρ hmem => ?_, BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2⟩
              obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hmem
              exact BCValueAllFrozenDeep.substLifetimes_to hmap (hfrozen.1 τ hτ)
          | var name inner =>
              change inner.Frozen Γ at hfrozen
              simp only [Value.substLifetimes]
              change (inner.substLifetimes σ).Frozen Γ'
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
              refine ⟨hmap α₀ hfrozen.1,
                hmap α hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2.1,
                hbc hfrozen.2.2.2⟩
          | mutBorrow _ α₀ α τ_p_0 τ_p inner =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimes, Value.Frozen]
              exact ⟨hmap α₀ hfrozen.1,
                hopt hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2.2.1,
                ih (by simp_all; omega) hfrozen.2.2.2.2⟩
          | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
              cases ov with
              | none =>
                  simp only [Value.Frozen] at hfrozen
                  simp only [Value.substLifetimes, Value.Frozen]
                  exact ⟨hopt hfrozen.1,
                    BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.1,
                    BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2.1,
                    BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2.2.1,
                    BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2.2.2⟩
              | some inner =>
                  simp only [Value.Frozen] at hfrozen
                  simp only [Value.substLifetimes, Value.Frozen]
                  exact ⟨hopt hfrozen.1,
                    BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.1,
                    BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2.1,
                    BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2.2.1,
                    BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2.2.2.1,
                    ih (by simp_all; omega) hfrozen.2.2.2.2.2⟩
          | cyclicMutLoan _ _ _ α τ_f τs =>
              -- `Value.Frozen` of a cyclic mutable loan is `False`.
              simp only [Value.Frozen] at hfrozen
          | cyclicMutBorrow _ _ β τ_p_0 τ_p τ_c_0 τ_c inner =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimes, Value.Frozen]
              exact ⟨hopt hfrozen.1,
                BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2.2.2.1,
                ih (by simp_all; omega) hfrozen.2.2.2.2.2⟩
          | pinnedMutBorrow =>
              -- `Value.Frozen` of a pinned mutable borrow is `False`.
              exact hfrozen.1.elim
          | virtualMutLoan α₀ α inner τ_f τs =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimes, Value.Frozen]
              exact ⟨hmap α₀ hfrozen.1,
                hmap α hfrozen.2.1,
                ih (by simp_all; omega) hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2.2.1,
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
              exact ⟨hmap α₀ hfrozen.1,
                BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.1,
                hopt hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2.2⟩
          | deadShrBorrow α τ₀ τ ov =>
              cases ov with
              | none =>
                  simp only [Value.Frozen] at hfrozen
                  simp only [Value.substLifetimes, Value.Frozen]
                  exact ⟨hopt hfrozen.1,
                    BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.1,
                    BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2⟩
              | some inner =>
                  simp only [Value.Frozen] at hfrozen
                  simp only [Value.substLifetimes, Value.Frozen]
                  exact ⟨hopt hfrozen.1,
                    BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.1,
                    BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2.2.1,
                    ih (by simp_all; omega) hfrozen.2.2.2⟩
          | box inner =>
              change inner.Frozen Γ at hfrozen
              simp only [Value.substLifetimes]
              change (inner.substLifetimes σ).Frozen Γ'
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
              obtain ⟨lfts, θ₀, he, hl, ht, hθ⟩ := hfrozen.2 hc
              exact ⟨lfts.map (Option.map σ), θ₀.substLifetimes σ, by simp only [he, Option.map_some],
                hlft hl, hbc ht, BCValueAllFrozenDeep.substLifetimes_to hmap hθ⟩
          | variants T nn τs vs V =>
              simp only [Value.Frozen] at hfrozen
              rw [Value.substLifetimes_variants]
              simp only [Value.Frozen]
              refine ⟨hvals vs hfrozen.1 (by simp at hsize ⊢; omega), ?_⟩
              simpa only [BC.Ty.substLifetimes_variants] using
                BCValueAllFrozenDeep.substLifetimes_to hmap hfrozen.2
  exact key (sizeOf v + 1) (Nat.lt_succ_self _) hfrozen

/-- `Value.Frozen.substLifetimes_to` in one context, for `σ` fixing its frozen lifetimes. -/
private theorem Value.Frozen.substLifetimes
    {Γ : BC.LftCtx} {σ : Lifetime → Lifetime} {v : Value}
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hfrozen : v.Frozen Γ) :
    (v.substLifetimes σ).Frozen Γ :=
  Value.Frozen.substLifetimes_to (fun α hα => by rw [hfixes α hα]; exact hα) hfrozen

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
    (hD : D.WellFormed) (Γ' : BC.LftCtx)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hfrozen : τ.AllFrozen Γ)
    (hwf : BC.Ty.WellFormed D Δ.toBC τ) :
    BC.Subtype D Δ.toBC Γ' ∅ (τ.substLifetimes σ) τ ∧
    BC.Subtype D Δ.toBC Γ' ∅ τ (τ.substLifetimes σ) ∧
    BC.SharedSubtype D Δ.toBC Γ' (τ.substLifetimes σ) τ ∧
    BC.SharedSubtype D Δ.toBC Γ' τ (τ.substLifetimes σ) := by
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
theorem Value.WellFormed.fnPtr_substLifetimes {Δ : TyVarCtx} (hD : D.WellFormed)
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
        · simp [BC.LftCtx.endLft, BC.LftDead.emptyDead rfl]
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

mutual
/-- A lifetime substitution maps the hidden lists. -/
theorem Value.hidden_substLifetimes (σ : Lifetime → Lifetime) :
    ∀ v : Value, (v.substLifetimes σ).hidden = v.hidden.map σ
  | .lit .. => by simp only [Value.substLifetimes, Value.hidden, List.map_nil]
  | .var _ v => by
      simp only [Value.substLifetimes, Value.hidden]; exact Value.hidden_substLifetimes σ v
  | .tuple vs => by
      simp only [Value.substLifetimes, Value.hidden]; exact Values.hidden_substLifetimes σ vs
  | .mutLoan .. => by simp only [Value.substLifetimes, Value.hidden, List.map_nil]
  | .mutBorrow _ _ _ _ _ v => by
      simp only [Value.substLifetimes, Value.hidden]; exact Value.hidden_substLifetimes σ v
  | .deadMutBorrow _ _ _ _ _ none => by simp only [Value.substLifetimes, Value.hidden, List.map_nil]
  | .deadMutBorrow _ _ _ _ _ (some v) => by
      simp only [Value.substLifetimes, Value.hidden]; exact Value.hidden_substLifetimes σ v
  | .cyclicMutLoan .. => by simp only [Value.substLifetimes, Value.hidden, List.map_nil]
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
      simp only [Value.substLifetimes, Value.hidden]; exact Value.hidden_substLifetimes σ v
  | .pinnedMutBorrow _ _ _ _ _ _ v => by
      simp only [Value.substLifetimes, Value.hidden]; exact Value.hidden_substLifetimes σ v
  | .virtualMutLoan _ _ v _ _ => by
      simp only [Value.substLifetimes, Value.hidden]; exact Value.hidden_substLifetimes σ v
  | .fakeMutLoan _ v => by
      simp only [Value.substLifetimes, Value.hidden]; exact Value.hidden_substLifetimes σ v
  | .shrLoan _ _ _ v => by
      simp only [Value.substLifetimes, Value.hidden]; exact Value.hidden_substLifetimes σ v
  | .shrBorrow .. => by simp only [Value.substLifetimes, Value.hidden, List.map_nil]
  | .deadShrBorrow _ _ _ none => by simp only [Value.substLifetimes, Value.hidden, List.map_nil]
  | .deadShrBorrow _ _ _ (some v) => by
      simp only [Value.substLifetimes, Value.hidden]; exact Value.hidden_substLifetimes σ v
  | .resBorrow .. => by simp only [Value.substLifetimes, Value.hidden, List.map_nil]
  | .activatedResBorrow _ _ _ _ v => by
      simp only [Value.substLifetimes, Value.hidden]; exact Value.hidden_substLifetimes σ v
  | .cyclicResBorrow .. => by simp only [Value.substLifetimes, Value.hidden, List.map_nil]
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
      simp only [Value.substLifetimes, Value.hidden]; exact Value.hidden_substLifetimes σ v
  | .activatedResLoan _ _ _ _ _ v => by
      simp only [Value.substLifetimes, Value.hidden]; exact Value.hidden_substLifetimes σ v
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
      simp only [Value.substLifetimes, Value.hidden]; exact Value.hidden_substLifetimes σ v
  | .box v => by
      simp only [Value.substLifetimes, Value.hidden]; exact Value.hidden_substLifetimes σ v
  | .adt _ _ _ _ _ vs _ _ _ => by
      simp only [Value.substLifetimes, Value.hidden, List.map_append]
      rw [Values.hidden_substLifetimes σ vs]
  | .variants T n τs vs V => by
      rw [Value.substLifetimes_variants]
      simp only [Value.hidden]
      exact Values.hidden_substLifetimes σ vs
  | .bot none _ => by simp only [Value.substLifetimes, Value.hidden, List.map_nil]
  | .bot (some v) _ => by
      simp only [Value.substLifetimes, Value.hidden]; exact Value.hidden_substLifetimes σ v
  | .fnPtr .. => by simp only [Value.substLifetimes, Value.hidden, List.map_nil]
  | .ifThenElse _ _ v _ _ => by
      simp only [Value.substLifetimes, Value.hidden]; exact Value.hidden_substLifetimes σ v

theorem Values.hidden_substLifetimes (σ : Lifetime → Lifetime) :
    ∀ vs : List Value, Values.hidden (vs.map (Value.substLifetimes σ)) = (Values.hidden vs).map σ
  | [] => rfl
  | v :: vs => by
      simp only [List.map_cons, Values.hidden, List.map_append]
      rw [Value.hidden_substLifetimes σ v, Values.hidden_substLifetimes σ vs]
end

/-- A lifetime substitution keeps the hidden lifetimes live in the tight image. -/
private theorem Value.hiddenLive_substLifetimes {σ : Lifetime → Lifetime} {Γ : BC.LftCtx}
    [hc : LftSubstCompat σ Γ] {v : Value} (h : ∀ η ∈ v.hidden, η ∈ Γ.live) :
    (v.substLifetimes σ).HiddenLive (BC.LftCtx.substLifetimesTight σ Γ) := by
  intro η hη
  rw [Value.hidden_substLifetimes] at hη
  obtain ⟨η₀, h₀, rfl⟩ := List.mem_map.mp hη
  exact BC.LftLive.substLifetimesTight hc (h η₀ h₀)

/-- A compatible substitution maps a frozen lifetime into the frozen lifetimes of its tight
    image, with no fixed-point condition. -/
private theorem LftSubstCompat.map_mem_frozen {σ : Lifetime → Lifetime} {Γ : BC.LftCtx}
    (hc : LftSubstCompat σ Γ) (hfrozenLive : Γ.frozen ⊆ Γ.live)
    {α : Lifetime} (hα : α ∈ Γ.frozen) :
    σ α ∈ (BC.LftCtx.substLifetimesTight σ Γ (hc := hc)).frozen := by
  simp only [BC.LftCtx.substLifetimesTight, Finset.mem_inter,
    Finset.mem_image, BC.LftCtx.mem_substSet]
  exact ⟨⟨α, hα, rfl⟩, ⟨α, hfrozenLive hα, rfl⟩,
    fun γ hγ => hc.live γ α hγ (hfrozenLive hα)⟩

private theorem Value.WellFormed.substLifetimes (hD : D.WellFormed) {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ Γs : BC.LftCtx}
    (hcompat : LftSubstCompat σ Γ)
    (hfixS : ∀ α ∈ Γs.frozen, σ α = α)
    (hfrozenLive : Γ.frozen ⊆ Γ.live)
    (htyFrozen : ∀ {name : String} {τ : BC.Ty},
      Δ.types name = some τ → τ.AllFrozen Γs)
    {Α : BC.LftSet} {allowDead : Bool}
    {v : Value} (h : v.WellFormed D Δ Γ Α allowDead) (hval : v.AllValidLifetimes Γ)
    (hsep : LftSubstSep σ v.hidden) (hHL : v.HiddenLive Γ) :
    (v.substLifetimes σ).WellFormed D Δ
      (BC.LftCtx.substLifetimesTight σ Γ) (Α.image (Option.map σ)) allowDead := by
  have key : ∀ n (v : Value) (Α : BC.LftSet) (allowDead : Bool), sizeOf v < n →
      Value.AllValidLifetimes Γ v → Value.WellFormed D Δ Γ Α v allowDead →
      LftSubstSep σ v.hidden → (∀ η ∈ v.hidden, η ∈ Γ.live) →
      Value.WellFormed D Δ (BC.LftCtx.substLifetimesTight σ Γ)
        (Α.image (Option.map σ)) (v.substLifetimes σ) allowDead
        := by
    intro n
    induction n with
    | zero =>
        intro v Α allowDead hsize
        omega
    | succ n ih =>
        intro v Α allowDead hsize hval h hsep hHL
        cases v with
        | ifThenElse s b inner τ_i_0 τ =>
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            exact ⟨ih inner Α allowDead (by simp at hsize; omega) hval.1 h.1
              (by simpa only [Value.hidden] using hsep) (by simpa only [Value.hidden] using hHL),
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
            · exact (ih c _ allowDead (by simp at hsize; omega) hval.2.2.2.2.1 h.2.2.2.1
              (by simpa only [Value.hidden] using hsep) (by simpa only [Value.hidden] using hHL)).change_alpha
                (hHL := Value.hiddenLive_substLifetimes (by simpa only [Value.hidden] using hHL))
                (BC.LftSet.filterLe_image_subst_retarget σ)
            · intro he
              obtain ⟨hd, ht, hf⟩ := h.2.2.2.2.2.2.2.1 he
              refine ⟨BC.LftDead.substLifetimesTight σ hd, ?_, ?_⟩
              · simpa only [Finset.image_empty] using HasType.substLifetimes σ ht
              · simpa only [Finset.image_empty] using Forgettable.substLifetimes σ (by simpa only [Value.hidden] using hsep) hf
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
              ih l Α allowDead (by simp at hsize; omega) hval.2.2.1 h.2.2.1
                (by simpa only [Value.hidden] using hsep) (by simpa only [Value.hidden] using hHL),
              ?_⟩
            · simpa only [BC.Ty.substLifetimes] using
                BC.Ty.WellFormed.renameLifetimes σ h.2.1
            · simpa only [BC.Ty.substLifetimes] using
                HasType.substLifetimes σ h.2.2.2
        | activatedResBorrow α p β f b =>
            simp only [Value.substLifetimes, Value.WellFormed, BC.LftVar.monadLift_eq_ofOpt,
              ← BC.LftVar.map_rename_ofOpt] at h ⊢
            refine ⟨?_, ih b Α allowDead (by simp at hsize; omega) hval.2.2.1 h.2.1
              (by simpa only [Value.hidden] using hsep) (by simpa only [Value.hidden] using hHL),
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
                (by simpa only [Value.hidden] using hsep) (by simpa only [Value.hidden] using hHL)
            · simpa only [Finset.image_empty] using
                Forgettable.substLifetimes σ (by simpa only [Value.hidden] using hsep) h.2.2.2.2.1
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
            simp only [Value.substLifetimes]
            have hwfInner' :=
              ih inner Α _ (by
                have hbound :
                    sizeOf inner + 1 ≤
                      sizeOf (Value.var name inner) := by
                  simp only [Value.var.sizeOf_spec]
                  omega
                omega) hval hwfInner (by simpa only [Value.hidden] using hsep) (by simpa only [Value.hidden] using hHL)
            have htypeSub :=
              HasType.substLifetimes σ htype
            have htype' :
                HasType D Δ (BC.LftCtx.substLifetimesTight σ Γ)
                  (Α.image (Option.map σ)) (inner.substLifetimes σ) τ :=
              BC.Subtype.trans htypeSub
                (BC.Ty.AllFrozen.substEquiv hD (BC.LftCtx.substLifetimesTight σ Γ) hfixS
                  (htyFrozen hlookup) hwfτ).1.of_empty_alpha
            have hfrozen' :
                (inner.substLifetimes σ).Frozen
                  (BC.LftCtx.substLifetimesTight σ Γ) :=
              Value.Frozen.substLifetimes_to (fun _ hα => hcompat.map_mem_frozen hfrozenLive hα)
                hfrozen
            refine ⟨τ, hlookup, hwfInner', htype', hfrozen', hwfτ,
              fun hconstraint => ?_, hcopy⟩
            have hf :=
              Forgettable.substLifetimes σ (by simpa only [Value.hidden] using hsep) (hforget hconstraint)
            simpa only [Finset.image_empty] using hf
        | tuple vs =>
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            have listKey : ∀ vs : List Value, Values.AllValidLifetimes Γ vs →
                Values.WellFormed D Δ Γ Α vs allowDead →
                sizeOf (Value.tuple vs) < n + 1 → LftSubstSep σ (Values.hidden vs) →
                (∀ η ∈ Values.hidden vs, η ∈ Γ.live) →
                Values.WellFormed D Δ (BC.LftCtx.substLifetimesTight σ Γ)
                  (Α.image (Option.map σ))
                  (vs.map (Value.substLifetimes σ)) allowDead := by
              intro vs
              induction vs with
              | nil =>
                  intro _ hwf hsize _ _
                  trivial
              | cons v vs ihTail =>
                  intro hv hwf hsize hs hl
                  exact ⟨ih v Α _ (by simp at hsize; omega) hv.1 hwf.1
                      (hs.mono fun _ hx => List.mem_append_left _ hx)
                      (fun η hη => hl η (List.mem_append_left _ hη)),
                    ihTail hv.2 hwf.2 (by simp at hsize ⊢; omega)
                      (hs.mono fun _ hx => List.mem_append_right _ hx)
                      (fun η hη => hl η (List.mem_append_right _ hη))⟩
            exact listKey vs hval h hsize (by simpa only [Value.hidden] using hsep)
              (by simpa only [Value.hidden] using hHL)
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
            have hinner := (ih v _ _ (by simp_all; omega) hval.2.2.2.2 h.2.2.2.1
              (by simpa only [Value.hidden] using hsep) (by simpa only [Value.hidden] using hHL)).change_alpha
              (BC.LftSet.filterLe_image_subst_retarget σ)
              (Value.hiddenLive_substLifetimes (by simpa only [Value.hidden] using hHL))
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
                  Forgettable.substLifetimes σ (by simpa only [Value.hidden] using hsep)
                    h.2.2.2.2.2.2.2.1,
                  by simpa [BC.Ty.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                    BC.LftVar.map_rename_ofOpt] using
                    CompatType.substLifetimes σ h.2.2.2.2.2.2.2.2.1,
                  ih w Α _ (by simp_all; omega) hval.2.2.2.2.2 h.2.2.2.2.2.2.2.2.2
                    (by simpa only [Value.hidden] using hsep)
                    (by simpa only [Value.hidden] using hHL)⟩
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
              (by simpa only [Value.hidden] using hsep) (by simpa only [Value.hidden] using hHL)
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
        | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v =>
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            have hty := HasType.substLifetimes σ h.2.2.1
            have hinner := (ih v _ _ (by simp_all; omega) hval.2.2.2.2.2 h.2.2.2.1
              (by simpa only [Value.hidden] using hsep) (by simpa only [Value.hidden] using hHL)).change_alpha
              (BC.LftSet.filterLe_image_subst_retarget σ)
              (Value.hiddenLive_substLifetimes (by simpa only [Value.hidden] using hHL))
            simp only [Finset.image_empty] at hty
            exact ⟨by simpa only [Finset.image_empty] using BC.Subtype.substLifetimes σ h.1,
              BC.Compat.substLifetimes σ h.2.1, hty, hinner,
              BC.Ty.WellFormed.renameLifetimes σ h.2.2.2.2.1,
              BC.Ty.WellFormed.renameLifetimes σ h.2.2.2.2.2.1,
              BC.LftDead.substLifetimesTight σ h.2.2.2.2.2.2⟩
        | virtualMutLoan α₀ α v τ_f τs =>
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            have hty :=
              HasType.substLifetimes σ h.2.2.1
            rw [BC.LftCtx.substLifetimesTight_kill σ] at hty
            have hforgetInner :=
              Forgettable.substLifetimes σ (by simpa only [Value.hidden] using hsep) h.2.2.2.2.1
            simp only [Finset.image_empty] at hforgetInner
            refine ⟨ih v Α _ (by simp_all; omega) hval.2.2.1 h.1 (by simpa only [Value.hidden] using hsep) (by simpa only [Value.hidden] using hHL),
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
            exact ih v Α _ (by simp_all; omega) hval.2 h (by simpa only [Value.hidden] using hsep) (by simpa only [Value.hidden] using hHL)
        | shrLoan vis ℓ α v =>
            /- The hidden-loan justification travels with the index; the payload
               index grows by the loan's lifetime exactly when it is visible. -/
            simp only [Value.substLifetimes, Value.WellFormed,
              ] at h ⊢
            have hinner := ih v (if vis then insert α Α else Α) allowDead
              (by simp_all; omega) hval.2 h.2 (by simpa only [Value.hidden] using hsep) (by simpa only [Value.hidden] using hHL)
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
                  Forgettable.substLifetimes σ (by simpa only [Value.hidden] using hsep)
                    h.2.2.2.2.1,
                  by simpa [BC.Ty.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                    BC.LftVar.map_rename_ofOpt] using
                    CompatType.substLifetimes σ h.2.2.2.2.2.1,
                  ih w Α _ (by simp_all; omega) hval.2.2.2 h.2.2.2.2.2.2
                    (by simpa only [Value.hidden] using hsep)
                    (by simpa only [Value.hidden] using hHL)⟩
        | box v =>
            simp only [Value.substLifetimes]
            exact ih v Α _ (by simp_all; omega) hval h (by simpa only [Value.hidden] using hsep) (by simpa only [Value.hidden] using hHL)
        | bot inner τ =>
            cases inner with
            | none =>
                simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
                exact BC.Ty.WellFormed.renameLifetimes σ h
            | some v =>
                simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
                exact ⟨Forgettable.substLifetimes σ (by simpa only [Value.hidden] using hsep) h.1,
                  CompatType.substLifetimes σ h.2.1,
                  ih v Α _ (by simp_all; omega) hval h.2.2.1 (by simpa only [Value.hidden] using hsep) (by simpa only [Value.hidden] using hHL),
                  BC.Ty.WellFormed.renameLifetimes σ h.2.2.2⟩
        | adt T nn cns αs τs vs ηs ζ φ =>
            have hvs := h.adt_values
            obtain ⟨T_d, hd, hshape, hlenα, hlenτ, hnlt, hcons₃, hnc, hlenvs, hcompat,
              htyped, -, hargs⟩ := h
            have hvalues : ∀ vs : List Value, Values.AllValidLifetimes Γ vs →
                Values.WellFormed D Δ Γ Α vs allowDead → sizeOf vs < n →
                LftSubstSep σ (Values.hidden vs) → (∀ η ∈ Values.hidden vs, η ∈ Γ.live) →
                Values.WellFormed D Δ (BC.LftCtx.substLifetimesTight σ Γ)
                  (Α.image (Option.map σ))
                  (vs.map (Value.substLifetimes σ)) allowDead := by
              intro vs
              induction vs with
              | nil => intro _ _ _ _ _; trivial
              | cons w ws ihTail =>
                  intro hv hall hsizeList hs hl
                  exact ⟨ih w Α _ (by simp at hsizeList; omega) hv.1 hall.1
                      (hs.mono fun _ hx => List.mem_append_left _ hx)
                      (fun η hη => hl η (List.mem_append_left _ hη)),
                    ihTail hv.2 hall.2 (by simp at hsizeList ⊢; omega)
                      (hs.mono fun _ hx => List.mem_append_right _ hx)
                      (fun η hη => hl η (List.mem_append_right _ hη))⟩
            have hsepAdt : LftSubstSep σ (ηs ++ Values.hidden vs) := by
              simpa only [Value.hidden] using hsep
            have hHLAdt : ∀ η ∈ ηs ++ Values.hidden vs, η ∈ Γ.live := by
              simpa only [Value.hidden] using hHL
            have hvalVs : Values.AllValidLifetimes Γ vs := by
              cases αs with
              | none => exact hval.2
              | some _ => exact hval.2.2.2.2
            have hlfts : (if cns = true then List.replicate T_d.lifetimes.length none
                  else ((αs.map fun (αs, θ₀) => (αs.map (Option.map σ), θ₀.substLifetimes σ)).map
                    Prod.fst).getD []) =
                (if cns = true then List.replicate T_d.lifetimes.length none
                  else (αs.map Prod.fst).getD []).map (Option.map σ) := by
              cases cns with
              | true => simp
              | false =>
                  cases αs with
                  | none => simp
                  | some hdr =>
                      obtain ⟨lfts, θ₀⟩ := hdr
                      rfl
            have hγs : (if cns = true then List.replicate (T_d.ctorExists nn).length none
                  else (ηs.map σ).map some) =
                (if cns = true then List.replicate (T_d.ctorExists nn).length none
                  else ηs.map some).map (Option.map σ) := by
              cases cns with
              | true => simp
              | false => simp [Function.comp_def]
            have hcomm := BC.TypeDecl.fieldTypesExists_substLifetimes (σ := σ)
              (T_d := T_d) (n := nn) (τs := τs) (rfl :
                T_d.fieldTypesExists nn (if cns = true then List.replicate T_d.lifetimes.length none
                  else (αs.map Prod.fst).getD []) τs
                  (if cns = true then List.replicate (T_d.ctorExists nn).length none
                    else ηs.map some) = _)
            simp only [Value.substLifetimes]
            unfold Value.WellFormed
            refine ⟨T_d, hd, by simpa only [Option.map_eq_none_iff] using hshape,
              ?_, by simpa using hlenτ, hnlt, ?_, ?_, ?_⟩
            · intro lfts θ he
              cases αs with
              | none => simp at he
              | some p =>
                  obtain ⟨sourceLfts, θ₀⟩ := p
                  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
                  obtain ⟨rfl, rfl⟩ := he
                  obtain ⟨hl, ⟨a₀, t₀, rfl, hla, hlt⟩, hwθ, hsub⟩ := hlenα sourceLfts _ rfl
                  -- the pinned initial header is renamed with the current one (`lsubst`)
                  refine ⟨by simpa only [List.length_map] using hl,
                    ⟨a₀.map (Option.map σ), t₀.map (BC.Ty.substLifetimes σ), ?_,
                      by simpa only [List.length_map] using hla,
                      by simpa only [List.length_map] using hlt⟩,
                    BC.Ty.WellFormed.renameLifetimes σ hwθ, ?_⟩
                  · simp [BC.Ty.substLifetimes]
                  · have hs' := BC.SharedSubtype.substLifetimes σ hsub
                    simpa [BC.Ty.substLifetimes, Function.comp_def] using hs'
            · intro hc
              obtain ⟨h₁, h₂, h₃⟩ := hcons₃ hc
              exact ⟨by simp [h₁], by simp [h₂], h₃⟩
            · intro hc
              obtain ⟨hlenη, hnodup, hanc⟩ := hnc hc
              refine ⟨by simpa using hlenη, ?_, ?_⟩
              · exact hnodup.map_on fun x hx y _ he =>
                  (hsepAdt x (List.mem_append_left _ hx) y he.symm).symm
              · intro hz
                simpa using hanc (by simpa using hz)
            · dsimp only
              rw [hlfts, hγs, hcomm]
              refine ⟨by simpa using hlenvs, ?_, ?_,
                hvalues vs hvalVs hvs (by simp at hsize ⊢; omega)
                  (hsepAdt.mono fun _ hx => List.mem_append_right _ hx)
                  (fun η hη => hHLAdt η (List.mem_append_right _ hη)), ?_⟩
              · intro k hk hk'
                have hck := CompatType.substLifetimes σ
                  (hcompat k (by simpa using hk) (by simpa using hk'))
                simpa only [List.getElem_map] using hck
              · intro hcns k hk hk'
                have htk := HasType.substLifetimes σ
                  (htyped hcns k (by simpa using hk) (by simpa using hk'))
                rw [BC.LftCtx.substLifetimesTight_kill σ] at htk
                simpa only [List.getElem_map] using htk
              · intro τ hτ
                obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
                exact BC.Ty.WellFormed.renameLifetimes σ (hargs τ₀ hτ₀)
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
                LftSubstSep σ (Values.hidden vs) → (∀ η ∈ Values.hidden vs, η ∈ Γ.live) →
                Values.WellFormed D Δ (BC.LftCtx.substLifetimesTight σ Γ)
                  (Α.image (Option.map σ))
                  (vs.map (Value.substLifetimes σ)) allowDead := by
              intro vs
              induction vs with
              | nil => intro _ _ _ _ _; trivial
              | cons w ws ihTail =>
                  intro hv hall hsizeList hs hl
                  exact ⟨ih w Α _ (by simp at hsizeList; omega) hv.1 hall.1
                      (hs.mono fun _ hx => List.mem_append_left _ hx)
                      (fun η hη => hl η (List.mem_append_left _ hη)),
                    ihTail hv.2 hall.2 (by simp at hsizeList ⊢; omega)
                      (hs.mono fun _ hx => List.mem_append_right _ hx)
                      (fun η hη => hl η (List.mem_append_right _ hη))⟩
            refine ⟨?_, ⟨T_d, hd, hnlt, ?_, ?_⟩,
              hvalues vs hval.1 hvals (by simp at hsize ⊢; omega)
                (by simpa only [Value.hidden] using hsep)
                (by simpa only [Value.hidden] using hHL)⟩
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
  exact key (sizeOf v + 1) v Α allowDead (Nat.lt_succ_self _) hval h hsep hHL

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
  | pinnedMutBorrow hv hτ hge hp _ ih =>
      subst_vars
      simp only [Value.substLifetimes, BC.Ty.substLifetimes, ← bindFree_map_rename]
      exact .pinnedMutBorrow rfl rfl
        (BC.LftLe.substLifetimesTight σ hge)
        (BC.SharedSubtype.substLifetimes σ hp) ih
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
  | adt hv hτ hd hα hlenτ hargs hn hex hσ hlen _ ih =>
      subst hv
      subst hτ
      subst hσ
      simp only [Value.substLifetimes, BC.Ty.substLifetimes, map_rename_map_ofOpt]
      /- `SharedSubtype-Adt`'s header premise is a context-free `BC.Compat`,
         and substituting the lifetimes of the target arguments substitutes them
         in the declared field types (`subst_substParams_substLifetimes`). -/
      refine .adt rfl rfl hd (by simpa using hα) (by simpa using hlenτ)
        (fun j hj => ?_) hn hex rfl (by simpa using hlen) (fun k hk => ?_)
      · simpa only [List.getElem_map] using
          BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hk' := hk
        simp only [List.length_map] at hk'
        have hf := ih k hk'
        rw [BC.Ty.subst_substParams_substLifetimes (hlen ▸ hk')]
        simpa only [List.getElem_map] using hf
  | folded hv hne hs =>
      subst hv
      simp only [Value.substLifetimes, Option.map_some]
      exact .folded rfl (by simpa using hne) (BC.SharedSubtype.substLifetimes σ hs)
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
  | variantsAdt hv hτ hd hα hlenτ hargs hm hex hσd hlen _ ih =>
      subst hv hτ hσd
      rw [Value.substLifetimes_variants]
      simp only [BC.Ty.substLifetimes, map_rename_map_ofOpt]
      refine .variantsAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ)
        (fun j hj => ?_) hm hex rfl (by simpa using hlen) (fun k hk => ?_)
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
  | pinnedMutBorrow hv hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .pinnedMutBorrow rfl rfl ih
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
  | .pinnedMutBorrow _ _ _ _ _ _ v_c => match p with | .deref => some v_c | _ => none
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
  | .adt _ _ _ _ _ υs _ _ _ => match p with | .field f => υs[f]? | _ => none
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
  | var | tuple | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan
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
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c =>
      cases p with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
          simp [Value.substLifetimes, stepValue]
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
  | pinnedMutBorrow hv hP hread =>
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
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c =>
      cases p with
      | cycle | loan | bot | var | field | ifThenElse => simp [stepValue] at hstep
      | deref =>
          simp only [stepValue, Option.some.injEq] at hstep
          subst hstep
          exact .pinnedMutBorrow rfl rfl h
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
  | pinnedMutBorrow => simp [Value.substLifetimes] at h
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

private theorem Value.substLifetimes_eq_pinnedMutBorrow {σ : Lifetime → Lifetime}
    {v : Value} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {v_c : Value}
    (h : v.substLifetimes σ = .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c) :
    ∃ α₀' β'_c τ_p_0' τ_p' τ_c' v_c', v = .pinnedMutBorrow ℓ α₀' β'_c τ_p_0' τ_p' τ_c' v_c' ∧
      σ α₀' = α₀ ∧ v_c'.substLifetimes σ = v_c := by
  cases v with
  | pinnedMutBorrow ℓ' α₀' β'_c τ_p_0' τ_p' τ_c' v_c' =>
      simp only [Value.substLifetimes, Value.pinnedMutBorrow.injEq] at h
      obtain ⟨rfl, hα, -, -, -, -, hv⟩ := h
      exact ⟨α₀', β'_c, τ_p_0', τ_p', τ_c', v_c', rfl, hα, hv⟩
  | bot inner =>
      cases inner with
      | none => simp [Value.substLifetimes] at h
      | some => simp [Value.substLifetimes] at h
  | deadMutBorrow _ _ _ _ _ inner =>
      cases inner with
      | none => simp [Value.substLifetimes] at h
      | some => simp [Value.substLifetimes] at h
  | deadShrBorrow _ _ _ inner =>
      cases inner with
      | none => simp [Value.substLifetimes] at h
      | some => simp [Value.substLifetimes] at h
  | _ => simp [Value.substLifetimes] at h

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
  | pinnedMutBorrow => simp [Value.substLifetimes] at h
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
  | pinnedMutBorrow => simp [Value.substLifetimes] at h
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
  | pinnedMutBorrow => simp [Value.substLifetimes] at h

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
  | pinnedMutBorrow => simp [Value.substLifetimes] at h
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
        | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c w =>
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
        | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c w =>
            simp only [Value.substLifetimes, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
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
        | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            refine ⟨hlive _ h.1, ?_,
              BC.Ty.ValidLifetimes.substLive hlive h.2.2.1,
              BC.Ty.ValidLifetimes.substLive hlive h.2.2.2.1,
              BC.Ty.ValidLifetimes.substLive hlive h.2.2.2.2.1,
              ih v (by simp_all; omega) h.2.2.2.2.2⟩
            cases β_c with
            | none => exact Or.inl rfl
            | some β => exact BC.LftValid_some.mpr (hlive _ (BC.LftValid_some.mp h.2.1))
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
        | adt T n? cns αs τs vs ηs ζ φ =>
            simp only [Value.substLifetimes]
            have hζ : ∀ ζ : Option Lifetime, BC.LftValid Γ ζ → BC.LftValid (Γ') (ζ.map σ) := by
              intro ζ hζ
              cases ζ with
              | none => exact Or.inl rfl
              | some α => exact BC.LftValid_some.mpr (hlive _ (BC.LftValid_some.mp hζ))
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
                simp only [Option.map_none, Value.AllValidLifetimes] at h ⊢
                exact ⟨hζ ζ h.1, hvals vs h.2 (by simp at hsize ⊢; omega)⟩
            | some hdr =>
                obtain ⟨lfts, θ₀⟩ := hdr
                simp only [Option.map_some, Value.AllValidLifetimes] at h ⊢
                refine ⟨hlft lfts h.1, ?_, BC.Ty.ValidLifetimes.substLive hlive h.2.2.1,
                  hζ ζ h.2.2.2.1, hvals vs h.2.2.2.2 (by simp at hsize ⊢; omega)⟩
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
        | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v =>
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
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
    | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt | variants | fnPtr
    | ifThenElse => simp [Value.substLifetimes, Value.loanId]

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
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
    | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt | variants | fnPtr
    | ifThenElse => simp [Value.substLifetimes, Value.mutBorrowId]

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
  | derefPinnedMutBorrow hv hP hallow _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .derefPinnedMutBorrow rfl rfl (by
        rcases hallow with h | ⟨γ, h, hle⟩
        · exact Or.inl (congrArg (Capa.substLifetimes σ) h)
        · exact Or.inr ⟨σ γ, congrArg (Capa.substLifetimes σ) h,
            BC.LftLe.substLifetimesTight σ hle⟩) ih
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
  | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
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
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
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
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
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
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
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
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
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
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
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
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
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
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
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
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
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
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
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
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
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
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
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
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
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
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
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
  | lit | var | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | resLoan | resBorrow | activatedResLoan
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box | adt | variants | ifThenElse
  | fnPtr =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_adt {σ : Lifetime → Lifetime}
    {v : Value} {T : String} {n : Nat} {cons : Bool}
    {αs? : Option AdtHeader} {τs : List BC.Ty} {ws : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (h : v.substLifetimes σ = .adt T n cons αs? τs ws ηs ζ φ) :
    ∃ αs?' τs' ws₀ ηs₀ ζ₀, v = .adt T n cons αs?' τs' ws₀ ηs₀ ζ₀ φ ∧
      ws₀.map (Value.substLifetimes σ) = ws := by
  cases v with
  | adt T' n' cons' αs?' τs' ws₀ ηs₀ ζ₀ φ₀ =>
      simp only [Value.substLifetimes, Value.adt.injEq] at h
      obtain ⟨rfl, rfl, rfl, -, -, hw, -, -, rfl⟩ := h
      exact ⟨αs?', τs', ws₀, ηs₀, ζ₀, rfl, hw⟩
  | deadMutBorrow _ _ _ _ _ opt | deadShrBorrow _ _ _ opt | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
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
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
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
  | derefPinnedMutBorrow hv hP hallow _ ih =>
      subst hv hP hk
      obtain ⟨α₀', β'_c, τ_p_0', τ_p', τ_c', v_c', rfl, hα₀, hv_c⟩ :=
        Value.substLifetimes_eq_pinnedMutBorrow hv₀
      have hr' := PlaceEval.read_endpoint (Γ := Γ) (k := .immut)
        (.derefPinnedMutBorrow rfl rfl (Or.inl rfl) (.base rfl rfl)) hr
      obtain ⟨w, hw⟩ := ih rfl hv_c hr'
      refine ⟨w, .derefPinnedMutBorrow rfl rfl ?_ hw⟩
      rcases hallow with hm | ⟨γ, hγ, hle⟩
      · cases hm
      · injection hγ with hγ
        subst hγ hα₀
        exact Or.inr ⟨g, rfl, BC.LftLe.substLifetimesTight_inv hle⟩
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
      obtain ⟨π_b', β'', τ_p''_0, τ_p'', τ_c''_0, τ_c'', v_c', hb', -⟩ := hwf.cmlToCmbH hr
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
      obtain ⟨π_l', vis', β_l, τ_f_l, τ_s_l, v_c', hl', -⟩ := hwf.crbToCrlH hr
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
      obtain ⟨αs?', τs', ws₀, _, _, rfl, hws⟩ := Value.substLifetimes_eq_adt hv₀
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

theorem Env.hidden_substLifetimes (σ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimes σ).hidden = Ω.hidden.map σ := by
  rw [Env.hidden, Env.hidden, Env.bindings_substLifetimes, List.flatMap_map, List.map_flatMap]
  exact congrArg (List.flatMap · Ω.bindings) (funext fun p => Value.hidden_substLifetimes σ p.2)

/-- Round m418B: a substituted value is a reserved borrow only if it was one (m415C's
    `Value.subst_eq_resBorrow_m415C`). -/
theorem Value.subst_eq_resBorrow_m418B {ρ : Lifetime → Lifetime} {w : Value} {res : Bool}
    {ℓ : LoanId} {a₀ α : Lifetime} {τ_p : BC.Ty} {τs : List BC.Ty} {b₀ : Lifetime}
    {β : Option Lifetime} {g f : BC.Ty}
    (hw : w.substLifetimes ρ = .resBorrow res ℓ a₀ α τ_p τs b₀ β g f) :
    ∃ a₀' α' τ_p' τs' b₀' β' g' f', w = .resBorrow res ℓ a₀' α' τ_p' τs' b₀' β' g' f' ∧
      a₀ = ρ a₀' ∧ b₀ = ρ b₀' := by
  cases w with
  | resBorrow res' ℓ' a₀' α' τ_p' τs' b₀' β' g' f' =>
      simp only [Value.substLifetimes, Value.resBorrow.injEq] at hw
      obtain ⟨rfl, rfl, rfl, -, -, -, rfl, -, -, -⟩ := hw
      exact ⟨a₀', α', τ_p', τs', b₀', β', g', f', rfl, rfl, rfl⟩
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => simp [Value.substLifetimes] at hw
      | some => simp [Value.substLifetimes] at hw
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => simp [Value.substLifetimes] at hw
      | some => simp [Value.substLifetimes] at hw
  | bot o _ =>
      cases o with
      | none => simp [Value.substLifetimes] at hw
      | some => simp [Value.substLifetimes] at hw
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | activatedResBorrow | cyclicResBorrow
  | resLoan | activatedResLoan | cyclicResLoan | box | adt | variants | fnPtr | ifThenElse =>
      simp [Value.substLifetimes] at hw

/-- Round m418B: **`rb_hidden_eq` across a substitution separating the hidden lifetimes**
    (`LftSubstSep σ Ω.hidden`: Reorg-SubstLifetimes, Reorg-CollapseLifetimes, the normalizations;
    m415C's `Env.RbHiddenEq_m415C.substLifetimes`). -/
theorem Env.RbHiddenEq.substLifetimes_m418B {Ω : Env} {σ : Lifetime → Lifetime}
    (hsep : LftSubstSep σ Ω.hidden) (h : Env.RbHiddenEq Ω) :
    Env.RbHiddenEq (Ω.substLifetimes σ) := by
  refine h.map (σ := σ) ?_ ?_
  · intro π' res' ℓ' a₀' α' τ_p' τs' b₀' β' g' f' hr
    obtain ⟨w₀, hr₀, hw⟩ := EnvRead.substLifetimes_inv σ hr
    obtain ⟨a₀, α, τ_p, τs, b₀, β, g, f, rfl, rfl, rfl⟩ := Value.subst_eq_resBorrow_m418B hw
    exact .inr ⟨π', res', ℓ', a₀, α, τ_p, τs, b₀, β, g, f, hr₀, rfl, rfl,
      fun x hx => ⟨hsep x hx a₀, hsep x hx b₀⟩⟩
  · intro y hy
    rw [Env.hidden_substLifetimes] at hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact ⟨x, hx, rfl⟩

/-- A lifetime of a renamed BC value outside its layout annotations is the image of one of
    the value. -/
private theorem BC.Ty.mem_lifetimes_substLifetimes {f : Lifetime → Lifetime} {x : Lifetime}
    (τ : BC.Ty) : x ∈ (τ.substLifetimes f).lifetimes → ∃ y ∈ τ.lifetimes, f y = x := by
  have hlist : ∀ (τs : List BC.Ty), (∀ τ ∈ τs, x ∈ (τ.substLifetimes f).lifetimes →
      ∃ y ∈ τ.lifetimes, f y = x) →
      x ∈ (τs.map (BC.Ty.substLifetimes f)).foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ →
      ∃ y ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅, f y = x := by
    intro τs ih hx
    obtain ⟨τ', hτ', hxτ⟩ := (BC.Tys.mem_foldl_lifetimes_iff.mp hx).resolve_left
      (Finset.notMem_empty x)
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ'
    obtain ⟨y, hy, hfy⟩ := ih τ₀ hτ₀ hxτ
    exact ⟨y, BC.Tys.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨τ₀, hτ₀, hy⟩), hfy⟩
  have hl : ∀ (a : Option BC.LftVar),
      x ∈ BC.LftVar.freeLifetimes (a.map (BC.LftVar.rename f)) →
      ∃ y ∈ BC.LftVar.freeLifetimes a, f y = x := by
    intro a ha
    rw [BC.LftVar.freeLifetimes_map_rename, Finset.mem_image] at ha
    exact ha
  induction τ using BC.Ty.induct with
  | lit | var | symbolic => intro hx; simp [BC.Ty.substLifetimes, BC.Ty.lifetimes] at hx
  | tuple τs ih =>
      intro hx
      simp only [BC.Ty.substLifetimes, BC.Ty.lifetimes] at hx ⊢
      exact hlist τs ih hx
  | mutBorrow α p c ihp ihc =>
      intro hx
      simp only [BC.Ty.substLifetimes, BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · obtain ⟨y, hy, h⟩ := hl α hx
        exact ⟨y, Or.inl (Or.inl hy), h⟩
      · obtain ⟨y, hy, h⟩ := ihp hx
        exact ⟨y, Or.inl (Or.inr hy), h⟩
      · obtain ⟨y, hy, h⟩ := ihc hx
        exact ⟨y, Or.inr hy, h⟩
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      intro hx
      simp only [BC.Ty.substLifetimes, BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · obtain ⟨y, hy, h⟩ := hl α hx
        exact ⟨y, Or.inl hy, h⟩
      · obtain ⟨y, hy, h⟩ := ih hx
        exact ⟨y, Or.inr hy, h⟩
  | resLoan α p c β' fr ihp ihc ihf =>
      intro hx
      simp only [BC.Ty.substLifetimes, BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · obtain ⟨y, hy, h⟩ := hl α hx
        exact ⟨y, Or.inl (Or.inl (Or.inl (Or.inl hy))), h⟩
      · obtain ⟨y, hy, h⟩ := ihp hx
        exact ⟨y, Or.inl (Or.inl (Or.inl (Or.inr hy))), h⟩
      · obtain ⟨y, hy, h⟩ := ihc hx
        exact ⟨y, Or.inl (Or.inl (Or.inr hy)), h⟩
      · obtain ⟨y, hy, h⟩ := hl β' hx
        exact ⟨y, Or.inl (Or.inr hy), h⟩
      · obtain ⟨y, hy, h⟩ := ihf hx
        exact ⟨y, Or.inr hy, h⟩
  | resBorrow α p β' fr ihp ihf =>
      intro hx
      simp only [BC.Ty.substLifetimes, BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with ((hx | hx) | hx) | hx
      · obtain ⟨y, hy, h⟩ := hl α hx
        exact ⟨y, Or.inl (Or.inl (Or.inl hy)), h⟩
      · obtain ⟨y, hy, h⟩ := ihp hx
        exact ⟨y, Or.inl (Or.inl (Or.inr hy)), h⟩
      · obtain ⟨y, hy, h⟩ := hl β' hx
        exact ⟨y, Or.inl (Or.inr hy), h⟩
      · obtain ⟨y, hy, h⟩ := ihf hx
        exact ⟨y, Or.inr hy, h⟩
  | box τ ih =>
      intro hx
      simp only [BC.Ty.substLifetimes, BC.Ty.lifetimes] at hx ⊢
      exact ih hx
  | bot τ _ => intro hx; simp [BC.Ty.substLifetimes, BC.Ty.lifetimes] at hx
  | adt T αs τs ih =>
      intro hx
      simp only [BC.Ty.substLifetimes, BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map] at hx
        obtain ⟨_, ⟨a, ha, rfl⟩, hm⟩ := hx
        obtain ⟨y, hy, h⟩ := hl a (by simpa [BC.LftVar.freeLifetimes] using hm)
        refine ⟨y, Or.inl ?_, h⟩
        simp only [List.mem_toFinset, List.mem_flatMap]
        exact ⟨a, ha, by simpa [BC.LftVar.freeLifetimes] using hy⟩
      · obtain ⟨y, hy, h⟩ := hlist τs ih hx
        exact ⟨y, Or.inr hy, h⟩
  | cons T n τs υs _ ihυ =>
      intro hx
      simp only [BC.Ty.substLifetimes, BC.Ty.lifetimes] at hx ⊢
      exact hlist υs ihυ hx
  | variants T τs V _ ihV =>
      intro hx
      rw [BC.Ty.substLifetimes_variants] at hx
      obtain ⟨υs, hυs, υ, hυ, hx⟩ := BC.Ty.mem_lifetimes_variants.mp hx
      obtain ⟨υs₀, hυs₀, rfl⟩ := BC.Variants.some_mem_map_optMap.mp hυs
      obtain ⟨υ₀, hυ₀, rfl⟩ := List.mem_map.mp hυ
      obtain ⟨y, hy, h⟩ := ihV υs₀ hυs₀ υ₀ hυ₀ hx
      exact ⟨y, BC.Ty.mem_lifetimes_variants.mpr ⟨υs₀, hυs₀, υ₀, hυ₀, hy⟩, h⟩
  | fnPtr n C τs τ ihs ih =>
      intro hx
      rw [BC.Ty.substLifetimes_fnPtr] at hx
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · rw [BC.LftVarConstraint.lifetimes_substLifetimes, Finset.mem_image] at hx
        obtain ⟨y, hy, h⟩ := hx
        exact ⟨y, Or.inl (Or.inl hy), h⟩
      · obtain ⟨y, hy, h⟩ := hlist τs ihs hx
        exact ⟨y, Or.inl (Or.inr hy), h⟩
      · obtain ⟨y, hy, h⟩ := ih hx
        exact ⟨y, Or.inr hy, h⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hx
      simp only [BC.Ty.substLifetimes, BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · obtain ⟨y, hy, h⟩ := ih₀ hx
        exact ⟨y, Or.inl hy, h⟩
      · obtain ⟨y, hy, h⟩ := ih₁ hx
        exact ⟨y, Or.inr hy, h⟩

mutual
/-- A lifetime substitution keeps the fold anchors hidden. -/
private theorem Value.AnchorsHidden.substLifetimes (σ : Lifetime → Lifetime) : ∀ {v : Value},
    v.AnchorsHidden → (v.substLifetimes σ).AnchorsHidden
  | .lit _ _, _ => by simp only [Value.substLifetimes, Value.AnchorsHidden]
  | .var _ v, h => by
      simp only [Value.substLifetimes, Value.AnchorsHidden]
      exact Value.AnchorsHidden.substLifetimes σ (v := v) h
  | .tuple vs, h => by
      simp only [Value.substLifetimes, Value.AnchorsHidden]
      exact Values.AnchorsHidden.substLifetimes σ (vs := vs) h
  | .mutLoan .., _ => by simp only [Value.substLifetimes, Value.AnchorsHidden]
  | .mutBorrow _ _ _ _ _ v, h => by
      simp only [Value.substLifetimes, Value.AnchorsHidden]
      exact Value.AnchorsHidden.substLifetimes σ (v := v) h
  | .deadMutBorrow _ _ _ _ _ none, _ => by simp only [Value.substLifetimes, Value.AnchorsHidden]
  | .deadMutBorrow _ _ _ _ _ (some _), _ => by simp only [Value.substLifetimes, Value.AnchorsHidden]
  | .cyclicMutLoan .., _ => by simp only [Value.substLifetimes, Value.AnchorsHidden]
  | .cyclicMutBorrow _ _ _ _ _ _ _ v, h => by
      simp only [Value.substLifetimes, Value.AnchorsHidden]
      exact Value.AnchorsHidden.substLifetimes σ (v := v) h
  | .pinnedMutBorrow _ _ _ _ _ _ v, h => by
      simp only [Value.substLifetimes, Value.AnchorsHidden]
      exact Value.AnchorsHidden.substLifetimes σ (v := v) h
  | .virtualMutLoan _ _ v _ _, h => by
      simp only [Value.substLifetimes, Value.AnchorsHidden]
      exact Value.AnchorsHidden.substLifetimes σ (v := v) h
  | .fakeMutLoan _ v, h => by
      simp only [Value.substLifetimes, Value.AnchorsHidden]
      exact Value.AnchorsHidden.substLifetimes σ (v := v) h
  | .shrLoan _ _ _ v, h => by
      simp only [Value.substLifetimes, Value.AnchorsHidden]
      exact Value.AnchorsHidden.substLifetimes σ (v := v) h
  | .shrBorrow .., _ => by simp only [Value.substLifetimes, Value.AnchorsHidden]
  | .deadShrBorrow _ _ _ none, _ => by simp only [Value.substLifetimes, Value.AnchorsHidden]
  | .deadShrBorrow _ _ _ (some _), _ => by simp only [Value.substLifetimes, Value.AnchorsHidden]
  | .resBorrow .., _ => by simp only [Value.substLifetimes, Value.AnchorsHidden]
  | .activatedResBorrow _ _ _ _ v, h => by
      simp only [Value.substLifetimes, Value.AnchorsHidden]
      exact Value.AnchorsHidden.substLifetimes σ (v := v) h
  | .cyclicResBorrow .., _ => by simp only [Value.substLifetimes, Value.AnchorsHidden]
  | .resLoan _ _ _ _ _ v _ _ _ _ _, h => by
      simp only [Value.substLifetimes, Value.AnchorsHidden]
      exact Value.AnchorsHidden.substLifetimes σ (v := v) h
  | .activatedResLoan _ _ _ _ _ v, h => by
      simp only [Value.substLifetimes, Value.AnchorsHidden]
      exact Value.AnchorsHidden.substLifetimes σ (v := v) h
  | .cyclicResLoan _ _ _ _ _ _ _ v, h => by
      simp only [Value.substLifetimes, Value.AnchorsHidden]
      exact Value.AnchorsHidden.substLifetimes σ (v := v) h
  | .box v, h => by
      simp only [Value.substLifetimes, Value.AnchorsHidden]
      exact Value.AnchorsHidden.substLifetimes σ (v := v) h
  | .adt _ _ _ _ _ vs _ _ _, ⟨hζ, h⟩ => by
      simp only [Value.substLifetimes, Value.AnchorsHidden, hζ, Option.map_none, true_and]
      exact Values.AnchorsHidden.substLifetimes σ (vs := vs) h
  | .variants _ _ _ vs _, h => by
      rw [Value.substLifetimes_variants]
      simp only [Value.AnchorsHidden]
      exact Values.AnchorsHidden.substLifetimes σ (vs := vs) h
  | .bot none _, _ => by simp only [Value.substLifetimes, Value.AnchorsHidden]
  | .bot (some _) _, _ => by simp only [Value.substLifetimes, Value.AnchorsHidden]
  | .fnPtr .., _ => by simp only [Value.substLifetimes, Value.AnchorsHidden]
  | .ifThenElse _ _ v _ _, h => by
      simp only [Value.substLifetimes, Value.AnchorsHidden]
      exact Value.AnchorsHidden.substLifetimes σ (v := v) h

private theorem Values.AnchorsHidden.substLifetimes (σ : Lifetime → Lifetime) :
    ∀ {vs : List Value}, Values.AnchorsHidden vs →
      Values.AnchorsHidden (vs.map (Value.substLifetimes σ))
  | [], _ => trivial
  | v :: vs, ⟨h, hs⟩ =>
      ⟨Value.AnchorsHidden.substLifetimes σ (v := v) h,
        Values.AnchorsHidden.substLifetimes σ (vs := vs) hs⟩
end

/-- A lifetime substitution and the hidden lifetimes of the environment, given its
    compatibility with `Γ ∪ {hidden(Ω), ∅}` and its injectivity on the hidden lifetimes: it
    maps that context to `σ(Γ) ∪ {hidden(σ(Ω)), ∅}` and keeps `hidden_wf`. -/
private theorem Env.substLifetimes_hiddenCtx_core (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} (hcompat : LftSubstCompat σ Γ) (Ω : Env)
    (hcH : LftSubstCompat σ (Γ.extend Ω.hidden []))
    (hpre : LftSubstCompat σ (Γ.extendPre Ω.hidden []))
    (hsepH : ∀ {h y : Lifetime}, h ∈ Ω.hidden → σ h = σ y → h = y)
    (hnodup : Ω.hidden.Nodup → (Ω.hidden.map σ).Nodup) :
    (∃ hc : LftSubstCompat σ (Γ.extend Ω.hidden []),
      @BC.LftCtx.substLifetimesTight σ (Γ.extend Ω.hidden []) hc =
        (BC.LftCtx.substLifetimesTight σ Γ).extend (Ω.substLifetimes σ).hidden []) ∧
    (Env.HiddenWf Γ Ω →
      Env.HiddenWf (BC.LftCtx.substLifetimesTight σ Γ) (Ω.substLifetimes σ)) := by
  refine ⟨⟨hcH, ?_⟩, ?_⟩
  · rw [hcH.tight_eq, hcompat.tight_eq, hpre.extend_subst, Env.hidden_substLifetimes]
    rfl
  · rintro ⟨hnd, hdisj, hnm, hanc⟩
    have hmemH : ∀ {x : Lifetime}, x ∈ (Ω.substLifetimes σ).hidden.toFinset →
        ∃ h ∈ Ω.hidden, σ h = x := by
      intro x hx
      rw [List.mem_toFinset, Env.hidden_substLifetimes, List.mem_map] at hx
      exact hx
    have hsep : ∀ {h y : Lifetime}, h ∈ Ω.hidden → σ h = σ y → h ∈ Ω.hidden.toFinset ∧ h = y :=
      fun hh he => ⟨List.mem_toFinset.mpr hh, hsepH hh he⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Env.hidden_substLifetimes]
      exact hnodup hnd
    · refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
      obtain ⟨h, hh, rfl⟩ := hmemH hx₁
      rw [hcompat.tight_eq] at hx₂
      have hy : ∃ y ∈ Γ.lifetimes, σ y = σ h := by
        simp only [BC.LftCtx.lifetimes, BC.LftCtx.substLifetimes, Finset.mem_union,
          Finset.mem_image] at hx₂ ⊢
        rcases hx₂ with ⟨y, hy, he⟩ | ⟨y, hy, he⟩
        · exact ⟨y, Or.inl hy, he⟩
        · exact ⟨y, Or.inr hy, he⟩
      obtain ⟨y, hy, he⟩ := hy
      obtain ⟨hh', rfl⟩ := hsep hh he.symm
      exact Finset.notMem_empty h (hdisj ▸ Finset.mem_inter.mpr ⟨hh', hy⟩)
    · intro x u hu
      rw [Env.bindings_substLifetimes, List.mem_map] at hu
      obtain ⟨⟨b, v⟩, hv, he⟩ := hu
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
      obtain ⟨ha₁, ha₂⟩ := Finset.mem_inter.mp ha
      obtain ⟨h, hh, rfl⟩ := hmemH ha₁
      rw [Value.toBC_substLifetimes] at ha₂
      obtain ⟨y, hy, he⟩ := BC.Ty.mem_lifetimes_substLifetimes _ ha₂
      obtain ⟨hh', rfl⟩ := hsep hh he.symm
      exact Finset.notMem_empty h (hnm x v hv ▸ Finset.mem_inter.mpr ⟨hh', hy⟩)
    · intro b u hu
      rw [Env.bindings_substLifetimes, List.mem_map] at hu
      obtain ⟨⟨b₀, v⟩, hv, he⟩ := hu
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact (hanc b₀ v hv).substLifetimes σ

/-- An injective lifetime substitution and the hidden lifetimes of the environment: it is
    compatible with `Γ ∪ {hidden(Ω), ∅}`, maps that context to
    `σ(Γ) ∪ {hidden(σ(Ω)), ∅}`, and keeps `hidden_wf`. -/
private theorem Env.substLifetimes_hiddenCtx_of_injective (σ : Lifetime → Lifetime)
    (hinj : Function.Injective σ) {Γ : BC.LftCtx} (hcompat : LftSubstCompat σ Γ) (Ω : Env) :
    (∃ hc : LftSubstCompat σ (Γ.extend Ω.hidden []),
      @BC.LftCtx.substLifetimesTight σ (Γ.extend Ω.hidden []) hc =
        (BC.LftCtx.substLifetimesTight σ Γ).extend (Ω.substLifetimes σ).hidden []) ∧
    (Env.HiddenWf Γ Ω →
      Env.HiddenWf (BC.LftCtx.substLifetimesTight σ Γ) (Ω.substLifetimes σ)) :=
  Env.substLifetimes_hiddenCtx_core σ hcompat Ω (.of_injective hinj) (.of_injective hinj)
    (fun _ he => hinj he) (fun hnd => hnd.map hinj)

private theorem BC.LftCtx.extendPre_nil_eq (Γ : BC.LftCtx) (X : List Lifetime) :
    Γ.extendPre X [] = Γ.extend X [] :=
  (BC.LftCtx.extend_eq_extendPre_of_longer (by simp)).symm

/-- A lifetime substitution compatible with `Γ` that fixes the hidden lifetimes and maps no
    other lifetime onto them (Reorg-CollapseLifetimes, whose lifetimes are not hidden), and
    the hidden lifetimes of the environment: it is compatible with `Γ ∪ {hidden(Ω), ∅}`, maps
    that context to `σ(Γ) ∪ {hidden(σ(Ω)), ∅}`, and keeps `hidden_wf`. -/
private theorem Env.substLifetimes_hiddenCtx_of_fixesHidden (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {Ω : Env} (hcompat : LftSubstCompat σ Γ)
    (hfixH : ∀ h ∈ Ω.hidden, σ h = h)
    (hpreH : ∀ h ∈ Ω.hidden, ∀ y, σ y = h → y = h)
    (hwf : Env.HiddenWf Γ Ω) :
    (∃ hc : LftSubstCompat σ (Γ.extend Ω.hidden []),
      @BC.LftCtx.substLifetimesTight σ (Γ.extend Ω.hidden []) hc =
        (BC.LftCtx.substLifetimesTight σ Γ).extend (Ω.substLifetimes σ).hidden []) ∧
    Env.HiddenWf (BC.LftCtx.substLifetimesTight σ Γ) (Ω.substLifetimes σ) := by
  have hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live := by
    intro x hx hl
    refine Finset.notMem_empty x (hwf.2.1 ▸ Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hx, ?_⟩)
    simp only [BC.LftCtx.lifetimes, Finset.mem_union]
    exact Or.inl hl
  have hsepH : ∀ {h y : Lifetime}, h ∈ Ω.hidden → σ h = σ y → h = y := by
    intro h y hh he
    rw [hfixH h hh] at he
    exact (hpreH h hh y he.symm).symm
  have hcH : LftSubstCompat σ (Γ.extend Ω.hidden []) := by
    refine ⟨fun γ δ he hδ => ?_, fun γ δ he => ?_⟩
    · by_cases hγ : γ ∈ Ω.hidden
      · exact (BC.LftCtx.extend_nil_live Γ Ω.hidden γ).mpr (Or.inr hγ)
      · rcases (BC.LftCtx.extend_nil_live Γ Ω.hidden δ).mp hδ with hδ | hδ
        · exact (BC.LftCtx.extend_nil_live Γ Ω.hidden γ).mpr
            (Or.inl (hcompat.live γ δ he hδ))
        · exact absurd ((hsepH hδ he.symm) ▸ hδ) hγ
    · by_cases hγ : γ ∈ Ω.hidden
      · exact .reflOld (congrArg some (hsepH hγ he))
      · exact BC.LftLe.extend_nil hX (hcompat.lftLe γ δ he)
          (fun a ha => Option.some.inj ha ▸ hγ)
  have hpre : LftSubstCompat σ (Γ.extendPre Ω.hidden []) :=
    (BC.LftCtx.extendPre_nil_eq Γ Ω.hidden) ▸ hcH
  have hmapH : Ω.hidden.map σ = Ω.hidden := by
    conv_rhs => rw [← List.map_id Ω.hidden]
    exact List.map_congr_left hfixH
  have hcore := Env.substLifetimes_hiddenCtx_core σ hcompat Ω hcH hpre
    hsepH (fun hnd => by rw [hmapH]; exact hnd)
  exact ⟨hcore.1, hcore.2 hwf⟩

/-- A lifetime substitution maps the context `Env.hctx Γ Ω` of the invariant into the one of
    the substituted environment: `σ` is compatible with it, and its tight image derives fewer
    constraints, has the same live lifetimes and fewer frozen ones (twins: `LftSubstCompat.hctx`,
    `Env.hctx_tight_le`, `Env.hctx_tight_live`, `Env.hctx_tight_frozen`). -/
def Env.HctxSubst (σ : Lifetime → Lifetime) (Γ : BC.LftCtx) [LftSubstCompat σ Γ] (Ω : Env) :
    Prop :=
  ∃ hc : LftSubstCompat σ (Env.hctx Γ Ω),
    BC.Ctx.Le (@BC.LftCtx.substLifetimesTight σ (Env.hctx Γ Ω) hc)
      (Env.hctx (BC.LftCtx.substLifetimesTight σ Γ) (Ω.substLifetimes σ)) ∧
    (@BC.LftCtx.substLifetimesTight σ (Env.hctx Γ Ω) hc).frozen ⊆
      (Env.hctx (BC.LftCtx.substLifetimesTight σ Γ) (Ω.substLifetimes σ)).frozen ∧
    (@BC.LftCtx.substLifetimesTight σ (Env.hctx Γ Ω) hc).live =
      (Env.hctx (BC.LftCtx.substLifetimesTight σ Γ) (Ω.substLifetimes σ)).live

/-- `Env.HctxSubst` from the image of `Γ ∪ {hidden(Ω), ∅}` (`Env.hctx_subst_of_extend`; twin:
    `Env.hctxSubst_of_compat`, which needs only the compatibility part of the hypothesis). -/
theorem Env.hctxSubst_of_extend {σ : Lifetime → Lifetime} {Γ : BC.LftCtx} {Ω : Env}
    [LftSubstCompat σ Γ]
    (hH : ∃ hc : LftSubstCompat σ (Γ.extend Ω.hidden []),
      @BC.LftCtx.substLifetimesTight σ (Γ.extend Ω.hidden []) hc =
        (BC.LftCtx.substLifetimesTight σ Γ).extend (Ω.substLifetimes σ).hidden [])
    (hnh : ∀ c ∈ Ω.upConstraints, c.longer ∈ Γ.live → c.longer ∉ Ω.hidden →
      σ c.longer ∉ (Ω.substLifetimes σ).hidden) :
    Env.HctxSubst σ Γ Ω :=
  Env.hctx_subst_of_extend hH hnh

private theorem Env.WellFormedAndLive.substLifetimes {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime)
    (hcompat : LftSubstCompat σ Γ)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hH : ∃ hc : LftSubstCompat σ (Γ.extend Ω.hidden []),
      @BC.LftCtx.substLifetimesTight σ (Γ.extend Ω.hidden []) hc =
        (BC.LftCtx.substLifetimesTight σ Γ).extend (Ω.substLifetimes σ).hidden [])
    (hW : Env.HctxSubst σ Γ Ω)
    (hsepH : LftSubstSep σ Ω.hidden)
    (h : Env.WellFormedAndLive D Δ Γ Ω) :
    Env.WellFormedAndLive D Δ (BC.LftCtx.substLifetimesTight σ Γ)
      (Ω.substLifetimes σ) := by
  obtain ⟨hcH, hctxH⟩ := hH
  obtain ⟨hcW, hleW, hfrW, hlvW⟩ := hW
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
      mlToMbH := ?_
      mbToMlH := ?_
      cmlToCmbH := ?_
      cmbToCmlH := ?_
      rlToRbH := by
        intro π res vis ℓ a₀ b₀ β α p f ts c hr
        obtain ⟨v₀, hr₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
        cases v₀ with
        | resLoan res₀ ℓ₀ a₀₀ a p₀ c₀ vis₀ b₀₀ b f₀ ts₀ =>
            simp only [Value.substLifetimes, Value.resLoan.injEq] at hv
            rcases hv with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            obtain ⟨ρ, res_b, ab, bb, pb, fb₀, fb, tsb, hb, hp, hf⟩ := h.rlToRbH hr₀
            refine ⟨ρ, res_b, σ ab, bb.map σ, pb.substLifetimes σ, fb₀.substLifetimes σ,
              fb.substLifetimes σ,
              tsb.map (BC.Ty.substLifetimes σ), ?_, ?_, ?_⟩
            · simpa only [Value.substLifetimes] using EnvRead.substLifetimes σ hb
            · simpa only [Finset.image_empty] using (BC.Subtype.substLifetimes σ hp).mono hleW
            · simpa only [Finset.image_empty] using (BC.Subtype.substLifetimes σ hf).mono hleW
        | deadMutBorrow _ _ _ _ _ opt | deadShrBorrow _ _ _ opt =>
            cases opt with
            | none => simp [Value.substLifetimes] at hv
            | some => simp [Value.substLifetimes] at hv
        | bot opt _ =>
            cases opt with
            | none => simp [Value.substLifetimes] at hv
            | some => simp [Value.substLifetimes] at hv
        | lit | var | tuple | box | adt | variants | mutLoan | mutBorrow | shrLoan | shrBorrow
        | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | resBorrow
        | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | ifThenElse
          | fnPtr =>
            simp [Value.substLifetimes] at hv
      rbToRlH := by
        intro π res_b ℓ a₀ a b₀ b p f_0 f ts hr
        obtain ⟨v₀, hr₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
        cases v₀ with
        | resBorrow res_b₀ ℓ₀ a₀₀ a₁ p₀ ts₀ b₀₀ b₁ f₀₀ f₀ =>
            simp only [Value.substLifetimes, Value.resBorrow.injEq] at hv
            rcases hv with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            obtain ⟨ρ, res, vis, al, bl, pl, fl, tsl, c, hl, hp, hf⟩ := h.rbToRlH hr₀
            refine ⟨ρ, res, vis, al.map σ, bl.map σ, pl.substLifetimes σ, fl.substLifetimes σ,
              tsl.map (BC.Ty.substLifetimes σ), c.substLifetimes σ, ?_, ?_, ?_⟩
            · simpa only [Value.substLifetimes] using EnvRead.substLifetimes σ hl
            · simpa only [Finset.image_empty] using (BC.Subtype.substLifetimes σ hp).mono hleW
            · simpa only [Finset.image_empty] using (BC.Subtype.substLifetimes σ hf).mono hleW
        | deadMutBorrow _ _ _ _ _ opt | deadShrBorrow _ _ _ opt =>
            cases opt with
            | none => simp [Value.substLifetimes] at hv
            | some => simp [Value.substLifetimes] at hv
        | bot opt _ =>
            cases opt with
            | none => simp [Value.substLifetimes] at hv
            | some => simp [Value.substLifetimes] at hv
        | lit | var | tuple | box | adt | variants | mutLoan | mutBorrow | shrLoan | shrBorrow
        | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | resLoan
        | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | ifThenElse
          | fnPtr =>
            simp [Value.substLifetimes] at hv
      crlToCrbH := by
        intro π vis ℓ A b₀ b f ts c hr
        obtain ⟨v₀, hr₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
        cases v₀ with
        | cyclicResLoan vis₀ ℓ₀ Α_c b₀₀ b₁ f₀ ts₀ c₀ =>
            simp only [Value.substLifetimes, Value.cyclicResLoan.injEq] at hv
            rcases hv with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            obtain ⟨ρ, bb, fb₀, fb, p, tsb, hb, ht, hf⟩ := h.crlToCrbH hr₀
            refine ⟨ρ, bb.map σ, fb₀.substLifetimes σ, fb.substLifetimes σ, p.substLifetimes σ,
              tsb.map (BC.Ty.substLifetimes σ), ?_, ?_, ?_⟩
            · simpa only [Value.substLifetimes] using EnvRead.substLifetimes σ hb
            · simpa only [Finset.image_empty] using (HasType.substLifetimes σ ht).mono hleW
            · simpa only [Finset.image_empty] using (BC.Subtype.substLifetimes σ hf).mono hleW
        | deadMutBorrow _ _ _ _ _ opt | deadShrBorrow _ _ _ opt =>
            cases opt with
            | none => simp [Value.substLifetimes] at hv
            | some => simp [Value.substLifetimes] at hv
        | bot opt _ =>
            cases opt with
            | none => simp [Value.substLifetimes] at hv
            | some => simp [Value.substLifetimes] at hv
        | lit | var | tuple | box | adt | variants | mutLoan | mutBorrow | shrLoan | shrBorrow
        | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | resLoan
        | activatedResLoan | activatedResBorrow | resBorrow | cyclicResBorrow | ifThenElse
          | fnPtr =>
            simp [Value.substLifetimes] at hv
      crbToCrlH := by
        intro π ℓ A b₀ b f_0 f p ts hr
        obtain ⟨v₀, hr₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
        cases v₀ with
        | cyclicResBorrow ℓ₀ Α_c b₀₀ b₁ f₀₀ f₀ p₀ ts₀ =>
            simp only [Value.substLifetimes, Value.cyclicResBorrow.injEq] at hv
            rcases hv with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            obtain ⟨ρ, vis, bl, fl, tsl, c, hl, ht, hf⟩ := h.crbToCrlH hr₀
            refine ⟨ρ, vis, σ bl, fl.substLifetimes σ,
              tsl.map (BC.Ty.substLifetimes σ), c.substLifetimes σ, ?_, ?_, ?_⟩
            · simpa only [Value.substLifetimes] using EnvRead.substLifetimes σ hl
            · simpa only [Finset.image_empty] using (HasType.substLifetimes σ ht).mono hleW
            · simpa only [Finset.image_empty] using (BC.Subtype.substLifetimes σ hf).mono hleW
        | deadMutBorrow _ _ _ _ _ opt | deadShrBorrow _ _ _ opt =>
            cases opt with
            | none => simp [Value.substLifetimes] at hv
            | some => simp [Value.substLifetimes] at hv
        | bot opt _ =>
            cases opt with
            | none => simp [Value.substLifetimes] at hv
            | some => simp [Value.substLifetimes] at hv
        | lit | var | tuple | box | adt | variants | mutLoan | mutBorrow | shrLoan | shrBorrow
        | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | resLoan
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
      sbToSlH := ?_
      allLive := ?_ }
  · intro p hp
    rw [Env.bindings_substLifetimes] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨b, v⟩ := q
    refine (Value.WellFormed.substLifetimes h.declsWf σ hcW hfixes
      (Env.hctx Γ Ω).frozenLive
      (fun hτ => h.tyVarsWf.frozen hτ)
      (h.bindingsWf (b, v) hq)
      (Value.AllValidLifetimes.hctx_iff.mpr (Value.AllValidLifetimes.hctx_iff.mp <| h.allLive (b, v) hq))
      (hsepH.mono fun _ hx => List.mem_flatMap.mpr ⟨(b, v), hq, hx⟩)
      (fun η hη => (Env.hctx_live_mem_iff Γ Ω η).2
        (Or.inr (List.mem_flatMap.mpr ⟨(b, v), hq, hη⟩)))).mono h.declsWf hleW hfrW
      (fun _ α hd => ?_) (fun η _ hη => hlvW ▸ hη)
    cases hd with
    | dead hdeq hn => cases hdeq; exact .dead rfl (hlvW ▸ hn)
    | emptyDead hdeq => cases hdeq; exact .emptyDead rfl
  · intro π_l vis ℓ α_l₀ α_l τ_f τs hread
    obtain ⟨v₀, hread₀, hv₀⟩ := EnvRead.substLifetimes_inv σ hread
    obtain ⟨α_l₀', α_l', τ_f', τs', rfl, hα_l₀, hα_l, hτ_f, hτs⟩ :=
      Value.substLifetimes_eq_mutLoan hv₀
    obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur,
      hborrow, hrel⟩ := h.mlToMbH hread₀
    have hborrow' : EnvRead (Ω.substLifetimes σ) π_b
          (.mutBorrow ℓ (σ α_b₀) (α_b.map σ) (τ_p_0.substLifetimes σ) (τ_p.substLifetimes σ)
            (v_cur.substLifetimes σ)) ∨
        ∃ τ_c, EnvRead (Ω.substLifetimes σ) π_b
          (.pinnedMutBorrow ℓ (σ α_b₀) (α_b.map σ) (τ_p_0.substLifetimes σ) (τ_p.substLifetimes σ) τ_c
            (v_cur.substLifetimes σ)) := by
      rcases hborrow with hb | ⟨τ_c, hb⟩
      · have hb' := EnvRead.substLifetimes σ hb
        simp only [Value.substLifetimes] at hb'
        exact .inl hb'
      · have hb' := EnvRead.substLifetimes σ hb
        simp only [Value.substLifetimes] at hb'
        exact .inr ⟨_, hb'⟩
    refine ⟨π_b, σ α_b₀, α_b.map σ,
      τ_p_0.substLifetimes σ, τ_p.substLifetimes σ, v_cur.substLifetimes σ,
      hborrow', ?_⟩
    simpa only [hα_l₀, hτ_f] using
      (relatedMutb.substLifetimes σ hrel).mono hleW
  · intro π_b ℓ α_b₀ α_b τ_p_0 τ_p v_cur hread
    obtain ⟨v₀, hread₀, hv₀⟩ := EnvRead.substLifetimes_inv σ hread
    obtain ⟨α_b₀', α_b', τ_p_0', τ_p', v_cur', rfl, hα_b₀, hα_b, hτ_p_0, hτ_p, hv_cur⟩ :=
      Value.substLifetimes_eq_mutBorrow hv₀
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrel⟩ := h.mbToMlH hread₀
    have hloan' := EnvRead.substLifetimes σ hloan
    simp only [Value.substLifetimes] at hloan'
    refine ⟨π_l, vis, σ α_l₀, σ α_l,
      τ_f.substLifetimes σ,
      τs.map (BC.Ty.substLifetimes σ),
      hloan', ?_⟩
    simpa only [hα_b₀, hτ_p] using
      (relatedMutb.substLifetimes σ hrel).mono hleW
  · intro π_l vis ℓ A α τ_f τs hread
    obtain ⟨v₀, hread₀, hv₀⟩ := EnvRead.substLifetimes_inv σ hread
    obtain ⟨A', α', τ_f', τs', rfl, rfl, hα, hτ_f, hτs⟩ :=
      Value.substLifetimes_eq_cyclicMutLoan hv₀
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, htype⟩ := h.cmlToCmbH hread₀
    have hborrow' := EnvRead.substLifetimes σ hborrow
    simp only [Value.substLifetimes] at hborrow'
    refine ⟨π_b, β.map σ, τ_p_0.substLifetimes σ, τ_p.substLifetimes σ,
      τ_c_0.substLifetimes σ, τ_c.substLifetimes σ,
      v_c.substLifetimes σ, hborrow', ?_⟩
    simpa only [hτ_f, Finset.image_empty] using
      (HasType.substLifetimes σ htype).mono hleW
  · intro π_b ℓ A β τ_p_0 τ_p τ_c_0 τ_c v_c hread
    obtain ⟨v₀, hread₀, hv₀⟩ := EnvRead.substLifetimes_inv σ hread
    obtain ⟨A', β', τ_p'_0, τ_p', τ_c'_0, τ_c', v_c', rfl, rfl, hβ, hτ_p_0, hτ_p, hτ_c_0, hτ_c,
      hv_c⟩ :=
      Value.substLifetimes_eq_cyclicMutBorrow hv₀
    obtain ⟨π_l, vis, α, τ_f, τs, hloan, htype⟩ := h.cmbToCmlH hread₀
    have hloan' := EnvRead.substLifetimes σ hloan
    simp only [Value.substLifetimes] at hloan'
    refine ⟨π_l, vis, α.map σ,
      τ_f.substLifetimes σ,
      τs.map (BC.Ty.substLifetimes σ),
      hloan', ?_⟩
    simpa only [hv_c, Finset.image_empty] using
      (HasType.substLifetimes σ htype).mono hleW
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
    obtain ⟨π_l, vis, β, v_l, hloan, hle, hsub⟩ := h.sbToSlH hread₀
    have hloan' := EnvRead.substLifetimes σ hloan
    simp only [Value.substLifetimes] at hloan'
    refine ⟨π_l, vis, β.map σ, v_l.substLifetimes σ, hloan', ?_, ?_⟩
    · simpa only [Option.map_some, hα₀] using
        hleW.lftLe (BC.LftLe.substLifetimesTight σ hle)
    · simpa only [hτ₀] using
        (SharedSubtypeVT.substLifetimes σ hsub).mono hleW
  · intro p hp
    rw [Env.bindings_substLifetimes] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨b, v⟩ := q
    rw [Value.AllValidLifetimes.hctx_iff, ← hctxH]
    exact Value.AllValidLifetimes.substLifetimes hcH
      (Value.AllValidLifetimes.hctx_iff.mp (h.allLive (b, v) hq))

private theorem Env.AnonDroppable.substLifetimes {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime)
    [hcompat : LftSubstCompat σ Γ]
    (hsepH : LftSubstSep σ Ω.hidden)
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
    (hsepH.mono fun _ hx => List.mem_flatMap.mpr ⟨(b₀, v₀), hq, hx⟩)
    (inside := false) (h hq hbinder))

private theorem Env.WellFormedAndLive.mono {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Ω : Env}
    (hΓΓ'h : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ' Ω))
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
  have hfrozenh : (Env.hctx Γ Ω).frozen ⊆ (Env.hctx Γ' Ω).frozen :=
    Env.hctx_frozen_mono_left hfrozen
  have hDeadBackh : ∀ α : Option Lifetime,
      BC.LftDead (Env.hctx Γ' Ω) α → BC.LftDead (Env.hctx Γ Ω) α := by
    intro α hd
    cases hd with
    | dead hdeq hn =>
        cases hdeq
        refine .dead rfl fun hl => hn ?_
        rcases (Env.hctx_live_mem_iff Γ Ω _).1 hl with hl | hl
        · by_contra hn'
          have hd' := hDeadBack (some _) (.dead rfl fun h' => hn' ((Env.hctx_live_mem_iff Γ' Ω _).2
            (Or.inl h')))
          cases hd' with
          | dead hdeq hn'' => cases hdeq; exact hn'' hl
          | emptyDead hdeq => cases hdeq
        · exact (Env.hctx_live_mem_iff Γ' Ω _).2 (Or.inr hl)
    | emptyDead hdeq => cases hdeq; exact .emptyDead rfl
  have hliveh : ∀ α, BC.LftLive (Γ.extend Ω.hidden []) α →
      BC.LftLive (Γ'.extend Ω.hidden []) α := by
    intro α hl
    rcases (BC.LftCtx.extend_nil_live Γ _ _).1 hl with hl | hl
    · exact (BC.LftCtx.extend_nil_live Γ' _ _).2 (Or.inl (hlive α hl))
    · exact (BC.LftCtx.extend_nil_live Γ' _ _).2 (Or.inr hl)
  refine
    { declsWf := h.declsWf
      tyVarsWf := h.tyVarsWf.withLifetimes htyVarsFrozen htyVarsForget
      bindingsWf := ?_
      mlToMbH := ?_
      mbToMlH := ?_
      cmlToCmbH := ?_
      cmbToCmlH := ?_
      rlToRbH := by
        intro π res vis ℓ a₀ b₀ β α p f ts c hr
        obtain ⟨ρ, res_b, a, b, p', f₀', f', ts', hb, hp, hf⟩ := h.rlToRbH hr
        exact ⟨ρ, res_b, a, b, p', f₀', f', ts', hb, hp.mono hΓΓ'h, hf.mono hΓΓ'h⟩
      rbToRlH := by
        intro π res_b ℓ a₀ a b₀ b p f_0 f ts hr
        obtain ⟨ρ, res, vis, α, β, p', f', ts', c, hl, hp, hf⟩ := h.rbToRlH hr
        exact ⟨ρ, res, vis, α, β, p', f', ts', c, hl, hp.mono hΓΓ'h, hf.mono hΓΓ'h⟩
      crlToCrbH := by
        intro π vis ℓ A b₀ b f ts c hr
        obtain ⟨ρ, β, f₀', f', p, ts', hb, ht, hf⟩ := h.crlToCrbH hr
        exact ⟨ρ, β, f₀', f', p, ts', hb, ht.mono hΓΓ'h, hf.mono hΓΓ'h⟩
      crbToCrlH := by
        intro π ℓ A b₀ β f_0 f p ts hr
        obtain ⟨ρ, vis, b, f', ts', c, hl, ht, hf⟩ := h.crbToCrlH hr
        exact ⟨ρ, vis, b, f', ts', c, hl, ht.mono hΓΓ'h, hf.mono hΓΓ'h⟩
      loanUnique := h.loanUnique
      borrowUnique := h.borrowUnique
      symbolicAgreement := fun hr hr' => h.symbolicAgreement hr hr'
      symbolicConditionalAgreement := fun hr hr' => h.symbolicConditionalAgreement hr hr'
      conditionalAgreement := fun hr hr' => h.conditionalAgreement hr hr'
      sbToSlH := ?_
      allLive := ?_ }
  · intro p hp
    exact (h.bindingsWf p hp).mono h.declsWf hΓΓ'h hfrozenh (fun _ => hDeadBackh)
      (fun η hη _ => (Env.hctx_live_mem_iff Γ' Ω η).2 (Or.inr (List.mem_flatMap.mpr ⟨_, hp, hη⟩)))
  · intro π_l vis ℓ α_l₀ α_l τ_f τs hread
    obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur,
      hborrow, hrel⟩ := h.mlToMbH hread
    exact ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur,
      hborrow, hrel.mono hΓΓ'h⟩
  · intro π_b ℓ α_b₀ α_b τ_p_0 τ_p v_cur hread
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrel⟩ := h.mbToMlH hread
    exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrel.mono hΓΓ'h⟩
  · intro π_l vis ℓ A α τ_f τs hread
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, htype⟩ := h.cmlToCmbH hread
    exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, htype.mono hΓΓ'h⟩
  · intro π_b ℓ A β τ_p_0 τ_p τ_c_0 τ_c v_c hread
    obtain ⟨π_l, vis, α, τ_f, τs, hloan, htype⟩ := h.cmbToCmlH hread
    exact ⟨π_l, vis, α, τ_f, τs, hloan, htype.mono hΓΓ'h⟩
  · intro π_b ℓ α₀ τ₀ α τ hread
    obtain ⟨π_l, vis, β, v_l, hloan, hle, hsub⟩ := h.sbToSlH hread
    exact ⟨π_l, vis, β, v_l, hloan, hΓΓ'h.lftLe hle, hsub.mono hΓΓ'h⟩
  · intro p hp
    exact Value.AllValidLifetimes.hctx_iff.mpr <| Value.AllValidLifetimes.monoLive hliveh
      (Value.AllValidLifetimes.hctx_iff.mp <| h.allLive p hp)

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
    (h : Env.WellFormedAndLive D Δ Γ Ω) (hfresh : ∀ x ∈ Ω.hidden, x ∉ Γ.live) :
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
  exact h.mono (Env.hctx_le (BC.Ctx.Le.extend_nil_mono hΓ hfresh hfresh) (fun _ _ h _ => .inl h)
      (Env.hctx_up_of_sub (Finset.Subset.refl _) (fun _ hx => .inl hx)
        (fun _ _ hl hnh => ⟨hl, hnh⟩)))
    hfr (fun _ hd => hdead _ hd) (fun _ ha => ha)
    (fun ht => allFrozen_freeze (h.tyVarsWf.frozen ht)) hforget

mutual
/-- A lifetime substitution maps dead fold anchors of a value with valid lifetimes to dead fold
    anchors, when it maps every live lifetime dead in the old context to one dead in the new. -/
theorem Value.AnchorsDead.substLifetimes (σ : Lifetime → Lifetime) {K Γa Γb : BC.LftCtx}
    (hd : ∀ z, BC.LftLive K z → BC.LftDead Γa (some z) → BC.LftDead Γb (some (σ z))) :
    ∀ {v : Value}, v.AllValidLifetimes K → v.AnchorsDead Γa →
      (v.substLifetimes σ).AnchorsDead Γb
  | .var _ v, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsDead]
      exact Value.AnchorsDead.substLifetimes σ hd (v := v) hv h
  | .mutBorrow _ _ _ _ _ v, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsDead]
      exact Value.AnchorsDead.substLifetimes σ hd (v := v) hv.2.2.2.2 h
  | .pinnedMutBorrow _ _ _ _ _ _ v, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsDead]
      exact Value.AnchorsDead.substLifetimes σ hd (v := v) hv.2.2.2.2.2 h
  | .cyclicMutBorrow _ _ _ _ _ _ _ v, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsDead]
      exact Value.AnchorsDead.substLifetimes σ hd (v := v) hv.2.2.2.2.2.2 h
  | .virtualMutLoan _ _ v _ _, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsDead]
      exact Value.AnchorsDead.substLifetimes σ hd (v := v) hv.2.2.1 h
  | .fakeMutLoan _ v, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsDead]
      exact Value.AnchorsDead.substLifetimes σ hd (v := v) hv.2 h
  | .shrLoan _ _ _ v, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsDead]
      exact Value.AnchorsDead.substLifetimes σ hd (v := v) hv.2 h
  | .activatedResBorrow _ _ _ _ v, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsDead]
      exact Value.AnchorsDead.substLifetimes σ hd (v := v) hv.2.2.1 h
  | .resLoan _ _ _ _ _ v _ _ _ _ _, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsDead]
      exact Value.AnchorsDead.substLifetimes σ hd (v := v) hv.2.2.2.2.1 h
  | .activatedResLoan _ _ _ _ _ v, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsDead]
      exact Value.AnchorsDead.substLifetimes σ hd (v := v) hv.2.2.1 h
  | .cyclicResLoan _ _ _ _ _ _ _ v, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsDead]
      exact Value.AnchorsDead.substLifetimes σ hd (v := v) hv.2.2.2.1 h
  | .box v, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsDead]
      exact Value.AnchorsDead.substLifetimes σ hd (v := v) hv h
  | .ifThenElse _ _ v _ _, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsDead]
      exact Value.AnchorsDead.substLifetimes σ hd (v := v) hv.1 h
  | .tuple vs, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsDead]
      exact Values.AnchorsDead.substLifetimes σ hd (vs := vs) hv h
  | .variants _ _ _ vs _, hv, h => by
      rw [Value.substLifetimes_variants]
      simp only [Value.AnchorsDead]
      exact Values.AnchorsDead.substLifetimes σ hd (vs := vs) hv.1 h
  | .adt _ _ _ none _ vs _ ζ _, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsDead, Option.map_none]
      refine ⟨?_, Values.AnchorsDead.substLifetimes σ hd (vs := vs) hv.2 h.2⟩
      cases ζ with
      | none => exact .emptyDead rfl
      | some z => exact hd z (BC.LftValid_some.mp hv.1) h.1
  | .adt _ _ _ (some (_, _)) _ vs _ ζ _, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsDead, Option.map_some]
      refine ⟨?_, Values.AnchorsDead.substLifetimes σ hd (vs := vs) hv.2.2.2.2 h.2⟩
      cases ζ with
      | none => exact .emptyDead rfl
      | some z => exact hd z (BC.LftValid_some.mp hv.2.2.2.1) h.1
  | .lit .., _, _ | .mutLoan .., _, _ | .deadMutBorrow _ _ _ _ _ none, _, _
  | .deadMutBorrow _ _ _ _ _ (some _), _, _ | .cyclicMutLoan .., _, _
  | .shrBorrow .., _, _ | .deadShrBorrow _ _ _ none, _, _ | .deadShrBorrow _ _ _ (some _), _, _
  | .resBorrow .., _, _
  | .cyclicResBorrow .., _, _ | .bot none _, _, _ | .bot (some _) _, _, _ | .fnPtr .., _, _ => by
      simp only [Value.substLifetimes, Value.AnchorsDead]

theorem Values.AnchorsDead.substLifetimes (σ : Lifetime → Lifetime) {K Γa Γb : BC.LftCtx}
    (hd : ∀ z, BC.LftLive K z → BC.LftDead Γa (some z) → BC.LftDead Γb (some (σ z))) :
    ∀ {vs : List Value}, Values.AllValidLifetimes K vs → Values.AnchorsDead Γa vs →
      Values.AnchorsDead Γb (vs.map (Value.substLifetimes σ))
  | [], _, _ => trivial
  | _ :: _, hv, h =>
      ⟨Value.AnchorsDead.substLifetimes σ hd hv.1 h.1,
        Values.AnchorsDead.substLifetimes σ hd hv.2 h.2⟩
end

mutual
/-- A lifetime substitution keeps the contained fold anchors of a value with valid lifetimes,
    when it maps every live lifetime dead in `kill(K, α^?)` to one dead in
    `kill(K', σ(α^?))`. -/
theorem Value.AnchorsContained.substLifetimes (σ : Lifetime → Lifetime) {K K' : BC.LftCtx}
    (hd : ∀ (α : Option Lifetime) z, BC.LftLive K z → BC.LftDead (K.killOpt α) (some z) →
      BC.LftDead (K'.killOpt (α.map σ)) (some (σ z))) :
    ∀ {v : Value}, v.AllValidLifetimes K → v.AnchorsContained K →
      (v.substLifetimes σ).AnchorsContained K'
  | .var _ v, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsContained]
      exact Value.AnchorsContained.substLifetimes σ hd (v := v) hv h
  | .virtualMutLoan α₀ _ v _ _, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsContained]
      exact ⟨Value.AnchorsDead.substLifetimes σ (hd (some α₀)) hv.2.2.1 h.1,
        Value.AnchorsContained.substLifetimes σ hd (v := v) hv.2.2.1 h.2⟩
  | .fakeMutLoan _ v, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsContained]
      exact Value.AnchorsContained.substLifetimes σ hd (v := v) hv.2 h
  | .shrLoan _ _ _ v, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsContained]
      exact Value.AnchorsContained.substLifetimes σ hd (v := v) hv.2 h
  | .activatedResBorrow _ _ _ _ v, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsContained]
      exact Value.AnchorsContained.substLifetimes σ hd (v := v) hv.2.2.1 h
  | .activatedResLoan _ _ _ _ _ v, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsContained]
      exact Value.AnchorsContained.substLifetimes σ hd (v := v) hv.2.2.1 h
  | .box v, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsContained]
      exact Value.AnchorsContained.substLifetimes σ hd (v := v) hv h
  | .ifThenElse _ _ v _ _, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsContained]
      exact Value.AnchorsContained.substLifetimes σ hd (v := v) hv.1 h
  | .bot (some v) _, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsContained]
      exact Value.AnchorsContained.substLifetimes σ hd (v := v) hv h
  | .mutBorrow _ α₀ _ _ _ v, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsContained]
      exact ⟨Value.AnchorsDead.substLifetimes σ (hd (some α₀)) hv.2.2.2.2 h.1,
        Value.AnchorsContained.substLifetimes σ hd (v := v) hv.2.2.2.2 h.2⟩
  | .pinnedMutBorrow _ α₀ _ _ _ _ v, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsContained]
      exact ⟨Value.AnchorsDead.substLifetimes σ (hd (some α₀)) hv.2.2.2.2.2 h.1,
        Value.AnchorsContained.substLifetimes σ hd (v := v) hv.2.2.2.2.2 h.2⟩
  | .resLoan _ _ α₀ _ _ v _ _ _ _ _, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsContained]
      exact ⟨Value.AnchorsDead.substLifetimes σ (hd (some α₀)) hv.2.2.2.2.1 h.1,
        Value.AnchorsContained.substLifetimes σ hd (v := v) hv.2.2.2.2.1 h.2⟩
  | .cyclicMutBorrow _ _ _ _ _ _ _ v, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsContained]
      exact ⟨Value.AnchorsDead.substLifetimes σ (hd (none)) hv.2.2.2.2.2.2 h.1,
        Value.AnchorsContained.substLifetimes σ hd (v := v) hv.2.2.2.2.2.2 h.2⟩
  | .cyclicResLoan _ _ _ _ _ _ _ v, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsContained]
      exact ⟨Value.AnchorsDead.substLifetimes σ (hd (none)) hv.2.2.2.1 h.1,
        Value.AnchorsContained.substLifetimes σ hd (v := v) hv.2.2.2.1 h.2⟩
  | .tuple vs, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsContained]
      exact Values.AnchorsContained.substLifetimes σ hd (vs := vs) hv h
  | .variants _ _ _ vs _, hv, h => by
      rw [Value.substLifetimes_variants]
      simp only [Value.AnchorsContained]
      exact Values.AnchorsContained.substLifetimes σ hd (vs := vs) hv.1 h
  | .adt _ _ _ none _ vs _ _ _, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsContained]
      exact Values.AnchorsContained.substLifetimes σ hd (vs := vs) hv.2 h
  | .adt _ _ _ (some (_, _)) _ vs _ _ _, hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsContained]
      exact Values.AnchorsContained.substLifetimes σ hd (vs := vs) hv.2.2.2.2 h
  | .deadMutBorrow _ _ _ _ _ (some v), hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsContained]
      exact Value.AnchorsContained.substLifetimes σ hd (v := v) hv.2.2.2.2.2 h
  | .deadShrBorrow _ _ _ (some v), hv, h => by
      simp only [Value.substLifetimes, Value.AnchorsContained]
      exact Value.AnchorsContained.substLifetimes σ hd (v := v) hv.2.2.2 h
  | .lit .., _, _ | .mutLoan .., _, _ | .deadMutBorrow _ _ _ _ _ none, _, _
  | .cyclicMutLoan .., _, _
  | .shrBorrow .., _, _ | .deadShrBorrow _ _ _ none, _, _
  | .resBorrow .., _, _
  | .cyclicResBorrow .., _, _ | .bot none _, _, _ | .fnPtr .., _, _ => by
      simp only [Value.substLifetimes, Value.AnchorsContained]

theorem Values.AnchorsContained.substLifetimes (σ : Lifetime → Lifetime) {K K' : BC.LftCtx}
    (hd : ∀ (α : Option Lifetime) z, BC.LftLive K z → BC.LftDead (K.killOpt α) (some z) →
      BC.LftDead (K'.killOpt (α.map σ)) (some (σ z))) :
    ∀ {vs : List Value}, Values.AllValidLifetimes K vs → Values.AnchorsContained K vs →
      Values.AnchorsContained K' (vs.map (Value.substLifetimes σ))
  | [], _, _ => trivial
  | _ :: _, hv, h =>
      ⟨Value.AnchorsContained.substLifetimes σ hd hv.1 h.1,
        Values.AnchorsContained.substLifetimes σ hd hv.2 h.2⟩
end

/-- A lifetime substitution compatible with `Γ ∪ {hidden(Ω), ∅}` keeps the contained fold
    anchors: it is compatible with `Γ^Ω` and keeps its orderings
    (`BC.LftLe.substLifetimesTight`, `Env.hctx_substLifetimes_le`). -/
theorem Env.AnchorsContained.substLifetimes (σ : Lifetime → Lifetime) {Γ : BC.LftCtx}
    {Ω : Env} [hcΓ : LftSubstCompat σ Γ] (hcH : LftSubstCompat σ (Γ.extend Ω.hidden []))
    (hnh : ∀ c ∈ Ω.upConstraints, c.longer ∈ Γ.live → c.longer ∉ Ω.hidden →
      σ c.longer ∉ (Ω.substLifetimes σ).hidden)
    (hval : Env.AllValidLifetimes Γ Ω) (h : Env.AnchorsContained Γ Ω) :
    Env.AnchorsContained (BC.LftCtx.substLifetimesTight σ Γ) (Ω.substLifetimes σ) := by
  have hcK : LftSubstCompat σ (Env.hctx Γ Ω) :=
    { live := fun a b hab hb => (Env.hctx_live_iff Γ Ω a).mpr
        (hcH.live a b hab ((Env.hctx_live_iff Γ Ω b).mp hb))
      lftLe := fun a b hab => (Env.extend_le_hctx Γ Ω).lftLe (hcH.lftLe a b hab) }
  have hle : BC.Ctx.Le (@BC.LftCtx.substLifetimesTight σ (Env.hctx Γ Ω) hcK)
      (Env.hctx (BC.LftCtx.substLifetimesTight σ Γ) (Ω.substLifetimes σ)) := by
    rw [hcK.tight_eq, hcΓ.tight_eq]
    exact Env.hctx_substLifetimes_le σ Γ Ω hnh
  intro b v' hm
  rw [Env.bindings_substLifetimes, List.mem_map] at hm
  obtain ⟨⟨b₀, v⟩, hv, he⟩ := hm
  obtain ⟨-, rfl⟩ := Prod.mk.inj he
  refine (h b₀ v hv).substLifetimes σ (fun α z hz hdead => ?_) (hval (b₀, v) hv)
  cases hdead with
  | dead hdeq hn =>
      cases hdeq
      have hle' := BC.LftLe.substLifetimesTight σ (hc := hcK)
        (BC.LftLive.le_of_not_live_kill hz hn)
      rcases α with _ | a
      · exact (hn hz).elim
      · exact .dead rfl fun hl => (BC.LftLive.kill_some_iff.mp hl).2 (hle.lftLe hle')
  | emptyDead hdeq => cases hdeq

/-- A type-variable payload of a renamed value is the renaming of a payload of the original, so
    it is frozen wherever `σ` maps the frozen lifetimes. -/
theorem Value.substLifetimes_var_frozen_to
    {Γ₀ Γ₁ : BC.LftCtx} {σ : Lifetime → Lifetime} {v : Value}
    (hmap : ∀ α ∈ Γ₀.frozen, σ α ∈ Γ₁.frozen)
    (hvars : ∀ {P name w}, Read v P (.var name w) → w.Frozen Γ₀) :
    ∀ {P name w}, Read (v.substLifetimes σ) P (.var name w) → w.Frozen Γ₁ := by
  intro P name w hr
  obtain ⟨root, hroot, he⟩ := Read.substLifetimes_inv σ P hr
  cases root with
  | var name' payload =>
      simp only [Value.substLifetimes, Value.var.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact Value.Frozen.substLifetimes_to hmap (hvars hroot)
  | bot v τ =>
      cases v with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at he
      | some v => simp only [Value.substLifetimes, reduceCtorEq] at he
  | deadMutBorrow _ _ _ _ _ v =>
      cases v with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at he
      | some v => simp only [Value.substLifetimes, reduceCtorEq] at he
  | deadShrBorrow _ _ _ v =>
      cases v with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at he
      | some v => simp only [Value.substLifetimes, reduceCtorEq] at he
  | _ => simp only [Value.substLifetimes, reduceCtorEq] at he

/-- **`var_frozen` across a lifetime renaming** that maps the frozen lifetimes to frozen ones. -/
theorem Env.VarPayloadsFrozen.substLifetimes
    {Γ₀ Γ₁ : BC.LftCtx} {σ : Lifetime → Lifetime} {Ω : Env}
    (hmap : ∀ α ∈ Γ₀.frozen, σ α ∈ Γ₁.frozen) (h : Env.VarPayloadsFrozen Γ₀ Ω) :
    Env.VarPayloadsFrozen Γ₁ (Ω.substLifetimes σ) := by
  intro b hb P name w hr
  rw [Env.bindings_substLifetimes, List.mem_map] at hb
  obtain ⟨⟨b₀, v⟩, hv, rfl⟩ := hb
  exact Value.substLifetimes_var_frozen_to hmap (fun hr' => h _ hv hr') hr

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
    (hhid' : Env.HiddenWf Γ' Ω)
    (hup' : Env.UpWf Γ' Ω)
    (h : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ Γ' [] Ω := by
  have hle := BC.Ctx.Le.extend_nil_mono hΓΓ' h.hiddenWf.not_live hhid'.not_live
  have hleW : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ' Ω) :=
    Env.hctx_le hle (fun _ _ h _ => .inl h)
      (Env.hctx_up_of_sub (Finset.Subset.refl _) (fun _ hx => .inl hx)
        (fun _ _ hl hnh => ⟨hlive _ hl, hnh⟩))
  have hw := h.core.wellFormedAndLive
  /- A valid lifetime live in `Γ'` is not hidden (`hhid'`), so it is live in `Γ`: the tracked
     lifetimes and the protecting sources do not grow. -/
  have hsrc : ∀ b, b ∈ Γ.live ∨ b ∈ Ω.hidden → b ∈ Γ'.live → b ∈ Γ.live := fun b hb h₁ =>
    hb.resolve_right fun hh => hhid'.not_live b hh h₁
  /- The stored landing clauses (round m98I): the context change only shrinks the frozen set and
     keeps the live lifetimes of the subjects (`hsrc`). -/
  have hplo : Env.PromiseLandedOuter D Γ' (Env.consAnonList [] Ω) := by
    intro i x root S ℓ α₀ α' τ_p_0 τ_p w X a hb hr hle hsub hexp hl ha
    have hlb := (hw.allLive _ (List.mem_of_getElem? hb)).read hr
    have hv : ∀ b, BC.LftLive (Env.hctx Γ Ω) b → b ∈ Γ'.live → b ∉ Γ'.frozen →
        b ∈ Γ.live ∧ b ∉ Γ.frozen := fun b hl h₁ h₂ =>
      ⟨hsrc b ((Finset.mem_union.mp hl).imp_right List.mem_toFinset.mp) h₁,
        fun hf => h₂ (hfrozen hf)⟩
    refine h.promiseLandedOuter i x root S ℓ α₀ α' τ_p_0 τ_p w X a hb hr hle ?_ hexp hl
      (ha.imp_right fun h' hf => h' (hfrozen hf))
    rcases hsub with hh | ⟨hi, h₁ | ⟨b, rfl, h₁⟩⟩
    · exact .inl hh
    · exact .inr ⟨hi, .inl (hv α₀ hlb.1 h₁.1 h₁.2)⟩
    · exact .inr ⟨hi, .inr ⟨b, rfl, hv b (BC.LftValid_some.mp hlb.2.1) h₁.1 h₁.2⟩⟩
  have hlo : Env.LoansLandedOuter D Γ' (Env.consAnonList [] Ω) := fun i x root P α₀ hb hl hle hc =>
    h.loansLandedOuter i x root P α₀ hb hl hle (hc.imp_right fun hc' hf => hc' (hfrozen hf))
  have hks : Env.SimKitKS D Δ Γ' [] Ω := by
    have hanc := Env.AllValidLifetimes.anchor_src hw.allLive
    refine ⟨fun π_b ℓ α₀ a τ_p_0 τ_p w hb hex ho hnv hh hp hfz => ?_,
      fun π_b ℓ α₀ a τ_p_0 τ_p w hb hnv ho hh ha hfa => ?_,
      fun π_b ℓ α₀ a τ_p_0 τ_p w hb ho hnv ha hp hfz hne => ?_⟩
    · have hp₀ : α₀ ∈ Env.prot Γ Ω :=
        Env.reach_subset_of_sources (fun p hpa hm => hsrc p.1 (hanc p hpa) hm) hp
      exact HasType.mono (hleW.kill _) (h.outerProtKillForms π_b ℓ α₀ a τ_p_0 τ_p w hb hex ho hnv hh
        hp₀ fun hm => hfz (Finset.union_subset_union hfrozen (Env.reach_mono hfrozen) hm))
    · exact HasType.mono (hleW.kill _) (h.fksViewKillProt π_b ℓ α₀ a τ_p_0 τ_p w hb hnv ho hh
        ha fun hf => hfa (hfrozen hf))
    · /- round m287A: P2-K-H, as F-OUT2 at the view -/
      have hp₀ : a ∈ Env.prot Γ Ω :=
        Env.reach_subset_of_sources (fun p hpa hm => hsrc p.1 (hanc p hpa) hm) hp
      exact HasType.mono (hleW.kill _) (h.outerProtKillFormsH π_b ℓ α₀ a τ_p_0 τ_p w hb ho hnv
        ha hp₀ (fun hm => hfz (Env.reach_mono hfrozen hm)) hne)
  /- round m248B: `outer_unexposed` along `Γ ≤ Γ'`: a carried lifetime live in `Γ'` is live in
     `Γ` (`hsrc`), `prot` does not grow on the carried lifetimes, the frozen set grows. -/
  have hou : Env.MembersUnexposed_m210C D Γ' (Env.consAnonList [] Ω) := by
    have hanc := Env.AllValidLifetimes.anchor_src hw.allLive
    refine h.outerUnexposed.of_ctx_m248B hw.allLive fun b hb hm => ?_
    rw [Env.consAnonList_nil] at hb hm ⊢
    obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hm
    refine Finset.mem_sdiff.mpr ⟨?_, fun h₃ => h₂ ?_⟩
    · rcases Finset.mem_union.mp h₁ with h₁ | h₁
      · exact Finset.mem_union_left _
          (hsrc b ((Env.hctx_live_mem_iff Γ Ω b).mp hb) h₁)
      · exact Finset.mem_union_right _
          (Env.reach_subset_of_sources (fun p hpa hm => hsrc p.1 (hanc p hpa) hm) h₁)
    · exact Finset.union_subset_union hfrozen (Env.reach_mono hfrozen) h₃
  refine Env.SimInvariant.PreFlip.toSimBO_m90I (hvf := h.varFrozen.mono hfrozen)
    (hhh := Env.HeldHiddenWf.nil _) (hlo := hlo) (hplo := hplo) (hks := hks) (hou := hou)
    /- round m354A: `outer_nf_syn` along `Γ ≤ Γ'` (`Ω` kept, the frozen set grows) -/
    (hnf := h.outerNFSyn.of_outFrames_m354A rfl hfrozen
      (Env.frz_mono_of_anchors hfrozen fun _ h => h) fun _ => subset_rfl)
    /- round m367B: `outer_mb_syn` along `Γ ≤ Γ'` (`Ω` kept, the frozen set and `frz` grow) -/
    (hrb := h.rbHiddenEq) (hmb := h.outerMbSyn.of_outFrames_m367B rfl hfrozen (Env.frz_mono_of_anchors hfrozen fun _ h => h)
      fun _ => subset_rfl)
    (hpin2V := h.curHiddenPinned2V.mono_live fun a ha => hlive a ha)
    (hfva := fun π_b ℓ α₀ a τ_p_0 τ_p w hb hnv hne hnp =>
      /- round m114D: F‴ₕ moves along `Γ ≤ Γ'`; the live lifetimes grow (`hlive`), so does
         `prot`, and an initial/view lifetime unprotected in `Γ'` is unprotected in `Γ` -/
      HasType.mono (hleW.kill _) (h.fksViewHidUnprot π_b ℓ α₀ a τ_p_0 τ_p w hb hnv hne
        (hnp.imp
          (fun ⟨hh, h', hex⟩ => ⟨hh, fun hp => h' (Env.reach_mono (fun x hx => hlive x hx) hp), hex⟩)
          (fun ⟨hh, h', hex⟩ => ⟨hh, fun hp => h' (Env.reach_mono (fun x hx => hlive x hx) hp), hex⟩))))
    (hk := h.kitB.of_ctx h.core.wellFormedAndLive.allLive)
    (hkh := h.kitH.of_ctx h.core.wellFormedAndLive.allLive hleW hfrozen fun x hx => by
      by_contra hn
      cases hΓΓ'.2 x hn with
      | emptyDead hα_eq => cases hα_eq
      | dead hα_eq h => cases hα_eq; exact h hx) ?_
  refine ⟨⟨h.core.wellFormedAndLive.mono hleW hfrozen hDeadBack hlive
      htyVarsFrozen htyVarsForget,
    Env.AnonDroppable.mono hleW h.core.anonDroppable
      (fun η hη => (Env.hctx_live_mem_iff Γ' (Env.consAnonList [] Ω) η).2 (Or.inr hη)),
    h.core.outerFrozen.of_outFrames_le (fun _ hp => hp)
      (Env.hctx_frozen_mono_of_sub hfrozen (fun _ h => h) (fun _ h => h)), h.core.outerAnch.of_outFrames_le (fun _ hp => hp)
      (Env.hctx_frozen_mono_of_sub hfrozen (fun _ h => h) (fun _ h => h))⟩, h.closedCycles,
    h.borrowDepAcyclic, hhid', h.hiddenPinned.mono_live fun a ha => hlive a ha,
    ?_, ⟨?_, ?_⟩, ?_,
    fun b v hv => (h.anchorsContained b v hv).ctxLe hleW,
    h.hiddenPinned2.mono_live (fun a ha => hlive a ha), h.anchorsAcyclic,
    Env.FrozenKillSteps2W.ofReal (h.fks2.mono hleW (Env.prot_mono _ fun a ha => hlive a ha)
      hfrozen), by simpa only [Env.consAnonList_nil] using hup'⟩
  · intro π_b ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hr
    obtain ⟨π_l, vis, α_l, τ_f, τs, hl, hsub, hty⟩ := h.pinnedLinks π_b ℓ α₀ _ τ_p_0 τ_p τ_c v_c hr
    exact ⟨π_l, vis, α_l, τ_f, τs, hl, BC.Subtype.mono hleW hsub, HasType.mono hleW hty⟩
  · rintro π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hvis, hcase, hfold⟩
    have hcase' : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨
        (Ω.OutsideCurFrame π_b ∧ α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset) :=
      hcase.imp
        (fun h' => Finset.sdiff_subset_sdiff subset_rfl (Env.prot_mono Ω fun a ha => hlive a ha) h')
        fun h' => ⟨h'.1, fun hm => h'.2 (Finset.union_subset_union hfrozen subset_rfl hm)⟩
    obtain ⟨h₁, h₂⟩ := h.frozenKillSteps.1 π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hvis, hcase', hfold⟩
    exact ⟨fun hα => HasType.mono hleW (h₁ hα),
      fun hα => HasType.mono (hleW.kill _) (h₂ hα)⟩
  · exact fun _ _ _ _ _ _ _ _ _ _ hi => absurd hi Env.not_insideFoldedNotHidingHeld_zero
  · exact h.outerRevealedCovered.of_outFrames (fun p hp => hp) hfrozen (fun a ha => .inl ha) hleW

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
    | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | resLoan
    | activatedResLoan | activatedResBorrow | resBorrow | cyclicResLoan | ifThenElse | fnPtr =>
        simp [Value.substLifetimes] at hv

mutual
/-- Renaming lifetimes renames the initial lifetimes BC sees. -/
theorem Value.initLfts_substLifetimes (σ : Lifetime → Lifetime) :
    ∀ (v : Value), (v.substLifetimes σ).initLfts = v.initLfts.image σ
  | .lit .. | .var .. | .cyclicMutLoan ..
  | .cyclicMutBorrow .. | .pinnedMutBorrow .. | .activatedResBorrow .. | .activatedResLoan ..
  | .fnPtr .. => by
      simp [Value.substLifetimes, Value.initLfts]
  | .deadMutBorrow _ _ _ _ _ none | .deadMutBorrow _ _ _ _ _ (some _)
  | .deadShrBorrow _ _ _ none | .deadShrBorrow _ _ _ (some _) => by
      simp [Value.substLifetimes, Value.initLfts]
  | .bot none _ | .bot (some _) _ => by
      simp [Value.substLifetimes, Value.initLfts]
  | .mutLoan .. | .virtualMutLoan .. | .cyclicResLoan .. => by
      simp [Value.substLifetimes, Value.initLfts]
  | .mutBorrow _ _ _ _ _ v => by
      simp [Value.substLifetimes, Value.initLfts, Value.initLfts_substLifetimes σ v]
  | .fakeMutLoan _ v | .shrLoan _ _ _ v | .box v | .ifThenElse _ _ v _ _ => by
      simp [Value.substLifetimes, Value.initLfts, Value.initLfts_substLifetimes σ v]
  | .shrBorrow _ _ _ α _ => by
      cases α with
      | none => simp [Value.substLifetimes, Value.initLfts]
      | some a => simp [Value.substLifetimes, Value.initLfts]
  | .resBorrow _ _ _ _ _ _ _ β _ _ => by
      cases β with
      | none => simp [Value.substLifetimes, Value.initLfts]
      | some b => simp [Value.substLifetimes, Value.initLfts, Finset.image_insert]
  | .cyclicResBorrow _ _ _ β _ _ _ _ => by
      cases β with
      | none => simp [Value.substLifetimes, Value.initLfts]
      | some b => simp [Value.substLifetimes, Value.initLfts]
  | .resLoan res _ _ _ _ v _ _ _ _ _ => by
      cases res with
      | false => simp [Value.substLifetimes, Value.initLfts, Finset.image_insert]
      | true => simp [Value.substLifetimes, Value.initLfts, Value.initLfts_substLifetimes σ v,
          Finset.image_insert]
  | .tuple vs => by
      simp only [Value.substLifetimes, Value.initLfts, Values.initLfts_substLifetimes σ vs]
  | .adt _ _ cons _ _ vs _ _ _ => by
      cases cons with
      | false => simp [Value.substLifetimes, Value.initLfts]
      | true =>
          simp only [Value.substLifetimes, Value.initLfts, Values.initLfts_substLifetimes σ vs]
  | .variants _ n _ vs V => by
      rw [Value.substLifetimes_variants]
      by_cases hn : n < V.length
      · simp only [Value.initLfts, List.length_map, hn, if_true,
          Values.initLfts_substLifetimes σ vs]
      · simp only [Value.initLfts, List.length_map, hn, if_false, Finset.image_empty]

theorem Values.initLfts_substLifetimes (σ : Lifetime → Lifetime) :
    ∀ (vs : List Value), Values.initLfts (vs.map (Value.substLifetimes σ)) =
      (Values.initLfts vs).image σ
  | [] => by simp [Values.initLfts]
  | v :: vs => by
      simp only [List.map_cons, Values.initLfts, Value.initLfts_substLifetimes σ v,
        Values.initLfts_substLifetimes σ vs, Finset.image_union]
end

@[simp] theorem Value.substLifetimes_deadMutBorrow (σ : Lifetime → Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p τ_c_0 τ_c : BC.Ty) (v? : Option Value) :
    (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v?).substLifetimes σ =
      .deadMutBorrow (α.map σ) (τ_p_0.substLifetimes σ) (τ_p.substLifetimes σ)
        (τ_c_0.substLifetimes σ) (τ_c.substLifetimes σ) (v?.map (Value.substLifetimes σ)) := by
  cases v? with
  | none => simp [Value.substLifetimes]
  | some => simp [Value.substLifetimes]

@[simp] theorem Value.substLifetimes_deadShrBorrow (σ : Lifetime → Lifetime) (α : Option Lifetime)
    (τ₀ τ : BC.Ty) (v? : Option Value) :
    (Value.deadShrBorrow α τ₀ τ v?).substLifetimes σ =
      .deadShrBorrow (α.map σ) (τ₀.substLifetimes σ) (τ.substLifetimes σ)
        (v?.map (Value.substLifetimes σ)) := by
  cases v? with
  | none => simp [Value.substLifetimes]
  | some => simp [Value.substLifetimes]

theorem Value.isVariantsNode_substLifetimes_m637 (σ : Lifetime → Lifetime) (v : Value) :
    (v.substLifetimes σ).IsVariantsNode ↔ v.IsVariantsNode := by
  cases v with
  | bot o | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none | some => simp [Value.substLifetimes, Value.IsVariantsNode]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
    | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt | variants | fnPtr
    | ifThenElse =>
      simp [Value.substLifetimes, Value.IsVariantsNode]

theorem Value.visibleChildAt_substLifetimes (σ : Lifetime → Lifetime) (v : Value)
    (e : PathElem) :
    (v.substLifetimes σ).visibleChildAt e = (v.visibleChildAt e).map (Value.substLifetimes σ) := by
  cases v with
  | tuple vs =>
      cases e with
      | field i => simp [Value.substLifetimes, Value.visibleChildAt]
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp [Value.substLifetimes, Value.visibleChildAt]
  | adt T n cons =>
      cases cons with
      | true =>
          cases e with
          | field i => simp [Value.substLifetimes, Value.visibleChildAt]
          | deref | loan | bot | var | cycle | ifThenElse =>
              simp [Value.substLifetimes, Value.visibleChildAt]
      | false => simp [Value.substLifetimes, Value.visibleChildAt]
  | variants T n τs vs V =>
      rw [Value.substLifetimes_variants]
      cases e with
      | field i =>
          by_cases hn : n < V.length
          · simp [Value.visibleChildAt, hn]
          · simp [Value.visibleChildAt, hn]
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.visibleChildAt]
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | loan => simp [Value.substLifetimes, Value.visibleChildAt]
          | deref | bot | var | cycle | field | ifThenElse =>
              simp [Value.substLifetimes, Value.visibleChildAt]
      | false => simp [Value.substLifetimes, Value.visibleChildAt]
  | mutBorrow | box =>
      cases e with
      | deref => simp [Value.substLifetimes, Value.visibleChildAt]
      | loan | bot | var | cycle | field | ifThenElse =>
          simp [Value.substLifetimes, Value.visibleChildAt]
  | fakeMutLoan | shrLoan =>
      cases e with
      | loan => simp [Value.substLifetimes, Value.visibleChildAt]
      | deref | bot | var | cycle | field | ifThenElse =>
          simp [Value.substLifetimes, Value.visibleChildAt]
  | ifThenElse =>
      cases e with
      | ifThenElse => simp [Value.substLifetimes, Value.visibleChildAt]
      | deref | loan | bot | var | cycle | field =>
          simp [Value.substLifetimes, Value.visibleChildAt]
  | bot o τ =>
      cases o with
      | none => simp [Value.substLifetimes, Value.visibleChildAt]
      | some u => simp [Value.substLifetimes, Value.visibleChildAt]
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow
    | cyclicResBorrow | activatedResLoan | cyclicResLoan | fnPtr =>
      simp [Value.substLifetimes, Value.visibleChildAt]

theorem Value.visibleAlong_substLifetimes (σ : Lifetime → Lifetime) (v : Value)
    (P : PathElems) : (v.substLifetimes σ).VisibleAlong P ↔ v.VisibleAlong P := by
  induction P generalizing v with
  | nil => simp [Value.visibleAlong_nil]
  | cons e P ih =>
      simp only [Value.visibleAlong_cons, Value.visibleChildAt_substLifetimes,
        Option.map_eq_some_iff]
      constructor
      · rintro ⟨c, ⟨u, hu, rfl⟩, hv⟩
        exact ⟨u, hu, (ih u).mp hv⟩
      · rintro ⟨u, hu, hv⟩
        exact ⟨u.substLifetimes σ, ⟨u, hu, rfl⟩, (ih u).mpr hv⟩

theorem Env.visiblePath_substLifetimes (σ : Lifetime → Lifetime) (Ω : Env) (π : Path) :
    (Ω.substLifetimes σ).VisiblePath π ↔ Ω.VisiblePath π := by
  unfold Env.VisiblePath
  rw [Env.bindings_substLifetimes, List.getElem?_map]
  constructor
  · rintro ⟨x, v', hv', hvis⟩
    obtain ⟨⟨b, v⟩, hv, he⟩ := Option.map_eq_some_iff.mp hv'
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨x, v, hv, (Value.visibleAlong_substLifetimes σ v _).mp hvis⟩
  · rintro ⟨x, v, hv, hvis⟩
    exact ⟨x, v.substLifetimes σ, by rw [hv]; rfl,
      (Value.visibleAlong_substLifetimes σ v _).mpr hvis⟩

theorem Value.upToFoldedChildAt_substLifetimes (σ : Lifetime → Lifetime) (v : Value)
    (e : PathElem) :
    (v.substLifetimes σ).upToFoldedChildAt e =
      (v.upToFoldedChildAt e).map (Value.substLifetimes σ) := by
  cases v with
  | tuple vs =>
      cases e with
      | field i => simp [Value.substLifetimes, Value.upToFoldedChildAt]
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp [Value.substLifetimes, Value.upToFoldedChildAt]
  | adt =>
      cases e with
      | field i => simp [Value.substLifetimes, Value.upToFoldedChildAt]
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp [Value.substLifetimes, Value.upToFoldedChildAt]
  | variants =>
      rw [Value.substLifetimes_variants]
      cases e with
      | field i => simp [Value.upToFoldedChildAt]
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.upToFoldedChildAt]
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | loan => simp [Value.substLifetimes, Value.upToFoldedChildAt]
          | deref | bot | var | cycle | field | ifThenElse =>
              simp [Value.substLifetimes, Value.upToFoldedChildAt]
      | false => simp [Value.substLifetimes, Value.upToFoldedChildAt]
  | mutBorrow | box =>
      cases e with
      | deref => simp [Value.substLifetimes, Value.upToFoldedChildAt]
      | loan | bot | var | cycle | field | ifThenElse =>
          simp [Value.substLifetimes, Value.upToFoldedChildAt]
  | fakeMutLoan | shrLoan =>
      cases e with
      | loan => simp [Value.substLifetimes, Value.upToFoldedChildAt]
      | deref | bot | var | cycle | field | ifThenElse =>
          simp [Value.substLifetimes, Value.upToFoldedChildAt]
  | ifThenElse =>
      cases e with
      | ifThenElse => simp [Value.substLifetimes, Value.upToFoldedChildAt]
      | deref | loan | bot | var | cycle | field =>
          simp [Value.substLifetimes, Value.upToFoldedChildAt]
  | bot o τ =>
      cases o with
      | none => simp [Value.substLifetimes, Value.upToFoldedChildAt]
      | some u => simp [Value.substLifetimes, Value.upToFoldedChildAt]
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow
    | cyclicResBorrow | activatedResLoan | cyclicResLoan | fnPtr =>
      simp [Value.substLifetimes, Value.upToFoldedChildAt]

theorem Value.visibleAlongUpToFolded_substLifetimes (σ : Lifetime → Lifetime) (v : Value)
    (P : PathElems) :
    (v.substLifetimes σ).VisibleAlongUpToFolded P ↔ v.VisibleAlongUpToFolded P := by
  induction P generalizing v with
  | nil => simp [Value.visibleAlongUpToFolded_nil]
  | cons e P ih =>
      simp only [Value.visibleAlongUpToFolded_cons, Value.upToFoldedChildAt_substLifetimes,
        Option.map_eq_some_iff]
      constructor
      · rintro ⟨c, ⟨u, hu, rfl⟩, hv⟩
        exact ⟨u, hu, (ih u).mp hv⟩
      · rintro ⟨u, hu, hv⟩
        exact ⟨u.substLifetimes σ, ⟨u, hu, rfl⟩, (ih u).mpr hv⟩

theorem Env.visiblePathUpToFolded_substLifetimes (σ : Lifetime → Lifetime) (Ω : Env)
    (π : Path) :
    (Ω.substLifetimes σ).VisiblePathUpToFolded π ↔ Ω.VisiblePathUpToFolded π := by
  unfold Env.VisiblePathUpToFolded
  rw [Env.bindings_substLifetimes, List.getElem?_map]
  constructor
  · rintro ⟨x, v', hv', hvis⟩
    obtain ⟨⟨b, v⟩, hv, he⟩ := Option.map_eq_some_iff.mp hv'
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨x, v, hv, (Value.visibleAlongUpToFolded_substLifetimes σ v _).mp hvis⟩
  · rintro ⟨x, v, hv, hvis⟩
    exact ⟨x, v.substLifetimes σ, by rw [hv]; rfl,
      (Value.visibleAlongUpToFolded_substLifetimes σ v _).mpr hvis⟩

theorem Env.outsideCurFrame_substLifetimes (σ : Lifetime → Lifetime) (Ω : Env) (π : Path) :
    (Ω.substLifetimes σ).OutsideCurFrame π ↔ Ω.OutsideCurFrame π := by
  unfold Env.OutsideCurFrame
  rw [Env.curFrame_bindings_substLifetimes, List.length_map]

theorem Value.revealableChildAt_substLifetimes (σ : Lifetime → Lifetime) (v : Value)
    (e : PathElem) :
    (v.substLifetimes σ).revealableChildAt e =
      (v.revealableChildAt e).map (Value.substLifetimes σ) := by
  cases v with
  | activatedResBorrow =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
        simp [Value.substLifetimes, Value.revealableChildAt, Value.upToFoldedChildAt]
  | bot o =>
      cases o with
      | none => simp [Value.substLifetimes, Value.revealableChildAt, Value.upToFoldedChildAt]
      | some => simp [Value.substLifetimes, Value.revealableChildAt, Value.upToFoldedChildAt]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt
    | variants | fnPtr | ifThenElse =>
      rw [Value.revealableChildAt_of_ne (by intros; simp [Value.substLifetimes]),
        Value.revealableChildAt_of_ne (by intros; simp), Value.upToFoldedChildAt_substLifetimes]

theorem Value.revealableAlong_substLifetimes (σ : Lifetime → Lifetime) (v : Value)
    (P : PathElems) :
    (v.substLifetimes σ).RevealableAlong P ↔ v.RevealableAlong P := by
  induction P generalizing v with
  | nil => simp [Value.revealableAlong_nil]
  | cons e P ih =>
      simp only [Value.revealableAlong_cons, Value.revealableChildAt_substLifetimes,
        Option.map_eq_some_iff]
      constructor
      · rintro ⟨c, ⟨u, hu, rfl⟩, hv⟩
        exact ⟨u, hu, (ih u).mp hv⟩
      · rintro ⟨u, hu, hv⟩
        exact ⟨u.substLifetimes σ, ⟨u, hu, rfl⟩, (ih u).mpr hv⟩

theorem Env.revealablePath_substLifetimes (σ : Lifetime → Lifetime) (Ω : Env) (π : Path) :
    (Ω.substLifetimes σ).RevealablePath π ↔ Ω.RevealablePath π := by
  unfold Env.RevealablePath
  rw [Env.bindings_substLifetimes, List.getElem?_map]
  constructor
  · rintro ⟨x, v', hv', hvis⟩
    obtain ⟨⟨b, v⟩, hv, he⟩ := Option.map_eq_some_iff.mp hv'
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨x, v, hv, (Value.revealableAlong_substLifetimes σ v _).mp hvis⟩
  · rintro ⟨x, v, hv, hvis⟩
    exact ⟨x, v.substLifetimes σ, by rw [hv]; rfl,
      (Value.revealableAlong_substLifetimes σ v _).mpr hvis⟩

/-- The simulation invariant is preserved by a lifetime substitution compatible with `Γ`
    (`LftSubstCompat`; the tight image of `Γ` agrees with `LftCtx.substLifetimes σ Γ` under
    exactly that hypothesis), given its behaviour on the hidden lifetimes of `Ω`. -/
theorem Value.hardInitLfts_substLifetimes (σ : Lifetime → Lifetime) (v : Value) :
    (v.substLifetimes σ).hardInitLfts = v.hardInitLfts.image σ := by
  cases v with
  | resLoan res => cases res with | false | true => simp [Value.substLifetimes, Value.hardInitLfts]
  | bot o τ => cases o with | none | some => simp [Value.substLifetimes, Value.hardInitLfts]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan
    | box | adt | variants | fnPtr | ifThenElse =>
      simp [Value.substLifetimes, Value.hardInitLfts]

theorem Value.isContentContainer_substLifetimes (σ : Lifetime → Lifetime) (v : Value) :
    (v.substLifetimes σ).IsContentContainer ↔ v.IsContentContainer := by
  cases v with
  | adt T n cons αs τs υs ηs ζ φ =>
      cases cons with | false | true => simp [Value.substLifetimes, Value.IsContentContainer]
  | bot o τ => cases o with | none | some => simp [Value.substLifetimes, Value.IsContentContainer]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
    | cyclicResLoan | box | variants | fnPtr | ifThenElse =>
      simp [Value.substLifetimes, Value.IsContentContainer]

theorem Value.forgetSourceAt_substLifetimes_none (σ : Lifetime → Lifetime) (v : Value)
    (e : PathElem) :
    (v.substLifetimes σ).forgetSourceAt e = none ↔ v.forgetSourceAt e = none := by
  cases v with
  | bot o τ =>
      cases o with
      | none | some =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              simp [Value.substLifetimes, Value.forgetSourceAt]
  | resLoan res =>
      cases res with
      | false | true =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              simp [Value.substLifetimes, Value.forgetSourceAt]
  | deadMutBorrow _ _ _ _ _ v? | deadShrBorrow _ _ _ v? =>
      cases v? with
      | none | some =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              simp [Value.forgetSourceAt]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
    | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan
    | box | adt | variants | fnPtr | ifThenElse =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
          simp [Value.substLifetimes, Value.forgetSourceAt]

private theorem Env.outFrames_substLifetimes' (σ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimes σ).outFrames = Ω.outFrames.substLifetimes σ := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v => exact ih

private theorem Value.childAt_substLifetimes_some' (σ : Lifetime → Lifetime) {v c : Value}
    {e : PathElem} (h : v.childAt e = some c) :
    (v.substLifetimes σ).childAt e = some (c.substLifetimes σ) := by
  have hr : Read v [e] c := Read.cons_iff.mpr ⟨c, h, .base rfl rfl⟩
  obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp (Read.substLifetimes σ hr)
  rw [hc', Read.det hr' (.base rfl rfl)]

private theorem Value.forgetFreeAlong_substLifetimes (σ : Lifetime → Lifetime) :
    ∀ (v : Value) (P : PathElems), (v.substLifetimes σ).ForgetFreeAlong P → v.ForgetFreeAlong P
  | _, [], _ => trivial
  | v, e :: P, h => by
      refine ⟨(Value.forgetSourceAt_substLifetimes_none σ v e).mp h.1, fun c hc => ?_⟩
      exact Value.forgetFreeAlong_substLifetimes σ c P
        (h.2 _ (Value.childAt_substLifetimes_some' σ hc))

/-- A value that blocks pinning for `H` still blocks it after a renaming, for any `H'` containing
    the `σ`-image of `H`. -/
private theorem Value.PinBlocks.substLifetimes {H H' : Lifetime → Prop}
    {σ : Lifetime → Lifetime} (hH : ∀ η, H η → H' (σ η)) {w : Value} (h : w.PinBlocks H) :
    (w.substLifetimes σ).PinBlocks H' := by
  cases w with
  | bot v τ =>
      cases v with | none | some => simp [Value.substLifetimes, Value.PinBlocks]
  | resLoan res =>
      cases res with
      | false | true =>
        simp_all [Value.substLifetimes, Value.PinBlocks,
      Value.ownHidden, Value.foldInfo]
  | adt =>
      simp only [Value.PinBlocks, Value.ownHidden, Value.foldInfo, Value.substLifetimes,
        List.mem_map] at h ⊢
      obtain ⟨η, hη, hH'⟩ := h
      exact ⟨σ η, ⟨η, hη, rfl⟩, hH η hH'⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan
    | box | variants | fnPtr | ifThenElse =>
      simp_all [Value.substLifetimes, Value.PinBlocks, Value.ownHidden, Value.foldInfo]

/-- **L7.2 across a lifetime renaming** that maps the live lifetimes to live ones and is
    injective on the hidden lifetimes. -/
private theorem Env.HiddenPinned2.substLifetimes {Γ Γ' : BC.LftCtx} {Ω : Env}
    {σ : Lifetime → Lifetime} (hl : ∀ α ∈ Γ.live, σ α ∈ Γ'.live)
    (hpre : ∀ {y : Lifetime}, σ y ∈ (Ω.substLifetimes σ).hidden → y ∈ Ω.hidden)
    (h : Env.HiddenPinned2 Γ Ω) : Env.HiddenPinned2 Γ' (Ω.substLifetimes σ) := by
  intro π ℓ α₀ α τ_p_0 τ_p w hr hpin hα₀
  obtain ⟨v₀, hr₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
  cases v₀ with
  | mutBorrow ℓ' a α' p0 p w' =>
      simp only [Value.substLifetimes, Value.mutBorrow.injEq] at hv
      obtain ⟨rfl, rfl, -, -, -, -⟩ := hv
      refine Env.prot_substLifetimes_of hl (h π ℓ' a α' p0 p w' hr₀ ?_ (hpre hα₀))
      obtain ⟨x, root', hb', hp⟩ := hpin
      rw [Env.bindings_substLifetimes', List.getElem?_map] at hb'
      obtain ⟨⟨b, root⟩, hroot, he⟩ := Option.map_eq_some_iff.mp hb'
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨x, root, hroot, fun P₁ e P₂ u hP hr hblk => ?_⟩
      refine hp P₁ e P₂ _ hP (Read.substLifetimes σ hr) (hblk.substLifetimes ?_)
      rintro η (rfl | hη)
      · exact .inl rfl
      · exact .inr (Env.chain_substLifetimes_of hη)
  | bot v τ =>
      cases v with | none | some => simp [Value.substLifetimes] at hv
  | _ => simp [Value.substLifetimes] at hv

/-- `CurHiddenPinned2V` across a lifetime renaming. -/
private theorem Env.CurHiddenPinned2V.substLifetimes {Γ Γ' : BC.LftCtx} {Ω : Env}
    {σ : Lifetime → Lifetime} (hl : ∀ α ∈ Γ.live, σ α ∈ Γ'.live)
    (hpre : ∀ {y : Lifetime}, σ y ∈ (Ω.substLifetimes σ).hidden → y ∈ Ω.hidden)
    (h : Env.CurHiddenPinned2V Γ Ω) : Env.CurHiddenPinned2V Γ' (Ω.substLifetimes σ) := by
  have hcurLen : (Ω.substLifetimes σ).curFrame.bindings.length = Ω.curFrame.bindings.length := by
    clear hpre h
    cases Ω with
    | mk es U =>
        induction es with
        | nil => rfl
        | cons e es ih =>
            cases e with
            | frame => rfl
            | binding b v =>
                change ((Env.mk es U).substLifetimes σ).curFrame.bindings.length + 1 =
                  (Env.mk es U).curFrame.bindings.length + 1
                exact congrArg Nat.succ ih
  intro π ℓ α₀ a τ_p_0 τ_p w hr hcur hpin ha
  obtain ⟨v₀, hr₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
  cases v₀ with
  | mutBorrow ℓ' a₀ α' p0 p w' =>
      simp only [Value.substLifetimes, Value.mutBorrow.injEq] at hv
      obtain ⟨rfl, rfl, hα', -, -, -⟩ := hv
      cases α' with
      | none => simp at hα'
      | some b =>
          simp only [Option.map_some, Option.some.injEq] at hα'
          subst hα'
          have hcur₀ : ¬ Ω.OutsideCurFrame π := by
            intro hout
            apply hcur
            unfold Env.OutsideCurFrame at hout ⊢
            omega
          refine Env.prot_substLifetimes_of hl (h π ℓ' a₀ b p0 p w' hr₀ hcur₀ ?_ (hpre ha))
          obtain ⟨x, root', hb', hp⟩ := hpin
          rw [Env.bindings_substLifetimes', List.getElem?_map] at hb'
          obtain ⟨⟨b₁, root⟩, hroot, he⟩ := Option.map_eq_some_iff.mp hb'
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          refine ⟨x, root, hroot, fun P₁ e P₂ u hP hr hblk => ?_⟩
          refine hp P₁ e P₂ _ hP (Read.substLifetimes σ hr) (hblk.substLifetimes ?_)
          rintro η (rfl | hη)
          · exact .inl rfl
          · exact .inr (Env.chain_substLifetimes_of hη)
  | bot v τ =>
      cases v with | none | some => simp [Value.substLifetimes] at hv
  | _ => simp [Value.substLifetimes] at hv

/-- **L10 across a lifetime renaming** injective on the hidden lifetimes: every anchor pair
    targets a hidden lifetime, so a cycle of the renamed pairs lifts to a cycle of the original
    ones. -/
private theorem Env.AnchorsAcyclic.substLifetimes {Ω : Env} {σ : Lifetime → Lifetime}
    (hsepH : LftSubstSep σ Ω.hidden) (h : Env.AnchorsAcyclic Ω) :
    Env.AnchorsAcyclic (Ω.substLifetimes σ) := by
  have ha := (Env.hidden_anchors_substLifetimes σ Ω).2
  have hstep : ∀ {x y : Lifetime}, (x, y) ∈ (Ω.substLifetimes σ).anchors →
      ∃ a b, (a, b) ∈ Ω.anchors ∧ σ a = x ∧ σ b = y := by
    intro x y hxy
    rw [ha, List.mem_map] at hxy
    obtain ⟨⟨a, b⟩, hab, he⟩ := hxy
    simp only [Prod.map, Prod.mk.injEq] at he
    exact ⟨a, b, hab, he.1, he.2⟩
  have hlift : ∀ {x y : Lifetime},
      Relation.TransGen (fun a b => (a, b) ∈ (Ω.substLifetimes σ).anchors) x y →
      ∀ a, a ∈ Ω.hidden → σ a = x →
        ∃ b, σ b = y ∧ Relation.TransGen (fun a b => (a, b) ∈ Ω.anchors) a b := by
    intro x y hxy
    induction hxy using Relation.TransGen.head_induction_on with
    | single hxy =>
        intro a haH hax
        obtain ⟨a', b, hab, ha', rfl⟩ := hstep hxy
        obtain rfl := hsepH a haH a' (ha'.trans hax.symm)
        exact ⟨b, rfl, .single hab⟩
    | head hxw _ ih =>
        intro a haH hax
        obtain ⟨a', b, hab, ha', rfl⟩ := hstep hxw
        obtain rfl := hsepH a haH a' (ha'.trans hax.symm)
        obtain ⟨c, hc, hbc⟩ := ih b (Env.mem_hidden_of_mem_anchors hab) rfl
        exact ⟨c, hc, .head hab hbc⟩
  intro ζ hζ
  obtain ⟨z, -, hz⟩ := Relation.TransGen.tail'_iff.mp hζ
  obtain ⟨a', b, hab, -, rfl⟩ := hstep hz
  have hbH := Env.mem_hidden_of_mem_anchors hab
  obtain ⟨c, hc, hbc⟩ := hlift hζ b hbH rfl
  obtain rfl := hsepH b hbH c hc
  exact h _ hbc

/-- A lifetime substitution keeps the context-free form. -/
theorem Value.PmbContentsHidden.substLifetimes (σ : Lifetime → Lifetime) {v : Value}
    (h : v.PmbContentsHidden) : (v.substLifetimes σ).PmbContentsHidden := by
  intro Q ℓ α₀ β τ_p_0 τ_p τ_c u hr
  obtain ⟨w₀, hw₀, he⟩ := Read.substLifetimes_inv σ Q hr
  obtain ⟨α₀', β', σ_p_0, σ_p, σ_c, u₀, rfl, -, rfl⟩ := Value.substLifetimes_eq_pinnedMutBorrow he
  exact Value.AnchorsHidden.substLifetimes σ (h Q ℓ α₀' β' σ_p_0 σ_p σ_c u₀ hw₀)

/-- **Reorg-SubstLifetimes and Reorg-CollapseLifetimes keep `Env.PmbAnchorsHidden`** (in any
    context), under valid lifetimes. -/
theorem Env.PmbAnchorsHidden.substLifetimes {Γ Γ' : BC.LftCtx} {Ω : Env}
    (σ : Lifetime → Lifetime) (h : Env.PmbAnchorsHidden Γ Ω) (hval : Env.AllValidLifetimes Γ Ω) :
    Env.PmbAnchorsHidden Γ' (Ω.substLifetimes σ) := by
  refine Env.PmbAnchorsHidden.of_contentsHidden fun b v hm => ?_
  rw [Env.bindings_substLifetimes'] at hm
  obtain ⟨⟨b₀, v₀⟩, hm₀, he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact (h.contentsHidden hval b₀ v₀ hm₀).substLifetimes σ

/-- `StructAt` along a lifetime substitution. -/
private theorem BC.Ty.StructAt.substLifetimes (σ : Lifetime → Lifetime) {τ u : BC.Ty}
    {R : BC.PathElems} (h : BC.Ty.StructAt τ R u) :
    BC.Ty.StructAt (τ.substLifetimes σ) R (u.substLifetimes σ) := by
  induction h with
  | nil => exact .nil
  | box _ ih =>
      simp only [BC.Ty.substLifetimes]
      exact .box ih
  | tuple hget _ ih =>
      simp only [BC.Ty.substLifetimes]
      exact .tuple (by rw [List.getElem?_map, hget]; rfl) ih
  | cons hget _ ih =>
      simp only [BC.Ty.substLifetimes]
      exact .cons (by rw [List.getElem?_map, hget]; rfl) ih
  | mutBorrow _ ih =>
      simp only [BC.Ty.substLifetimes]
      exact .mutBorrow ih

/-- `StructAt` back along a lifetime substitution. -/
private theorem BC.Ty.StructAt.substLifetimes_inv (σ : Lifetime → Lifetime) {τ' u : BC.Ty}
    {R : BC.PathElems} (h : BC.Ty.StructAt τ' R u) :
    ∀ {τ : BC.Ty}, τ.substLifetimes σ = τ' →
      ∃ u₀, BC.Ty.StructAt τ R u₀ ∧ u₀.substLifetimes σ = u := by
  induction h with
  | nil => exact fun {τ} hτ => ⟨τ, .nil, hτ⟩
  | box _ ih =>
      intro τ hτ
      cases τ with
      | box τ₁ =>
          simp only [BC.Ty.substLifetimes, BC.Ty.box.injEq] at hτ
          obtain ⟨u₀, hu₀, he⟩ := ih hτ
          exact ⟨u₀, .box hu₀, he⟩
      | _ => simp [BC.Ty.substLifetimes] at hτ
  | @tuple τs i τ₁ u P hget _ ih =>
      intro τ hτ
      cases τ with
      | tuple τs₀ =>
          simp only [BC.Ty.substLifetimes, BC.Ty.tuple.injEq] at hτ
          subst hτ
          rw [List.getElem?_map] at hget
          obtain ⟨τ₀, hτ₀, rfl⟩ := Option.map_eq_some_iff.mp hget
          obtain ⟨u₀, hu₀, he⟩ := ih rfl
          exact ⟨u₀, .tuple hτ₀ hu₀, he⟩
      | _ => simp [BC.Ty.substLifetimes] at hτ
  | @cons T n τs υs k υ u P hget _ ih =>
      intro τ hτ
      cases τ with
      | cons T₀ n₀ τs₀ υs₀ =>
          simp only [BC.Ty.substLifetimes, BC.Ty.cons.injEq] at hτ
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hτ
          rw [List.getElem?_map] at hget
          obtain ⟨υ₀, hυ₀, rfl⟩ := Option.map_eq_some_iff.mp hget
          obtain ⟨u₀, hu₀, he⟩ := ih rfl
          exact ⟨u₀, .cons hυ₀ hu₀, he⟩
      | _ => simp [BC.Ty.substLifetimes] at hτ
  | @mutBorrow α τ_p τ_c u P _ ih =>
      intro τ hτ
      cases τ with
      | mutBorrow α₀ τ_p₀ τ_c₀ =>
          simp only [BC.Ty.substLifetimes, BC.Ty.mutBorrow.injEq] at hτ
          obtain ⟨-, -, hc⟩ := hτ
          obtain ⟨u₀, hu₀, he⟩ := ih hc
          exact ⟨u₀, .mutBorrow hu₀, he⟩
      | _ => simp [BC.Ty.substLifetimes] at hτ

/-- A BC mutable borrow with a free (or empty) lifetime back along a lifetime substitution. -/
private theorem BC.Ty.substLifetimes_eq_mutBorrowOpt {σ : Lifetime → Lifetime}
    {u : BC.Ty} {β : Option Lifetime} {P C : BC.Ty}
    (h : u.substLifetimes σ = .mutBorrow β P C) :
    ∃ (β₀ : Option Lifetime) (P₀ C₀ : BC.Ty), u = .mutBorrow β₀ P₀ C₀ ∧ β = β₀.map σ ∧
      P = P₀.substLifetimes σ ∧ C = C₀.substLifetimes σ := by
  cases u with
  | mutBorrow α P₀ C₀ =>
      simp only [BC.Ty.substLifetimes, BC.Ty.mutBorrow.injEq] at h
      obtain ⟨hα, rfl, rfl⟩ := h
      rcases α with _ | (x | b)
      · cases β with
        | none => exact ⟨none, P₀, C₀, rfl, rfl, rfl, rfl⟩
        | some _ => simp at hα
      · cases β with
        | none => simp at hα
        | some y =>
            simp only [Option.map_some, BC.LftVar.rename] at hα
            exact ⟨some x, P₀, C₀, rfl, by simpa using hα.symm, rfl, rfl⟩
      · cases β with
        | none => simp at hα
        | some y => simp [BC.LftVar.rename] at hα
  | _ => simp [BC.Ty.substLifetimes] at h

/-- The coercion of an optional lifetime commutes with a renaming. -/
private theorem BC.LftVar.coe_map_rename (σ : Lifetime → Lifetime) (β : Option Lifetime) :
    (β : Option BC.LftVar).map (BC.LftVar.rename σ) =
      ((β.map σ : Option Lifetime) : Option BC.LftVar) := by
  cases β with
  | none => rfl
  | some b => rfl

/-- A folded value with a header back along a lifetime substitution. -/
private theorem Value.substLifetimes_eq_foldedAdt {σ : Lifetime → Lifetime} {v : Value}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    (h : v.substLifetimes σ = .adt T n false (some (αs, θ₀)) τs vs ηs none φ) :
    ∃ αs₀ θ₀₀ τs₀ vs₀ ηs₀, v = .adt T n false (some (αs₀, θ₀₀)) τs₀ vs₀ ηs₀ none φ ∧
      αs = αs₀.map (Option.map σ) ∧ τs = τs₀.map (BC.Ty.substLifetimes σ) ∧
      vs = vs₀.map (Value.substLifetimes σ) ∧ ηs = ηs₀.map σ := by
  cases v with
  | adt T' n' cons' hdr τs₀ vs₀ ηs₀ ζ₀ φ₀ =>
      simp only [Value.substLifetimes, Value.adt.injEq] at h
      obtain ⟨rfl, rfl, rfl, hh, rfl, rfl, rfl, hζ, rfl⟩ := h
      rcases hdr with _ | ⟨αs₀, θ₀₀⟩
      · simp at hh
      · rcases ζ₀ with _ | ζ₀
        · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hh
          obtain ⟨rfl, rfl⟩ := hh
          exact ⟨αs₀, θ₀₀, τs₀, vs₀, ηs₀, rfl, rfl, rfl, rfl, rfl⟩
        · simp at hζ
  | bot o τ =>
      cases o with
      | none => simp [Value.substLifetimes] at h
      | some u => simp [Value.substLifetimes] at h
  | _ => simp [Value.substLifetimes] at h

/-- The instantiated field types of a substituted fold are the substituted ones. -/
private theorem BC.TypeDecl.fieldTypes_substLifetimes_eta {T_d : BC.TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {ηs : List Lifetime}
    (σ : Lifetime → Lifetime) :
    T_d.fieldTypesExists n (αs.map (Option.map σ)) (τs.map (BC.Ty.substLifetimes σ))
        ((ηs.map σ).map some) =
      (T_d.fieldTypesExists n αs τs (ηs.map some)).map (BC.Ty.substLifetimes σ) := by
  have h := BC.TypeDecl.fieldTypesExists_substLifetimes (T_d := T_d) (n := n) (αs := αs)
    (τs := τs) (γs := ηs.map some) (σ := σ) rfl
  rwa [List.map_map, show (Option.map σ ∘ some) = (some ∘ σ) from rfl, ← List.map_map] at h

/-- `VisibleInBinding` along a lifetime substitution. -/
private theorem Env.visibleInBinding_substLifetimes (σ : Lifetime → Lifetime) (Ω : Env)
    (π : Path) : (Ω.substLifetimes σ).VisibleInBinding π ↔ Ω.VisibleInBinding π := by
  unfold Env.VisibleInBinding
  rw [Env.bindings_substLifetimes', List.getElem?_map]
  constructor
  · rintro ⟨b, v', hv', hvis⟩
    obtain ⟨⟨b₀, v⟩, hv, he⟩ := Option.map_eq_some_iff.mp hv'
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨b₀, v, hv, (Value.visibleAlong_substLifetimes σ v _).mp hvis⟩
  · rintro ⟨b, v, hv, hvis⟩
    exact ⟨b, v.substLifetimes σ, by rw [hv]; rfl,
      (Value.visibleAlong_substLifetimes σ v _).mpr hvis⟩

/-- `VisibleUpToFoldedInBinding` along a lifetime substitution. -/
private theorem Env.visibleUpToFoldedInBinding_substLifetimes (σ : Lifetime → Lifetime)
    (Ω : Env) (π : Path) :
    (Ω.substLifetimes σ).VisibleUpToFoldedInBinding π ↔ Ω.VisibleUpToFoldedInBinding π := by
  unfold Env.VisibleUpToFoldedInBinding
  rw [Env.bindings_substLifetimes', List.getElem?_map]
  constructor
  · rintro ⟨b, v', hv', hvis⟩
    obtain ⟨⟨b₀, v⟩, hv, he⟩ := Option.map_eq_some_iff.mp hv'
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨b₀, v, hv, (Value.visibleAlongUpToFolded_substLifetimes σ v _).mp hvis⟩
  · rintro ⟨b, v, hv, hvis⟩
    exact ⟨b, v.substLifetimes σ, by rw [hv]; rfl,
      (Value.visibleAlongUpToFolded_substLifetimes σ v _).mpr hvis⟩

/-- **BC headers along a lifetime substitution** (`reports/bc3-w2-ki-reorg.md`, formerly residue
    R-HDR-SUBST). The BC headers of `Ω.substLifetimes σ` are the `σ`-images of those of `Ω`, at the
    same positions: the substitution keeps the shape of the values, commutes with the BC view
    (`Value.toBC_substLifetimes`), with the instantiated field types of a fold
    (`BC.TypeDecl.fieldTypes_substLifetimes`, `η⃗` being substituted too) and with `StructAt`. -/
private theorem Env.BCHeaderAt.substLifetimes_iff' {D : BC.DeclCtx} (σ : Lifetime → Lifetime)
    {Ω : Env} {π : Path} :
    (∀ {β : Option Lifetime} {P C : BC.Ty}, (Ω.substLifetimes σ).BCHeaderAt D π β P C →
      ∃ β₀ P₀ C₀, Ω.BCHeaderAt D π β₀ P₀ C₀ ∧ β = β₀.map σ ∧ P = P₀.substLifetimes σ ∧
        C = C₀.substLifetimes σ) ∧
    (∀ {β : Option Lifetime} {P C : BC.Ty}, Ω.BCHeaderAt D π β P C →
      (Ω.substLifetimes σ).BCHeaderAt D π (β.map σ) (P.substLifetimes σ)
        (C.substLifetimes σ)) := by
  constructor
  · intro β P C h
    cases h with
    | visible hvis hr he =>
        obtain ⟨v₀, hr₀, rfl⟩ := EnvRead.substLifetimes_inv σ hr
        rw [Value.toBC_substLifetimes] at he
        obtain ⟨β₀, P₀, C₀, he₀, rfl, rfl, rfl⟩ := BC.Ty.substLifetimes_eq_mutBorrowOpt he
        exact ⟨β₀, P₀, C₀, .visible ((Env.visibleInBinding_substLifetimes σ Ω π).mp hvis) hr₀ he₀,
          rfl, rfl, rfl⟩
    | folded hpos hprojs hvf hrf hk hvR hT hτf hst =>
        obtain ⟨u₀, hr₀, hu₀⟩ := EnvRead.substLifetimes_inv σ hrf
        obtain ⟨αs₀, θ₀₀, τs₀, vs₀, ηs₀, rfl, rfl, rfl, rfl, rfl⟩ :=
          Value.substLifetimes_eq_foldedAdt hu₀
        rw [List.getElem?_map] at hk
        obtain ⟨v₀, hk₀, rfl⟩ := Option.map_eq_some_iff.mp hk
        rw [BC.TypeDecl.fieldTypes_substLifetimes_eta, List.getElem?_map] at hτf
        obtain ⟨τf₀, hτf₀, rfl⟩ := Option.map_eq_some_iff.mp hτf
        obtain ⟨u, hst₀, hu⟩ := BC.Ty.StructAt.substLifetimes_inv σ hst rfl
        obtain ⟨β₀, P₀, C₀, rfl, rfl, rfl, rfl⟩ := BC.Ty.substLifetimes_eq_mutBorrowOpt hu
        exact ⟨β₀, P₀, C₀, .folded hpos hprojs
          ((Env.visibleUpToFoldedInBinding_substLifetimes σ Ω _).mp hvf) hr₀ hk₀
          ((Value.visibleAlong_substLifetimes σ v₀ _).mp hvR) hT hτf₀ hst₀, rfl, rfl, rfl⟩
  · intro β P C h
    cases h with
    | visible hvis hr he =>
        refine .visible ((Env.visibleInBinding_substLifetimes σ Ω π).mpr hvis)
          (EnvRead.substLifetimes σ hr) ?_
        rw [Value.toBC_substLifetimes, he]
        simp [BC.Ty.substLifetimes]
    | @folded π_f k R T n αs θ₀ τs vs ηs φ v T_d τf hpos hprojs hvf hrf hk hvR hT hτf hst =>
        have hrf' := EnvRead.substLifetimes σ hrf
        simp only [Value.substLifetimes, Option.map_some, Option.map_none] at hrf'
        have hst' := BC.Ty.StructAt.substLifetimes σ hst
        simp only [BC.Ty.substLifetimes, BC.LftVar.coe_map_rename] at hst'
        refine .folded hpos hprojs ((Env.visibleUpToFoldedInBinding_substLifetimes σ Ω _).mpr hvf)
          hrf' (v := v.substLifetimes σ) (by rw [List.getElem?_map, hk]; rfl)
          ((Value.visibleAlong_substLifetimes σ v _).mpr hvR) hT
          (τf := τf.substLifetimes σ) ?_ hst'
        rw [BC.TypeDecl.fieldTypes_substLifetimes_eta, List.getElem?_map, hτf]
        rfl


/-- (C1′) of a direct child across a lifetime substitution. -/
private theorem Value.anchChildOk_substLifetimes_m151D {σ : Lifetime → Lifetime}
    {G G' : Finset Lifetime} (hG : ∀ a ∈ G, σ a ∈ G') :
    ∀ {c : Value}, c.AnchChildOk_m148I (· ∈ G) →
      (c.substLifetimes σ).AnchChildOk_m148I (· ∈ G')
  | .mutLoan _ _ α₀ _ _ _, h => by
      simp only [Value.substLifetimes, Value.AnchChildOk_m148I] at h ⊢
      exact hG α₀ h
  | .virtualMutLoan α₀ _ _ _ _, h => by
      simp only [Value.substLifetimes, Value.AnchChildOk_m148I] at h ⊢
      exact hG α₀ h
  | .resLoan _ _ α₀ _ _ _ _ _ _ _ _, h => by
      simp only [Value.substLifetimes, Value.AnchChildOk_m148I] at h ⊢
      exact hG α₀ h
  | .cyclicResLoan _ _ _ β₀ _ _ _ _, h => by
      simp only [Value.substLifetimes, Value.AnchChildOk_m148I] at h ⊢
      exact hG β₀ h
  | .cyclicMutLoan .., h => h.elim
  | .deadMutBorrow _ _ _ _ _ none, _ | .deadMutBorrow _ _ _ _ _ (some _), _
  | .deadShrBorrow _ _ _ none, _ | .deadShrBorrow _ _ _ (some _), _
  | .bot none _, _ | .bot (some _) _, _ => by
      simp [Value.substLifetimes, Value.AnchChildOk_m148I]
  | .lit .., _ | .var .., _ | .tuple .., _ | .mutBorrow .., _ | .cyclicMutBorrow .., _
  | .pinnedMutBorrow .., _ | .fakeMutLoan .., _ | .shrLoan .., _ | .shrBorrow .., _
  | .resBorrow .., _ | .activatedResBorrow .., _ | .cyclicResBorrow .., _
  | .activatedResLoan .., _ | .box .., _ | .adt .., _ | .variants .., _ | .fnPtr .., _
  | .ifThenElse .., _ => by
      simp [Value.substLifetimes, Value.AnchChildOk_m148I]

/-- **`outer_anchor` (per-root stored form) across a lifetime substitution** (round m151D): the
    configurations of `v.substLifetimes σ` are the images of those of `v`. -/
private theorem Value.AnchStored_m151D.substLifetimes_m151D {σ : Lifetime → Lifetime}
    {G G' : Finset Lifetime} {v : Value} (h : v.AnchStored_m151D G)
    (hG : ∀ a ∈ G, σ a ∈ G') : (v.substLifetimes σ).AnchStored_m151D G' := by
  refine ⟨?_, ?_⟩
  · intro Q a τ_p₁ τ_c₁ β τ_f c hvis hr
    obtain ⟨w₀, hr₀, hw⟩ := Read.substLifetimes_inv σ Q hr
    obtain ⟨a', τ_p', τ_c', β', τ_f', c₀, rfl, hc⟩ := Value.substLifetimes_eq_activatedResLoan hw
    subst hc
    exact Value.anchChildOk_substLifetimes_m151D hG
      (h.child Q a' τ_p' τ_c' β' τ_f' c₀ ((Value.visibleAlong_substLifetimes σ v Q).mp hvis) hr₀)
  · intro Q a τ_p₁ τ_c₁ β τ_f γ v' R ℓ α₀ α τ_p_0 τ_p w hvis hrK hR hrM
    obtain ⟨w₀, hr₀, hw⟩ := Read.substLifetimes_inv σ Q hrK
    obtain ⟨a', τ_p', τ_c', β', τ_f', c₀, rfl, hc⟩ := Value.substLifetimes_eq_activatedResLoan hw
    obtain ⟨γ', u₀, rfl, hu⟩ := Value.substLifetimes_eq_fakeMutLoan hc
    subst hu
    obtain ⟨n₀, hn₀, hn⟩ := Read.substLifetimes_inv σ R hrM
    obtain ⟨α₀', α', p0, p, w', rfl, rfl, -, -, -, -⟩ := Value.substLifetimes_eq_mutBorrow hn
    have hR₀ : u₀.StructAlong R :=
      Value.StructAlong.of_sim_m637 (fun a b => a = b.substLifetimes σ)
        (fun a b e c hab hc => by
          subst hab
          rw [Value.visibleChildAt_substLifetimes] at hc
          obtain ⟨d, hd, hde⟩ := Option.map_eq_some_iff.mp hc
          exact ⟨d, hd, hde.symm⟩)
        (fun a b hab hb => by
          subst hab
          exact (Value.isVariantsNode_substLifetimes_m637 σ b).mpr hb)
        rfl hR
    exact hG _ (h.mb Q a' τ_p' τ_c' β' τ_f' γ' u₀ R ℓ α₀' α' p0 p w'
      ((Value.visibleAlong_substLifetimes σ v Q).mp hvis) hr₀ hR₀ hn₀)

mutual
/-- The peel commutes with a lifetime substitution (round m160A). -/
theorem Value.peelW_substLifetimes_m160A (σ : Lifetime → Lifetime) :
    ∀ v : Value, (v.substLifetimes σ).peelW_m155I = v.peelW_m155I.substLifetimes σ
  | .lit .. | .fnPtr .. | .resBorrow .. | .cyclicResBorrow .. | .mutLoan .. | .shrBorrow ..
  | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan .. | .deadShrBorrow _ _ _ none
  | .bot none _ => by
      simp only [Value.substLifetimes, Value.peelW_m155I]
  | .var _ c | .cyclicMutBorrow _ _ _ _ _ _ _ c | .pinnedMutBorrow _ _ _ _ _ _ c
  | .cyclicResLoan _ _ _ _ _ _ _ c | .mutBorrow _ _ _ _ _ c | .virtualMutLoan _ _ c _ _
  | .fakeMutLoan _ c | .shrLoan _ _ _ c | .ifThenElse _ _ c _ _ | .resLoan _ _ _ _ _ c _ _ _ _ _
  | .activatedResLoan _ _ _ _ _ c | .activatedResBorrow _ _ _ _ c | .box c | .bot (some c) _
  | .deadMutBorrow _ _ _ _ _ (some c) | .deadShrBorrow _ _ _ (some c) => by
      simp only [Value.substLifetimes, Value.peelW_m155I, Value.peelW_substLifetimes_m160A σ c]
  | .tuple vs | .adt _ _ _ _ _ vs _ _ _ => by
      simp only [Value.substLifetimes, Value.peelW_m155I, Values.peelW_map_substLifetimes_m160A σ vs]
  | .variants _ _ _ vs _ => by
      rw [Value.substLifetimes_variants]
      simp only [Value.peelW_m155I, Values.peelW_map_substLifetimes_m160A σ vs]
      rw [Value.substLifetimes_variants]

theorem Values.peelW_map_substLifetimes_m160A (σ : Lifetime → Lifetime) :
    ∀ vs : List Value,
      Values.peelW_m155I (vs.map (Value.substLifetimes σ)) =
        (Values.peelW_m155I vs).map (Value.substLifetimes σ)
  | [] => rfl
  | v :: vs => by
      simp only [List.map_cons, Values.peelW_m155I, Value.peelW_substLifetimes_m160A σ v,
        Values.peelW_map_substLifetimes_m160A σ vs]
end

/-- **The peeled per-root form across a lifetime substitution** (round m160A). -/
theorem Value.AnchStoredP_m155I.substLifetimes_m160A {σ : Lifetime → Lifetime}
    {G G' : Finset Lifetime} {v : Value} (h : v.AnchStoredP_m155I G)
    (hG : ∀ a ∈ G, σ a ∈ G') : (v.substLifetimes σ).AnchStoredP_m155I G' := by
  unfold Value.AnchStoredP_m155I at h ⊢
  rw [Value.peelW_substLifetimes_m160A]
  exact h.substLifetimes_m151D hG

/-- **`reach` pulls back along a lifetime substitution separating the hidden lifetimes**, from
    sources whose anchoring preimages are sources (`hZ`). -/
private theorem Env.reach_substLifetimes_back {σ : Lifetime → Lifetime} {Z Z' : Finset Lifetime}
    {Ω : Env} (hsep : LftSubstSep σ Ω.hidden) (hZ : ∀ p ∈ Ω.anchors, σ p.1 ∈ Z' → p.1 ∈ Z)
    {y : Lifetime} (hy : y ∈ Ω.hidden) (h : σ y ∈ (Ω.substLifetimes σ).reach Z') :
    y ∈ Ω.reach Z := by
  obtain ⟨-, ha⟩ := Env.hidden_anchors_substLifetimes σ Ω
  obtain ⟨s, hs, ht⟩ := Env.mem_reach.mp h
  have key : ∀ t, Relation.TransGen (Env.AnchorStep (Ω.substLifetimes σ)) s t →
      ∃ ζ y', ζ ∈ Z ∧ σ y' = t ∧ Relation.TransGen (Env.AnchorStep Ω) ζ y' := by
    intro t ht
    induction ht with
    | single hst =>
        have hm := Env.anchorStep_iff.mp hst
        rw [ha, List.mem_map] at hm
        obtain ⟨⟨ζ, η⟩, hp, he⟩ := hm
        simp only [Prod.map, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨ζ, η, hZ _ hp hs, rfl, .single (Env.anchorStep_iff.mpr hp)⟩
    | tail _ hst ih =>
        obtain ⟨ζ, y', hζ, rfl, hr⟩ := ih
        have hm := Env.anchorStep_iff.mp hst
        rw [ha, List.mem_map] at hm
        obtain ⟨⟨ζ', η⟩, hp, he⟩ := hm
        simp only [Prod.map, Prod.mk.injEq] at he
        obtain ⟨he₁, rfl⟩ := he
        have hy' : y' ∈ Ω.hidden := Env.Reaches.mem_hidden (P := fun _ => True) ⟨ζ, trivial, hr⟩
        obtain rfl := hsep y' hy' ζ' he₁
        exact ⟨ζ, η, hζ, rfl, hr.tail (Env.anchorStep_iff.mpr hp)⟩
  obtain ⟨ζ, y', hζ, he, hr⟩ := key _ ht
  obtain rfl := hsep y hy y' he
  exact Env.mem_reach.mpr ⟨ζ, hζ, hr⟩

/-- Proof-only (round m258B): **the exposure pulls back across a lifetime substitution**, as a
    closed statement. It is a theorem (`Env.exposedSubstBack_m258B`,
    `Call/Frame/MembersSubst258.lean`, from `Value.ExposedMB.of_substLifetimes_m23`), proved
    above this file in the import graph: the substitution steps take it as a hypothesis. -/
def Env.ExposedSubstBack_m258B (D : BC.DeclCtx) : Prop :=
  ∀ (σ : Lifetime → Lifetime) (v : Value) (S : PathElems),
    (v.substLifetimes σ).ExposedMB D S → v.ExposedMB D S

/-- **The member fact across a lifetime substitution** (round m258B; possibly collapsing, the
    hidden lifetimes separated). A member lifetime of the target pulls back to one of the source:
    live by the tight image (every preimage of a live image is live), protected by
    `Env.reach_substLifetimes_back` (a protected image is hidden, so its preimage is the hidden
    lifetime itself), not frozen and not frozen-reached since both map forward. The exposure pulls
    back by `hxb`. -/
theorem Env.MembersUnexposed_m210C.substLifetimes_m258B {Γ : BC.LftCtx} {Ω : Env}
    (σ : Lifetime → Lifetime) [hc : LftSubstCompat σ Γ]
    (hsepH : LftSubstSep σ Ω.hidden) (hxb : Env.ExposedSubstBack_m258B D)
    (h : Env.MembersUnexposed_m210C D Γ Ω) :
    Env.MembersUnexposed_m210C D (BC.LftCtx.substLifetimesTight σ Γ) (Ω.substLifetimes σ) := by
  have hfz : ∀ α ∈ Γ.frozen, σ α ∈ (BC.LftCtx.substLifetimesTight σ Γ).frozen := fun α hα =>
    Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem σ hα,
      BC.LftLive.substLifetimesTight hc (Γ.frozenLive hα)⟩
  have hback : ∀ a, σ a ∈ Env.memLfts_m210C (BC.LftCtx.substLifetimesTight σ Γ)
      (Ω.substLifetimes σ) → a ∈ Env.memLfts_m210C Γ Ω := by
    intro a ha
    obtain ⟨hlp, hnf⟩ := Finset.mem_sdiff.mp ha
    refine Finset.mem_sdiff.mpr ⟨?_, fun hm => hnf ?_⟩
    · rcases Finset.mem_union.mp hlp with hl | hp
      · exact Finset.mem_union_left _ (((BC.LftCtx.mem_substSet _ _ _).mp hl).2 a rfl)
      · have hh : σ a ∈ (Ω.substLifetimes σ).hidden :=
          List.mem_toFinset.mp (Env.reach_subset_hidden _ _ hp)
        have ha' : a ∈ Ω.hidden := by
          rw [Env.hidden_substLifetimes, List.mem_map] at hh
          obtain ⟨η, hη, he⟩ := hh
          rw [hsepH η hη a he.symm]
          exact hη
        exact Finset.mem_union_right _ (Env.reach_substLifetimes_back hsepH
          (fun p _ hl => ((BC.LftCtx.mem_substSet _ _ _).mp hl).2 p.1 rfl) ha' hp)
    · rcases Finset.mem_union.mp hm with hf | hf
      · exact Finset.mem_union_left _ (hfz a hf)
      · exact Finset.mem_union_right _ (Env.frz_substLifetimes_of hfz hf)
  intro k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr hx
  cases k with
  | succ k =>
      rcases htr with ⟨h₀, -⟩ | ⟨a, -, h₁, -⟩
      · simp [Env.famAt0_m210C] at h₀
      · simp [Env.famAt0_m210C] at h₁
  | zero =>
      have ho₀ : Ω.OutsideCurFrame π := (Env.outsideCurFrame_substLifetimes σ Ω π).mp ho
      change (Ω.substLifetimes σ).bindings[π.pos]? = _ at hb
      rw [Env.bindings_substLifetimes', List.getElem?_map] at hb
      obtain ⟨⟨b, v⟩, hv, he⟩ := Option.map_eq_some_iff.mp hb
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨w₀, hr₀, hw₀⟩ := Read.substLifetimes_inv σ π.projs hr
      obtain ⟨α₀', α', p0, p, w', rfl, rfl, hαe, rfl, rfl, rfl⟩ :=
        Value.substLifetimes_eq_mutBorrow hw₀
      refine h 0 π x v ℓ α₀' α' p0 p w' ho₀ hv hr₀ ?_ (hxb σ v π.projs hx)
      rcases htr with ⟨h₀, -⟩ | ⟨a, ha, h₁, -⟩
      · exact .inl ⟨by simpa [Env.famAt0_m210C] using hback α₀' (by
          simpa [Env.famAt0_m210C] using h₀), by simp⟩
      · subst ha
        cases α' with
        | none => simp at hαe
        | some a' =>
            simp only [Option.map_some, Option.some.injEq] at hαe
            subst hαe
            exact .inr ⟨a', rfl, by simpa [Env.famAt0_m210C] using hback a' (by
              simpa [Env.famAt0_m210C] using h₁), by simp⟩

private theorem Env.SimInvariant.substLifetimes_of_hidden {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime)
    (hcompat : LftSubstCompat σ Γ)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hH : (∃ hc : LftSubstCompat σ (Γ.extend Ω.hidden []),
      @BC.LftCtx.substLifetimesTight σ (Γ.extend Ω.hidden []) hc =
        (BC.LftCtx.substLifetimesTight σ Γ).extend (Ω.substLifetimes σ).hidden []) ∧
      (Env.HiddenWf Γ Ω →
        Env.HiddenWf (BC.LftCtx.substLifetimesTight σ Γ) (Ω.substLifetimes σ)))
    (hW : Env.HctxSubst σ Γ Ω)
    (hsepH : LftSubstSep σ Ω.hidden)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hxb : Env.ExposedSubstBack_m258B D)
    (hp3f : Env.CoreSimInvariant D Δ (BC.LftCtx.substLifetimes σ Γ) [] (Ω.substLifetimes σ) →
      Env.LoansLandedOuter D (BC.LftCtx.substLifetimes σ Γ)
        (Env.consAnonList [] (Ω.substLifetimes σ)))
    (hplf : Env.CoreSimInvariant D Δ (BC.LftCtx.substLifetimes σ Γ) [] (Ω.substLifetimes σ) →
      Env.PromiseLandedOuter D (BC.LftCtx.substLifetimes σ Γ)
        (Env.consAnonList [] (Ω.substLifetimes σ)))
    /- round m354A: `outer_nf_syn` of the image (the caller's, from the node map,
       `Env.SimInvariant.outerNFSynSubst_m354A`) -/
    (hnff : Env.CoreSimInvariant D Δ (BC.LftCtx.substLifetimes σ Γ) [] (Ω.substLifetimes σ) →
      Env.OuterNFSyn_m349I (BC.LftCtx.substLifetimes σ Γ)
        (Env.consAnonList [] (Ω.substLifetimes σ)))
    /- round m367B: `outer_mb_syn` of the image (the caller's) -/
    (hmbf : Env.CoreSimInvariant D Δ (BC.LftCtx.substLifetimes σ Γ) [] (Ω.substLifetimes σ) →
      Env.OuterMbSyn_m353I (BC.LftCtx.substLifetimes σ Γ)
        (Env.consAnonList [] (Ω.substLifetimes σ))) :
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
  have hsel :
      Env.OuterFrozen (BC.LftCtx.substLifetimesTight σ Γ) (Ω.substLifetimes σ) ∧
      (Ω.substLifetimes σ).HiddenPinned (BC.LftCtx.substLifetimesTight σ Γ) ∧
      Env.PinnedLinks D Δ (BC.LftCtx.substLifetimesTight σ Γ) (Ω.substLifetimes σ) ∧
      Env.FrozenKillStepsV1 D Δ (BC.LftCtx.substLifetimesTight σ Γ) (Ω.substLifetimes σ) := by
    obtain ⟨hcW, hleW, -, -⟩ := hW
    have hfz : ∀ α ∈ Γ.frozen, σ α ∈ (BC.LftCtx.substLifetimesTight σ Γ).frozen :=
      fun α hα => hlive α hα
    have hl : ∀ α ∈ Γ.live, σ α ∈ (BC.LftCtx.substLifetimesTight σ Γ).live := fun α hα =>
      (BC.LftCtx.mem_substSet _ _ _).mpr ⟨⟨α, hα, rfl⟩, fun γ hγ => hcompat.live γ α hγ hα⟩
    have hpre : ∀ {y : Lifetime}, σ y ∈ (Ω.substLifetimes σ).hidden → y ∈ Ω.hidden := by
      intro y hy
      rw [Env.hidden_substLifetimes, List.mem_map] at hy
      obtain ⟨η, hη, he⟩ := hy
      rw [hsepH η hη y he.symm]
      exact hη
    have hty : ∀ {Γ₀ : BC.LftCtx} [LftSubstCompat σ Γ₀] {v : Value} {τ : BC.Ty},
        HasType D Δ Γ₀ ∅ v τ →
        HasType D Δ (BC.LftCtx.substLifetimesTight σ Γ₀) ∅ (v.substLifetimes σ)
          (τ.substLifetimes σ) := by
      intro Γ₀ _ v τ ht
      simpa using HasType.substLifetimes σ ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x v' hm
      rw [Env.outFrames_bindings_substLifetimes] at hm
      obtain ⟨⟨b, v⟩, hv, he⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have h0 := hinv.core.outerFrozen x v hv
      have hfz' : ∀ y, y ∈ (Env.hctx Γ (Env.consAnonList [] Ω)).frozen →
          σ y ∈ (Env.hctx (BC.LftCtx.substLifetimesTight σ Γ) (Ω.substLifetimes σ)).frozen := by
        intro y hy
        rcases Finset.mem_union.mp hy with hy | hy
        · exact Finset.mem_union_left _ (hfz y hy)
        · exact Finset.mem_union_right _ (Env.frz_substLifetimes_of hfz hy)
      rw [ToBC.substLifetimes σ rfl, Value.initLfts_substLifetimes]
      intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · obtain ⟨y, hy, rfl⟩ := BC.Ty.mem_lifetimes_substLifetimes _ ha
        exact hfz' y (h0 (Finset.mem_union_left _ hy))
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
        exact hfz' y (h0 (Finset.mem_union_right _ hy))
    · intro x v' hm a ha
      rw [Env.bindings_substLifetimes] at hm
      obtain ⟨⟨b, v⟩, hv, he⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨haH, haI⟩ := Finset.mem_inter.mp ha
      rw [Value.initLfts_substLifetimes] at haI
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp haI
      exact Env.prot_substLifetimes_of hl (hinv.hiddenPinned x v hv
        (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (hpre (List.mem_toFinset.mp haH)), hy⟩))
    · intro π_b ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hr
      obtain ⟨v₀, hr₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
      cases v₀ with
      | pinnedMutBorrow ℓ' α₀' β' p0 p c w =>
          simp only [Value.substLifetimes, Value.pinnedMutBorrow.injEq] at hv
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv
          obtain ⟨π_l, vis, α_l, τ_f, τs, hl, hs, ht⟩ :=
            hinv.pinnedLinks π_b ℓ' α₀' β' p0 p c w hr₀
          have hl' := EnvRead.substLifetimes σ hl
          simp only [Value.substLifetimes] at hl'
          refine ⟨π_l, vis, σ α_l, τ_f.substLifetimes σ, τs.map (BC.Ty.substLifetimes σ),
            hl', ?_, ?_⟩
          · simpa using (BC.Subtype.substLifetimes (hcompat := hcW) σ hs).mono hleW
          · exact (hty (Γ₀ := Env.hctx Γ Ω) ht).mono hleW
      | bot o τ =>
          cases o with
          | none => simp [Value.substLifetimes] at hv
          | some => simp [Value.substLifetimes] at hv
      | deadMutBorrow _ _ _ _ _ o =>
          cases o with
          | none => simp at hv
          | some => simp at hv
      | deadShrBorrow _ _ _ o =>
          cases o with
          | none => simp at hv
          | some => simp at hv
      | _ => simp [Value.substLifetimes] at hv
    · rintro π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hcond, hfold⟩
      obtain ⟨v₀, hr₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
      obtain ⟨α₀', α', p0, p, w', rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
        Value.substLifetimes_eq_mutBorrow hv
      have hfold₀ : ¬ Ω.InsideFoldedHidingChain π_b α₀' := by
        refine fun hi => hfold ?_
        · obtain ⟨ρ, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hP, hrQ, hη⟩ := hi
          have hrQ' := EnvRead.substLifetimes σ hrQ
          simp only [Value.substLifetimes] at hrQ'
          exact ⟨ρ, e, S, T, n, _, _, _, ηs.map σ, _, φ, hpos, hP, hrQ',
            hη.imp List.mem_map_of_mem fun ⟨η, hm, hc⟩ =>
              ⟨σ η, List.mem_map_of_mem hm, Env.chain_substLifetimes_of hc⟩⟩
      have hcond₀ : α₀' ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨
          (Ω.OutsideCurFrame π_b ∧ α₀' ∉ Γ.frozen ∪ Ω.hidden.toFinset) := by
        rcases hcond with hh | ⟨ho, hf⟩
        · obtain ⟨hh, hnp⟩ := Finset.mem_sdiff.mp hh
          exact Or.inl (Finset.mem_sdiff.mpr
            ⟨List.mem_toFinset.mpr (hpre (List.mem_toFinset.mp hh)),
              fun hp => hnp (Env.prot_substLifetimes_of hl hp)⟩)
        · refine Or.inr ⟨(Env.outsideCurFrame_substLifetimes σ Ω π_b).mp ho, fun hm => hf ?_⟩
          rcases Finset.mem_union.mp hm with hm | hm
          · exact Finset.mem_union_left _ (hfz _ hm)
          · refine Finset.mem_union_right _ (List.mem_toFinset.mpr ?_)
            rw [Env.hidden_substLifetimes]
            exact List.mem_map_of_mem (List.mem_toFinset.mp hm)
      obtain ⟨hn, hs⟩ := hinv.frozenKillSteps.1 π_b ℓ α₀' α' p0 p w'
        ⟨hr₀, fun hvis => hnv ((Env.visiblePath_substLifetimes σ Ω π_b).mpr hvis), hcond₀,
          hfold₀⟩
      have hnh : (Ω.substLifetimes σ).InsideFoldedNotHiding π_b (σ α₀') →
          Ω.InsideFoldedNotHiding π_b α₀' := by
        rintro ⟨ρ, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hvf, hrQ, hη, hυ, hvυ⟩
        obtain ⟨x, hx, hxe⟩ := EnvRead.substLifetimes_inv σ hrQ
        have hxe' := hxe
        obtain ⟨αs?', τs', ws₀, ηs₀, ζ₀, rfl, hws⟩ := Value.substLifetimes_eq_adt hxe
        simp only [Value.substLifetimes, Value.adt.injEq] at hxe'
        obtain ⟨-, -, -, -, -, -, hηe, -, -⟩ := hxe'
        subst hws
        rw [List.getElem?_map] at hυ
        obtain ⟨υ₀, hυ₀, rfl⟩ := Option.map_eq_some_iff.mp hυ
        refine ⟨ρ, k, S, T, n, αs?', τs', ws₀, ηs₀, ζ₀, φ, υ₀, hpos, hQ,
          (Env.visiblePathUpToFolded_substLifetimes σ Ω ρ).mp hvf, hx, fun hm => hη ?_,
          hυ₀, (Value.visibleAlong_substLifetimes σ υ₀ S).mp hvυ⟩
        rw [← hηe]
        exact List.mem_map_of_mem hm
      refine ⟨fun hα => ?_, fun hα => ?_⟩
      · have hα' : α' = none ∨ Ω.InsideFoldedNotHiding π_b α₀' := by
          refine hα.imp (fun h0 => ?_) hnh
          cases α' with
          | none => rfl
          | some a => simp at h0
        exact (hty (Γ₀ := Env.hctx Γ Ω) (hn hα')).mono hleW
      · have hα' : α' ≠ none := by
          intro h0
          subst h0
          exact hα rfl
        have h' := hty (Γ₀ := (Env.hctx Γ Ω).killOpt (some α₀')) (hs hα')
        rw [BC.LftCtx.substLifetimesTight_kill σ] at h'
        simpa using h'.mono (hleW.kill _)
  have hfks2 : Env.FrozenKillStepsHeld2 D Δ (BC.LftCtx.substLifetimesTight σ Γ) 0
      (Ω.substLifetimes σ) := by
    obtain ⟨hcW, hleW, -, -⟩ := hW
    have hfz : ∀ α ∈ Γ.frozen, σ α ∈ (BC.LftCtx.substLifetimesTight σ Γ).frozen :=
      fun α hα => hlive α hα
    have hl : ∀ α ∈ Γ.live, σ α ∈ (BC.LftCtx.substLifetimesTight σ Γ).live := fun α hα =>
      (BC.LftCtx.mem_substSet _ _ _).mpr ⟨⟨α, hα, rfl⟩, fun γ hγ => hcompat.live γ α hγ hα⟩
    have hpre : ∀ {y : Lifetime}, σ y ∈ (Ω.substLifetimes σ).hidden → y ∈ Ω.hidden := by
      intro y hy
      rw [Env.hidden_substLifetimes, List.mem_map] at hy
      obtain ⟨η, hη, he⟩ := hy
      rw [hsepH η hη y he.symm]
      exact hη
    have hpost : ∀ {y : Lifetime}, y ∈ Ω.hidden → σ y ∈ (Ω.substLifetimes σ).hidden := by
      intro y hy
      rw [Env.hidden_substLifetimes]
      exact List.mem_map_of_mem hy
    have hty : ∀ {Γ₀ : BC.LftCtx} [LftSubstCompat σ Γ₀] {v : Value} {τ : BC.Ty},
        HasType D Δ Γ₀ ∅ v τ →
        HasType D Δ (BC.LftCtx.substLifetimesTight σ Γ₀) ∅ (v.substLifetimes σ)
          (τ.substLifetimes σ) := by
      intro Γ₀ _ v τ ht
      simpa using HasType.substLifetimes σ ht
    have H : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω := hinv.fks2
    refine .of_parts (fun π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hcond hfold => ?_)
      (fun π_b ℓ α₀ a τ_p_0 τ_p w ⟨hr, hnv, ho, hh, hαh, hfr⟩ => ?_)
    · obtain ⟨v₀, hr₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
      obtain ⟨α₀', α', p0, p, w', rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
        Value.substLifetimes_eq_mutBorrow hv
      have hfold₀ : ¬ Ω.InsideFoldedHidingChain π_b α₀' := by
        refine fun hi => hfold ?_
        · obtain ⟨ρ, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hP, hrQ, hη⟩ := hi
          have hrQ' := EnvRead.substLifetimes σ hrQ
          simp only [Value.substLifetimes] at hrQ'
          exact ⟨ρ, e, S, T, n, _, _, _, ηs.map σ, _, φ, hpos, hP, hrQ',
            hη.imp List.mem_map_of_mem fun ⟨η, hm, hc⟩ =>
              ⟨σ η, List.mem_map_of_mem hm, Env.chain_substLifetimes_of hc⟩⟩
      have hcond₀ : Env.FksSubject Γ Ω π_b α₀' := by
        rcases hcond with hh | ⟨ho, hf⟩
        · obtain ⟨hh, hnp⟩ := Finset.mem_sdiff.mp hh
          exact Or.inl (Finset.mem_sdiff.mpr
            ⟨List.mem_toFinset.mpr (hpre (List.mem_toFinset.mp hh)),
              fun hp => hnp (Env.prot_substLifetimes_of hl hp)⟩)
        · refine Or.inr ⟨(Env.outsideCurFrame_substLifetimes σ Ω π_b).mp ho, fun hm => hf ?_⟩
          rcases Finset.mem_union.mp hm with hm | hm
          · exact Finset.mem_union_left _ (hfz _ hm)
          · exact Finset.mem_union_right _
              (List.mem_toFinset.mpr (hpost (List.mem_toFinset.mp hm)))
      obtain ⟨hn, hs⟩ := H.main π_b ℓ α₀' α' p0 p w' hr₀
        (fun hvis => hnv ((Env.visiblePath_substLifetimes σ Ω π_b).mpr hvis)) hcond₀ hfold₀
      have hnh : (Ω.substLifetimes σ).InsideFoldedNotHiding π_b (σ α₀') →
          Ω.InsideFoldedNotHiding π_b α₀' := by
        rintro ⟨ρ, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hvf, hrQ, hη, hυ, hvυ⟩
        obtain ⟨x, hx, hxe⟩ := EnvRead.substLifetimes_inv σ hrQ
        have hxe' := hxe
        obtain ⟨αs?', τs', ws₀, ηs₀, ζ₀, rfl, hws⟩ := Value.substLifetimes_eq_adt hxe
        simp only [Value.substLifetimes, Value.adt.injEq] at hxe'
        obtain ⟨-, -, -, -, -, -, hηe, -, -⟩ := hxe'
        subst hws
        rw [List.getElem?_map] at hυ
        obtain ⟨υ₀, hυ₀, rfl⟩ := Option.map_eq_some_iff.mp hυ
        refine ⟨ρ, k, S, T, n, αs?', τs', ws₀, ηs₀, ζ₀, φ, υ₀, hpos, hQ,
          (Env.visiblePathUpToFolded_substLifetimes σ Ω ρ).mp hvf, hx, fun hm => hη ?_,
          hυ₀, (Value.visibleAlong_substLifetimes σ υ₀ S).mp hvυ⟩
        rw [← hηe]
        exact List.mem_map_of_mem hm
      refine ⟨fun hα => ?_, fun hα => ?_⟩
      · have hα' : α' = none ∨ Env.FksLivePremise 0 Ω π_b α₀' := by
          rcases hα with h0 | hl' | hl' | ⟨hh, hl' | hl'⟩
          · left
            cases α' with
            | none => rfl
            | some a => simp at h0
          · exact .inr (.inl (hnh hl'))
          · exact absurd hl' Env.not_insideFoldedNotHidingHeld_zero
          · exact .inr (.inr (.inr ⟨List.mem_toFinset.mpr (hpre (List.mem_toFinset.mp hh)),
              .inl ((Env.revealablePath_substLifetimes σ Ω π_b).mp hl')⟩))
          · exact absurd hl' Env.not_revealablePathHeld_zero
        exact (hty (Γ₀ := Env.hctx Γ Ω) (hn hα')).mono hleW
      · have hα' : α' ≠ none := by
          intro h0
          subst h0
          exact hα rfl
        have h' := hty (Γ₀ := (Env.hctx Γ Ω).killOpt (some α₀')) (hs hα')
        rw [BC.LftCtx.substLifetimesTight_kill σ] at h'
        simpa using h'.mono (hleW.kill _)
    · obtain ⟨v₀, hr₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
      obtain ⟨α₀', α', p0, p, w', rfl, rfl, hαe, rfl, rfl, rfl⟩ :=
        Value.substLifetimes_eq_mutBorrow hv
      obtain ⟨a', rfl, rfl⟩ : ∃ a', α' = some a' ∧ σ a' = a := by
        cases α' with
        | none => simp at hαe
        | some a' => exact ⟨a', rfl, by simpa using hαe⟩
      have ht := H.outer π_b ℓ α₀' a' p0 p w' ⟨hr₀,
        fun hvis => hnv ((Env.visiblePath_substLifetimes σ Ω π_b).mpr hvis),
        (Env.outsideCurFrame_substLifetimes σ Ω π_b).mp ho,
        fun hm => hh (List.mem_toFinset.mpr (hpost (List.mem_toFinset.mp hm))),
        fun hm => hαh (List.mem_toFinset.mpr (hpost (List.mem_toFinset.mp hm))),
        hfr.imp (fun h hm => h (hfz _ hm)) (fun h hm => h (hfz _ hm))⟩
      have h' := hty (Γ₀ := (Env.hctx Γ Ω).killOpt (some a')) ht
      rw [BC.LftCtx.substLifetimesTight_kill σ] at h'
      simpa using h'.mono (hleW.kill _)
  rw [← BC.LftCtx.substLifetimesTight_eq hcompat hfrozenLive]
  have hbound : (Ω.substLifetimes σ).BorrowBound (fun a b => BorrowDep Ω a b 0) :=
    Env.BorrowBound.substLifetimes Ω.borrowBound_self σ
  obtain ⟨hcH, -⟩ := hH.1
  obtain ⟨hcW, hleW, -, -⟩ := id hW
  have hdrop : Env.AnonDroppable D Δ
      (Env.hctx (BC.LftCtx.substLifetimesTight σ Γ) (Ω.substLifetimes σ))
      (Ω.substLifetimes σ) :=
    have h0 : Env.AnonDroppable D Δ (Env.hctx Γ Ω) Ω := hinv.core.anonDroppable
    Env.AnonDroppable.mono hleW
      (Env.AnonDroppable.substLifetimes (hcompat := hcW) σ hsepH h0)
      (fun η hη => (Env.hctx_live_mem_iff _ _ η).2 (Or.inr hη))
  -- the invariant kit of the target
  have hkit : Env.SimKitB D Δ (BC.LftCtx.substLifetimesTight σ Γ) (Ω.substLifetimes σ) := by
    have hk₀ : Env.SimKitB D Δ Γ Ω := hinv.kitB
    refine ⟨Env.PmbAnchorsHidden.substLifetimes σ hk₀.pmbAnchorsHidden
        hinv.core.wellFormedAndLive.allLive,
      fun {π_b} {T} {n} {cons} {hdr} {τs} {vs} {ηs} {ζ} hr => ?_⟩
    · obtain ⟨v₀, hr₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
      cases v₀ with
      | adt T' n' cons' hdr' τs' vs' ηs' ζ' φ' =>
          simp only [Value.substLifetimes, Value.adt.injEq] at hv
          obtain ⟨-, -, -, -, -, -, hηe, -, rfl⟩ := hv
          rw [← hηe]
          simpa using hk₀.phiFoldExists hr₀
      | bot o τ =>
          cases o with
          | none => simp [Value.substLifetimes] at hv
          | some => simp [Value.substLifetimes] at hv
      | _ => simp [Value.substLifetimes] at hv
  /- The kit's `dead_forms_outer` follows the renaming: a subject of the target is the image of a
     subject of the source (`EnvRead.substLifetimes_inv`), not IFHC there (an IFHC fold maps to one),
     in the same frame class; forms rename (`HasType.substLifetimes`), the frozen alternative maps
     forward (`Env.frz_substLifetimes_of`). -/
  have hkh : Env.SimKitH D Δ (BC.LftCtx.substLifetimesTight σ Γ) [] (Ω.substLifetimes σ) := by
    obtain ⟨hcW, hleW, -, -⟩ := hW
    have hfz : ∀ α ∈ Γ.frozen, σ α ∈ (BC.LftCtx.substLifetimesTight σ Γ).frozen :=
      fun α hα => hlive α hα
    have hty : ∀ {Γ₀ : BC.LftCtx} [LftSubstCompat σ Γ₀] {v : Value} {τ : BC.Ty},
        HasType D Δ Γ₀ ∅ v τ →
        HasType D Δ (BC.LftCtx.substLifetimesTight σ Γ₀) ∅ (v.substLifetimes σ)
          (τ.substLifetimes σ) := by
      intro Γ₀ _ v τ ht
      simpa using HasType.substLifetimes σ ht
    have hfold₀ : ∀ {π_b : Path} {α₀ : Lifetime},
        ¬ (Ω.substLifetimes σ).InsideFoldedHidingChain π_b (σ α₀) →
        ¬ Ω.InsideFoldedHidingChain π_b α₀ := by
      intro π_b α₀ hfold hi
      obtain ⟨ρ, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hP, hrQ, hη⟩ := hi
      have hrQ' := EnvRead.substLifetimes σ hrQ
      simp only [Value.substLifetimes] at hrQ'
      exact hfold ⟨ρ, e, S, T, n, _, _, _, ηs.map σ, _, φ, hpos, hP, hrQ',
        hη.imp List.mem_map_of_mem fun ⟨η, hm, hc⟩ =>
          ⟨σ η, List.mem_map_of_mem hm, Env.chain_substLifetimes_of hc⟩⟩
    refine ⟨hkit.pmbAnchorsHidden, hkit.phiFoldExists, .of_deadFormsOuter ?_⟩
    intro π_b ℓ α₀ τ_p_0 τ_p w hr hex ho
    obtain ⟨v₀, hr₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
    obtain ⟨α₀', α', p0, p, w', rfl, rfl, hα', rfl, rfl, rfl⟩ :=
      Value.substLifetimes_eq_mutBorrow hv
    cases α' with
    | some a => simp at hα'
    | none =>
        rcases hinv.deadFormsOuter π_b ℓ α₀' p0 p w' hr₀ (hfold₀ hex)
            ((Env.outsideCurFrame_substLifetimes σ Ω π_b).mp ho) with hf | hf
        · exact .inl ((hty (Γ₀ := Env.hctx Γ Ω) hf).mono hleW)
        · rcases Finset.mem_union.mp hf with hm | hm
          · exact .inr (Finset.mem_union_left _ (hfz _ hm))
          · exact .inr (Finset.mem_union_right _ (Env.frz_substLifetimes_of hfz hm))
  /- F-OUT2 and P2-K follow the renaming: a subject of the target is the image of a subject of the
     source; protection pulls back (`Env.reach_substLifetimes_back`: an anchor source live in the
     target is not hidden, so it is live in `Γ`, and it stays unkilled), the frozen alternative maps
     forward, and the kill-step forms rename (`HasType.substLifetimes`). -/
  obtain ⟨hks, hfva⟩ : Env.SimKitKS D Δ (BC.LftCtx.substLifetimesTight σ Γ) [] (Ω.substLifetimes σ) ∧
      Env.FksViewHidUnprot_m112D D Δ (BC.LftCtx.substLifetimesTight σ Γ)
        (Ω.substLifetimes σ) := by
    obtain ⟨hcW, hleW, -, -⟩ := hW
    have hfz : ∀ α ∈ Γ.frozen, σ α ∈ (BC.LftCtx.substLifetimesTight σ Γ).frozen :=
      fun α hα => hlive α hα
    have hty : ∀ {Γ₀ : BC.LftCtx} [LftSubstCompat σ Γ₀] {v : Value} {τ : BC.Ty},
        HasType D Δ Γ₀ ∅ v τ →
        HasType D Δ (BC.LftCtx.substLifetimesTight σ Γ₀) ∅ (v.substLifetimes σ)
          (τ.substLifetimes σ) := by
      intro Γ₀ _ v τ ht
      simpa using HasType.substLifetimes σ ht
    have hpre : ∀ {y : Lifetime}, σ y ∈ (Ω.substLifetimes σ).hidden → y ∈ Ω.hidden := by
      intro y hy
      rw [Env.hidden_substLifetimes, List.mem_map] at hy
      obtain ⟨η, hη, he⟩ := hy
      rw [hsepH η hη y he.symm]
      exact hη
    have hpost : ∀ {y : Lifetime}, y ∈ Ω.hidden → σ y ∈ (Ω.substLifetimes σ).hidden := by
      intro y hy
      rw [Env.hidden_substLifetimes]
      exact List.mem_map_of_mem hy
    have hhw' := hH.2 hinv.hiddenWf
    have hanc := Env.AllValidLifetimes.anchor_src hinv.core.wellFormedAndLive.allLive
    have hsrc : ∀ p ∈ Ω.anchors, σ p.1 ∈ (BC.LftCtx.substLifetimesTight σ Γ).live →
        p.1 ∈ Γ.live := fun p hp hl =>
      (hanc p hp).resolve_right fun hh => hhw'.not_live _ (hpost hh) hl
    have hfold₀ : ∀ {π_b : Path} {α₀ : Lifetime},
        ¬ (Ω.substLifetimes σ).InsideFoldedHidingChain π_b (σ α₀) →
        ¬ Ω.InsideFoldedHidingChain π_b α₀ := by
      intro π_b α₀ hfold hi
      obtain ⟨ρ, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hP, hrQ, hη⟩ := hi
      have hrQ' := EnvRead.substLifetimes σ hrQ
      simp only [Value.substLifetimes] at hrQ'
      exact hfold ⟨ρ, e, S, T, n, _, _, _, ηs.map σ, _, φ, hpos, hP, hrQ',
        hη.imp List.mem_map_of_mem fun ⟨η, hm, hc⟩ =>
          ⟨σ η, List.mem_map_of_mem hm, Env.chain_substLifetimes_of hc⟩⟩
    refine ⟨⟨fun π_b ℓ α₀ a τ_p_0 τ_p w hr hex ho hnv hh hp hnf => ?_,
      fun π_b ℓ α₀ a τ_p_0 τ_p w hr hnv ho hh ha hfa => ?_,
      fun π_b ℓ α₀ a τ_p_0 τ_p w hr ho hnv ha hp hnf hne => ?_⟩,
      fun π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hne hnp => ?_⟩
    · obtain ⟨v₀, hr₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
      obtain ⟨α₀', α', p0, p, w', rfl, rfl, hαe, rfl, rfl, rfl⟩ :=
        Value.substLifetimes_eq_mutBorrow hv
      obtain ⟨a', rfl, rfl⟩ : ∃ a', α' = some a' ∧ σ a' = a := by
        cases α' with
        | none => simp at hαe
        | some a' => exact ⟨a', rfl, by simpa using hαe⟩
      have hh₀ : α₀' ∈ Ω.hidden := hpre (List.mem_toFinset.mp hh)
      have ht := hinv.outerProtKillForms π_b ℓ α₀' a' p0 p w' hr₀ (hfold₀ hex)
        ((Env.outsideCurFrame_substLifetimes σ Ω π_b).mp ho)
        (fun hvis => hnv ((Env.visiblePath_substLifetimes σ Ω π_b).mpr hvis))
        (List.mem_toFinset.mpr hh₀)
        (Env.reach_substLifetimes_back hsepH (fun p hp' hl => hsrc p hp' hl) hh₀ hp)
        (fun hm => hnf (by
          rcases Finset.mem_union.mp hm with hm | hm
          · exact Finset.mem_union_left _ (hfz _ hm)
          · exact Finset.mem_union_right _ (Env.frz_substLifetimes_of hfz hm)))
      have h' := hty (Γ₀ := (Env.hctx Γ Ω).killOpt (some α₀')) ht
      rw [BC.LftCtx.substLifetimesTight_kill σ] at h'
      simpa using h'.mono (hleW.kill _)
    · obtain ⟨v₀, hr₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
      obtain ⟨α₀', α', p0, p, w', rfl, rfl, hαe, rfl, rfl, rfl⟩ :=
        Value.substLifetimes_eq_mutBorrow hv
      obtain ⟨a', rfl, rfl⟩ : ∃ a', α' = some a' ∧ σ a' = a := by
        cases α' with
        | none => simp at hαe
        | some a' => exact ⟨a', rfl, by simpa using hαe⟩
      have hh₀ : α₀' ∈ Ω.hidden := hpre (List.mem_toFinset.mp hh)
      have ht := hinv.fksViewKillProt π_b ℓ α₀' a' p0 p w' hr₀
        (fun hvis => hnv ((Env.visiblePath_substLifetimes σ Ω π_b).mpr hvis))
        ((Env.outsideCurFrame_substLifetimes σ Ω π_b).mp ho) (List.mem_toFinset.mpr hh₀)
        (fun hm => ha (List.mem_toFinset.mpr (hpost (List.mem_toFinset.mp hm))))
        (fun hm => hfa (hfz _ hm))
      have h' := hty (Γ₀ := (Env.hctx Γ Ω).killOpt (some a')) ht
      rw [BC.LftCtx.substLifetimesTight_kill σ] at h'
      simpa using h'.mono (hleW.kill _)
    · -- round m287A: P2-K-H, as F-OUT2 (renamed), at the view
      obtain ⟨v₀, hr₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
      obtain ⟨α₀', α', p0, p, w', rfl, rfl, hαe, rfl, rfl, rfl⟩ :=
        Value.substLifetimes_eq_mutBorrow hv
      obtain ⟨a', rfl, rfl⟩ : ∃ a', α' = some a' ∧ σ a' = a := by
        cases α' with
        | none => simp at hαe
        | some a' => exact ⟨a', rfl, by simpa using hαe⟩
      have ha₀ : a' ∈ Ω.hidden := hpre (List.mem_toFinset.mp ha)
      have ht := hinv.outerProtKillFormsH π_b ℓ α₀' a' p0 p w' hr₀
        ((Env.outsideCurFrame_substLifetimes σ Ω π_b).mp ho)
        (fun hvis => hnv ((Env.visiblePath_substLifetimes σ Ω π_b).mpr hvis))
        (List.mem_toFinset.mpr ha₀)
        (Env.reach_substLifetimes_back hsepH (fun p hp' hl => hsrc p hp' hl) ha₀ hp)
        (fun hm => hnf (Env.frz_substLifetimes_of hfz hm))
        (fun he => hne (by rw [he]))
      have h' := hty (Γ₀ := (Env.hctx Γ Ω).killOpt (some a')) ht
      rw [BC.LftCtx.substLifetimesTight_kill σ] at h'
      simpa using h'.mono (hleW.kill _)
    · -- `fks_view_hid` (round m114D; FKS-VA before, round m22b): the source's, renamed; `prot`
      -- maps forward along `σ` (the live lifetimes do, `hcompat.live`)
      obtain ⟨v₀, hr₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
      obtain ⟨α₀', α', p0, p, w', rfl, rfl, hαe, rfl, rfl, rfl⟩ :=
        Value.substLifetimes_eq_mutBorrow hv
      obtain ⟨a', rfl, rfl⟩ : ∃ a', α' = some a' ∧ σ a' = a := by
        cases α' with
        | none => simp at hαe
        | some a' => exact ⟨a', rfl, by simpa using hαe⟩
      have hl : ∀ α ∈ Γ.live, σ α ∈ (BC.LftCtx.substLifetimesTight σ Γ).live := fun α hα =>
        (BC.LftCtx.mem_substSet _ _ _).mpr ⟨⟨α, hα, rfl⟩, fun γ hγ => hcompat.live γ α hγ hα⟩
      have hnp₀ : (α₀' ∈ Ω.hidden.toFinset ∧ α₀' ∉ Env.prot Γ Ω ∧
            ¬ Ω.InsideFoldedHidingChain π_b α₀') ∨
          (a' ∈ Ω.hidden.toFinset ∧ a' ∉ Env.prot Γ Ω ∧
            ¬ Ω.InsideFoldedHidingChain π_b a') :=
        hnp.imp
          (fun ⟨hh, h, hex⟩ => ⟨List.mem_toFinset.mpr (hpre (List.mem_toFinset.mp hh)),
            fun hp => h (Env.prot_substLifetimes_of hl hp), hfold₀ hex⟩)
          (fun ⟨ha', h, hex⟩ => ⟨List.mem_toFinset.mpr (hpre (List.mem_toFinset.mp ha')),
            fun hp => h (Env.prot_substLifetimes_of hl hp), hfold₀ hex⟩)
      have ht := hinv.fksViewHidUnprot π_b ℓ α₀' a' p0 p w' hr₀
        (fun hvis => hnv ((Env.visiblePath_substLifetimes σ Ω π_b).mpr hvis))
        (fun he => hne (by rw [he])) hnp₀
      have h' := hty (Γ₀ := (Env.hctx Γ Ω).killOpt (some a')) ht
      rw [BC.LftCtx.substLifetimesTight_kill σ] at h'
      simpa using h'.mono (hleW.kill _)
  rw [← BC.LftCtx.substLifetimesTight_eq hcompat hfrozenLive] at hp3f hplf hnff hmbf
  have hcore : Env.CoreSimInvariant D Δ (BC.LftCtx.substLifetimesTight σ Γ) []
      (Ω.substLifetimes σ) :=
    ⟨Env.WellFormedAndLive.substLifetimes
      σ hcompat hfixes hH.1 hW hsepH hinv.core.wellFormedAndLive, hdrop, hsel.1, by
        rw [Env.consAnonList_nil]
        intro x v' hm
        rw [Env.outFrames_bindings_substLifetimes] at hm
        obtain ⟨⟨b, v⟩, hv, he⟩ := List.mem_map.mp hm
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have hfz : ∀ α ∈ Γ.frozen, σ α ∈ (BC.LftCtx.substLifetimesTight σ Γ).frozen :=
          fun α hα => hlive α hα
        refine (hinv.core.outerAnch x v hv).substLifetimes_m160A fun y hy => ?_
        rcases Finset.mem_union.mp hy with hy | hy
        · exact Finset.mem_union_left _ (hfz y hy)
        · exact Finset.mem_union_right _ (Env.frz_substLifetimes_of hfz hy)⟩
  refine Env.SimInvariant.PreFlip.toSimBO_m90I (hvf := by
    simpa [Env.consAnonList] using
      (show Env.VarPayloadsFrozen Γ Ω by simpa [Env.consAnonList] using hinv.varFrozen).substLifetimes
        (Γ₁ := BC.LftCtx.substLifetimesTight σ Γ) fun α hα => hlive α hα) (hk := hkit)
    (hkh := hkh) (hhh := Env.HeldHiddenWf.nil _) (hlo := hp3f hcore) (hplo := hplf hcore) (hks := hks)
    (hfva := by simpa only [Env.consAnonList_nil] using hfva)
    (hou := by
      rw [Env.consAnonList_nil]
      have hou₀ := hinv.outerUnexposed
      rw [Env.consAnonList_nil] at hou₀
      exact hou₀.substLifetimes_m258B σ hsepH hxb)
    (hnf := hnff hcore)
    (hmb := hmbf hcore)
    /- round m418B: `rb_hidden_eq` (the substitution separates the hidden lifetimes) -/
    (hrb := by
      rw [Env.consAnonList_nil]
      exact hinv.rbNil_m418B.substLifetimes_m418B hsepH)
    (hpin2V := by
      simpa [Env.consAnonList] using
        (show Env.CurHiddenPinned2V Γ Ω by
          simpa [Env.consAnonList] using hinv.curHiddenPinned2V).substLifetimes
          (Γ' := BC.LftCtx.substLifetimesTight σ Γ)
          (fun α hα => (BC.LftCtx.mem_substSet _ _ _).mpr
            ⟨⟨α, hα, rfl⟩, fun γ hγ => hcompat.live γ α hγ hα⟩)
          (fun {y} hy => by
            rw [Env.hidden_substLifetimes, List.mem_map] at hy
            obtain ⟨η, hη, he⟩ := hy
            rw [hsepH η hη y he.symm]
            exact hη)) ?_
  refine ⟨hcore,
    Env.ClosedCycles.substLifetimes σ hinv.closedCycles,
    hbound.acyclic_of_origin hinv.borrowDepAcyclic,
    hH.2 hinv.hiddenWf, hsel.2.1,
    hsel.2.2.1, Env.frozenKillStepsHeld_zero.mpr hsel.2.2.2,
    ?_, Env.AnchorsContained.substLifetimes σ hcH (fun c _ hll _ hm => by
        rw [(Env.hidden_anchors_substLifetimes σ Ω).1] at hm
        obtain ⟨h, hh, hσ⟩ := List.mem_map.mp hm
        exact hinv.hiddenWf.not_live h hh (hcompat.live h c.longer hσ hll))
      hinv.core.wellFormedAndLive.allLive hinv.anchorsContained,
    Env.HiddenPinned2W.ofReal (by
      simpa [Env.consAnonList] using
        (show Env.HiddenPinned2 Γ Ω by
          simpa [Env.consAnonList] using hinv.hiddenPinned2.real).substLifetimes
          (Γ' := BC.LftCtx.substLifetimesTight σ Γ)
          (fun α hα => (BC.LftCtx.mem_substSet _ _ _).mpr
            ⟨⟨α, hα, rfl⟩, fun γ hγ => hcompat.live γ α hγ hα⟩)
          (fun {y} hy => by
            rw [Env.hidden_substLifetimes, List.mem_map] at hy
            obtain ⟨η, hη, he⟩ := hy
            rw [hsepH η hη y he.symm]
            exact hη)),
    Env.AnchorsAcyclicW.ofReal (by
      simpa [Env.consAnonList] using
        (show Env.AnchorsAcyclic Ω by
          simpa [Env.consAnonList] using hinv.anchorsAcyclic.real).substLifetimes hsepH),
    Env.FrozenKillSteps2W.ofReal hfks2, ?_⟩
  · -- `outer_revealed_covered`: `σ` fixes the frozen and the hidden lifetimes, the covers map along
    -- `σ` (`BC.Forgettable.substLifetimes`, `hctxH`)
    have hfz : ∀ α ∈ Γ.frozen, σ α ∈ (BC.LftCtx.substLifetimesTight σ Γ).frozen :=
      fun α hα => hlive α hα
    rw [Env.consAnonList_nil]
    intro x r' Q₀ e R y' c' u' hmem hvis hy' hct hyc hu hfree hmb ⟨a, ha, hfa, hha⟩
    rw [Env.outFrames_substLifetimes', Env.bindings_substLifetimes, List.mem_map] at hmem
    obtain ⟨⟨b, r⟩, hmem₀, hbr⟩ := hmem
    simp only [Prod.mk.injEq] at hbr
    obtain ⟨rfl, rfl⟩ := hbr
    obtain ⟨y, hy, rfl⟩ := Read.substLifetimes_inv σ Q₀ hy'
    obtain ⟨c, hc, rfl⟩ := Read.substLifetimes_inv σ [e] (Read.cons_iff.mpr ⟨c', hyc, .base rfl rfl⟩)
    have hyc₀ : y.childAt e = some c := by
      obtain ⟨c₀, hc₀, hr₀⟩ := Read.cons_iff.mp hc
      rw [hc₀, Read.det hr₀ (.base rfl rfl)]
    obtain ⟨u, hu₀, rfl⟩ := Read.substLifetimes_inv σ R hu
    rw [Value.hardInitLfts_substLifetimes, Finset.mem_image] at ha
    obtain ⟨a₀, ha₀, rfl⟩ := ha
    obtain ⟨R₁, R₂, w, hR, hw, Α, inside, hf⟩ := hinv.outerRevealedCovered x r Q₀ e R y c u hmem₀
      ((Value.visibleAlong_substLifetimes σ r Q₀).mp hvis) hy
      ((Value.isContentContainer_substLifetimes σ y).mp hct) hyc₀ hu₀
      (Value.forgetFreeAlong_substLifetimes σ r _ hfree)
      (fun ℓ α₀ α τ_p_0 τ_p w hw' => by
        subst hw'
        exact hmb ℓ (σ α₀) (α.map σ) (τ_p_0.substLifetimes σ) (τ_p.substLifetimes σ)
          (w.substLifetimes σ) (by simp [Value.substLifetimes]))
      ⟨a₀, ha₀, fun hf₀ => hfa (hfz a₀ hf₀), fun hh₀ => hha (by
        rw [Env.hidden_substLifetimes]
        exact List.mem_map_of_mem hh₀)⟩
    refine ⟨R₁, R₂, w.substLifetimes σ, hR, Read.substLifetimes σ hw, Α.image (Option.map σ),
      inside, ?_⟩
    rw [Value.toBC_substLifetimes]
    exact (BC.Forgettable.substLifetimes (hcompat := hcW) σ hf).mono hleW
  · rw [Env.consAnonList_nil]
    have hup : Env.UpWf Γ Ω := by simpa only [Env.consAnonList_nil] using hinv.upWf
    refine ⟨fun c hc => ?_, fun c hc β hle x v' hb hβ => ?_, fun β hβ c hc hr => ?_⟩
    · obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
      exact ⟨List.mem_toFinset.mpr (by
          rw [Env.hidden_substLifetimes]
          exact List.mem_map_of_mem (List.mem_toFinset.mp (hup.1 c₀ hc₀).1)),
        BC.LftLive.substLifetimesTight hcompat (hup.1 c₀ hc₀).2⟩
    · obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
      rw [Env.bindings_substLifetimes, List.mem_map] at hb
      obtain ⟨⟨b₁, v₁⟩, hb₁, hpe⟩ := hb
      simp only [Prod.mk.injEq] at hpe
      obtain ⟨rfl, rfl⟩ := hpe
      rw [Value.toBC_substLifetimes, BC.Ty.lifetimes_substLifetimes] at hβ
      obtain ⟨β₀, hβ₀, rfl⟩ := Finset.mem_image.mp hβ
      exact hup.2.1 c₀ hc₀ β₀ (BC.LftLe.substLifetimesTight_inv hle) x v₁ hb₁ hβ₀
    · obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨⟨β₀, _, rfl⟩, hβ₀_all⟩ := (BC.LftCtx.mem_substSet _ _ _).mp hβ
      have hreach := Env.reach_substLifetimes_back hsepH
        (Z := Γ.live.filter (fun ζ => σ ζ = σ β₀))
        (fun p _ hσ => Finset.mem_filter.mpr
          ⟨hβ₀_all p.1 (Finset.mem_singleton.mp hσ), Finset.mem_singleton.mp hσ⟩)
        (List.mem_toFinset.mp (hup.1 c₀ hc₀).1) hr
      obtain ⟨ζ, hζ, htrans⟩ := Env.mem_reach.mp hreach
      obtain ⟨hζl, hζσ⟩ := Finset.mem_filter.mp hζ
      have hle₀ := hup.2.2 ζ hζl c₀ hc₀ (Env.mem_reach.mpr ⟨ζ, Finset.mem_singleton_self ζ, htrans⟩)
      have hle' := BC.LftLe.substLifetimesTight σ hle₀
      simpa only [Option.map_some, hζσ, BC.LftConstraint.substLifetimes] using hle'

/-- The simulation invariant is preserved by a lifetime substitution compatible with `Γ`
    that fixes the hidden lifetimes and maps no other lifetime onto them. -/
theorem Env.SimInvariant.substLifetimes {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime)
    (hcompat : LftSubstCompat σ Γ)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hfixH : ∀ h ∈ Ω.hidden, σ h = h)
    (hpreH : ∀ h ∈ Ω.hidden, ∀ y, σ y = h → y = h)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hxb : Env.ExposedSubstBack_m258B D)
    (hp3f : Env.CoreSimInvariant D Δ (BC.LftCtx.substLifetimes σ Γ) [] (Ω.substLifetimes σ) →
      Env.LoansLandedOuter D (BC.LftCtx.substLifetimes σ Γ)
        (Env.consAnonList [] (Ω.substLifetimes σ)))
    (hplf : Env.CoreSimInvariant D Δ (BC.LftCtx.substLifetimes σ Γ) [] (Ω.substLifetimes σ) →
      Env.PromiseLandedOuter D (BC.LftCtx.substLifetimes σ Γ)
        (Env.consAnonList [] (Ω.substLifetimes σ)))
    /- round m354A: `outer_nf_syn` of the image (the caller's, from the node map,
       `Env.SimInvariant.outerNFSynSubst_m354A`) -/
    (hnff : Env.CoreSimInvariant D Δ (BC.LftCtx.substLifetimes σ Γ) [] (Ω.substLifetimes σ) →
      Env.OuterNFSyn_m349I (BC.LftCtx.substLifetimes σ Γ)
        (Env.consAnonList [] (Ω.substLifetimes σ)))
    /- round m367B: `outer_mb_syn` of the image (the caller's) -/
    (hmbf : Env.CoreSimInvariant D Δ (BC.LftCtx.substLifetimes σ Γ) [] (Ω.substLifetimes σ) →
      Env.OuterMbSyn_m353I (BC.LftCtx.substLifetimes σ Γ)
        (Env.consAnonList [] (Ω.substLifetimes σ))) :
    Env.SimInvariant D Δ (BC.LftCtx.substLifetimes σ Γ) []
      (Ω.substLifetimes σ) :=
  have hH := Env.substLifetimes_hiddenCtx_of_fixesHidden σ hcompat hfixH hpreH hinv.hiddenWf
  Env.SimInvariant.substLifetimes_of_hidden σ hcompat hfixes ⟨hH.1, fun _ => hH.2⟩
    (Env.hctxSubst_of_extend hH.1 fun c _ hll _ hm => by
      rw [(Env.hidden_anchors_substLifetimes σ Ω).1] at hm
      obtain ⟨h, hh, hσ⟩ := List.mem_map.mp hm
      exact hinv.hiddenWf.not_live h hh (hcompat.live h c.longer hσ hll))
    (fun η hη y he => hpreH η hη y (he.trans (hfixH η hη))) hinv hxb hp3f hplf hnff hmbf

/-- A collapse of `α` onto `β`, neither of them hidden, fixes the hidden lifetimes and maps
    no other lifetime onto them. -/
theorem collapse_fixesHidden {σ : Lifetime → Lifetime} {Ω : Env} {α β : Lifetime}
    (hσ : σ α = β) (hfix : ∀ α' ≠ α, σ α' = α')
    (hαH : α ∉ Ω.hidden) (hβH : β ∉ Ω.hidden) :
    (∀ h ∈ Ω.hidden, σ h = h) ∧ (∀ h ∈ Ω.hidden, ∀ y, σ y = h → y = h) := by
  refine ⟨fun h hh => hfix h (fun he => hαH (he ▸ hh)), fun h hh y he => ?_⟩
  by_cases hy : y = α
  · subst hy
    exact absurd (hσ ▸ he ▸ hh) hβH
  · exact (hfix y hy).symm.trans he

/-- The simulation invariant is preserved by `Reorg-CollapseLifetimes`. -/
theorem Env.SimInvariant.substLifetimes_of_collapse {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime) {α β : Lifetime}
    (hσ : σ α = β) (heq : BC.LftEq Γ (some α) (some β))
    (hfix : ∀ α' ≠ α, σ α' = α')
    (hfixes : ∀ γ ∈ Γ.frozen, σ γ = γ)
    (hαH : α ∉ Ω.hidden) (hβH : β ∉ Ω.hidden)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hxb : Env.ExposedSubstBack_m258B D)
    (hp3f : Env.CoreSimInvariant D Δ (BC.LftCtx.substLifetimes σ Γ) [] (Ω.substLifetimes σ) →
      Env.LoansLandedOuter D (BC.LftCtx.substLifetimes σ Γ)
        (Env.consAnonList [] (Ω.substLifetimes σ)))
    (hplf : Env.CoreSimInvariant D Δ (BC.LftCtx.substLifetimes σ Γ) [] (Ω.substLifetimes σ) →
      Env.PromiseLandedOuter D (BC.LftCtx.substLifetimes σ Γ)
        (Env.consAnonList [] (Ω.substLifetimes σ)))
    /- round m354A: `outer_nf_syn` of the image (the caller's, from the node map,
       `Env.SimInvariant.outerNFSynSubst_m354A`) -/
    (hnff : Env.CoreSimInvariant D Δ (BC.LftCtx.substLifetimes σ Γ) [] (Ω.substLifetimes σ) →
      Env.OuterNFSyn_m349I (BC.LftCtx.substLifetimes σ Γ)
        (Env.consAnonList [] (Ω.substLifetimes σ)))
    /- round m367B: `outer_mb_syn` of the image (the caller's) -/
    (hmbf : Env.CoreSimInvariant D Δ (BC.LftCtx.substLifetimes σ Γ) [] (Ω.substLifetimes σ) →
      Env.OuterMbSyn_m353I (BC.LftCtx.substLifetimes σ Γ)
        (Env.consAnonList [] (Ω.substLifetimes σ))) :
    Env.SimInvariant D Δ (BC.LftCtx.substLifetimes σ Γ) []
      (Ω.substLifetimes σ) :=
  have hH := collapse_fixesHidden hσ hfix hαH hβH
  hinv.substLifetimes σ (.of_collapse hσ heq hfix) hfixes hH.1 hH.2 hxb hp3f hplf hnff hmbf

/-- The simulation invariant is preserved by an injective lifetime substitution
    (`Reorg-SubstLifetimes`). -/
theorem Env.SimInvariant.substLifetimes_of_injective {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime)
    (hinj : Function.Injective σ)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hxb : Env.ExposedSubstBack_m258B D)
    (hp3f : Env.CoreSimInvariant D Δ (BC.LftCtx.substLifetimes σ Γ) [] (Ω.substLifetimes σ) →
      Env.LoansLandedOuter D (BC.LftCtx.substLifetimes σ Γ)
        (Env.consAnonList [] (Ω.substLifetimes σ)))
    (hplf : Env.CoreSimInvariant D Δ (BC.LftCtx.substLifetimes σ Γ) [] (Ω.substLifetimes σ) →
      Env.PromiseLandedOuter D (BC.LftCtx.substLifetimes σ Γ)
        (Env.consAnonList [] (Ω.substLifetimes σ)))
    /- round m354A: `outer_nf_syn` of the image (the caller's, from the node map,
       `Env.SimInvariant.outerNFSynSubst_m354A`) -/
    (hnff : Env.CoreSimInvariant D Δ (BC.LftCtx.substLifetimes σ Γ) [] (Ω.substLifetimes σ) →
      Env.OuterNFSyn_m349I (BC.LftCtx.substLifetimes σ Γ)
        (Env.consAnonList [] (Ω.substLifetimes σ)))
    /- round m367B: `outer_mb_syn` of the image (the caller's) -/
    (hmbf : Env.CoreSimInvariant D Δ (BC.LftCtx.substLifetimes σ Γ) [] (Ω.substLifetimes σ) →
      Env.OuterMbSyn_m353I (BC.LftCtx.substLifetimes σ Γ)
        (Env.consAnonList [] (Ω.substLifetimes σ))) :
    Env.SimInvariant D Δ (BC.LftCtx.substLifetimes σ Γ) []
      (Ω.substLifetimes σ) :=
  haveI : LftSubstCompat σ Γ := .of_injective hinj
  have hH := Env.substLifetimes_hiddenCtx_of_injective σ hinj (.of_injective hinj) Ω
  Env.SimInvariant.substLifetimes_of_hidden σ (.of_injective hinj) hfixes hH
    (Env.hctxSubst_of_extend hH.1 fun c _ hll _ hm => by
      rw [(Env.hidden_anchors_substLifetimes σ Ω).1] at hm
      obtain ⟨h, hh, hσ⟩ := List.mem_map.mp hm
      exact hinv.hiddenWf.not_live h hh (hinj hσ ▸ hll))
    (.of_injective hinj _) hinv hxb hp3f hplf hnff hmbf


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
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τp τc v => simp only [Value.substLifetimes, reduceCtorEq] at he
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
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 tp tc v =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      refine ⟨BC.Compat.substLifetimes σ hw.1, ?_,
        Value.WeakWellFormed.renameLifetimes hD σ hw.2.2.1,
        BC.Ty.WellFormed.renameLifetimes σ hw.2.2.2.1,
        BC.Ty.WellFormed.renameLifetimes σ hw.2.2.2.2.1,
        BC.Compat.substLifetimes σ hw.2.2.2.2.2.1,
        BC.Ty.WellFormed.renameLifetimes σ hw.2.2.2.2.2.2⟩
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
  | adt T n cons αs ts vs ηs ζ φ =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      obtain ⟨⟨Td, hd, hshape, hα, ht, hn, hcons₃, hf⟩, hvs, hargs⟩ := hw
      have hlfts :
          ((αs.map fun (αs, θ₀) => (αs.map (Option.map σ), θ₀.substLifetimes σ)).map
            Prod.fst).getD (List.replicate Td.lifetimes.length none) =
          ((αs.map Prod.fst).getD (List.replicate Td.lifetimes.length none)).map (Option.map σ) := by
        cases αs with
        | none => simp
        | some hdr =>
            obtain ⟨lfts, θ₀⟩ := hdr
            rfl
      refine ⟨⟨Td, hd, by simpa only [Option.map_eq_none_iff] using hshape,
        ?_, by simpa using ht, hn, fun hc => ?_, ?_⟩,
        Values.WeakWellFormed.renameLifetimes hD σ hvs, ?_⟩
      · intro lfts θ he
        cases αs with
        | none => simp at he
        | some p =>
            obtain ⟨sourceLfts, θ₀⟩ := p
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            obtain ⟨hl, ⟨a₀, t₀, rfl, hla, hlt⟩, hwθ, hcθ⟩ := hα sourceLfts _ rfl
            exact ⟨by simpa only [List.length_map] using hl,
              ⟨a₀.map (Option.map σ), t₀.map (BC.Ty.substLifetimes σ), by simp [BC.Ty.substLifetimes],
                by simpa only [List.length_map] using hla, by simpa only [List.length_map] using hlt⟩,
              BC.Ty.WellFormed.renameLifetimes σ hwθ,
              by
                have hc := BC.Compat.substLifetimes σ hcθ
                simp only [BC.Ty.substLifetimes, BC.LftVar.map_map_ofOpt_rename] at hc ⊢
                exact hc⟩
      · obtain ⟨h₁, h₂, h₃⟩ := hcons₃ hc
        exact ⟨by simp [h₁], by simp [h₂], h₃⟩
      · intro fields he
        subst fields
        have hcomm := BC.TypeDecl.fieldTypes_substLifetimes
          (T_d := Td) (n := n)
          (αs := (αs.map Prod.fst).getD (List.replicate Td.lifetimes.length none)) (τs := ts)
          (σ := σ) rfl
        rw [hlfts, hcomm]
        obtain ⟨hlen, hfields⟩ :=
          hf (Td.fieldTypes n ((αs.map Prod.fst).getD (List.replicate Td.lifetimes.length none)) ts) rfl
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

/-- The weak invariant survives any lifetime renaming of the environment; only the
    type-variable context depends on the lifetime context, and is supplied for the target. -/
theorem Env.WeakWellFormed.renameLifetimes_to {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime)
    (hΔ : TyVarCtx.WellFormed D Δ Γ')
    (h : Env.WeakWellFormed D Δ Γ Ω) (hclosed : Ω.ClosedCycles) :
    Env.WeakWellFormed D Δ Γ' (Ω.substLifetimes σ) := by
  refine ⟨h.declsWf, hΔ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    have hb' : EnvRead (Ω.substLifetimes σ) π_b
          (.mutBorrow ℓ (σ β₀) (β.map σ) (tp₀.substLifetimes σ) (tp.substLifetimes σ)
            (vc.substLifetimes σ)) ∨
        ∃ τ_c, EnvRead (Ω.substLifetimes σ) π_b
          (.pinnedMutBorrow ℓ (σ β₀) (β.map σ) (tp₀.substLifetimes σ) (tp.substLifetimes σ) τ_c
            (vc.substLifetimes σ)) := by
      rcases hb with hb | ⟨τ_c, hb⟩
      · have hb' := EnvRead.substLifetimes σ hb
        simp only [Value.substLifetimes] at hb'
        exact .inl hb'
      · have hb' := EnvRead.substLifetimes σ hb
        simp only [Value.substLifetimes] at hb'
        exact .inr ⟨_, hb'⟩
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
        | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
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
    | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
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
        | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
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
    | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
    | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan
    | activatedResLoan | box | adt | variants | ifThenElse | fnPtr =>
        simp only [Value.substLifetimes, reduceCtorEq] at hvl

theorem Env.WeakWellFormed.renameLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime)
    (hcompat : LftSubstCompat σ Γ) (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (h : Env.WeakWellFormed D Δ Γ Ω) (hclosed : Ω.ClosedCycles) :
    Env.WeakWellFormed D Δ (BC.LftCtx.substLifetimes σ Γ) (Ω.substLifetimes σ) :=
  h.renameLifetimes_to σ (h.tyVarsWf.renameLifetimes σ hcompat hfixes) hclosed

theorem Env.ClosedCycles.renameLifetimes (σ : Lifetime → Lifetime)
    {Ω : Env} (h : Ω.ClosedCycles) : (Ω.substLifetimes σ).ClosedCycles :=
  Env.ClosedCycles.substLifetimes σ h

end BorrowCheck.LLBCA

end
