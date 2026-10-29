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
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenMove
public import BorrowCheck.LLBCA.Proofs.Typing.HiddenDistinct
public import BorrowCheck.LLBCA.Proofs.Typing.HiddenConeMono
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeMono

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
    (σ : Lifetime → Lifetime) (τ_f : BC.Value) (τs : List BC.Value) :
    latestFuture (τ_f.substLifetimes σ)
        (τs.map (BC.Value.substLifetimes σ)) =
      (latestFuture τ_f τs).substLifetimes σ := by
  induction τs generalizing τ_f with
  | nil => rfl
  | cons τ τs ih =>
      simpa [latestFuture] using ih τ

private theorem ToBC.substLifetimes
    {v : Value} {τ : BC.Value} (σ : Lifetime → Lifetime)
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
                if_false, BC.Value.substLifetimes, hi]
          | true =>
              simp only [Value.substLifetimes,
                  Value.toBC, if_true, BC.Value.substLifetimes, hi]
      | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
          cases res with
          | false =>
              cases vis with
              | false => simp only [Value.substLifetimes,
                      Value.toBC, latestFuture_substLifetimes]
              | true =>
                  simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                      BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Value.substLifetimes,
                    latestFuture_substLifetimes]
          | true =>
              have hc := ih (sizeOf c) (by simp at hsize; omega) rfl
              simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                  BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Value.substLifetimes,
                latestFuture_substLifetimes, hc]
      | resBorrow res =>
          cases res with
          | false =>
              simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                  BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Value.substLifetimes,
                latestFuture_substLifetimes]
          | true =>
              simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                  BC.LftVar.map_rename_ofOpt, BC.LftVar.rename, Value.toBC, BC.Value.substLifetimes,
                latestFuture_substLifetimes, Option.map_some]
      | ghost inner ηs =>
          have hi := ih (sizeOf inner) (by simp at hsize; omega) rfl
          simp only [Value.substLifetimes, Value.toBC, hi]
      | activatedResLoan | activatedResBorrow =>
          simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Value.substLifetimes]
      | cyclicResLoan vis =>
          cases vis with
          | false | true =>
              simp only [Value.substLifetimes,
                  BC.LftVar.rename, Value.toBC, BC.Value.substLifetimes,
                latestFuture_substLifetimes, Option.map_some]
      | cyclicResBorrow =>
          simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Value.substLifetimes, latestFuture_substLifetimes]
      | lit q lv =>
          cases q with
          | none =>
              cases lv with
              | mk transparent lit =>
                  cases transparent with
                  | false | true =>
                      simp [Value.substLifetimes,
                          Value.toBC, Literal.toBC,
                        BC.Value.substLifetimes]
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
                            BC.Value.substLifetimes]
                  | true =>
                      cases transparent with
                      | false | true =>
                          simp [Value.substLifetimes,
                              Value.toBC, Literal.toBC,
                            BC.Value.substLifetimes]
      | fnPtr f τs τ_fn τ_fn_0 =>
          simp only [Value.substLifetimes, Value.toBC]
      | var name inner =>
          simp only [Value.substLifetimes,
              Value.toBC, BC.Value.substLifetimes]
      | tuple vs =>
          simp only [Value.substLifetimes,
              Value.toBC, BC.Value.substLifetimes,
            BC.Value.tuple.injEq, List.map_map]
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
                  BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Value.substLifetimes,
                Option.map_some, latestFuture_substLifetimes]
      | mutBorrow ℓ α₀ α τ_p_0 τ_p inner =>
          have hi := ih (sizeOf inner) (by
            simp only [Value.mutBorrow.sizeOf_spec] at hsize
            omega) rfl
          simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Value.substLifetimes, hi]
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Value.substLifetimes]
      | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
          cases vis with
          | false =>
              simp only [Value.substLifetimes,
                  Value.toBC, latestFuture_substLifetimes]
          | true =>
              simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                  BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Value.substLifetimes,
                latestFuture_substLifetimes]
      | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c inner =>
          simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Value.substLifetimes]
      | virtualMutLoan α₀ α inner τ_f τs =>
          simp only [Value.substLifetimes,
              BC.LftVar.rename, Value.toBC, BC.Value.substLifetimes,
            Option.map_some, latestFuture_substLifetimes]
      | fakeMutLoan α inner =>
          have hi := ih (sizeOf inner) (by
            simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
            omega) rfl
          simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Value.substLifetimes, hi]
      | shrLoan vis ℓ α inner =>
          have hi := ih (sizeOf inner) (by
            simp only [Value.shrLoan.sizeOf_spec] at hsize
            omega) rfl
          cases vis with
          | false => simp only [Value.substLifetimes,
                  Value.toBC, hi]
          | true => simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                  BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Value.substLifetimes, hi]
      | shrBorrow ℓ α₀ τ₀ α τ =>
          simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Value.substLifetimes]
      | deadShrBorrow α τ₀ τ => simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Value.substLifetimes]
      | box inner =>
          have hi := ih (sizeOf inner) (by
            simp only [Value.box.sizeOf_spec] at hsize
            omega) rfl
          simp only [Value.substLifetimes,
              Value.toBC, BC.Value.substLifetimes, hi]
      | adt T index flag αs τs vs =>
          cases flag with
          | false =>
              cases αs with
              | none =>
                  simp only [Value.substLifetimes,
                      Option.map_none, Value.toBC,
                    BC.Value.substLifetimes, List.map_nil]
              | some lfts =>
                  simp [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes,
                    listOfOpt_map_rename]
          | true =>
              simp only [Value.substLifetimes,
                  Value.toBC, BC.Value.substLifetimes,
                BC.Value.cons.injEq, true_and, List.map_map]
              apply List.map_congr_left
              intro inner hmem
              exact ih (sizeOf inner) (by
                have hlt := List.sizeOf_lt_of_mem hmem
                simp only [Value.adt.sizeOf_spec] at hsize
                omega) rfl
      | bot inner τ =>
          cases inner with
          | none => simp only [Value.substLifetimes,
                Value.toBC, BC.Value.substLifetimes]
          | some inner => simp only [Value.substLifetimes,
                Value.toBC, BC.Value.substLifetimes]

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
              BC.Value.substLifetimes σ v.toBC)) ih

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
  · exact .empty
  · exact .mem (fun hlive => h.not_live
      (BC.LftLive.substLifetimesTight hcompat hlive))

private theorem BC.Compat.substLifetimes
    (σ : Lifetime → Lifetime) {τ τ' : BC.Value}
    (h : BC.Compat D τ τ') :
    BC.Compat D (τ.substLifetimes σ) (τ'.substLifetimes σ) :=
  BorrowCheck.BC.Compat.substLifetimes σ h

/-- Renaming lifetimes preserves BC well-formedness: the predicate only
    constrains type variables, declared arities and the compatibility of the
    types a value stores, none of which a lifetime renaming can disturb. -/
theorem BC.Value.WellFormedL.substLifetimes {Δ : BC.TyVarCtx}
    (σ : Lifetime → Lifetime) {τ : BC.Value}
    (h : BC.Value.WellFormedL D Δ τ) :
    BC.Value.WellFormedL D Δ (τ.substLifetimes σ) := by
  have key : ∀ n, ∀ {τ : BC.Value}, BC.Value.WellFormedL D Δ τ →
      τ.size < n → BC.Value.WellFormedL D Δ (τ.substLifetimes σ) := by
    intro n
    induction n with
    | zero => intro τ _ hsize; omega
    | succ n ih =>
        intro τ h hsize
        have listKey : ∀ (τs : List BC.Value),
            (∀ υ ∈ τs, BC.Value.WellFormedL D Δ υ) →
            BC.Values.size τs < n + 1 →
            ∀ υ ∈ τs.map (BC.Value.substLifetimes σ),
              BC.Value.WellFormedL D Δ υ := by
          intro τs hall hsz υ hυ
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ
          have hmem := BC.Values.size_lt_of_mem hw
          exact ih (hall w hw) (by omega)
        cases τ with
        | symbolic => simpa only [BC.Value.substLifetimes] using h
        | ifThenElse s τ₀ τ₁ =>
            simp only [BC.Value.substLifetimes, BC.Value.WellFormedL] at h ⊢
            exact ⟨BC.Compat.substLifetimes σ h.1,
              ih h.2.1 (by simp only [BC.Value.size] at hsize; omega), ih h.2.2 (by simp only [BC.Value.size] at hsize; omega)⟩
        | resLoan α p c β f =>
            simp only [BC.Value.substLifetimes, BC.Value.WellFormedL] at h ⊢
            exact ⟨BC.Compat.substLifetimes σ h.1, BC.Compat.substLifetimes σ h.2.1,
              ih h.2.2.1 (by simp only [BC.Value.size] at hsize; omega),
              ih h.2.2.2.1 (by simp only [BC.Value.size] at hsize; omega), ih h.2.2.2.2 (by simp only [BC.Value.size] at hsize; omega)⟩
        | resBorrow α p β f =>
            simp only [BC.Value.substLifetimes, BC.Value.WellFormedL] at h ⊢
            exact ⟨BC.Compat.substLifetimes σ h.1,
              ih h.2.1 (by simp only [BC.Value.size] at hsize; omega), ih h.2.2 (by simp only [BC.Value.size] at hsize; omega)⟩
        | lit l => simp only [BC.Value.substLifetimes, BC.Value.WellFormedL.lit_iff]
        | fnPtr m C τs τ =>
            obtain ⟨βs, hlen, hC, hτs, hτ⟩ := BC.Value.WellFormedL.fnPtr_iff.mp h
            simp only [BC.Value.size] at hsize
            have hopen : ∀ υ : BC.Value,
                (υ.substLifetimes σ).openBody ((βs.map σ).map some) =
                  (υ.openBody (βs.map some)).substLifetimes σ := fun υ =>
              (BorrowCheck.BC.Value.substLifetimes_openBody σ βs υ).symm
            rw [BorrowCheck.BC.Value.substLifetimes_fnPtr]
            refine BC.Value.WellFormedL.fnPtr_iff.mpr ⟨βs.map σ, by simpa using hlen, ?_, ?_, ?_⟩
            · rw [← BorrowCheck.BC.LftVarConstraint.substLifetimes_openBody]
              exact (BorrowCheck.BC.LftVarConstraint.closed_substLifetimes_iff).mpr hC
            · intro υ hυ
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ
              rw [hopen]
              exact ih (hτs w hw) (by
                have := BC.Values.size_lt_of_mem hw
                rw [BorrowCheck.BC.Value.size_openBody]; omega)
            · rw [hopen]
              exact ih hτ (by rw [BorrowCheck.BC.Value.size_openBody]; omega)
        | var name =>
            simpa only [BC.Value.substLifetimes,
              BC.Value.WellFormedL.var_iff] using h
        | tuple τs =>
            simp only [BC.Value.substLifetimes,
              BC.Value.WellFormedL.tuple_iff] at h ⊢
            exact listKey τs h (by
              simp only [BC.Value.size] at hsize; omega)
        | mutBorrow α τ_p τ_c =>
            simp only [BC.Value.substLifetimes,
              BC.Value.WellFormedL] at h ⊢
            exact ⟨BC.Compat.substLifetimes σ h.1,
              ih h.2.1 (by
                simp only [BC.Value.size] at hsize; omega),
              ih h.2.2 (by
                simp only [BC.Value.size] at hsize; omega)⟩
        | shrBorrow α τ_b =>
            simp only [BC.Value.substLifetimes,
              BC.Value.WellFormedL] at h ⊢
            exact ih h (by
              simp only [BC.Value.size] at hsize; omega)
        | mutLoan α τ_i =>
            simp only [BC.Value.substLifetimes,
              BC.Value.WellFormedL] at h ⊢
            exact ih h (by
              simp only [BC.Value.size] at hsize; omega)
        | shrLoan α τ_i =>
            simp only [BC.Value.substLifetimes,
              BC.Value.WellFormedL] at h ⊢
            exact ih h (by
              simp only [BC.Value.size] at hsize; omega)
        | box τ_i =>
            simp only [BC.Value.substLifetimes,
              BC.Value.WellFormedL.box_iff] at h ⊢
            exact ih h (by
              simp only [BC.Value.size] at hsize; omega)
        | bot τ_i =>
            simp only [BC.Value.substLifetimes,
              BC.Value.WellFormedL.bot_iff] at h ⊢
            exact ih h (by
              simp only [BC.Value.size] at hsize; omega)
        | adt T αs τs =>
            obtain ⟨⟨T_d, hd, hlenα, hlenτ⟩, hargs⟩ :=
              BC.Value.WellFormedL.adt_iff.mp h
            simp only [BC.Value.substLifetimes]
            refine BC.Value.WellFormedL.adt_iff.mpr
              ⟨⟨T_d, hd, by simpa using hlenα, by simpa using hlenτ⟩, ?_⟩
            exact listKey τs hargs (by
              simp only [BC.Value.size] at hsize; omega)
        | cons T m τs υs =>
            obtain ⟨hargs, ⟨T_d, hd, hlenτ, hm, hlenf, hcompat⟩, hυs⟩ :=
              BC.Value.WellFormedL.cons_iff.mp h
            have hfields :
                T_d.fieldTypes m
                    (List.replicate T_d.lifetimes.length none)
                    (τs.map (BC.Value.substLifetimes σ)) (T_d.existsArgs m none) =
                  (T_d.fieldTypes m (List.replicate T_d.lifetimes.length none) τs
                    (T_d.existsArgs m none)).map (BC.Value.substLifetimes σ) := by
              simpa only [List.map_replicate, Option.map_none] using
                (BC.TypeDecl.fieldTypes_existsArgs_substLifetimes (σ := σ)
                  (T_d := T_d) (n := m)
                  (αs := List.replicate T_d.lifetimes.length none) (τs := τs) rfl)
            simp only [BC.Value.substLifetimes]
            refine BC.Value.WellFormedL.cons_iff.mpr
              ⟨listKey τs hargs (by
                  simp only [BC.Value.size] at hsize; omega),
                ⟨T_d, hd, by simpa using hlenτ, hm, ?_, ?_⟩, ?_⟩
            · rw [hfields]; simpa using hlenf
            · intro k hk hk'
              have hkk : k < (T_d.fieldTypes m (List.replicate T_d.lifetimes.length none) τs
                  (T_d.existsArgs m none)).length := by
                have := hfields ▸ hk
                simpa using this
              have hkυ : k < υs.length := by simpa using hk'
              rw [List.getElem_of_eq hfields hk]
              simp only [List.getElem_map]
              exact BC.Compat.substLifetimes σ (hcompat k hkk hkυ)
            · exact listKey υs hυs (by
                simp only [BC.Value.size] at hsize; omega)
  exact key (τ.size + 1) h (Nat.lt_succ_self _)

/-- Renaming lifetimes preserves BC well-formedness. -/
private theorem BC.Value.WellFormed.substLifetimes {Δ : BC.TyVarCtx}
    (σ : Lifetime → Lifetime) {τ : BC.Value}
    (h : BC.Value.WellFormed D Δ τ) :
    BC.Value.WellFormed D Δ (τ.substLifetimes σ) :=
  BorrowCheck.BC.Value.WellFormed.substLifetimes σ h

theorem BC.Value.WellFormed.renameLifetimes {Δ : BC.TyVarCtx}
    (σ : Lifetime → Lifetime) {τ : BC.Value} (h : BC.Value.WellFormed D Δ τ) :
    BC.Value.WellFormed D Δ (τ.substLifetimes σ) :=
  BC.Value.WellFormed.substLifetimes σ h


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
  obtain ⟨T_d, hd, αs', hlen, hcomp, hcons⟩ := h
  refine ⟨T_d, hd, αs'.map (Option.map σ), by simpa only [List.length_map],
    fun i hi => ?_, fun c hc => ?_⟩
  · simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      BC.LftComp.substLifetimesTight σ (hcomp i hi)
  · simpa only [← BC.TypeDecl.lftArg_map (f := Option.map σ) rfl] using
      BC.LftLe.substLifetimesTight σ (hcons c hc)

private theorem BC.LftSet.filterLe_image_subst (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} [hc : LftSubstCompat σ Γ] {μ : Option Lifetime} {Α : BC.LftSet} :
    ∀ β ∈ (BC.LftSet.filterLe Γ μ Α).image (Option.map σ),
      β ∈ BC.LftSet.filterLe (BC.LftCtx.substLifetimesTight σ Γ)
        (μ.map σ) (Α.image (Option.map σ)) ∨
      BC.LftDead (BC.LftCtx.substLifetimesTight σ Γ) β := by
  intro β hβ
  obtain ⟨β₀, hβ₀, rfl⟩ := Finset.mem_image.mp hβ
  obtain ⟨hv, hle, γ, hγ, hβγ⟩ := BC.LftSet.mem_filterLe.mp hβ₀
  have hv' : BC.LftLiveNonempty (BC.LftCtx.substLifetimesTight σ Γ) (β₀.map σ) := by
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
  · exact Or.inr ⟨β, hmem, BC.LftLe.refl rfl⟩
  · exact Or.inl hdead

private theorem filterLe_image_subst_retargetHidden (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} [hc : LftSubstCompat σ Γ] {μ : Option Lifetime} {Α : BC.LftSet}
    {S : Finset Lifetime} :
    AlphaRetargetHidden (BC.LftCtx.substLifetimesTight σ Γ) S
      ((BC.LftSet.filterLe Γ μ Α).image (Option.map σ))
      (BC.LftSet.filterLe (BC.LftCtx.substLifetimesTight σ Γ) (μ.map σ)
        (Α.image (Option.map σ))) :=
  .of_kept fun β hβ => (BC.LftSet.filterLe_image_subst σ β hβ).symm

/-- `replace_dead(Γ, γ, ·)` followed by a compatible collapse `σγ` of `Γ'` equals `σ` followed by
    `{dead_σ(Γ) ↦ γ'}`, when `σγ` sends `γ ↦ γ'` and agrees with `σ` on the lifetimes of `v`. -/
private theorem BC.Value.substLifetimes_mapOpt_substDead_compat {σ σγ : Lifetime → Lifetime}
    {Γ : BC.LftCtx} (hcompat : LftSubstCompat σ Γ) {γ γ' : Lifetime} (hσγ : σγ γ = γ')
    {v : BC.Value} (hagree : ∀ x ∈ v.allLifetimes, σγ x = σ x) :
    (v.mapOptLifetimes (Γ.substDead γ)).substLifetimes σγ =
      (v.substLifetimes σ).mapOptLifetimes ((Γ.substLifetimes σ).substDead γ') := by
  rw [BC.Value.substLifetimes_eq_mapOpt, BC.Value.substLifetimes_eq_mapOpt,
    BC.Value.mapOptLifetimes_comp, BC.Value.mapOptLifetimes_comp]
  refine BC.Value.mapOptLifetimes_congr ?_ v fun x hx => ?_
  · simp only [BC.LftCtx.substDead, if_pos BC.LftDead.empty, Option.map_some, hσγ,
      Option.map_none]
  · have hd := hcompat.dead_iff (a := some x)
    simp only [Option.map_some] at hd
    simp only [BC.LftCtx.substDead, Option.map_some]
    by_cases h : BC.LftDead Γ (some x)
    · rw [if_pos h, if_pos (hd.mpr h), Option.map_some, hσγ]
    · rw [if_neg h, if_neg (fun h' => h (hd.mp h')), Option.map_some, hagree x hx]

/-- Setup for renaming an instance of the function-pointer rule along a compatible
    collapse `σ`: the fresh `γ` is sent to a lifetime `γ'` fresh for the image, by a
    collapse `σγ` compatible with `Γ'` whose image of `Γ'` is `σ(Γ).freshBelow γ'`, and the
    replaced types are mapped onto the replaced images. -/
private theorem LftSubstCompat.fnPtr_substDead_setup {σ : Lifetime → Lifetime}
    {Γ : BC.LftCtx} (hcompat : LftSubstCompat σ Γ) {v₀ v₁ : BC.Value} {γ : Lifetime}
    (hγ : γ ∉ Γ.lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes) :
    ∃ (γ' : Lifetime) (σγ : Lifetime → Lifetime), LftSubstCompat σγ (Γ.freshBelow γ) ∧
      γ' ∉ (Γ.substLifetimes σ).lifetimes ∪ (v₀.substLifetimes σ).allLifetimes ∪
        (v₁.substLifetimes σ).allLifetimes ∧
      (v₀.mapOptLifetimes (Γ.substDead γ)).substLifetimes σγ =
        (v₀.substLifetimes σ).mapOptLifetimes ((Γ.substLifetimes σ).substDead γ') ∧
      (v₁.mapOptLifetimes (Γ.substDead γ)).substLifetimes σγ =
        (v₁.substLifetimes σ).mapOptLifetimes ((Γ.substLifetimes σ).substDead γ') ∧
      (Γ.freshBelow γ).substLifetimes σγ = (Γ.substLifetimes σ).freshBelow γ' := by
  obtain ⟨γs, hγs⟩ := BC.Fresh.exists ((Γ.substLifetimes σ).lifetimes ∪
    (v₀.substLifetimes σ).allLifetimes ∪ (v₁.substLifetimes σ).allLifetimes) 1
  obtain ⟨γ', rfl⟩ := List.length_eq_one_iff.mp hγs.1
  have hγ' := hγs.not_mem (List.mem_singleton_self γ')
  have hγ'Γ : γ' ∉ Γ.live.image σ := fun h => hγ' (Finset.mem_union_left _
    (Finset.mem_union_left _ (by
      simp only [BC.LftCtx.lifetimes, Finset.mem_union]
      exact Or.inl (Or.inl h))))
  have hγΓ : γ ∉ Γ.live := fun h => hγ (Finset.mem_union_left _ (Finset.mem_union_left _ (by
    simp only [BC.LftCtx.lifetimes, Finset.mem_union]
    exact Or.inl (Or.inl h))))
  obtain ⟨σγ, h₁, h₂, h₃, h₄⟩ := hcompat.freshBelow_renaming hγΓ hγ'Γ
  have hag : ∀ v : BC.Value, γ ∉ v.allLifetimes → γ' ∉ (v.substLifetimes σ).allLifetimes →
      ∀ x ∈ v.allLifetimes, σγ x = σ x := fun v hv hv' x hx => by
    refine h₂ x (fun he => hv (he ▸ hx)) (fun he => hv' ?_)
    rw [BC.Value.allLifetimes_substLifetimes]
    exact Finset.mem_image.mpr ⟨x, hx, he⟩
  have hγ₀ : γ ∉ v₀.allLifetimes := fun h => hγ (Finset.mem_union_left _
    (Finset.mem_union_right _ h))
  have hγ₁ : γ ∉ v₁.allLifetimes := fun h => hγ (Finset.mem_union_right _ h)
  have hγ'₀ : γ' ∉ (v₀.substLifetimes σ).allLifetimes := fun h => hγ' (Finset.mem_union_left _
    (Finset.mem_union_right _ h))
  have hγ'₁ : γ' ∉ (v₁.substLifetimes σ).allLifetimes := fun h =>
    hγ' (Finset.mem_union_right _ h)
  exact ⟨γ', σγ, h₃, hγ',
    BC.Value.substLifetimes_mapOpt_substDead_compat hcompat h₁ (hag v₀ hγ₀ hγ'₀),
    BC.Value.substLifetimes_mapOpt_substDead_compat hcompat h₁ (hag v₁ hγ₁ hγ'₁), h₄⟩

/-- Lifetime renaming transports shared subtyping, subtyping and
    forgettability; proven together since the judgements are mutually
    defined (`Subtype-SharedBorrow` has a shared subtyping premise). -/
private theorem BC.substLifetimesBlock {Δ : TyVarCtx} :
    (∀ {Γ : BC.LftCtx} {τ τ' : BC.Value} (h : BC.SharedSubtype D Δ.toBC Γ τ τ'),
      (fun Γ τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [LftSubstCompat σ Γ],
      BC.SharedSubtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
        (τ.substLifetimes σ) (τ'.substLifetimes σ)) Γ τ τ' h) ∧
    (∀ {Γ : BC.LftCtx} {Α : BC.LftSet} {τ τ' : BC.Value}
      (h : BC.Subtype D Δ.toBC Γ Α τ τ'), (fun Γ Α τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [LftSubstCompat σ Γ],
      BC.Subtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
        (Α.image (Option.map σ))
        (τ.substLifetimes σ) (τ'.substLifetimes σ)) Γ Α τ τ' h) := by
  suffices key : ∀ {Γ : BC.LftCtx} {Α : BC.LftSet} {m : BC.SubtypeMode} {τ τ' : BC.Value}
      (h : BC.SubtypeM D Δ.toBC Γ Α m τ τ'), (fun Γ Α m τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hcompat : LftSubstCompat σ Γ],
      BC.SubtypeM D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
        (Α.image (Option.map σ)) m
        (τ.substLifetimes σ) (τ'.substLifetimes σ)) Γ Α m τ τ' h from by
    refine ⟨?_, fun h => key h⟩
    intro Γ τ τ' h σ _
    have h' := key h (σ := σ)
    simp only [Finset.image_empty] at h'
    exact h'
  refine @BC.SubtypeM.recAll D Δ.toBC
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
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse
      ?sharedShrLoanLeft ?sharedBot ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
      ?covariant ?contravariant ?invariant ?fvar ?fbox ?ftuple ?flit ?fmutBorrow ?fshrBorrow
      ?fmutLoan ?fshrLoan ?fresBorrow ?fresLoan ?fadt ?fcons ?fstruct ?fbot ?ffnPtr
      ?fsymbolic ?fifThenElse
  case literalValue =>
      intro Γ Α _ v₀ v₁ lit hs ht σ hcompat
      subst hs; subst ht
      simpa [BC.Value.substLifetimes, BC.Literal.Val.toType] using
        (BC.SubtypeM.literalValue (D := D) (Δ := Δ.toBC)
          (Γ := BC.LftCtx.substLifetimesTight σ Γ) (Α := Α.image (Option.map σ)) rfl rfl)
  case symbolicElim =>
      intros
      rename_i hs ht hne σ hcompat
      subst hs; subst ht
      simp only [BC.Value.substLifetimes]
      exact .symbolicElim rfl rfl hne
  case symbolicSubtype =>
      intros
      rename_i hs ht hne hsub ih σ hcompat
      subst hs; subst ht
      simp only [BC.Value.substLifetimes] at ih ⊢
      exact .symbolicSubtype rfl rfl hne ih
  case ifThenElse =>
      intros
      rename_i hs ht h₀ h₁ ih₀ ih₁ σ hcompat
      subst hs; subst ht
      simp only [BC.Value.substLifetimes]
      exact .ifThenElse rfl rfl ih₀ ih₁
  case fsymbolic =>
      intros
      rename_i hs σ hcompat
      subst hs
      simp only [BC.Value.substLifetimes]
      exact .symbolic rfl
  case fifThenElse =>
      intros
      rename_i hs h₀ h₁ ih₀ ih₁ σ hcompat
      subst hs
      simp only [BC.Value.substLifetimes]
      exact .ifThenElse rfl ih₀ ih₁
  case resLoan =>
      intro Γ Α _ v₀ v₁ α α' β β' p p' c c' f f' hv hw ha hb hp hc hf ihp ihc ihf σ hcompat
      subst hv; subst hw
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .resLoan rfl rfl (BC.LftLe.substLifetimesTight σ ha) (BC.LftLe.substLifetimesTight σ hb)
        (by simpa using ihp)
        ((ihc (hcompat := hcompat)).change_alpha (BC.LftSet.filterLe_image_subst σ)) ihf
  case resBorrow =>
      intro Γ Α _ v₀ v₁ α α' β β' p p' f f' hv hw ha hb hp hf ihp ihf σ hcompat
      subst hv; subst hw
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .resBorrow rfl rfl (BC.LftLe.substLifetimesTight σ ha) (BC.LftLe.substLifetimesTight σ hb)
        ((ihp (hcompat := hcompat)).change_alpha (BC.LftSet.filterLe_image_subst σ))
        (by simpa using ihf)
  case resLoanActivate =>
      intro Γ Α _ v₀ v₁ α β p c f hv hw hne hd hcf hfg ihfg σ hcompat
      subst hv; subst hw
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .resLoanActivate rfl rfl hne (BC.LftDead.substLifetimesTight σ hd)
        (BC.Compat.substLifetimes σ hcf)
        (by simpa only [BC.Value.substLifetimes, Finset.image_empty, ← bindFree_map_rename] using ihfg)
  case resBorrowActivate =>
      intro Γ Α _ v₀ v₁ α β p f hv hw hne hd σ hcompat
      subst hv; subst hw
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .resBorrowActivate rfl rfl hne (BC.LftDead.substLifetimesTight σ hd)
  case resLoanDeadRight =>
      intro Γ Α _ v₀ v₁ α β p c f hv hw hne hd hpc hcf σ hcompat
      subst hv; subst hw
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .resLoanDeadRight rfl rfl hne (BC.LftDead.substLifetimesTight σ hd)
        (BC.Compat.substLifetimes σ hpc) (BC.Compat.substLifetimes σ hcf)
  case resBorrowRight =>
      intro Γ Α _ v₀ v₁ α β p f hv hw σ hcompat
      subst hv; subst hw
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .resBorrowRight rfl rfl
  case fresLoan =>
      intro Γ Α inside v α β p c f hv hc hf ihc ihf σ hcompat
      subst hv
      have hfuture := ihf (σ := σ) (hcompat := inferInstance)
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename] at hfuture ihc ⊢
      exact .resLoan rfl ihc hfuture
  case fresBorrow =>
      intro Γ Α inside v α β p f hv hf ih σ hcompat
      subst hv
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename] at ih ⊢
      exact .resBorrow rfl ih
  case refl =>
      intros
      rename_i h₀ σ hcompat
      subst h₀
      exact .refl rfl
  case transRule =>
      intros
      rename_i ih₀ ih₁ σ hcompat
      exact .transRule ih₀ ih₁
  case mutBorrow =>
      intros
      rename_i h₀ h₁ hle _ _ ihp ihc σ hcompat
      subst h₀
      subst h₁
      simp only [Finset.image_empty] at ihp
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .mutBorrow rfl rfl
        (BC.LftLe.substLifetimesTight σ hle) ihp
        ((ihc (hcompat := hcompat)).change_alpha (BC.LftSet.filterLe_image_subst σ))
  case shrBorrow =>
      intros
      rename_i h₀ h₁ hle hshared ihs σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .shrBorrow rfl rfl
        (BC.LftLe.substLifetimesTight σ hle)
        (ihs (hcompat := hcompat))
  case mutLoan =>
      intros
      rename_i h₀ h₁ hle _ ih σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .mutLoan rfl rfl
        (BC.LftLe.substLifetimesTight σ hle) ih
  case shrLoan =>
      intros
      rename_i h₀ h₁ hle _ ih σ hcompat
      subst h₀
      subst h₁
      simp only [Finset.image_insert] at ih
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .shrLoan rfl rfl
        (BC.LftLe.substLifetimesTight σ hle) ih
  case shrLoanSubsumed =>
      /- Subtype-SharedLoan-Subsumed: the witness `β ∈ Α` travels into the
         renamed index by `Finset.mem_image_of_mem`. -/
      intros
      rename_i h₀ h₁ hne hmem hle _ ih σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .shrLoanSubsumed rfl rfl hne
        (Finset.mem_image_of_mem (Option.map σ) hmem)
        (BC.LftLe.substLifetimesTight σ hle) ih
  case box =>
      intros
      rename_i h₀ h₁ _ ih σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes]
      exact .box rfl rfl ih
  case tuple =>
      intros
      rename_i τs τs' h₀ h₁ hlen _ ih σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes]
      exact .tuple rfl rfl (by simpa) (fun i hi => by
        have hcomponent := ih i (by simpa using hi) (σ := σ)
        simpa only [List.getElem_map] using hcomponent)
  case bot =>
      intros
      rename_i h₀ h₁ _ hc hfb ih σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes]
      refine .bot rfl rfl ih (BC.Compat.substLifetimes σ hc) (fun hm => ?_)
      obtain ⟨τ'', rfl⟩ := hfb hm
      exact ⟨τ''.substLifetimes σ, by simp only [BC.Value.substLifetimes]⟩
  case mutLoanDeadLeft =>
      intros
      rename_i h₀ h₁ hne hdead _ ih σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .mutLoanDeadLeft rfl rfl hne
        (BC.LftDead.substLifetimesTight σ hdead) ih
  case shrLoanDeadLeft =>
      intros
      rename_i h₀ h₁ hne hdead _ ih σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .shrLoanDeadLeft rfl rfl hne
        (BC.LftDead.substLifetimesTight σ hdead) ih
  case mutLoanRight =>
      intros
      rename_i h₀ h₁ hne _ _ ihinner ihforget σ hcompat
      subst h₀
      subst h₁
      have ihinner := ihinner (σ := σ) (hcompat := inferInstance)
      rw [BC.LftCtx.substLifetimesTight_kill σ] at ihinner
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .mutLoanRight rfl rfl hne ihinner ihforget
  case mutLoanSame =>
      intros
      rename_i h₀ h₁ _ ih σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .mutLoanSame rfl rfl ih
  case shrLoanRight =>
      intros
      rename_i h₀ h₁ _ ih σ hcompat
      subst h₀
      subst h₁
      simp only [Finset.image_insert] at ih
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .shrLoanRight rfl rfl ih
  case adt =>
      intros
      rename_i h₀ h₁ hd hlenα hlfts hlenτ _ ih σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes, map_rename_map_ofOpt]
      refine .adt rfl rfl hd (by simpa)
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
      simp only [BC.Value.substLifetimes]
      refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_)
        (by simpa) (fun k hk => ?_)
      · simpa only [List.getElem_map] using
          BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hfield := ihυ (σ := σ) k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  case consAdt =>
      intros
      rename_i h₀ h₁ hd hα hlenτ hargs hn hex hfields hlenυ hsubs ihυ σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes, map_rename_map_ofOpt]
      refine .consAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ) ?_
        hn hex
        (by simpa using BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
        (by simpa) (fun k hk => ?_)
      · intro j hj
        simpa only [List.getElem_map] using
          BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hfield := ihυ (σ := σ) k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  case adtStruct =>
      intros
      rename_i h₀ h₁ hd hα hone hex hlenτ hargs hfields hlenυ hsubs ihυ σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes, map_rename_map_ofOpt]
      refine .adtStruct rfl rfl hd (by simpa using hα) hone hex (by simpa using hlenτ) ?_
        (by simpa using BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
        (by simpa) (fun k hk => ?_)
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
      simp only [BC.Value.substLifetimes]
      exact .var rfl hconstraint
  case fbox =>
      intros
      rename_i hτ _ ih σ hcompat
      subst hτ
      simp only [BC.Value.substLifetimes]
      exact .box rfl ih
  case ftuple =>
      intros
      rename_i hτ _ ih σ hcompat
      subst hτ
      simp only [BC.Value.substLifetimes]
      exact .tuple rfl (fun i hi => by
        have hcomponent := ih i (by simpa using hi) (σ := σ)
        simpa only [List.getElem_map] using hcomponent)
  case flit =>
      intros
      rename_i hτ σ hcompat
      subst hτ
      simp only [BC.Value.substLifetimes]
      exact .lit rfl
  case fmutBorrow =>
      intros
      rename_i hτ _ _ ihsub ihinner σ hcompat
      subst hτ
      have ihsub := ihsub (σ := σ) (hcompat := inferInstance)
      rw [BC.LftCtx.substLifetimesTight_kill σ] at ihsub
      simp only [Finset.image_empty] at ihsub
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .mutBorrow rfl ihsub
        (ihinner (σ := σ) (hcompat := inferInstance)).change_alpha_inside
  case fshrBorrow =>
      intros
      rename_i hτ σ hcompat
      subst hτ
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .shrBorrow rfl
  case fmutLoan =>
      intros
      rename_i hτ _ hallow ih σ hcompat
      subst hτ
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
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
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      refine .shrLoan rfl ih ?_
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
      simp only [BC.Value.substLifetimes, map_rename_map_ofOpt]
      refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ)
        (BC.AdtLftForgettable.substLifetimes σ hlft)
        (fun j hj hC => ?_)
      have harg := ih (σ := σ) j (by simpa using hj) hC
      simp only [Finset.image_empty] at harg
      simpa only [List.getElem_map] using harg
  case fstruct =>
      intros
      rename_i hτ hd hlenα hlenτ hone hex hτf _ ih σ hcompat
      subst hτ
      simp only [BC.Value.substLifetimes, map_rename_map_ofOpt]
      refine .struct rfl hd (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ) hone hex
        (by simpa using BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hτf) (fun k hk => ?_)
      have hfield := ih (σ := σ) k (by simpa using hk)
      simpa only [List.getElem_map] using hfield
  case fcons =>
      intros
      rename_i hτ hd hlenτ hn hlenυ hfields ih σ hcompat
      subst hτ
      simp only [BC.Value.substLifetimes]
      refine .cons rfl hd (by simpa only [List.length_map] using hlenτ) hn
        (by simpa only [List.length_map] using hlenυ) (fun k hk => ?_)
      have hfield := ih (σ := σ) k (by simpa using hk)
      simpa only [List.getElem_map] using hfield
  case fbot =>
      intros
      rename_i hτ σ hcompat
      subst hτ
      simp only [BC.Value.substLifetimes]
      exact .bot rfl

  case fnPtr =>
      /- As `sFnPtr`. -/
      intro Γ Γ_fb Γ' Γ₃ Α _ v₀ v₁ γ δ n n' C C' τs τs' τ τ' βs ιs hγ hΓ_fb hv₀ hv₁
        hlen hfr hC' hΓ' hδ hΓ₃ hιlen hιlive hC hsat _ _ ihargs ihret σ hcompat
      subst hΓ_fb
      unfold BC.Value.replaceDead at hv₀ hv₁
      subst hΓ' hΓ₃
      obtain ⟨γ', σγ, hcγ, hγ', hv₀', hv₁', hΓγ⟩ := hcompat.fnPtr_substDead_setup hγ
      have hsub₀ := BC.Value.allLifetimes_mapOpt_substDead_subset Γ γ v₀
      have hsub₁ := BC.Value.allLifetimes_mapOpt_substDead_subset Γ γ v₁
      rw [hv₀] at hsub₀ hv₀'
      rw [hv₁] at hsub₁ hv₁'
      rw [BC.Value.substLifetimes_fnPtr] at hv₀' hv₁'
      have hcomp₀ := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C) (τs := τs) (τ := τ)
      have hcomp₁ := BC.Value.allLifetimes_fnPtr_components (n := n') (C := C') (τs := τs')
        (τ := τ')
      let R := (BC.Value.fnPtr n C τs τ).allLifetimes ∪ (BC.Value.fnPtr n' C' τs' τ').allLifetimes
      have hR : ∀ x ∈ BC.LftVarConstraint.lifetimes C', x ∈ R :=
        fun x hx => Finset.mem_union_right _ (hcomp₁.1 x hx)
      have hγlive : γ ∈ (Γ.freshBelow γ).lifetimes := by
        simp only [BC.LftCtx.lifetimes, BC.LftCtx.freshBelow, Finset.mem_union,
          Finset.mem_insert, true_or]
      have hRsub : ∀ x ∈ R, x ∈ (Γ.freshBelow γ).lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · rcases Finset.mem_insert.mp (hsub₀ hx) with rfl | hx
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hγlive)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
        · rcases Finset.mem_insert.mp (hsub₁ hx) with rfl | hx
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hγlive)
          · exact Finset.mem_union_right _ hx
      have hfrR : BC.Fresh n' βs ((Γ.freshBelow γ).lifetimes ∪ R) := by
        refine hfr.mono fun x hx => ?_
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
        · exact hRsub x hx
      obtain ⟨γs, σ', hγs, hmap, hagree, -, hc', hctx⟩ :=
        hcγ.fnPtr_renaming_avoid ((v₀.substLifetimes σ).allLifetimes ∪
          (v₁.substLifetimes σ).allLifetimes) hR hfrR
      rw [hΓγ] at hctx hγs
      -- `δ ↦ δ'`
      set Γ'' := (Γ.freshBelow γ).extend βs
        (BC.LftVarConstraint.openFree (βs.map some) C') with hΓ''
      set Γ''σ := ((BC.LftCtx.substLifetimes σ Γ).freshBelow γ').extend γs
        (BC.LftVarConstraint.openFree (γs.map some)
          (BC.LftVarConstraint.substLifetimes σγ C')) with hΓ''σ
      have hctx' : Γ''.substLifetimes σ' = Γ''σ := by rw [← hc'.tight_eq]; exact hctx
      obtain ⟨δ', hδ'⟩ := BC.Lifetime.exists_fresh (Γ''.lifetimes.image σ' ∪ R.image σ' ∪
        Γ''σ.lifetimes ∪ (v₀.substLifetimes σ).allLifetimes ∪ (v₁.substLifetimes σ).allLifetimes)
      simp only [Finset.mem_union, not_or] at hδ'
      obtain ⟨⟨⟨⟨hδ'Γ, hδ'R⟩, hδ'Γσ⟩, hδ'v₀⟩, hδ'v₁⟩ := hδ'
      simp only [Finset.mem_union, not_or] at hδ
      obtain ⟨⟨hδΓ'', hδv₀⟩, hδv₁⟩ := hδ
      have hδl : δ ∉ Γ''.live := fun h => hδΓ'' (by
        simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl h))
      have hδ'l : δ' ∉ Γ''.live.image σ' := fun h => hδ'Γ (by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_image_of_mem σ' (by
          simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hy)))
      obtain ⟨σδ, -, hagreeδ, hcδ, hctxδ⟩ := hc'.freshBelow_renaming hδl hδ'l
      have hδfr : δ ∉ (Γ.freshBelow γ).lifetimes ∧ δ ∉ βs := by
        obtain ⟨C₁, τs₁, τ₁, -, hC₁, -, -⟩ := BC.Value.mapOptLifetimes_eq_fnPtr hv₁
        subst hC₁
        exact BC.fnPrem_δ_fresh hC' hδΓ''
      have hβlive : ∀ b ∈ βs, b ∈ Γ''.live := by
        obtain ⟨C₁, τs₁, τ₁, -, hC₁, -, -⟩ := BC.Value.mapOptLifetimes_eq_fnPtr hv₁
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
        exact Or.inl (Or.inl (hβlive b hb))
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
      have hopen : ∀ (l : List Lifetime) (x : BC.Value), (∀ y ∈ x.allLifetimes, y ∈ R) →
          (x.openBody (l.map some)).substLifetimes σδ =
            (x.substLifetimes σγ).openBody ((l.map σδ).map some) := fun l x hx => by
        rw [BC.Value.substLifetimes_openBody,
          BC.Value.substLifetimes_congr x (fun y hy => hagreeR y (hx y hy))]
      have hfr' : BC.Fresh n' γs (((BC.LftCtx.substLifetimes σ Γ).freshBelow γ').lifetimes ∪
          (v₀.substLifetimes σ).allLifetimes ∪ (v₁.substLifetimes σ).allLifetimes) := by
        refine hγs.mono fun x hx => ?_
        simp only [Finset.mem_union] at hx ⊢
        rcases hx with (h | h) | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      rw [hcompat.tight_eq]
      refine .fnPtr (ιs := ιs.map σδ) hγ' rfl hv₀'.symm hv₁'.symm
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
      simp only [BC.Value.substLifetimes]
      exact .fnPtr rfl
  case sharedResLoan =>
      intros
      rename_i hv hw ha hb hp hc hf ihc ihf σ _
      subst_vars
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .sharedResLoan rfl rfl rfl (BC.LftLe.substLifetimesTight σ ha)
        (BC.LftLe.substLifetimesTight σ hb) (BC.Compat.substLifetimes σ hp)
        ((ihc (σ := σ)).shared_change_alpha _) ihf
  case sharedResLoanActivate =>
      intros
      rename_i hv hw hd hpc hcf σ _
      subst_vars
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .sharedResLoanActivate rfl rfl rfl (BC.LftDead.substLifetimesTight σ hd)
        (BC.Compat.substLifetimes σ hpc) (BC.Compat.substLifetimes σ hcf)
  case sharedBot =>
      intros
      rename_i h₀ h₁ hc σ _
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .sharedBot rfl rfl rfl (BC.Compat.substLifetimes σ hc)
  case sharedShrLoanLeft =>
      intros
      rename_i h₀ h₁ _ ih σ _
      subst_vars
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .sharedShrLoanLeft rfl rfl rfl ih
  case sharedMutLoanRight =>
      intros
      rename_i h₀ h₁ _ ih σ _
      subst_vars
      have ih := ih (σ := σ) (hcompat := inferInstance)
      rw [BC.LftCtx.substLifetimesTight_kill σ] at ih
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .sharedMutLoanRight rfl rfl rfl ih


private theorem BC.SharedSubtype.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {τ τ' : BC.Value}
    [hcompat : LftSubstCompat σ Γ]
    (h : BC.SharedSubtype D Δ.toBC Γ τ τ') :
    BC.SharedSubtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
      (τ.substLifetimes σ) (τ'.substLifetimes σ) :=
  (BC.substLifetimesBlock (Δ := Δ)).1 h (σ := σ)

private theorem BC.substLifetimesBoth {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {τ τ' : BC.Value}
    [hcompat : LftSubstCompat σ Γ]
    (h : BC.Subtype D Δ.toBC Γ Α τ τ') :
    BC.Subtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
      (Α.image (Option.map σ))
      (τ.substLifetimes σ) (τ'.substLifetimes σ) :=
  (BC.substLifetimesBlock (Δ := Δ)).2 h (σ := σ)

private theorem BC.Subtype.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {τ τ' : BC.Value}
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
    {τ : BC.Value} (h : BC.Forgettable D Δ.toBC Γ Α inside τ) :
    BC.Forgettable D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
      (Α.image (Option.map σ)) inside (τ.substLifetimes σ) := by
  refine BC.Forgettable.recSub
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun Γ Α inside τ _ =>
      ∀ [hcompat : LftSubstCompat σ Γ],
      BC.Forgettable D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
        (Α.image (Option.map σ)) inside (τ.substLifetimes σ))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight
    ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?covariant ?contravariant ?invariant
    ?fvar ?fbox ?ftuple ?flit ?fmutBorrow ?fshrBorrow
    ?fmutLoan ?fshrLoan ?fresBorrow ?fresLoan ?fadt ?fcons ?fstruct ?fbot ?ffnPtr ?fsymbolic ?fifThenElse h
  case literalValue | symbolicElim | symbolicSubtype | ifThenElse | fnPtr =>
      intros; trivial
  case ffnPtr =>
      intros
      rename_i hv hcompat
      subst hv
      simp only [BC.Value.substLifetimes]
      exact .fnPtr rfl
  case fsymbolic =>
      intros
      rename_i hs hcompat
      subst hs
      simp only [BC.Value.substLifetimes]
      exact .symbolic rfl
  case fifThenElse =>
      intros
      rename_i hs h₀ h₁ ih₀ ih₁ hcompat
      subst hs
      simp only [BC.Value.substLifetimes]
      exact .ifThenElse rfl ih₀ ih₁
  case refl | transRule | mutBorrow | shrBorrow | mutLoan | shrLoan
  | resLoan | resBorrow | resLoanActivate | resBorrowActivate | resLoanDeadRight | resBorrowRight
  | shrLoanSubsumed
  | box | tuple | bot
  | mutLoanDeadLeft
  | shrLoanDeadLeft | mutLoanRight | mutLoanSame | shrLoanRight
  | adt | cons | consAdt | adtStruct
  | covariant | contravariant | invariant => intros; trivial
  case fresLoan =>
      intro Γ Α inside v α β p c f hv hc hf ihc ihf hcompat
      subst hv
      have hfuture := ihf (hcompat := inferInstance)
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename] at hfuture ihc ⊢
      exact .resLoan rfl ihc hfuture
  case fresBorrow =>
      intro Γ Α inside v α β p f hv hf ih hcompat
      subst hv
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename] at ih ⊢
      exact .resBorrow rfl ih
  case fvar =>
      intros
      rename_i hτ hconstraint hcompat
      subst hτ
      simp only [BC.Value.substLifetimes]
      exact .var rfl hconstraint
  case fbox =>
      intros
      rename_i hτ _ ih hcompat
      subst hτ
      simp only [BC.Value.substLifetimes]
      exact .box rfl ih
  case ftuple =>
      intros
      rename_i hτ _ ih hcompat
      subst hτ
      simp only [BC.Value.substLifetimes]
      exact .tuple rfl (fun i hi => by
        have hcomponent := ih i (by simpa using hi)
        simpa only [List.getElem_map] using hcomponent)
  case flit =>
      intros
      rename_i hτ hcompat
      subst hτ
      simp only [BC.Value.substLifetimes]
      exact .lit rfl
  case fmutBorrow =>
      intros
      rename_i hτ hsub _ _ ihinner hcompat
      subst hτ
      have hsub' := BC.Subtype.substLifetimes σ hsub
      rw [BC.LftCtx.substLifetimesTight_kill σ] at hsub'
      simp only [Finset.image_empty] at hsub'
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .mutBorrow rfl hsub' ihinner.change_alpha_inside
  case fshrBorrow =>
      intros
      rename_i hτ hcompat
      subst hτ
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .shrBorrow rfl
  case fmutLoan =>
      intros
      rename_i hτ _ hallow ih hcompat
      subst hτ
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .mutLoan rfl ih
        (hallow.imp_right (BC.LftDead.substLifetimesTight σ))
  case fshrLoan =>
      /- Forgettable-SharedLoan's third disjunct travels with the index: the
         subsuming lifetime `γ ∈ Α` becomes `γ.map σ ∈ Α.image (Option.map σ)`. -/
      intros
      rename_i hτ _ hallow ih hcompat
      subst hτ
      rw [Finset.image_insert] at ih
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      refine .shrLoan rfl ih ?_
      rcases hallow with hin | hdead | ⟨γ, hγ, hle⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl (BC.LftDead.substLifetimesTight σ hdead))
      · exact Or.inr (Or.inr
          ⟨γ.map σ,
            Finset.mem_image_of_mem (Option.map σ) hγ,
            BC.LftLe.substLifetimesTight σ hle⟩)
  case fadt =>
      intros
      rename_i hτ hd hlenα hlenτ hlft _ ih hcompat
      subst hτ
      simp only [BC.Value.substLifetimes, map_rename_map_ofOpt]
      refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ)
        (BC.AdtLftForgettable.substLifetimes σ hlft)
        (fun j hj hC => ?_)
      have harg := ih j (by simpa using hj) hC
      simp only [Finset.image_empty] at harg
      simpa only [List.getElem_map] using harg
  case fstruct =>
      intros
      rename_i hτ hd hlenα hlenτ hone hex hτf _ ih hcompat
      subst hτ
      simp only [BC.Value.substLifetimes, map_rename_map_ofOpt]
      refine .struct rfl hd (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ) hone hex
        (by simpa using BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hτf) (fun k hk => ?_)
      have hfield := ih k (by simpa using hk)
      simpa only [List.getElem_map] using hfield
  case fcons =>
      intros
      rename_i hτ hd hlenτ hn hlenυ hfields ih hcompat
      subst hτ
      simp only [BC.Value.substLifetimes]
      refine .cons rfl hd (by simpa only [List.length_map] using hlenτ) hn
        (by simpa only [List.length_map] using hlenυ) (fun k hk => ?_)
      have hfield := ih k (by simpa using hk)
      simpa only [List.getElem_map] using hfield
  case fbot =>
      intros
      rename_i hτ hcompat
      subst hτ
      simp only [BC.Value.substLifetimes]
      exact .bot rfl


/-- `σ(m)`: the renaming of the lifetime of a `shared-exists` mode. -/
private def ExtSubtypeMode.rename (σ : Lifetime → Lifetime) : BC.ExtSubtypeMode → BC.ExtSubtypeMode
  | .sharedExists ρ => .sharedExists (ρ.map σ)
  | m => m

/-- An injective map agrees with a permutation on any finite set. -/
private theorem exists_perm_agree {σ : Lifetime → Lifetime} (hσ : Function.Injective σ)
    (S : Finset Lifetime) : ∃ π : Equiv.Perm Lifetime, ∀ x ∈ S, π x = σ x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a S ha ih =>
    obtain ⟨π, hπ⟩ := ih
    refine ⟨π.trans (Equiv.swap (π a) (σ a)), fun x hx => ?_⟩
    rw [Equiv.trans_apply]
    rcases Finset.mem_insert.mp hx with rfl | hx
    case inl => exact Equiv.swap_apply_left _ _
    case inr =>
      have hxa : x ≠ a := fun he => ha (he ▸ hx)
      rw [hπ x hx]
      apply Equiv.swap_apply_of_ne_of_ne
      · rw [← hπ x hx]
        exact fun he => hxa (π.injective he)
      · exact fun he => hxa (hσ he)

/-- Renaming a lifetime context only depends on the renaming of its lifetimes. -/
private theorem BC.LftCtx.substLifetimes_congr_of {σ σ' : Lifetime → Lifetime}
    {Γ : BC.LftCtx} (h : ∀ x ∈ Γ.lifetimes, σ x = σ' x) :
    BC.LftCtx.substLifetimes σ Γ = BC.LftCtx.substLifetimes σ' Γ := by
  apply BorrowCheck.BC.LftCtx.ext
  · exact Finset.image_congr (fun x hx => h x (by
      simp only [BC.LftCtx.lifetimes, Finset.mem_union]
      exact Or.inl (Or.inl (Finset.mem_coe.mp hx))))
  · exact Finset.image_congr (fun x hx => h x (by
      simp only [BC.LftCtx.lifetimes, Finset.mem_union]
      exact Or.inl (Or.inr (Finset.mem_coe.mp hx))))
  · refine Finset.image_congr (fun c hc => ?_)
    have hc' := Finset.mem_coe.mp hc
    have hs : c.shorter ∈ Γ.lifetimes := by
      simp only [BC.LftCtx.lifetimes, BC.LftConstraint.lifetimes, Finset.mem_union,
        Finset.mem_image]
      exact Or.inr (Or.inl ⟨c, hc', rfl⟩)
    have hl : c.longer ∈ Γ.lifetimes := by
      simp only [BC.LftCtx.lifetimes, BC.LftConstraint.lifetimes, Finset.mem_union,
        Finset.mem_image]
      exact Or.inr (Or.inr ⟨c, hc', rfl⟩)
    simp only [BC.LftConstraint.substLifetimes, h _ hs, h _ hl]

/-- Lifetime renaming along an injective map transports extended subtyping in `ext(Γ)`: the
    map agrees with a permutation on the lifetimes of the context, of `Α`, of the mode and of
    the two types, along which the derivation is renamed (`BC.ExtSubtype.substLifetimes`). -/
private theorem BC.ExtSubtype.substLifetimes_ext {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime) (hinj : Function.Injective σ)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {τ τ' : BC.Value}
    [hcompat : LftSubstCompat σ Γ]
    (h : BC.ExtSubtype D Δ.toBC (.ext Γ) Α m τ τ') :
    BC.ExtSubtype D Δ.toBC (.ext (BC.LftCtx.substLifetimesTight σ Γ))
      (Α.image (Option.map σ)) (ExtSubtypeMode.rename σ m)
      (τ.substLifetimes σ) (τ'.substLifetimes σ) := by
  obtain ⟨π, hπ⟩ := exists_perm_agree hinj (Γ.lifetimes ∪ τ.allLifetimes ∪ τ'.allLifetimes ∪
    Α.biUnion (fun β => β.toList.toFinset) ∪
    (match m with
      | .sharedExists r => r.toList.toFinset
      | _ => ∅))
  have hr := (BC.ExtSubtype.substLifetimes (D := D) (Δ := Δ.toBC) π).1 h
  have hctx : (BC.ExtLftCtx.ext Γ).substLifetimes π =
      .ext (BC.LftCtx.substLifetimesTight σ Γ) := by
    rw [BC.LftCtx.substLifetimesTight_eq hcompat Γ.frozenLive]
    simp only [BC.ExtLftCtx.substLifetimes, BC.ExtLftCtx.ext, Finset.image_empty]
    rw [BC.LftCtx.substLifetimes_congr_of (fun x hx => hπ x (by simp [hx]))]
  have hΑ : Α.image (Option.map π) = Α.image (Option.map σ) := by
    refine Finset.image_congr (fun β hβ => ?_)
    rcases β with _ | x
    case none => rfl
    case some =>
      have hx : x ∈ Α.biUnion (fun β => β.toList.toFinset) :=
        Finset.mem_biUnion.mpr ⟨some x, Finset.mem_coe.mp hβ, by simp⟩
      simp only [Option.map_some, hπ x (by simp [hx])]
  have hm : m.substLifetimes π = ExtSubtypeMode.rename σ m := by
    cases m with
    | regular => rfl
    | fnptr => rfl
    | sharedStrict => rfl
    | sharedExists r =>
      rcases r with _ | x
      case none => rfl
      case some =>
        simp only [BC.ExtSubtypeMode.substLifetimes, ExtSubtypeMode.rename, Option.map_some,
          hπ x (by simp)]
  rw [hctx, hΑ, hm, BC.Value.substLifetimes_congr τ (fun x hx => hπ x (by simp [hx])),
    BC.Value.substLifetimes_congr τ' (fun x hx => hπ x (by simp [hx]))] at hr
  exact hr

private theorem subtypeSequence.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime) (hinj : Function.Injective σ)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {τ_f : BC.Value} {τs : List BC.Value}
    [hcompat : LftSubstCompat σ Γ]
    (h : subtypeSequence D Δ (.ext Γ) Α τ_f τs) :
    subtypeSequence D Δ (.ext (BC.LftCtx.substLifetimesTight σ Γ))
      (Α.image (Option.map σ))
      (τ_f.substLifetimes σ)
      (τs.map (BC.Value.substLifetimes σ)) := by
  induction τs generalizing τ_f with
  | nil => trivial
  | cons τ τs ih =>
      have h₁ := h.1
      rw [BC.ExtLftCtx.seal_ext] at h₁
      refine ⟨?_, ih h.2⟩
      rw [BC.ExtLftCtx.seal_ext]
      exact BC.ExtSubtype.substLifetimes_ext σ hinj h₁

private theorem CompatType.substLifetimes
    (σ : Lifetime → Lifetime) {v : Value} {τ : BC.Value}
    (h : CompatType D v τ) :
    CompatType D (v.substLifetimes σ) (τ.substLifetimes σ) := by
  have he := ToBC.substLifetimes σ (v := v) rfl
  simpa only [CompatType, he] using BC.Compat.substLifetimes σ h

private theorem HasType.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value} {τ : BC.Value}
    [hcompat : LftSubstCompat σ Γ]
    (h : HasType D Δ Γ Α v τ) :
    HasType D Δ (BC.LftCtx.substLifetimesTight σ Γ) (Α.image (Option.map σ))
      (v.substLifetimes σ) (τ.substLifetimes σ) := by
  -- TODO(exadt-w3): renaming of `has_type` (extended subtyping in `⟨Γ, X, ∅⟩` with
  -- `X ⊆ hidden(v)`): `BC.ExtSubtype.substLifetimes_ext` generalized to bindable sets
  -- (`X` renamed to `σ(X) ⊆ hidden(σ(v))`, as for `pinnedView_substLifetimes`).
  sorry

private theorem Forgettable.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    [hcompat : LftSubstCompat σ Γ]
    {v : Value} (h : Forgettable₀ D Δ (.ext Γ) Α inside v) :
    Forgettable₀ D Δ (.ext (BC.LftCtx.substLifetimesTight σ Γ)) (Α.image (Option.map σ))
      inside (v.substLifetimes σ) := by
  -- TODO(exadt-w3): renaming of LLBC^α forgettability: the previous induction on `h`, with
  -- the context generalized to `ext(Γ) ∪ {μ ≤ η⃗}` (Forgettable-Adt) and `μ^?` generalized
  -- (Forgettable-MutableBorrow/-ReservedLoan check their content at `μ^? = β`); the BC
  -- premises are now extended forgettability/subtyping (renaming of `BC.ExtForgettable`, by
  -- induction as `BC.Forgettable.substLifetimes`, and `BC.ExtSubtype.substLifetimes_ext`, both
  -- generalized to these contexts).
  exact sorry

/-- Substituting lifetimes preserves deep frozenness: a frozen lifetime of `Γ` is
    mapped by `σ` to a frozen lifetime of `Γ₂`, and bottom annotations are layout-only
    witnesses that `BCValueAllFrozenDeep` ignores. -/
private theorem BCValueAllFrozenDeep.substLifetimes₂
    {Γ Γ₂ : BC.LftCtx} {σ : Lifetime → Lifetime} {τ : BC.Value}
    (hmaps : ∀ α ∈ Γ.frozen, σ α ∈ Γ₂.frozen)
    (hfrozen : BCValueAllFrozenDeep Γ τ) :
    BCValueAllFrozenDeep Γ₂ (τ.substLifetimes σ) := by
  rw [BC.Value.substLifetimes_eq_mapOpt]
  refine BCValueAllFrozenDeep.mapOpt₂ rfl (fun α hα => ?_) τ hfrozen
  rcases α with _ | a
  · exact hα.elim
  · exact hmaps a hα

/-- The LLBCα counterpart of `BCValueAllFrozenDeep.substLifetimes₂`. -/
private theorem Value.Frozen.substLifetimes₂
    {Γ Γ₂ : BC.LftCtx} {σ : Lifetime → Lifetime} {v : Value}
    (hmaps : ∀ α ∈ Γ.frozen, σ α ∈ Γ₂.frozen)
    (hfrozen : v.Frozen Γ) :
    (v.substLifetimes σ).Frozen Γ₂ := by
  have hopt : ∀ {α : Option Lifetime},
        BC.LftFrozenOpt Γ α → BC.LftFrozenOpt Γ₂ (α.map σ) := by
    intro α hα
    cases α with
    | none => exact (hα : False).elim
    | some α => exact hmaps α hα
  have hbc : ∀ {τs : List BC.Value},
        (∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ) →
        ∀ ρ ∈ τs.map (BC.Value.substLifetimes σ),
          BCValueAllFrozenDeep Γ₂ ρ := by
    intro τs hall ρ hmem
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hmem
    exact BCValueAllFrozenDeep.substLifetimes₂ hmaps (hall τ hτ)
  have hlft : ∀ {γs : List (Option Lifetime)},
        (∀ γ ∈ γs, BC.LftFrozenOpt Γ γ) →
        ∀ δ ∈ γs.map (Option.map σ), BC.LftFrozenOpt Γ₂ δ := by
    intro γs hall δ hmem
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hmem
    exact hopt (hall γ hγ)
  have key : ∀ n, ∀ {v : Value}, sizeOf v < n →
        v.Frozen Γ → (v.substLifetimes σ).Frozen Γ₂ := by
    intro n
    induction n with
    | zero =>
          intro v hsize
          omega
    | succ n ih =>
          have hvals : ∀ vs : List Value, Values.Frozen Γ vs →
              sizeOf vs < n →
              Values.Frozen Γ₂ (vs.map (Value.substLifetimes σ)) := by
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
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.2⟩
          | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
              simp only [Value.substLifetimes, Value.Frozen] at hfrozen ⊢
              exact ⟨hmaps a₀ hfrozen.1,
                hopt hfrozen.2.1, hmaps b₀ hfrozen.2.2.1,
                hopt hfrozen.2.2.2.1,
                ih (by simp at hsize; omega) hfrozen.2.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.2.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.2.2.2.2.2.1, hbc hfrozen.2.2.2.2.2.2.2⟩
          | resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f =>
              simp only [Value.substLifetimes, Value.Frozen] at hfrozen ⊢
              exact ⟨hmaps a₀ hfrozen.1,
                hmaps α hfrozen.2.1,
                hmaps b₀ hfrozen.2.2.1, hopt hfrozen.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.2.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.2.2.2.2.2.1,
                hbc hfrozen.2.2.2.2.2.2.2⟩
          | ghost c ηs =>
              simp only [Value.substLifetimes, Value.Frozen] at hfrozen ⊢
              exact ih (by simp at hsize; omega) hfrozen
          | activatedResLoan α p t β f c =>
              simp only [Value.substLifetimes, Value.Frozen] at hfrozen ⊢
              exact ⟨hopt hfrozen.1, hopt hfrozen.2.1, ih (by simp at hsize; omega) hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.2.2.2.2⟩
          | activatedResBorrow α p β f c =>
              simp only [Value.substLifetimes, Value.Frozen] at hfrozen ⊢
              exact ⟨hopt hfrozen.1, hopt hfrozen.2.1, ih (by simp at hsize; omega) hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.2.2.2⟩
          | cyclicResLoan vis ℓ Α_c b₀ β f ts c =>
              simp only [Value.substLifetimes, Value.Frozen] at hfrozen ⊢
              exact ⟨hmaps b₀ hfrozen.1,
                hmaps β hfrozen.2.1,
                ih (by simp at hsize; omega) hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.2.2.1, hbc hfrozen.2.2.2.2⟩
          | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
              simp only [Value.substLifetimes, Value.Frozen] at hfrozen ⊢
              exact ⟨hmaps b₀ hfrozen.1, hopt hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.2.2.2.1,
                hbc hfrozen.2.2.2.2.2⟩
          | lit _ => simp only [Value.substLifetimes, Value.Frozen]
          | fnPtr f τs τ_fn τ_fn_0 =>
              simp only [Value.substLifetimes, Value.Frozen] at hfrozen ⊢
              refine ⟨fun ρ hmem => ?_, BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.2⟩
              obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hmem
              exact BCValueAllFrozenDeep.substLifetimes₂ hmaps (hfrozen.1 τ hτ)
          | var name inner =>
              change inner.Frozen Γ at hfrozen
              simp only [Value.substLifetimes]
              change (inner.substLifetimes σ).Frozen Γ₂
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
              refine ⟨hmaps α₀ hfrozen.1,
                hmaps α hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.2.1,
                hbc hfrozen.2.2.2⟩
          | mutBorrow _ α₀ α τ_p_0 τ_p inner =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimes, Value.Frozen]
              exact ⟨hmaps α₀ hfrozen.1,
                hopt hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.2.2.1,
                ih (by simp_all; omega) hfrozen.2.2.2.2⟩
          | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimes, Value.Frozen]
              exact ⟨hopt hfrozen.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.2.2.2⟩
          | cyclicMutLoan _ _ _ α τ_f τs =>
              -- `Value.Frozen` of a cyclic mutable loan is `False`.
              simp only [Value.Frozen] at hfrozen
          | cyclicMutBorrow _ _ β τ_p_0 τ_p τ_c_0 τ_c inner =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimes, Value.Frozen]
              exact ⟨hopt hfrozen.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.2.2.2.1,
                ih (by simp_all; omega) hfrozen.2.2.2.2.2⟩
          | virtualMutLoan α₀ α inner τ_f τs =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimes, Value.Frozen]
              exact ⟨hmaps α₀ hfrozen.1,
                hmaps α hfrozen.2.1,
                ih (by simp_all; omega) hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.2.2.1,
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
              exact ⟨hmaps α₀ hfrozen.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.1,
                hopt hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.2.2⟩
          | deadShrBorrow α τ₀ τ =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimes, Value.Frozen]
              exact ⟨hopt hfrozen.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimes₂ hmaps hfrozen.2.2⟩
          | box inner =>
              change inner.Frozen Γ at hfrozen
              simp only [Value.substLifetimes]
              change (inner.substLifetimes σ).Frozen Γ₂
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
  exact key (sizeOf v + 1) (Nat.lt_succ_self _) hfrozen

/-- `BCValueAllFrozenDeep.substLifetimes₂` for a substitution fixing the frozen lifetimes. -/
private theorem BCValueAllFrozenDeep.substLifetimes
    {Γ : BC.LftCtx} {σ : Lifetime → Lifetime} {τ : BC.Value}
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hfrozen : BCValueAllFrozenDeep Γ τ) :
    BCValueAllFrozenDeep Γ (τ.substLifetimes σ) :=
  BCValueAllFrozenDeep.substLifetimes₂ (fun α hα => (hfixes α hα).symm ▸ hα) hfrozen

/-- The LLBCα counterpart of `BCValueAllFrozenDeep.substLifetimes`. It is stated
    as a `Frozen`-preservation rather than a syntactic equality because
    `frozen_value` puts no constraint on bottom annotations, which `subst` does
    rewrite. -/
private theorem Value.Frozen.substLifetimes
    {Γ : BC.LftCtx} {σ : Lifetime → Lifetime} {v : Value}
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hfrozen : v.Frozen Γ) :
    (v.substLifetimes σ).Frozen Γ :=
  Value.Frozen.substLifetimes₂ (fun α hα => (hfixes α hα).symm ▸ hα) hfrozen

private theorem BC.Value.AllFrozen.substCtx_fixed
    {Γ : BC.LftCtx} {σ : Lifetime → Lifetime} {τ : BC.Value}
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
  induction τ using BC.Value.induct with
  | symbolic => simp only [BC.Value.AllFrozen]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Value.AllFrozen] at hfrozen ⊢
      exact ⟨ih₀ hfrozen.1, ih₁ hfrozen.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Value.AllFrozen] at hfrozen ⊢
      exact ⟨hopt hfrozen.1, hopt hfrozen.2.1, ihp hfrozen.2.2.1, ihc hfrozen.2.2.2.1, ihf hfrozen.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Value.AllFrozen] at hfrozen ⊢
      exact ⟨hopt hfrozen.1, hopt hfrozen.2.1, ihp hfrozen.2.2.1, ihf hfrozen.2.2.2⟩
  | lit => simp only [BC.Value.AllFrozen]
  | fnPtr m C τs τ ihs ih =>
      simp only [BC.Value.AllFrozen] at hfrozen ⊢
      exact ⟨fun α hα => hcompat.mem_frozen hfixes hfrozenLive (hfrozen.1 α hα),
        fun τ hτ => ihs τ hτ (hfrozen.2.1 τ hτ), ih hfrozen.2.2⟩
  | var => simp only [BC.Value.AllFrozen]
  | tuple τs ihs =>
      simp only [BC.Value.AllFrozen] at hfrozen ⊢
      intro τ hmem
      exact ihs τ hmem (hfrozen τ hmem)
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BC.Value.AllFrozen] at hfrozen ⊢
      exact ⟨hopt hfrozen.1, ihp hfrozen.2.1, ihc hfrozen.2.2⟩
  | shrBorrow α τ ih
  | mutLoan α τ ih
  | shrLoan α τ ih =>
      simp only [BC.Value.AllFrozen] at hfrozen ⊢
      exact ⟨hopt hfrozen.1, ih hfrozen.2⟩
  | box τ ih =>
      simp only [BC.Value.AllFrozen] at hfrozen ⊢
      exact ih hfrozen
  | bot => simp only [BC.Value.AllFrozen]
  | adt T αs τs ihs =>
      simp only [BC.Value.AllFrozen] at hfrozen ⊢
      exact ⟨fun α hα => hopt (hfrozen.1 α hα),
        fun τ hτ => ihs τ hτ (hfrozen.2 τ hτ)⟩
  | cons T n τs υs ihτ ihυ =>
      simp only [BC.Value.AllFrozen] at hfrozen ⊢
      exact fun υ hυ => ihυ υ hυ (hfrozen υ hυ)

private theorem BC.Value.shape_substLifetimes
    (σ : Lifetime → Lifetime) (τ : BC.Value) :
    (τ.substLifetimes σ).shape = τ.shape := by
  induction τ using BC.Value.induct with
  | symbolic => simp only [BC.Value.substLifetimes, BC.Value.shape]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Value.substLifetimes, BC.Value.shape, ih₀]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Value.substLifetimes, BC.Value.shape, ihc]
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Value.substLifetimes, BC.Value.shape, ihp, ihf]
  | lit => simp only [BC.Value.substLifetimes, BC.Value.shape]
  | fnPtr m C τs τ ihs ih =>
      simp only [BC.Value.substLifetimes, BC.Value.shape, BC.Shape.fnPtr.injEq, ih, and_true]
      apply List.ext_getElem
      · simp
      · intro i hiMap hiSource
        have hi : i < τs.length := by simpa using hiSource
        simpa only [List.getElem_map] using ihs τs[i] (List.getElem_mem hi)
  | var => simp only [BC.Value.substLifetimes, BC.Value.shape]
  | tuple τs ihs =>
      simp only [BC.Value.substLifetimes, BC.Value.shape,
        BC.Shape.tuple.injEq]
      apply List.ext_getElem
      · simp
      · intro i hiMap hiSource
        have hi : i < τs.length := by simpa using hiSource
        simpa only [List.getElem_map] using
          ihs τs[i] (List.getElem_mem hi)
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BC.Value.substLifetimes, BC.Value.shape]
      rw [ihp, ihc]
  | shrBorrow α τ ih
  | box τ ih =>
      simp only [BC.Value.substLifetimes, BC.Value.shape]
      rw [ih]
  | mutLoan α τ ih
  | shrLoan α τ ih
  | bot τ ih =>
      simp only [BC.Value.substLifetimes, BC.Value.shape]
      exact ih
  | adt T αs τs ihs =>
      simp only [BC.Value.substLifetimes, BC.Value.shape,
        BC.Shape.adt.injEq]
      refine ⟨trivial, ?_⟩
      apply List.ext_getElem
      · simp
      · intro j hjMap hjSource
        have hj : j < τs.length := by simpa using hjSource
        simpa only [List.getElem_map] using ihs τs[j] (List.getElem_mem hj)
  | cons T n τs υs ihτ ihυ =>
      simp only [BC.Value.substLifetimes, BC.Value.shape,
        BC.Shape.adt.injEq]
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
private theorem BC.Value.AllFrozen.frozen_of_mem {Γ : BC.LftCtx} :
    ∀ τ : BC.Value, τ.AllFrozen Γ → ∀ x ∈ τ.lifetimes, x ∈ Γ.frozen := by
  have hlist : ∀ τs : List BC.Value,
      (∀ τ ∈ τs, τ.AllFrozen Γ → ∀ x ∈ τ.lifetimes, x ∈ Γ.frozen) →
      (∀ τ ∈ τs, τ.AllFrozen Γ) →
      ∀ x ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅, x ∈ Γ.frozen := by
    intro τs ih h x hx
    rcases (mem_foldl_union _ _ _ _).mp hx with hx | ⟨τ, hτ, hx⟩
    · simp at hx
    · exact ih τ hτ (h τ hτ) x hx
  intro τ
  induction τ using BC.Value.induct with
  | lit | var | symbolic => intro _ x hx; simp [BC.Value.lifetimes] at hx
  | bot τ _ => intro _ x hx; simp [BC.Value.lifetimes] at hx
  | tuple τs ih =>
      intro h x hx
      simp only [BC.Value.AllFrozen] at h
      simp only [BC.Value.lifetimes] at hx
      exact hlist τs ih h x hx
  | mutBorrow α p c ihp ihc =>
      intro h x hx
      simp only [BC.Value.AllFrozen] at h
      simp only [BC.Value.lifetimes, Finset.mem_union] at hx
      rcases hx with (hx | hx) | hx
      · exact BC.LftFrozenOptOrBound.mem_free h.1 x hx
      · exact ihp h.2.1 x hx
      · exact ihc h.2.2 x hx
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      intro h x hx
      simp only [BC.Value.AllFrozen] at h
      simp only [BC.Value.lifetimes, Finset.mem_union] at hx
      rcases hx with hx | hx
      · exact BC.LftFrozenOptOrBound.mem_free h.1 x hx
      · exact ih h.2 x hx
  | box τ ih =>
      intro h x hx
      simp only [BC.Value.AllFrozen] at h
      simp only [BC.Value.lifetimes] at hx
      exact ih h x hx
  | resBorrow α p β f ihp ihf =>
      intro h x hx
      simp only [BC.Value.AllFrozen] at h
      simp only [BC.Value.lifetimes, Finset.mem_union] at hx
      rcases hx with ((hx | hx) | hx) | hx
      · exact BC.LftFrozenOptOrBound.mem_free h.1 x hx
      · exact ihp h.2.2.1 x hx
      · exact BC.LftFrozenOptOrBound.mem_free h.2.1 x hx
      · exact ihf h.2.2.2 x hx
  | resLoan α p c β f ihp ihc ihf =>
      intro h x hx
      simp only [BC.Value.AllFrozen] at h
      simp only [BC.Value.lifetimes, Finset.mem_union] at hx
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · exact BC.LftFrozenOptOrBound.mem_free h.1 x hx
      · exact ihp h.2.2.1 x hx
      · exact ihc h.2.2.2.1 x hx
      · exact BC.LftFrozenOptOrBound.mem_free h.2.1 x hx
      · exact ihf h.2.2.2.2 x hx
  | adt T αs τs ih =>
      intro h x hx
      simp only [BC.Value.AllFrozen] at h
      simp only [BC.Value.lifetimes, Finset.mem_union] at hx
      rcases hx with hx | hx
      · simp only [List.mem_toFinset, List.mem_flatMap] at hx
        obtain ⟨α, hα, hx⟩ := hx
        exact BC.LftFrozenOptOrBound.mem_free (h.1 α hα) x
          (by simpa [BC.LftVar.freeLifetimes] using hx)
      · exact hlist τs ih h.2 x hx
  | cons T n τs υs _ ihυ =>
      intro h x hx
      simp only [BC.Value.AllFrozen] at h
      simp only [BC.Value.lifetimes] at hx
      exact hlist υs ihυ h x hx
  | fnPtr m C τs τ ihs ih =>
      intro h x hx
      simp only [BC.Value.AllFrozen] at h
      simp only [BC.Value.lifetimes, Finset.mem_union] at hx
      rcases hx with (hx | hx) | hx
      · exact h.1 x hx
      · exact hlist τs ihs h.2.1 x hx
      · exact ih h.2.2 x hx
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h x hx
      simp only [BC.Value.AllFrozen] at h
      simp only [BC.Value.lifetimes, Finset.mem_union] at hx
      rcases hx with hx | hx
      · exact ih₀ h.1 x hx
      · exact ih₁ h.2 x hx

/-- A renaming fixing the frozen lifetimes only changes, in a value whose
    inspected lifetimes are all frozen, the uninspected layout annotations
    (`⊥` contents and constructor type arguments). Bound lifetimes are never
    renamed, so this holds under binders too. -/
private theorem BC.Value.AllFrozen.layoutEquiv_subst {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {σ : Lifetime → Lifetime} (hD : D.WellFormed)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α) :
    ∀ τ : BC.Value, τ.AllFrozen Γ → τ.WellFormed D Δ →
      BC.Value.LayoutEquivalent D (τ.substLifetimes σ) τ := by
  intro τ hfrozen hwf
  rw [BC.Value.substLifetimes_eq_mapOpt]
  exact (BC.Value.layoutEquivalent_mapOptLifetimes hD (k := Option.map σ) rfl τ hwf.toL
    (hwf.closed _)
    (fun x hx => by
      simp only [Option.map_some, hfixes x (BC.Value.AllFrozen.frozen_of_mem τ hfrozen x hx)])).symm

private theorem BC.Value.AllFrozen.substEquiv {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {σ : Lifetime → Lifetime} {τ : BC.Value}
    [hcompat : LftSubstCompat σ Γ]
    (hD : D.WellFormed)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hfrozen : τ.AllFrozen Γ)
    (hwf : BC.Value.WellFormed D Δ.toBC τ) :
    let Γ' := BC.LftCtx.substLifetimesTight σ Γ
    BC.Subtype D Δ.toBC Γ' ∅ (τ.substLifetimes σ) τ ∧
    BC.Subtype D Δ.toBC Γ' ∅ τ (τ.substLifetimes σ) ∧
    BC.SharedSubtype D Δ.toBC Γ' (τ.substLifetimes σ) τ ∧
    BC.SharedSubtype D Δ.toBC Γ' τ (τ.substLifetimes σ) := by
  intro Γ'
  have hle := BC.Value.AllFrozen.layoutEquiv_subst hD hfixes _ hfrozen hwf
  have hwf' := BC.Value.WellFormed.substLifetimes σ hwf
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
    exact BC.LftDead.mem (fun hlive =>
      hnot (BC.LftCtx.mem_frozen_of_substLifetimesTight hfixes hlive))

/-- A lifetime substitution transports the coverage conjunct of the cyclic clauses,
    as it does the hidden shared loan's justification. -/
private theorem CyclicCover.substLifetimes (σ : Lifetime → Lifetime) {Γ Γ' : LftCtx}
    [hc : LftSubstCompat σ Γ] (hΓ' : Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ)
    {Α Α_c : BC.LftSet} {allowDead : Bool}
    (h : CyclicCover Γ Α Α_c allowDead) :
    CyclicCover Γ' (Α.image (Option.map σ))
      (Α_c.image (Option.map σ)) allowDead := by
  unfold CyclicCover
  rw [hΓ']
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

/-- Lifetime renaming transports a pinned shared view (`DMB`, `CMB`): a shared-strict
    chain with the budget `Lifetime`. -/
private theorem pinnedView_substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime) (hinj : Function.Injective σ) {Γ : BC.LftCtx}
    [hcompat : LftSubstCompat σ Γ] (hfrozenLive : Γ.frozen ⊆ Γ.live)
    {τ τ' : BC.Value}
    (h : Pin D Δ (.ext Γ) ∅ .sharedStrict τ τ') :
    Pin D Δ (.ext (BC.LftCtx.substLifetimesTight σ Γ)) ∅ .sharedStrict (τ.substLifetimes σ) (τ'.substLifetimes σ) := by
  /- Each step is renamed along a permutation agreeing with `σ` on the context and the
     endpoints of the whole pinned relation (`BC.ExtSubtype.substLifetimes`); the bound set
     `X` of a step becomes its image, which a pinned step may bind freely. -/
  obtain ⟨π, hπ⟩ := exists_perm_agree hinj (Γ.lifetimes ∪ τ.allLifetimes ∪ τ'.allLifetimes)
  have hctx : ∀ X : Finset Lifetime,
      ((BC.ExtLftCtx.ext Γ).withExists ((BC.ExtLftCtx.ext Γ).exists ∪ X)).substLifetimes π =
        (BC.ExtLftCtx.ext (BC.LftCtx.substLifetimesTight σ Γ)).withExists
          ((BC.ExtLftCtx.ext (BC.LftCtx.substLifetimesTight σ Γ)).exists ∪ X.image π) := by
    intro X
    rw [BC.LftCtx.substLifetimesTight_eq hcompat hfrozenLive]
    simp only [BC.ExtLftCtx.substLifetimes, BC.ExtLftCtx.ext, BC.ExtLftCtx.withExists,
      Finset.image_empty, Finset.empty_union]
    rw [BC.LftCtx.substLifetimes_congr_of (fun x hx => hπ x (by simp [hx]))]
  have hpin : Pin D Δ (.ext (BC.LftCtx.substLifetimesTight σ Γ)) ∅ .sharedStrict
      (τ.substLifetimes π) (τ'.substLifetimes π) := by
    clear hπ
    induction h with
    | refl => exact .refl _
    | tail _ hstep ih =>
      obtain ⟨X, m', hm', hX⟩ := hstep
      obtain rfl := Pin.StepMode.eq_sharedStrict hm'
      have hr := (BC.ExtSubtype.substLifetimes (D := D) (Δ := Δ.toBC) π).1 hX
      rw [hctx X, Finset.image_empty] at hr
      exact ih.trans (.of_step hr)
  rwa [BC.Value.substLifetimes_congr τ (fun x hx => hπ x (by simp [hx])),
    BC.Value.substLifetimes_congr τ' (fun x hx => hπ x (by simp [hx]))] at hpin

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
    (σ : Lifetime → Lifetime) (hinj : Function.Injective σ)
    {Γ Γ' : LftCtx}
    (hcompat : LftSubstCompat σ Γ)
    (hΓ' : Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ)
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead)
    (hvv : (Value.fnPtr f τs τ_fn τ_fn_0).AllValidLifetimes Γ) :
    ((Value.fnPtr f τs τ_fn τ_fn_0).substLifetimes σ).WellFormed D Δ
      Γ' (Α.image (Option.map σ))
      allowDead := by
  simp only [Value.WellFormed, Value.substLifetimes, LftCtx.lifetimes] at h ⊢
  rw [hΓ']
  obtain ⟨-, -, hv₀⟩ := hvv
  obtain ⟨f_d, hf, hlτ, n, C₀, τs_fn, τ', heq, hsigP, hwτ, hwfs, hsym, hvalid, hmove, hforget,
    hγ, hpin, hw₀, hshape⟩ := h
  subst heq
  have hpinT := BC.ExtSubtype.substLifetimes_ext (Δ := Δ) σ hinj (hcompat := hcompat) hpin
  rw [Finset.image_empty] at hpinT
  rw [hcompat.tight_eq] at hpinT ⊢
  have hliveT : ∀ a, BC.LftLive Γ a → BC.LftLive (Γ.substLifetimes σ) (σ a) :=
    fun a ha => hcompat.live_iff.mpr ha
  have hliveOpt : ∀ a : Option Lifetime, BC.LftLiveOpt Γ a →
      BC.LftLiveOpt (Γ.substLifetimes σ) (a.map σ) := by
    rintro (_ | a) ha
    · trivial
    · exact hliveT a ha
  have hτσ : ∀ τ : BC.Value, τ.substLifetimes σ = τ.mapOptLifetimes (Option.map σ) :=
    BC.Value.substLifetimes_eq_mapOpt σ
  -- ending the dead lifetimes commutes with the renaming
  have hendσ : ∀ τ : BC.Value, (τ.substLifetimes σ).endDeadLifetimes (Γ.substLifetimes σ) =
      (τ.endDeadLifetimes Γ).substLifetimes σ := by
    intro τ
    rw [hτσ, hτσ]
    unfold BC.Value.endDeadLifetimes
    refine BC.Value.mapOptLifetimesNoLayout_mapOpt (fun α => ?_) τ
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
  let S := if allowDead then τs.map (BC.Value.endDeadLifetimes Γ) else τs
  have hS : (if allowDead then (τs.map (BC.Value.substLifetimes σ)).map
        (BC.Value.endDeadLifetimes (Γ.substLifetimes σ))
      else τs.map (BC.Value.substLifetimes σ)) = S.map (BC.Value.substLifetimes σ) := by
    cases allowDead with
    | false => rfl
    | true =>
        simp only [if_true, S, List.map_map, Function.comp_def, hendσ]
  have hmapGet : ∀ (τs₀ : List BC.Value) (j : Nat) (τ_j : BC.Value),
      (τs₀.map (BC.Value.substLifetimes σ))[j]? = some τ_j →
      ∃ τ₀ : BC.Value, τs₀[j]? = some τ₀ ∧ τ_j = τ₀.substLifetimes σ := by
    intro τs₀ j τ_j hj
    rw [List.getElem?_map] at hj
    cases hτ₀ : τs₀[j]? with
    | none => simp [hτ₀] at hj
    | some τ₀ =>
        simp only [hτ₀, Option.map_some, Option.some.injEq] at hj
        exact ⟨τ₀, rfl, hj.symm⟩
  have hallMap : ∀ (τs₀ : List BC.Value) (x : Lifetime),
      x ∈ BC.Values.allLifetimes (τs₀.map (BC.Value.substLifetimes σ)) →
      x ∈ (BC.Values.allLifetimes τs₀).image σ := by
    intro τs₀ x hx
    rcases BC.Values.mem_foldl_allLifetimes_iff.mp hx with hx | ⟨v, hv, hxv⟩
    · simp at hx
    · obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hv
      rw [BC.Value.allLifetimes_substLifetimes] at hxv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxv
      exact Finset.mem_image_of_mem σ
        (BC.Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨τ, hτ, hy⟩))
  have hSsub : ∀ τ ∈ S, ∀ x ∈ τ.allLifetimes, x ∈ BC.Values.allLifetimes τs := by
    intro τ hτ x hx
    by_cases had : allowDead = true
    · simp only [S, had, if_true] at hτ
      obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
      by_contra hn
      exact not_mem_allLifetimes_endDead (fun h' => hn
        (BC.Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨τ₀, hτ₀, h'⟩))) hx
    · simp only [S, had, if_false, Bool.false_eq_true] at hτ
      exact BC.Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨τ, hτ, hx⟩)
  obtain ⟨hCv, -, -⟩ := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C₀)
    (τs := τs_fn) (τ := τ')
  -- the lifetimes of the constraints are live
  have hClive : ∀ x ∈ BC.LftVarConstraint.lifetimes C₀, BC.LftLive Γ x := fun x hx =>
    BC.Value.lifetimes_allLive hv₀ x (by
      simp only [BC.Value.lifetimes, Finset.mem_union]
      exact Or.inl (Or.inl hx))
  -- the signature condition
  obtain ⟨βs, κs, hfrβ, hlenκ, hsub, hvalsig⟩ := hsigP
  have hτsc : ∀ τ ∈ τs, τ.Closed := fun τ hτ => (hwfs τ hτ).closed
  have hSc : ∀ τ ∈ S, τ.Closed := by
    intro τ hτ
    by_cases had : allowDead = true
    · simp only [S, had, if_true] at hτ
      obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
      exact (BC.Value.wellFormed_mapOptLifetimesNoLayout hD _ (hwfs τ₀ hτ₀)).closed
    · simp only [S, had, if_false, Bool.false_eq_true] at hτ
      exact hτsc τ hτ
  let κm := if allowDead then κs.map Γ.endLft else κs
  let Rs := (f_d.sig βs κs τs).allLifetimes ∪ (f_d.sig βs κm S).allLifetimes ∪
    BC.Values.allLifetimes τs
  obtain ⟨γs, hγs⟩ := BC.Fresh.exists ((Γ.substLifetimes σ).lifetimes ∪ Rs.image σ) n
  have hlenβγ : βs.length = γs.length := by rw [hfrβ.1, hγs.1]
  obtain ⟨σs, hσsout, hσsmap⟩ := BC.Lifetime.exists_renaming_list hfrβ.2.1 hlenβγ σ
  have hβτs : ∀ x ∈ βs, ∀ τ ∈ τs, x ∉ τ.allLifetimes := fun x hx τ hτ hm =>
    hfrβ.not_mem hx (Finset.mem_union_right _
      (BC.Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨τ, hτ, hm⟩)))
  have hβS : ∀ x ∈ βs, ∀ τ ∈ S, x ∉ τ.allLifetimes := fun x hx τ hτ hm => by
    have := hSsub τ hτ x hm
    exact hfrβ.not_mem hx (Finset.mem_union_right _ this)
  have hsigσ : ∀ (κs₀ : List (Option Lifetime)) (τs₀ : List BC.Value),
      (∀ τ ∈ τs₀, τ.Closed) → (∀ x ∈ βs, ∀ τ ∈ τs₀, x ∉ τ.allLifetimes) →
      (∀ x ∈ (f_d.sig βs κs₀ τs₀).allLifetimes, x ∈ Rs) →
      (f_d.sig βs κs₀ τs₀).substLifetimes σ =
        f_d.sig γs (κs₀.map (Option.map σs)) (τs₀.map (BC.Value.substLifetimes σ)) := by
    intro κs₀ τs₀ hc₀ hβ₀ hR₀
    have hnotβ : ∀ x ∈ (f_d.sig βs κs₀ τs₀).allLifetimes, x ∉ βs := fun x hx hβ =>
      BC.FunDecl.not_mem_allLifetimes_sig f_d βs κs₀ τs₀ (Or.inl hβ) hx
    rw [BC.Value.substLifetimes_congr (f := σ) (g := σs) _ fun x hx =>
        (hσsout x (hnotβ x hx)).symm,
      BC.FunDecl.sig_substLifetimes_fresh hD hf hc₀ σs hσsmap hγs.2.1 ?_]
    · congr 1
      exact List.map_congr_left fun τ hτ => BC.Value.substLifetimes_congr τ fun x hx =>
        hσsout x fun hβ => hβ₀ x hβ τ hτ hx
    · intro x hx hm
      rw [BC.Value.allLifetimes_substLifetimes] at hm
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hm
      rw [hσsout y (hnotβ y hy)] at hx
      exact hγs.not_mem hx (Finset.mem_union_right _ (Finset.mem_image_of_mem σ (hR₀ y hy)))
  have hsigT : BC.SharedSubtype D Δ.toBC (Γ.substLifetimes σ)
      (f_d.sig γs (κs.map (Option.map σs)) (τs.map (BC.Value.substLifetimes σ)))
      ((BC.Value.fnPtr n C₀ τs_fn τ').substLifetimes σ) := by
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
        · simp [BC.LftCtx.endLft, BC.LftDead.empty]
        · by_cases hxβ : x ∈ βs
          · have hdΓ : BC.LftDead Γ (some x) := .mem fun hl => hfrβ.not_mem hxβ
              (Finset.mem_union_left _ ((BC.LftCtx.mem_lifetimes_iff_live _).mpr hl))
            have hσx : σs x ∈ γs := hσsmap ▸ List.mem_map_of_mem hxβ
            have hdT : BC.LftDead (Γ.substLifetimes σ) (some (σs x)) := .mem fun hl =>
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
      (if allowDead then (τs.map (BC.Value.substLifetimes σ)).map
        (BC.Value.endDeadLifetimes (Γ.substLifetimes σ))
      else τs.map (BC.Value.substLifetimes σ))).AllValidLifetimes (Γ.substLifetimes σ) := by
    have h' := BC.Value.AllValidLifetimes.mapOpt hliveOpt _ hvalsig
    rw [← hτσ, hsigσ κm S hSc hβS fun x hx =>
      Finset.mem_union_left _ (Finset.mem_union_right _ hx), hκm, ← hS] at h'
    exact h'
  have hfrT : BC.Fresh n γs ((Γ.substLifetimes σ).lifetimes ∪
      BC.Values.allLifetimes (τs.map (BC.Value.substLifetimes σ))) := by
    refine hγs.mono fun x hx => ?_
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_left _ hx
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hallMap τs x hx)
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem σ (Finset.mem_union_right _ hy))
  rw [BC.Value.substLifetimes_fnPtr] at hpinT hsigT ⊢
  refine ⟨f_d, hf, by simpa using hlτ, n, BC.LftVarConstraint.substLifetimes σ C₀,
    τs_fn.map (BC.Value.substLifetimes σ), τ'.substLifetimes σ, rfl,
    ⟨γs, κs.map (Option.map σs), hfrT, by simpa using hlenκ, hsigT, hvalT⟩,
    BC.Value.WellFormed.renameLifetimes σ hwτ, ?_, ?_, ?_, ?_, ?_, ?_, hpinT, ?_, ?_⟩
  · -- the type arguments are well formed
    intro τ hτ
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact BC.Value.WellFormed.renameLifetimes σ (hwfs τ₀ hτ₀)
  · -- symbols
    intro τ hτ
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    rw [hτσ, BC.Value.symbols_mapOptLifetimes]
    exact hsym τ₀ hτ₀
  · -- validity of the instantiation of the mode
    rw [hS]
    intro τ hτ
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    rw [hτσ]
    exact BC.Value.AllValidLifetimes.mapOpt hliveOpt τ₀ (hvalid τ₀ hτ₀)
  · -- move clauses
    intro j τ_j hj hm
    obtain ⟨τ₀, hτ₀, rfl⟩ := hmapGet τs j τ_j hj
    rw [hτσ]
    exact BC.Value.isMoveable.mapOpt rfl τ₀ (hmove j τ₀ hτ₀ hm)
  · -- forget clauses
    intro j τ_j hj hc
    obtain ⟨τ₀, hτ₀, rfl⟩ := hmapGet τs j τ_j hj
    have hτ₀mem : τ₀ ∈ τs := List.mem_of_getElem? hτ₀
    obtain ⟨βs', hfr', hF⟩ := hforget j τ₀ hτ₀ hc
    let R := (BC.Value.fnPtr n C₀ τs_fn τ').allLifetimes ∪ BC.Values.allLifetimes τs
    obtain ⟨γs₂, σ', hγs₂, -, hagree₂, hc', hctx⟩ := hcompat.fnPtr_renaming (C' := C₀) (R := R)
      (fun x hx => Finset.mem_union_left _ (hCv x hx)) (by rwa [← Finset.union_assoc])
    have hF' := BC.Forgettable.substLifetimes (Δ := Δ) σ' (hcompat := hc') hF
    rw [hctx, Finset.image_empty, BC.Value.substLifetimes_congr τ₀ fun x hx =>
      hagree₂ x (Finset.mem_union_right _
        (BC.Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨τ₀, hτ₀mem, hx⟩)))] at hF'
    refine ⟨γs₂, hγs₂.mono fun x hx => ?_, hF'⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ hx
      · rw [← BC.Value.substLifetimes_fnPtr, BC.Value.allLifetimes_substLifetimes] at hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem σ (Finset.mem_union_left _ hy))
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hallMap τs x hx)
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem σ (Finset.mem_union_right _ hy))
  · -- the `γ`-instances
    rw [hS]
    intro γ hγT j τ_j hj
    obtain ⟨τ₀, hτ₀, rfl⟩ := hmapGet S j τ_j hj
    have hτ₀mem : τ₀ ∈ S := List.mem_of_getElem? hτ₀
    have hlive₀ := BC.Value.lifetimes_allLive (hvalid τ₀ hτ₀mem)
    have hγT' : γ ∉ (Γ.substLifetimes σ).live := BC.LftCtx.fresh_iff.mp hγT
    obtain ⟨γs₀, hγs₀⟩ := BC.Fresh.exists (Γ.toLftCtx.lifetimes ∪
      (BC.Value.fnPtr n C₀ τs_fn τ').allLifetimes ∪ τ₀.allLifetimes) 1
    obtain ⟨γ₀, rfl⟩ := List.length_eq_one_iff.mp hγs₀.1
    have hγ₀X := hγs₀.not_mem (List.mem_singleton_self γ₀)
    simp only [Finset.mem_union, not_or, BC.LftCtx.mem_lifetimes_iff_live] at hγ₀X
    obtain ⟨⟨hγ₀Γ, hγ₀C⟩, hγ₀τ⟩ := hγ₀X
    obtain ⟨βs₀', τ'₀, hfr₀', hinst₀, hw', hmv, hfg₀⟩ :=
      hγ γ₀ (BC.LftCtx.fresh_iff.mpr hγ₀Γ) j τ₀ hτ₀
    -- re-choose the opened lifetimes away from the layout lifetimes of the type argument
    obtain ⟨βs₀, hfr₀, hinst, hfg⟩ := gammaClause_rechoose (D := D) (Δ := Δ.toBC) (Γ := Γ)
      (γ := γ₀) (X := (BC.Value.fnPtr n C₀ τs_fn τ').allLifetimes ∪ τ'₀.allLifetimes)
      τ₀.allLifetimes (P := f_d.forgetClause j = true)
      (fun x hx => Finset.mem_union_right _ hx) (fun x hx => Finset.mem_union_left _ (hCv x hx))
      (by rwa [← Finset.union_assoc]) hinst₀ hfg₀
    obtain ⟨ωs, hωs⟩ := BC.Fresh.exists (Γ.live.image σ ∪ {γ}) 1
    obtain ⟨ω, rfl⟩ := List.length_eq_one_iff.mp hωs.1
    have hω := hωs.not_mem (List.mem_singleton_self ω)
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hω
    obtain ⟨σγ, hσγ₀, hagreeγ, -, -, hωγ⟩ := hcompat.freshBelow_renaming_at hγ₀Γ hγT' hω.1 hω.2
    obtain ⟨γs₃, σ', hγs₃, hmap₃, hagree₃, hΓ₃, hc'', hctx₃⟩ :=
      hcompat.fnPtr_renaming_avoid (C' := C₀)
        (R := {γ₀} ∪ (BC.Value.fnPtr n C₀ τs_fn τ').allLifetimes ∪ τ'₀.allLifetimes ∪
          τ₀.allLifetimes) {γ, ω}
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
              · exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_union_right _ hx))
            · exact Finset.mem_union_right _ hx)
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
      refine BC.Value.substLifetimes_congr τ'₀ fun x hx => ?_
      by_cases hx₀ : x = γ₀
      · rw [hx₀, hσγ'₀, hσγ₀]
      · have hxR : x ∈ {γ₀} ∪ (BC.Value.fnPtr n C₀ τs_fn τ').allLifetimes ∪
            τ'₀.allLifetimes ∪ τ₀.allLifetimes :=
          Finset.mem_union_left _ (Finset.mem_union_right _ hx)
        by_cases hxγ : σ x = γ
        · rw [hωγ' x hx₀ (by rw [hagree₃ x hxR]; exact hxγ), hωγ x hx₀ hxγ]
        · rw [hagreeγ' x hx₀ (by rw [hagree₃ x hxR]; exact hxγ), hagree₃ x hxR,
            hagreeγ x hx₀ hxγ]
    have hσγlive : ∀ a, BC.LftLive (Γ.extend βs₀
        (BC.LftVarConstraint.openFree (βs₀.map some) C₀)) a → σγ' a = σ' a := fun a ha =>
      hagreeγ' a (fun he => hγ₀E (he ▸ ha))
        (fun he => hnotE γ hγT' hγγs (he ▸ Finset.mem_image_of_mem σ' ha))
    refine ⟨γs₃, τ'₀.substLifetimes σγ, ?_, ?_, BC.Value.WellFormed.renameLifetimes σγ hw', ?_,
      ?_⟩
    · -- freshness
      refine hγs₃.mono fun x hx => ?_
      rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_union.mp hx with hx | hx
        · rcases Finset.mem_union.mp hx with hx | hx
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
          · rw [Finset.mem_singleton] at hx
            subst hx
            exact Finset.mem_union_right _ (by simp)
        · rw [← BC.Value.substLifetimes_fnPtr, BC.Value.allLifetimes_substLifetimes] at hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem σ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ hy)))))
      · rw [BC.Value.allLifetimes_substLifetimes] at hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        by_cases hy₀ : y = γ₀
        · rw [hy₀, hσγ₀]
          exact Finset.mem_union_right _ (by simp)
        · by_cases hyγ : σ y = γ
          · rw [hωγ y hy₀ hyγ]
            exact Finset.mem_union_right _ (by simp)
          · rw [hagreeγ y hy₀ hyγ]
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem σ (Finset.mem_union_left _ (Finset.mem_union_right _ hy))))
    · -- the renamed `γ₀`-instance is the `replace_dead` instance at `γ` in the target
      rw [← hctx₃, hc''.tight_eq, ← BC.Value.substLifetimes_congr τ₀
        (fun x hx => hagree₃ x (Finset.mem_union_right _ hx)), ← hτσ, hinst,
        BC.Value.substLifetimes_eq_mapOpt, BC.Value.substLifetimes_eq_mapOpt]
      simp only [BC.Value.replaceDead]
      rw [BC.Value.mapOptLifetimes_comp, BC.Value.mapOptLifetimes_comp]
      refine BC.Value.mapOptLifetimes_congr ?_ τ₀ (fun x _ => ?_)
      · simp only [BC.LftCtx.substDead, if_pos BC.LftDead.empty, Option.map_some, hσγ'₀,
          Option.map_none]
      · by_cases hd : BC.LftDead (Γ.extend βs₀
            (BC.LftVarConstraint.openFree (βs₀.map some) C₀)) (some x)
        · have hd' := hc''.dead_iff.mpr hd
          rw [Option.map_some] at hd'
          simp only [BC.LftCtx.substDead, if_pos hd, Option.map_some, hσγ'₀, if_pos hd']
        · have hd' : ¬ BC.LftDead (BC.LftCtx.substLifetimes σ' (Γ.extend βs₀
              (BC.LftVarConstraint.openFree (βs₀.map some) C₀))) (some (σ' x)) := fun h' =>
            hd (hc''.dead_iff.mp (by rw [Option.map_some]; exact h'))
          simp only [BC.LftCtx.substDead, if_neg hd, Option.map_some, if_neg hd',
            hσγlive x (BC.LftDead.some_iff.not_left.mp hd)]
    · intro hm
      rw [BC.Value.substLifetimes_eq_mapOpt]
      exact BC.Value.isMoveable.mapOpt rfl τ'₀ (hmv hm)
    · intro hc
      have hF₁ := BC.Forgettable.substLifetimes (Δ := Δ) σγ' (hcompat := hcγ') (hfg hc)
      rw [hcγ'.tight_eq, himg', ← hc''.tight_eq, hctx₃, Finset.image_empty, hτσ] at hF₁
      exact hF₁
  · rw [← BC.Value.substLifetimes_fnPtr]
    exact BC.Value.WellFormed.renameLifetimes σ hw₀
  · obtain ⟨n₂, C₂, τs₂, τ₂, rfl⟩ := hshape
    exact ⟨_, _, _, _, BC.Value.substLifetimes_fnPtr σ n₂ C₂ τs₂ τ₂⟩

private theorem Value.WellFormed.substLifetimes (hD : D.WellFormed) {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime) (hinj : Function.Injective σ)
    {Γ Γ' : LftCtx}
    (hcompat : LftSubstCompat σ Γ)
    (hΓ' : Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ)
    (hH : Γ'.hidden = Γ.hidden.image σ)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hfrozenLive : Γ.frozen ⊆ Γ.live)
    (htyFrozen : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ → τ.AllFrozen Γ)
    {Α : BC.LftSet} {allowDead : Bool}
    {v : Value} (h : v.WellFormed D Δ Γ Α allowDead) (hval : v.AllValidLifetimes Γ) :
    (v.substLifetimes σ).WellFormed D Δ
      Γ' (Α.image (Option.map σ)) allowDead := by
  obtain ⟨Γ'₀, hidden', hl, hfz, hcs⟩ := Γ'
  dsimp only at hΓ' hH
  subst hΓ' hH
  let Γ' : LftCtx := ⟨BC.LftCtx.substLifetimesTight σ Γ, Γ.hidden.image σ, hl, hfz, hcs⟩
  show (v.substLifetimes σ).WellFormed D Δ Γ' (Α.image (Option.map σ)) allowDead
  have key : ∀ n (v : Value) (Α : BC.LftSet) (allowDead : Bool), sizeOf v < n →
      Value.AllValidLifetimes Γ v → Value.WellFormed D Δ Γ Α v allowDead →
      Value.WellFormed D Δ Γ'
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
              BC.Value.WellFormed.renameLifetimes σ h.2.1,
              CompatType.substLifetimes σ h.2.2.1,
              pinnedView_substLifetimes σ hinj hfrozenLive h.2.2.2.1,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2.2⟩
        | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
            simp only [Value.substLifetimes, Value.WellFormed,
              ] at h ⊢
            refine ⟨BC.LftLe.substLifetimesTight σ h.1,
              BC.LftLe.substLifetimesTight σ h.2.1,
              BC.LftLe.substLifetimesTight σ h.2.2.1, ?_,
              CompatType.substLifetimes σ h.2.2.2.2.1,
              BC.Compat.substLifetimes σ h.2.2.2.2.2.1,
              subtypeSequence.substLifetimes σ hinj h.2.2.2.2.2.2.1, ?_,
              (fun hv => BC.LftDead.substLifetimesTight σ (h.2.2.2.2.2.2.2.2.1 hv)),
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2.2.2.2.2.2.2.1,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
            · exact (ih c _ allowDead (by simp at hsize; omega) hval.2.2.2.2.1 h.2.2.2.1).change_alpha_core
                (filterLe_image_subst_retargetHidden σ)
            · intro he
              obtain ⟨hd, ht, hf⟩ := h.2.2.2.2.2.2.2.1 he
              refine ⟨BC.LftDead.substLifetimesTight σ hd, ?_, ?_⟩
              · simpa only [Finset.image_empty] using HasType.substLifetimes σ ht
              · exact (Forgettable.substLifetimes σ hf).change_alpha_core
                  (filterLe_image_subst_retargetHidden σ)
                  (by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext])
                  (fun _ ha => Multiset.mem_toFinset.mpr ha)
                  (fun _ ha => Multiset.mem_toFinset.mpr ha)
            · intro t ht
              obtain ⟨t, hmem, rfl⟩ := List.mem_map.mp ht
              exact BC.Value.WellFormed.renameLifetimes σ (h.2.2.2.2.2.2.2.2.2.2.2 t hmem)
        | resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f =>
            simp only [Value.substLifetimes, Value.WellFormed,
              ] at h ⊢
            refine ⟨BC.LftLe.substLifetimesTight σ h.1,
              BC.LftLe.substLifetimesTight σ h.2.1,
              BC.LftLe.substLifetimesTight σ h.2.2.1,
              fun hr => BC.LftDead.substLifetimesTight σ (h.2.2.2.1 hr), ?_, ?_, ?_,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2.2.2.2.2.1,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2.2.2.2.2.2.1, ?_⟩
            · exact (subtypeSequence.substLifetimes σ hinj h.2.2.2.2.1).retarget_alpha
                (BC.LftSet.filterLe_image_subst_retarget σ)
            · simpa only [latestFuture_substLifetimes] using
                BC.Compat.substLifetimes σ h.2.2.2.2.2.1
            · simpa only [Finset.image_empty, ExtSubtypeMode.rename] using
                BC.ExtSubtype.substLifetimes_ext σ hinj h.2.2.2.2.2.2.1
            · intro t ht
              obtain ⟨t, hmem, rfl⟩ := List.mem_map.mp ht
              exact BC.Value.WellFormed.renameLifetimes σ (h.2.2.2.2.2.2.2.2.2 t hmem)
        | activatedResLoan α p c β f l =>
            simp only [Value.substLifetimes, Value.WellFormed, BC.LftVar.monadLift_eq_ofOpt,
              ← BC.LftVar.map_rename_ofOpt] at h ⊢
            refine ⟨BC.LftDead.substLifetimesTight σ h.1, ?_,
              ih l Α allowDead (by simp at hsize; omega) hval.2.2.1 h.2.2.1,
              ?_⟩
            · simpa only [BC.Value.substLifetimes] using
                BC.Value.WellFormed.renameLifetimes σ h.2.1
            · simpa only [BC.Value.substLifetimes] using
                HasType.substLifetimes σ h.2.2.2
        | ghost c ηs =>
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            exact ih c Α allowDead (by simp at hsize; omega) hval h
        | activatedResBorrow α p β f b =>
            simp only [Value.substLifetimes, Value.WellFormed, BC.LftVar.monadLift_eq_ofOpt,
              ← BC.LftVar.map_rename_ofOpt] at h ⊢
            refine ⟨?_, ih b Α allowDead (by simp at hsize; omega) hval.2.2.1 h.2.1,
              ?_⟩
            · simpa only [BC.Value.substLifetimes] using
                BC.Value.WellFormed.renameLifetimes σ h.1
            · simpa only [BC.Value.substLifetimes] using
                HasType.substLifetimes σ h.2.2
        | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            refine ⟨BC.LftLe.substLifetimesTight σ h.1,
              fun he => BC.LftDead.substLifetimesTight σ (h.2.1 he),
              subtypeSequence.substLifetimes σ hinj h.2.2.1, ?_, ?_,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2.2.2.1, ?_⟩
            · exact ih c Α_c true (by simp at hsize; omega) hval.2.2.2.1 h.2.2.2.1
            · simpa only [Finset.image_empty] using
                Forgettable.substLifetimes σ h.2.2.2.2.1
            · intro t ht
              obtain ⟨t, hmem, rfl⟩ := List.mem_map.mp ht
              exact BC.Value.WellFormed.renameLifetimes σ (h.2.2.2.2.2.2 t hmem)
        | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
            simp only [Value.substLifetimes, Value.WellFormed,
              ] at h ⊢
            refine ⟨BC.LftLe.substLifetimesTight σ h.1,
              (CyclicCover.substLifetimes σ rfl h.2.1).retarget
                (BC.LftSet.filterLe_image_subst_retarget σ), ?_, ?_, ?_,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2.2.2.1,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2.2.2.2.1, ?_⟩
            · simpa only [latestFuture_substLifetimes] using
                BC.Compat.substLifetimes σ h.2.2.1
            · simpa only [Finset.image_empty, ExtSubtypeMode.rename] using
                BC.ExtSubtype.substLifetimes_ext σ hinj h.2.2.2.1
            · exact (subtypeSequence.substLifetimes σ hinj h.2.2.2.2.1).retarget_alpha
                (BC.LftSet.filterLe_image_subst_retarget σ)
            · intro t ht
              obtain ⟨t, hmem, rfl⟩ := List.mem_map.mp ht
              exact BC.Value.WellFormed.renameLifetimes σ (h.2.2.2.2.2.2.2 t hmem)
        | lit =>
            simp only [Value.substLifetimes, Value.WellFormed]
        | fnPtr f τs τ_fn τ_fn_0 =>
            exact Value.WellFormed.fnPtr_substLifetimes hD σ hinj hcompat rfl h hval
        | var name inner =>
            obtain ⟨τ, hlookup, hwfInner, htype, hfrozen, hwfτ, hforget⟩ := h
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
              htypeSub.trans_subtype
                (BC.Value.AllFrozen.substEquiv hD hfixes
                  (htyFrozen hlookup) hwfτ).1.of_empty_alpha
            have hfrozen' : (inner.substLifetimes σ).FrozenValue Γ' := by
              /- `σ` fixes `Γ.frozen` and maps `Γ.hidden` onto `Γ'.hidden`: it maps the frozen
                 set of `Γ.hiddenAsFrozen` into that of `Γ'.hiddenAsFrozen`. -/
              refine Value.Frozen.substLifetimes₂ (fun α hα => ?_) hfrozen
              change α ∈ Γ.frozen ∪ Γ.hidden at hα
              change σ α ∈ (BC.LftCtx.substLifetimesTight σ Γ).frozen ∪ Γ.hidden.image σ
              rcases Finset.mem_union.mp hα with hα | hα
              · rw [hfixes α hα]
                exact Finset.mem_union_left _ (hcompat.mem_frozen hfixes hfrozenLive hα)
              · exact Finset.mem_union_right _ (Finset.mem_image_of_mem σ hα)
            refine ⟨τ, hlookup, hwfInner', htype', hfrozen', hwfτ,
              fun hconstraint => ?_⟩
            have hf :=
              Forgettable.substLifetimes σ (hforget hconstraint)
            simpa only [Finset.image_empty] using hf
        | tuple vs =>
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            have listKey : ∀ vs : List Value, Values.AllValidLifetimes Γ vs →
                Values.WellFormed D Δ Γ Α vs allowDead →
                sizeOf (Value.tuple vs) < n + 1 →
                Values.WellFormed D Δ Γ'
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
              subtypeSequence.substLifetimes σ hinj h.2.2.1,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2.1, ?_⟩
            intro υ hυ
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ
            exact BC.Value.WellFormed.renameLifetimes σ (h.2.2.2.2 w hw)
        | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
            simp only [Value.substLifetimes, Value.WellFormed,
              ] at h ⊢
            have hinner := (ih v _ _ (by simp_all; omega) hval.2.2.2.2 h.2.2.2.1).change_alpha_core
              (filterLe_image_subst_retargetHidden σ)
            exact ⟨BC.LftLe.substLifetimesTight σ h.1,
              CompatType.substLifetimes σ h.2.1,
              by simpa only [Finset.image_empty, ExtSubtypeMode.rename] using
                BC.ExtSubtype.substLifetimes_ext σ hinj h.2.2.1,
              hinner,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2.2⟩
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
            simp only [Value.substLifetimes, Value.WellFormed,
              ] at h ⊢
            exact ⟨BC.Compat.substLifetimes σ h.1,
              BC.LftDead.substLifetimesTight σ h.2.1,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.1,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2.1,
              by simpa only [Finset.image_empty, ExtSubtypeMode.rename] using
                BC.ExtSubtype.substLifetimes_ext σ hinj h.2.2.2.2.1,
              pinnedView_substLifetimes σ hinj hfrozenLive h.2.2.2.2.2.1,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2.2.2.2⟩
        | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
            simp only [Value.substLifetimes, Value.WellFormed,
              ] at h ⊢
            refine ⟨fun hhidden =>
                BC.LftDead.substLifetimesTight σ (h.1 hhidden),
              CyclicCover.substLifetimes σ rfl h.2.1,
              subtypeSequence.substLifetimes σ hinj h.2.2.1,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2.1, ?_⟩
            intro υ hυ
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ
            exact BC.Value.WellFormed.renameLifetimes σ (h.2.2.2.2 w hw)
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
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2.2.1,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2.2.2.1,
              by simpa only [Finset.image_empty, ExtSubtypeMode.rename] using
                BC.ExtSubtype.substLifetimes_ext σ hinj h.2.2.2.2.2.2.1,
              pinnedView_substLifetimes σ hinj hfrozenLive h.2.2.2.2.2.2.2.1,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2.2.2.2.2.2⟩
        | virtualMutLoan α₀ α v τ_f τs =>
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            have h₃ := h.2.2.1
            rw [HasType, LftCtx.kill_toLftCtx] at h₃
            have hty := HasType.substLifetimes σ h₃
            rw [BC.LftCtx.substLifetimesTight_kill σ] at hty
            replace hty : HasType D Δ (Γ'.kill (some (σ α₀))) (Α.image (Option.map σ))
                (v.substLifetimes σ) (τ_f.substLifetimes σ) := by
              rw [HasType, LftCtx.kill_toLftCtx]
              exact hty
            have hforgetInner :=
              Forgettable.substLifetimes σ h.2.2.2.2.1
            refine ⟨ih v Α _ (by simp_all; omega) hval.2.2.1 h.1,
              BC.LftLe.substLifetimesTight σ h.2.1,
              hty,
              subtypeSequence.substLifetimes σ hinj
                h.2.2.2.1,
              hforgetInner,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2.2.2.1, ?_⟩
            intro υ hυ
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ
            exact BC.Value.WellFormed.renameLifetimes σ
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
            have hpin := BC.ExtSubtype.substLifetimes_ext σ hinj h.1
            rw [Finset.image_empty] at hpin
            simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind] at hpin
            exact ⟨hpin, BC.LftLe.substLifetimesTight σ h.2.1,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.1,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2⟩
        | deadShrBorrow α τ₀ τ =>
            simp only [Value.substLifetimes, Value.WellFormed,
              ] at h ⊢
            have hpin := BC.ExtSubtype.substLifetimes_ext σ hinj h.1
            rw [Finset.image_empty] at hpin
            simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind] at hpin
            exact ⟨hpin, BC.LftDead.substLifetimesTight σ h.2.1,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.1,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2⟩
        | box v =>
            simp only [Value.substLifetimes]
            exact ih v Α _ (by simp_all; omega) hval h
        | bot inner τ =>
            cases inner with
            | none =>
                simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
                exact BC.Value.WellFormed.renameLifetimes σ h
            | some v =>
                simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
                exact ⟨Forgettable.substLifetimes σ h.1,
                  CompatType.substLifetimes σ h.2.1,
                  ih v Α _ (by simp_all; omega) hval h.2.2.1,
                  BC.Value.WellFormed.renameLifetimes σ h.2.2.2⟩
        | adt T nn cns αs τs vs ηs =>
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            obtain ⟨⟨T_d, hd, hshape, hlenα, hlenτ, hnlt, hηs, hf⟩,
              hvals⟩ := h
            have hvalues : ∀ vs : List Value, Values.AllValidLifetimes Γ vs →
                Values.WellFormed D Δ Γ Α vs allowDead → sizeOf vs < n →
                Values.WellFormed D Δ Γ'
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
              | none => exact hval.1
              | some _ => exact hval.2.2.1
            have hlfts :
                (αs.map (List.map (Option.map σ))).getD (List.replicate T_d.lifetimes.length none) =
                (αs.getD (List.replicate T_d.lifetimes.length none)).map (Option.map σ) := by
              cases αs with
              | none => simp
              | some lfts => rfl
            refine ⟨⟨T_d, hd, by simpa only [Option.map_eq_none_iff] using hshape,
              ?_, by simpa using hlenτ, hnlt, ?_, ?_⟩,
              hvalues vs hvalVs hvals.1 (by simp at hsize ⊢; omega),
              ?_⟩
            · intro lfts he
              cases αs with
              | none => simp at he
              | some sourceLfts =>
                  have he' := Option.some.inj he
                  subst lfts
                  simpa only [List.length_map] using hlenα sourceLfts rfl
            · intro hc
              rcases hηs hc with hnil | hlen
              · exact Or.inl (by simp [hnil])
              · exact Or.inr (by simpa using hlen)
            · intro τf₂ hτf₂
              have hcomm := BC.TypeDecl.fieldTypes_substLifetimes
                (T_d := T_d) (n := nn)
                (αs := αs.getD (List.replicate T_d.lifetimes.length none)) (τs := τs)
                (γs := ηs.map some) (σ := σ) rfl
              have hη : (ηs.map σ).map some = (ηs.map some).map (Option.map σ) := by
                simp [List.map_map, Function.comp_def]
              obtain ⟨hlenvs, hcompat, htyped⟩ :=
                hf (T_d.fieldTypes nn (αs.getD (List.replicate T_d.lifetimes.length none)) τs
                  (ηs.map some)) rfl
              subst hτf₂
              rw [hlfts, hη, hcomm]
              refine ⟨by simpa using hlenvs, ?_, ?_⟩
              · intro k hk hk'
                have hck := CompatType.substLifetimes σ
                  (hcompat k (by simpa using hk) (by simpa using hk'))
                simpa only [List.getElem_map] using hck
              · intro hcns
                obtain ⟨⟨lfts, hlfts'⟩, hηlen, htyped'⟩ := htyped hcns
                refine ⟨⟨lfts.map (Option.map σ), by simp [hlfts']⟩, by simpa using hηlen,
                  fun k hk hk' => ?_⟩
                have htk := HasType.substLifetimes σ
                  (htyped' k (by simpa using hk) (by simpa using hk'))
                simpa only [List.getElem_map] using htk
            · intro τ hτ
              obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
              exact BC.Value.WellFormed.renameLifetimes σ (hvals.2 τ₀ hτ₀)
  exact key (sizeOf v + 1) v Α allowDead (Nat.lt_succ_self _) hval h

private theorem SharedSubtypeVTB.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ Γ' : LftCtx} {U : List (Option Lifetime)} {m : BC.ExtSubtypeMode} {v : Value}
    {τ : BC.Value}
    [hcompat : LftSubstCompat σ Γ]
    (hΓ' : Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ)
    (hH : Γ'.hidden = Γ.hidden.image σ)
    (h : SharedSubtypeVTB.UpToSat U D Δ Γ m v τ) :
    SharedSubtypeVTB.UpToSat (U.map (Option.map σ)) D Δ Γ' (ExtSubtypeMode.rename σ m)
      (v.substLifetimes σ) (τ.substLifetimes σ) := by
  -- TODO(exadt-w3): views up to saturation: each extension of `Γ'` is pulled back along `σ`
  -- (injective) to an extension of `Γ`; then the previous induction on `h`, now with the mode (renamed by
  -- `ExtSubtypeMode.rename`), the extended subtyping premises in `ext(Γ)`
  -- (`BC.ExtSubtype.substLifetimes_ext`), the `-Exists`/`-View` rules (their constructor
  -- instantiations `η⃗` are renamed with the value), and the LLBC^α contexts (the
  -- `-MutableLoan-Right` premise in `Γ.kill α` needs `Γ'.kill (σ α)`, from `hΓ'`, `hH` and
  -- `BC.LftCtx.substLifetimesTight_kill`).
  exact sorry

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
  | ghost hv hP hi ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .ghost rfl rfl ih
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
  | .deadMutBorrow _ _ _ _ _ _ => none
  | .cyclicMutLoan _ _ _ _ _ _ => none
  | .cyclicMutBorrow _ _ _ _ _ _ _ v_c =>
      match p with | .cycle => some v_c | _ => none
  | .virtualMutLoan _ _ v_i _ _ =>
      match p with | .loan => some v_i | _ => none
  | .fakeMutLoan _ v_i => match p with | .loan => some v_i | _ => none
  | .shrLoan _ _ _ v_i => match p with | .loan => some v_i | _ => none
  | .shrBorrow _ _ _ _ _ => none
  | .deadShrBorrow _ _ _ => none
  | .box v₀ => match p with | .deref => some v₀ | _ => none
  | .adt _ _ _ _ _ υs _ => match p with | .field f => υs[f]? | _ => none
  | .bot none _ => none
  | .bot (some v_i) _ => match p with | .bot => some v_i | _ => none
  | .resLoan _ _ _ _ _ c _ _ _ _ _ => match p with | .loan => some c | _ => none
  | .resBorrow .. => none
  | .activatedResLoan _ _ _ _ _ c _ => match p with | .loan => some c | _ => none
  | .activatedResBorrow _ _ _ _ c => match p with | .loan => some c | _ => none
  | .ghost c _ => match p with | .loan => some c | _ => none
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
  | shrLoan | box | adt | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
  | ifThenElse | ghost =>
      cases p with
      | var | deref | loan | bot | cycle | field | ifThenElse => rfl
  | deadMutBorrow | deadShrBorrow =>
      cases p with
      | var | deref | loan | bot | cycle | field | ifThenElse => rfl
  | bot opt t =>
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
  | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan | fnPtr | ghost =>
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
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => simp [Value.substLifetimes, stepValue]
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
  | deadShrBorrow α τ₀ τ => simp [Value.substLifetimes, stepValue]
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
  | activatedResLoan hv hP hread | activatedResBorrow hv hP hread | ghost hv hP hread =>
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
  | bot hv hP hread =>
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
  | ghost c ηs =>
      cases p with
      | deref | bot | var | cycle | field | ifThenElse => simp [stepValue] at hstep
      | loan =>
          simp only [stepValue, Option.some.injEq] at hstep
          subst u
          exact .ghost rfl rfl h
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
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => simp [stepValue] at hstep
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
  | deadShrBorrow α τ₀ τ => simp [stepValue] at hstep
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
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : v.substLifetimes σ = .mutLoan vis ℓ α₀ α τ_f τs) :
    ∃ α₀' α' τ_f' τs', v = .mutLoan vis ℓ α₀' α' τ_f' τs' ∧
      σ α₀' = α₀ ∧ σ α' = α ∧ τ_f'.substLifetimes σ = τ_f ∧
      τs'.map (BC.Value.substLifetimes σ) = τs := by
  cases v with
  | ifThenElse => simp [Value.substLifetimes] at h
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | fnPtr | ghost => simp [Value.substLifetimes] at h
  | lit => simp [Value.substLifetimes] at h
  | var => simp [Value.substLifetimes] at h
  | tuple => simp [Value.substLifetimes] at h
  | mutBorrow => simp [Value.substLifetimes] at h
  | deadMutBorrow _ _ _ _ _ => simp [Value.substLifetimes] at h
  | cyclicMutLoan => simp [Value.substLifetimes] at h
  | cyclicMutBorrow => simp [Value.substLifetimes] at h
  | virtualMutLoan => simp [Value.substLifetimes] at h
  | fakeMutLoan => simp [Value.substLifetimes] at h
  | shrLoan => simp [Value.substLifetimes] at h
  | shrBorrow => simp [Value.substLifetimes] at h
  | deadShrBorrow _ _ _ => simp [Value.substLifetimes] at h
  | box => simp [Value.substLifetimes] at h
  | adt => simp [Value.substLifetimes] at h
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
    {τ_p_0 τ_p : BC.Value} {v_c : Value}
    (h : v.substLifetimes σ = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) :
    ∃ α₀' α' τ_p_0' τ_p' v_c', v = .mutBorrow ℓ α₀' α' τ_p_0' τ_p' v_c' ∧
      σ α₀' = α₀ ∧ α'.map σ = α ∧ τ_p_0'.substLifetimes σ = τ_p_0 ∧
      τ_p'.substLifetimes σ = τ_p ∧
      v_c'.substLifetimes σ = v_c := by
  cases v with
  | ifThenElse => simp [Value.substLifetimes] at h
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | fnPtr | ghost => simp [Value.substLifetimes] at h
  | lit => simp [Value.substLifetimes] at h
  | var => simp [Value.substLifetimes] at h
  | tuple => simp [Value.substLifetimes] at h
  | mutLoan => simp [Value.substLifetimes] at h
  | deadMutBorrow _ _ _ _ _ => simp [Value.substLifetimes] at h
  | cyclicMutLoan => simp [Value.substLifetimes] at h
  | cyclicMutBorrow => simp [Value.substLifetimes] at h
  | virtualMutLoan => simp [Value.substLifetimes] at h
  | fakeMutLoan => simp [Value.substLifetimes] at h
  | shrLoan => simp [Value.substLifetimes] at h
  | shrBorrow => simp [Value.substLifetimes] at h
  | deadShrBorrow _ _ _ => simp [Value.substLifetimes] at h
  | box => simp [Value.substLifetimes] at h
  | adt => simp [Value.substLifetimes] at h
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
    {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (h : v.substLifetimes σ = .cyclicMutLoan vis ℓ Α_c α τ_f τs) :
    ∃ Α_c' α' τ_f' τs', v = .cyclicMutLoan vis ℓ Α_c' α' τ_f' τs' ∧
      Α_c'.image (Option.map σ) = Α_c ∧ α'.map σ = α ∧ τ_f'.substLifetimes σ = τ_f ∧
      τs'.map (BC.Value.substLifetimes σ) = τs := by
  cases v with
  | ifThenElse => simp [Value.substLifetimes] at h
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | fnPtr | ghost => simp [Value.substLifetimes] at h
  | lit => simp [Value.substLifetimes] at h
  | var => simp [Value.substLifetimes] at h
  | tuple => simp [Value.substLifetimes] at h
  | mutLoan => simp [Value.substLifetimes] at h
  | mutBorrow => simp [Value.substLifetimes] at h
  | deadMutBorrow _ _ _ _ _ => simp [Value.substLifetimes] at h
  | cyclicMutBorrow => simp [Value.substLifetimes] at h
  | virtualMutLoan => simp [Value.substLifetimes] at h
  | fakeMutLoan => simp [Value.substLifetimes] at h
  | shrLoan => simp [Value.substLifetimes] at h
  | shrBorrow => simp [Value.substLifetimes] at h
  | deadShrBorrow _ _ _ => simp [Value.substLifetimes] at h
  | box => simp [Value.substLifetimes] at h
  | adt => simp [Value.substLifetimes] at h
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
    {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value}
    (h : v.substLifetimes σ = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) :
    ∃ Α_c' β' τ_p'_0 τ_p' τ_c'_0 τ_c' v_c', v = .cyclicMutBorrow ℓ Α_c' β' τ_p'_0 τ_p' τ_c'_0 τ_c' v_c' ∧
      Α_c'.image (Option.map σ) = Α_c ∧ β'.map σ = β ∧ τ_p'_0.substLifetimes σ = τ_p_0 ∧
      τ_p'.substLifetimes σ = τ_p ∧ τ_c'_0.substLifetimes σ = τ_c_0 ∧
      τ_c'.substLifetimes σ = τ_c ∧ v_c'.substLifetimes σ = v_c := by
  cases v with
  | ifThenElse => simp [Value.substLifetimes] at h
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | fnPtr | ghost => simp [Value.substLifetimes] at h
  | lit => simp [Value.substLifetimes] at h
  | var => simp [Value.substLifetimes] at h
  | tuple => simp [Value.substLifetimes] at h
  | mutLoan => simp [Value.substLifetimes] at h
  | mutBorrow => simp [Value.substLifetimes] at h
  | deadMutBorrow _ _ _ _ _ => simp [Value.substLifetimes] at h
  | cyclicMutLoan => simp [Value.substLifetimes] at h
  | virtualMutLoan => simp [Value.substLifetimes] at h
  | fakeMutLoan => simp [Value.substLifetimes] at h
  | shrLoan => simp [Value.substLifetimes] at h
  | shrBorrow => simp [Value.substLifetimes] at h
  | deadShrBorrow _ _ _ => simp [Value.substLifetimes] at h
  | box => simp [Value.substLifetimes] at h
  | adt => simp [Value.substLifetimes] at h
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
    {v : Value} {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value}
    {α : Option Lifetime} {τ : BC.Value}
    (h : v.substLifetimes σ = .shrBorrow ℓ α₀ τ₀ α τ) :
    ∃ α₀' τ₀' α' τ', v = .shrBorrow ℓ α₀' τ₀' α' τ' ∧
      σ α₀' = α₀ ∧ τ₀'.substLifetimes σ = τ₀ ∧ α'.map σ = α ∧
      τ'.substLifetimes σ = τ := by
  cases v with
  | ifThenElse => simp [Value.substLifetimes] at h
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | fnPtr | ghost => simp [Value.substLifetimes] at h
  | lit => simp [Value.substLifetimes] at h
  | var => simp [Value.substLifetimes] at h
  | tuple => simp [Value.substLifetimes] at h
  | mutLoan => simp [Value.substLifetimes] at h
  | mutBorrow => simp [Value.substLifetimes] at h
  | deadMutBorrow _ _ _ _ _ => simp [Value.substLifetimes] at h
  | cyclicMutLoan => simp [Value.substLifetimes] at h
  | cyclicMutBorrow => simp [Value.substLifetimes] at h
  | virtualMutLoan => simp [Value.substLifetimes] at h
  | fakeMutLoan => simp [Value.substLifetimes] at h
  | shrLoan => simp [Value.substLifetimes] at h
  | deadShrBorrow _ _ _ => simp [Value.substLifetimes] at h
  | box => simp [Value.substLifetimes] at h
  | adt => simp [Value.substLifetimes] at h
  | bot inner =>
      cases inner with
      | none => simp [Value.substLifetimes] at h
      | some => simp [Value.substLifetimes] at h
  | shrBorrow ℓ' α₀' τ₀' α' τ' =>
      simp only [Value.substLifetimes, Value.shrBorrow.injEq] at h
      obtain ⟨hℓ, hα₀, hτ₀, hα, hτ⟩ := h
      subst hℓ
      exact ⟨α₀', τ₀', α', τ', rfl, hα₀, hτ₀, hα, hτ⟩

private theorem BC.LftLiveOpt.substLive
    {σ : Lifetime → Lifetime} {Γ Γ' : BC.LftCtx}
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' (σ α))
    {α : Option Lifetime} (h : BC.LftLiveOpt Γ α) :
    BC.LftLiveOpt Γ' (α.map σ) := by
  rcases α with _ | α
  · trivial
  · exact hlive α h

private theorem BC.LftSet.liveOpt_substLive
    {σ : Lifetime → Lifetime} {Γ Γ' : BC.LftCtx}
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' (σ α))
    {Α : BC.LftSet} (h : ∀ γ ∈ Α, BC.LftLiveOpt Γ γ) :
    ∀ γ ∈ Α.image (Option.map σ), BC.LftLiveOpt Γ' γ := by
  intro γ hγ
  obtain ⟨γ₀, hm, rfl⟩ := Finset.mem_image.mp hγ
  exact BC.LftLiveOpt.substLive hlive (h γ₀ hm)

/-- **Transporting `all_valid_lifetimes` along a lifetime substitution.**
    The only thing the transport needs of `σ` and of the target context is that
    the image of a valid lifetime is valid; the tight image
    (`BC.LftCtx.substLifetimesTight`) is the instance the reorganization rules
    use, and the *frozen* context is the instance the *outer frames are frozen*
    invariant uses. -/
private theorem BC.Value.AllValidLifetimes.substLive
    {σ : Lifetime → Lifetime} {Γ Γ' : BC.LftCtx}
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' (σ α)) :
    ∀ {τ : BC.Value}, BC.Value.AllValidLifetimes Γ τ →
      BC.Value.AllValidLifetimes (Γ')
        (τ.substLifetimes σ) := by
  intro τ h
  rw [BC.Value.substLifetimes_eq_mapOpt]
  refine BC.Value.AllValidLifetimes.mapOpt (fun a ha => ?_) τ h
  cases a with
  | none => trivial
  | some a => exact hlive a ha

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
        | ghost w ηs =>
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
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => simp only [Value.substLifetimes, Value.eraseHiddenLoanLifetimes]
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
        | deadShrBorrow α τ₀ τ => simp only [Value.substLifetimes, Value.eraseHiddenLoanLifetimes]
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
        | ghost w ηs =>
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
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => simp only [Value.substLifetimes, Value.eraseCyclicSets]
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
        | deadShrBorrow α τ₀ τ => simp only [Value.substLifetimes, Value.eraseCyclicSets]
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

/-- The LLBCα counterpart of `BC.Value.AllValidLifetimes.substLive`. -/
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
              BC.Value.AllValidLifetimes.substLive hlive h.2.1, BC.Value.AllValidLifetimes.substLive hlive h.2.2⟩
        | fnPtr f τs τ_fn τ_fn_0 =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            refine ⟨fun t ht => ?_, BC.Value.AllValidLifetimes.substLive hlive h.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2⟩
            obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
            exact BC.Value.AllValidLifetimes.substLive hlive (h.1 t hm)
        | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            refine ⟨hlive _ h.1, BC.LftLiveOpt.substLive hlive h.2.1,
              hlive _ h.2.2.1, BC.LftLiveOpt.substLive hlive h.2.2.2.1,
              ih c (by simp at hsize; omega) h.2.2.2.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.2.2.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.2.2.2.2.1, ?_⟩
            intro t ht
            obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
            exact BC.Value.AllValidLifetimes.substLive hlive (h.2.2.2.2.2.2.2 t hm)
        | resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            refine ⟨hlive _ h.1, hlive _ h.2.1, hlive _ h.2.2.1,
              BC.LftLiveOpt.substLive hlive h.2.2.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.2.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.2.2.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.2.2.2.2.1, ?_⟩
            intro t ht
            obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
            exact BC.Value.AllValidLifetimes.substLive hlive (h.2.2.2.2.2.2.2 t hm)
        | activatedResLoan α p c β f l =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            exact ⟨BC.LftLiveOpt.substLive hlive h.1, BC.LftLiveOpt.substLive hlive h.2.1,
              ih l (by simp at hsize; omega) h.2.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.2.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.2.2.2⟩
        | activatedResBorrow α p β f b =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            exact ⟨BC.LftLiveOpt.substLive hlive h.1, BC.LftLiveOpt.substLive hlive h.2.1,
              ih b (by simp at hsize; omega) h.2.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.2.2⟩
        | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            refine ⟨hlive _ h.1, hlive _ h.2.1,
              BC.LftSet.liveOpt_substLive hlive h.2.2.1,
              ih c (by simp at hsize; omega) h.2.2.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.2.2.1, ?_⟩
            intro t ht
            obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
            exact BC.Value.AllValidLifetimes.substLive hlive (h.2.2.2.2.2 t hm)
        | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            refine ⟨hlive _ h.1, BC.LftLiveOpt.substLive hlive h.2.1,
              BC.LftSet.liveOpt_substLive hlive h.2.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.2.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.2.2.2.1, ?_⟩
            intro t ht
            obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
            exact BC.Value.AllValidLifetimes.substLive hlive (h.2.2.2.2.2.2 t hm)
        | lit =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes]
        | var name v =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes]
            exact ih v (by
              simp only [Value.var.sizeOf_spec] at hsize
              omega) h
        | ghost v ηs =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes]
            exact ih v (by
              simp only [Value.ghost.sizeOf_spec] at hsize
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
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.1,
              fun τ hτ => by
                obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
                exact BC.Value.AllValidLifetimes.substLive hlive
                  (h.2.2.2 τ₀ hτ₀)⟩
        | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            refine ⟨hlive _ h.1, ?_,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.2.1,
              ih v (by simp_all; omega) h.2.2.2.2⟩
            cases α with
            | none => trivial
            | some α => exact hlive _ h.2.1
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
            simp only [Value.substLifetimes,
              Value.AllValidLifetimes] at h ⊢
            refine ⟨?_,
              BC.Value.AllValidLifetimes.substLive hlive h.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.2.2⟩
            cases α with
            | none => trivial
            | some α =>
                exact hlive _ h.1
        | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            refine ⟨?_,
              BC.LftSet.liveOpt_substLive hlive h.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.1,
              fun τ hτ => by
                obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
                exact BC.Value.AllValidLifetimes.substLive hlive (h.2.2.2 τ₀ hτ₀)⟩
            cases α with
            | none => trivial
            | some α => exact hlive _ h.1
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            refine ⟨?_,
              BC.LftSet.liveOpt_substLive hlive h.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.2.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.2.2.2.1,
              ih v (by simp_all; omega) h.2.2.2.2.2.2⟩
            cases β with
            | none => trivial
            | some β => exact hlive _ h.1
        | virtualMutLoan α₀ α v τ_f τs =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            exact ⟨hlive _ h.1,
              hlive _ h.2.1,
              ih v (by simp_all; omega) h.2.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.2.1,
              fun τ hτ => by
                obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
                exact BC.Value.AllValidLifetimes.substLive hlive
                  (h.2.2.2.2 τ₀ hτ₀)⟩
        | fakeMutLoan α v =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            refine ⟨?_, ih v (by simp_all; omega) h.2⟩
            cases α with
            | none => trivial
            | some α => exact hlive _ h.1
        | shrLoan vis ℓ α v =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            refine ⟨?_, ih v (by simp_all; omega) h.2⟩
            cases α with
            | none => trivial
            | some α => exact hlive _ h.1
        | shrBorrow ℓ α₀ τ₀ α τ =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            refine ⟨hlive _ h.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.1,
              ?_, BC.Value.AllValidLifetimes.substLive hlive h.2.2.2⟩
            cases α with
            | none => trivial
            | some α =>
                exact hlive _ h.2.2.1
        | deadShrBorrow α τ₀ τ =>
            simp only [Value.substLifetimes,
              Value.AllValidLifetimes] at h ⊢
            refine ⟨?_,
              BC.Value.AllValidLifetimes.substLive hlive h.2.1, BC.Value.AllValidLifetimes.substLive hlive h.2.2⟩
            cases α with
            | none => trivial
            | some α =>
                exact hlive _ h.1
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
        | adt T n? cns αs τs vs ηs =>
            simp only [Value.substLifetimes]
            have hηs : (∀ η ∈ ηs, BC.LftLive Γ η) → ∀ η ∈ ηs.map σ, BC.LftLive Γ' η := by
              intro hall η hη
              obtain ⟨η₀, hη₀, rfl⟩ := List.mem_map.mp hη
              exact hlive _ (hall η₀ hη₀)
            have hlft : ∀ γs : List (Option Lifetime),
                (∀ α ∈ γs, BC.LftLiveOpt Γ α) →
                ∀ α ∈ γs.map (Option.map σ),
                  BC.LftLiveOpt (Γ') α := by
              intro γs hall α hα
              obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
              exact BC.LftLiveOpt.substLive hlive (hall β hβ)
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
                exact ⟨hvals vs h.1 (by simp at hsize ⊢; omega), hηs h.2⟩
            | some lfts =>
                simp only [Option.map_some, Value.AllValidLifetimes] at h ⊢
                refine ⟨hlft lfts h.1, ?_,
                  hvals vs h.2.2.1 (by simp at hsize ⊢; omega), hηs h.2.2.2⟩
                intro τ hτ
                obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
                exact BC.Value.AllValidLifetimes.substLive hlive (h.2.1 τ₀ hτ₀)
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _) h


private theorem BC.Value.AllValidLifetimes.substLifetimes
    {σ : Lifetime → Lifetime} {Γ : BC.LftCtx}
    (hcompat : LftSubstCompat σ Γ) :
    ∀ {τ : BC.Value}, BC.Value.AllValidLifetimes Γ τ →
      BC.Value.AllValidLifetimes (BC.LftCtx.substLifetimesTight σ Γ)
        (τ.substLifetimes σ) :=
  BC.Value.AllValidLifetimes.substLive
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
        | ghost v ηs =>
            simp only [Value.substLifetimes, Value.loans]
            exact ih v (by
              simp only [Value.ghost.sizeOf_spec] at hsize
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
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
            simp [Value.substLifetimes, Value.loans]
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
        | deadShrBorrow α τ₀ τ =>
            simp [Value.substLifetimes, Value.loans]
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
  | deadMutBorrow _ _ _ _ _ => simp [Value.substLifetimes, Value.loanId]
  | deadShrBorrow _ _ _ => simp [Value.substLifetimes, Value.loanId]
  | bot inner _ =>
      cases inner with
      | none => simp [Value.substLifetimes, Value.loanId]
      | some v => simp [Value.substLifetimes, Value.loanId]
  | _ => simp [Value.substLifetimes, Value.loanId]

private theorem Value.mutBorrowId_substLifetimes (σ : Lifetime → Lifetime) (v : Value) :
    (v.substLifetimes σ).mutBorrowId = v.mutBorrowId := by
  cases v with
  | deadMutBorrow _ _ _ _ _ => simp [Value.substLifetimes, Value.mutBorrowId]
  | deadShrBorrow _ _ _ => simp [Value.substLifetimes, Value.mutBorrowId]
  | bot inner _ =>
      cases inner with
      | none => simp [Value.substLifetimes, Value.mutBorrowId]
      | some v => simp [Value.substLifetimes, Value.mutBorrowId]
  | _ => simp [Value.substLifetimes, Value.mutBorrowId]

private theorem relatedMutb.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime) (hinj : Function.Injective σ)
    {Γ Γ' : LftCtx} {α_l₀ α_b₀ : Lifetime}
    [hcompat : LftSubstCompat σ Γ]
    (hΓ' : Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ)
    {τ_f τ_p : BC.Value}
    (h : relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p) :
    relatedMutb D Δ Γ'
      (σ α_l₀) (σ α_b₀)
      (τ_f.substLifetimes σ) (τ_p.substLifetimes σ) := by
  refine ⟨congrArg σ h.1, ?_⟩
  rw [hΓ']
  simpa only [Finset.image_empty, ExtSubtypeMode.rename] using
    BC.ExtSubtype.substLifetimes_ext σ hinj h.2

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
    {Γ Γ' : LftCtx} {Ω : Env} {π π' : Path}
    [hcompat : LftSubstCompat σ Γ]
    (hΓ' : Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ)
    {v v' : Value} {P : Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π') :
    PlaceEval Γ'
      (Ω.substLifetimes σ) π (v.substLifetimes σ) P
      (k.substLifetimes σ) (v'.substLifetimes σ) π' := by
  obtain ⟨Γ'₀, hidden', hl, hfz, hcs⟩ := Γ'
  dsimp only at hΓ'
  subst hΓ'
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
  | enterGhost hv hi ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .enterGhost rfl ih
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

private theorem Value.substLifetimes_eq_symbolic {σ : Lifetime → Lifetime}
    {v : Value} {s : SymbolId} {vis : Bool} {lv : Literal}
    (h : v.substLifetimes σ = .lit (some (s, vis)) lv) :
    v = .lit (some (s, vis)) lv := by
  cases v with
  | lit q lv' =>
      simpa only [Value.substLifetimes] using h
  | deadMutBorrow | deadShrBorrow => simp only [Value.substLifetimes, reduceCtorEq] at h
  | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some v => simp only [Value.substLifetimes, reduceCtorEq] at h
  | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resLoan | resBorrow
  | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow
  | box | adt | ifThenElse | fnPtr | ghost => simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_ifThenElse {σ : Lifetime → Lifetime}
    {v inner : Value} {s : SymbolId} {b : Bool} {τ_i_0 τ : BC.Value}
    (h : v.substLifetimes σ = .ifThenElse s b inner τ_i_0 τ) :
    ∃ inner₀ τ₀_i_0 τ₀, v = .ifThenElse s b inner₀ τ₀_i_0 τ₀ ∧
      inner₀.substLifetimes σ = inner ∧ τ₀_i_0.substLifetimes σ = τ_i_0 ∧
      τ₀.substLifetimes σ = τ := by
  cases v with
  | ifThenElse s' b' inner₀ τ'_i_0 τ₀ =>
      simp only [Value.substLifetimes, Value.ifThenElse.injEq] at h
      obtain ⟨rfl, rfl, hi, hi₀, ht⟩ := h
      exact ⟨inner₀, τ'_i_0, τ₀, rfl, hi, hi₀, ht⟩
  | deadMutBorrow | deadShrBorrow => simp only [Value.substLifetimes, reduceCtorEq] at h
  | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some v => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resLoan | resBorrow
  | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow
  | box | adt | fnPtr | ghost => simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_box {σ : Lifetime → Lifetime}
    {v : Value} {w : Value}
    (h : v.substLifetimes σ = .box w) :
    ∃ w₀, v = .box w₀ ∧ w₀.substLifetimes σ = w := by
  cases v with
  | box w₀ =>
      simp only [Value.substLifetimes, Value.box.injEq] at h
      exact ⟨w₀, rfl, h⟩
  | deadMutBorrow | deadShrBorrow => simp only [Value.substLifetimes, reduceCtorEq] at h
  | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resLoan | resBorrow
  | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | adt
  | ifThenElse | fnPtr | ghost =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_bot {σ : Lifetime → Lifetime}
    {v : Value} {τ : BC.Value} {w : Value}
    (h : v.substLifetimes σ = .bot (some w) τ) :
    ∃ τ' w₀, v = .bot (some w₀) τ' ∧ w₀.substLifetimes σ = w := by
  cases v with
  | bot opt τ' =>
      cases opt with
      | none => simp [Value.substLifetimes] at h
      | some w₀ =>
          simp only [Value.substLifetimes, Value.bot.injEq, Option.some.injEq] at h
          exact ⟨τ', w₀, rfl, h.1⟩
  | deadMutBorrow | deadShrBorrow => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resLoan | resBorrow
  | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box | adt
  | ifThenElse | fnPtr | ghost =>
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
  | deadMutBorrow | deadShrBorrow => simp only [Value.substLifetimes, reduceCtorEq] at h
  | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrBorrow | resLoan | resBorrow | activatedResLoan
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box | adt | ifThenElse | fnPtr | ghost =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_virtualMutLoan {σ : Lifetime → Lifetime}
    {v : Value} {α₀ α : Lifetime} {w : Value} {τ_f : BC.Value}
    {τs : List BC.Value}
    (h : v.substLifetimes σ = .virtualMutLoan α₀ α w τ_f τs) :
    ∃ α₀' α' w₀ τ_f' τs', v = .virtualMutLoan α₀' α' w₀ τ_f' τs' ∧
      w₀.substLifetimes σ = w := by
  cases v with
  | virtualMutLoan α₀' α' w₀ τ_f' τs' =>
      simp only [Value.substLifetimes, Value.virtualMutLoan.injEq] at h
      exact ⟨α₀', α', w₀, τ_f', τs', rfl, h.2.2.1⟩
  | deadMutBorrow | deadShrBorrow => simp only [Value.substLifetimes, reduceCtorEq] at h
  | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | fakeMutLoan | shrLoan | shrBorrow | resLoan | resBorrow | activatedResLoan
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box | adt | ifThenElse | fnPtr | ghost =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_fakeMutLoan {σ : Lifetime → Lifetime}
    {v : Value} {α : Option Lifetime} {w : Value}
    (h : v.substLifetimes σ = .fakeMutLoan α w) :
    ∃ α' w₀, v = .fakeMutLoan α' w₀ ∧ w₀.substLifetimes σ = w := by
  cases v with
  | fakeMutLoan α' w₀ =>
      simp only [Value.substLifetimes, Value.fakeMutLoan.injEq] at h
      exact ⟨α', w₀, rfl, h.2⟩
  | deadMutBorrow | deadShrBorrow => simp only [Value.substLifetimes, reduceCtorEq] at h
  | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | shrLoan | shrBorrow | resLoan | resBorrow | activatedResLoan
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box | adt | ifThenElse | fnPtr | ghost =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_activatedResBorrow {σ : Lifetime → Lifetime}
    {v : Value} {α β : Option Lifetime} {τ_p τ_f : BC.Value} {w : Value}
    (h : v.substLifetimes σ = .activatedResBorrow α τ_p β τ_f w) :
    ∃ α' τ_p' β' τ_f' w₀, v = .activatedResBorrow α' τ_p' β' τ_f' w₀ ∧
      w₀.substLifetimes σ = w := by
  cases v with
  | activatedResBorrow α' τ_p' β' τ_f' w₀ =>
      simp only [Value.substLifetimes, Value.activatedResBorrow.injEq] at h
      exact ⟨α', τ_p', β', τ_f', w₀, rfl, h.2.2.2.2⟩
  | deadMutBorrow | deadShrBorrow => simp only [Value.substLifetimes, reduceCtorEq] at h
  | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resLoan | resBorrow
  | activatedResLoan | cyclicResLoan | cyclicResBorrow | box | adt | ifThenElse | fnPtr | ghost =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_activatedResLoan {σ : Lifetime → Lifetime}
    {v : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value} {w : Value}
    {ηs : List Lifetime}
    (h : v.substLifetimes σ = .activatedResLoan α τ_p τ_c β τ_f w ηs) :
    ∃ α' τ_p' τ_c' β' τ_f' w₀ ηs₀, v = .activatedResLoan α' τ_p' τ_c' β' τ_f' w₀ ηs₀ ∧
      w₀.substLifetimes σ = w := by
  cases v with
  | activatedResLoan α' τ_p' τ_c' β' τ_f' w₀ ηs₀ =>
      simp only [Value.substLifetimes, Value.activatedResLoan.injEq] at h
      exact ⟨α', τ_p', τ_c', β', τ_f', w₀, ηs₀, rfl, h.2.2.2.2.2.1⟩
  | deadMutBorrow | deadShrBorrow => simp only [Value.substLifetimes, reduceCtorEq] at h
  | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resLoan | resBorrow
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box | adt | ifThenElse | fnPtr | ghost =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_ghost {σ : Lifetime → Lifetime}
    {v : Value} {w : Value} {ηs : List Lifetime}
    (h : v.substLifetimes σ = .ghost w ηs) :
    ∃ w₀ ηs₀, v = .ghost w₀ ηs₀ ∧ w₀.substLifetimes σ = w := by
  cases v with
  | ghost w₀ ηs₀ =>
      simp only [Value.substLifetimes, Value.ghost.injEq] at h
      exact ⟨w₀, ηs₀, rfl, h.1⟩
  | deadMutBorrow | deadShrBorrow => simp only [Value.substLifetimes, reduceCtorEq] at h
  | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resLoan | resBorrow
  | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box | adt
  | ifThenElse | fnPtr =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_cyclicResBorrow {σ : Lifetime → Lifetime}
    {v : Value} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
    {β : Option Lifetime} {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value}
    (h : v.substLifetimes σ = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs) :
    ∃ Α_c' β₀' β' τ_f_0' τ_f' τ_p' τs',
      v = .cyclicResBorrow ℓ Α_c' β₀' β' τ_f_0' τ_f' τ_p' τs' ∧
      Α_c'.image (Option.map σ) = Α_c ∧ σ β₀' = β₀ := by
  cases v with
  | cyclicResBorrow ℓ' Α_c' β₀' β' τ_f_0' τ_f' τ_p' τs' =>
      simp only [Value.substLifetimes, Value.cyclicResBorrow.injEq] at h
      obtain ⟨rfl, hA, hβ₀, -⟩ := h
      exact ⟨Α_c', β₀', β', τ_f_0', τ_f', τ_p', τs', rfl, hA, hβ₀⟩
  | deadMutBorrow | deadShrBorrow => simp only [Value.substLifetimes, reduceCtorEq] at h
  | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resLoan | resBorrow
  | activatedResLoan | activatedResBorrow | cyclicResLoan | box | adt | ifThenElse | fnPtr | ghost =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_cyclicResLoan {σ : Lifetime → Lifetime}
    {v : Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value} {w : Value}
    (h : v.substLifetimes σ = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs w) :
    ∃ Α_c' β₀' β' τ_f' τs' w₀, v = .cyclicResLoan vis ℓ Α_c' β₀' β' τ_f' τs' w₀ ∧
      Α_c'.image (Option.map σ) = Α_c ∧ σ β₀' = β₀ ∧ w₀.substLifetimes σ = w := by
  cases v with
  | cyclicResLoan vis' ℓ' Α_c' β₀' β' τ_f' τs' w₀ =>
      simp only [Value.substLifetimes, Value.cyclicResLoan.injEq] at h
      obtain ⟨rfl, rfl, hA, hβ₀, -, -, -, hw⟩ := h
      exact ⟨Α_c', β₀', β', τ_f', τs', w₀, rfl, hA, hβ₀, hw⟩
  | deadMutBorrow | deadShrBorrow => simp only [Value.substLifetimes, reduceCtorEq] at h
  | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resLoan | resBorrow
  | activatedResLoan | activatedResBorrow | cyclicResBorrow | box | adt | ifThenElse | fnPtr | ghost =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_resLoan {σ : Lifetime → Lifetime}
    {v : Value} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Value} {τs : List BC.Value} {w : Value}
    (h : v.substLifetimes σ = .resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs) :
    ∃ α₀' α' τ_p' w₀ β₀' β' τ_f' τs',
      v = .resLoan res ℓ α₀' α' τ_p' w₀ vis β₀' β' τ_f' τs' ∧
      σ α₀' = α₀ ∧ w₀.substLifetimes σ = w := by
  cases v with
  | resLoan res' ℓ' α₀' α' τ_p' w₀ vis' β₀' β' τ_f' τs' =>
      simp only [Value.substLifetimes, Value.resLoan.injEq] at h
      obtain ⟨rfl, rfl, hα₀, -, -, hw, rfl, -⟩ := h
      exact ⟨α₀', α', τ_p', w₀, β₀', β', τ_f', τs', rfl, hα₀, hw⟩
  | deadMutBorrow | deadShrBorrow => simp only [Value.substLifetimes, reduceCtorEq] at h
  | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResLoan
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box | adt | ifThenElse | fnPtr | ghost =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_tuple {σ : Lifetime → Lifetime}
    {v : Value} {ws : List Value}
    (h : v.substLifetimes σ = .tuple ws) :
    ∃ ws₀, v = .tuple ws₀ ∧ ws₀.map (Value.substLifetimes σ) = ws := by
  cases v with
  | tuple ws₀ =>
      simp only [Value.substLifetimes, Value.tuple.injEq] at h
      exact ⟨ws₀, rfl, h⟩
  | deadMutBorrow | deadShrBorrow => simp only [Value.substLifetimes, reduceCtorEq] at h
  | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | resLoan | resBorrow | activatedResLoan
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box | adt | ifThenElse | fnPtr | ghost =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

/-- `Value.substLifetimes_eq_adt`, also recording the renaming of the hidden list. -/
private theorem Value.substLifetimes_eq_adt_hidden {σ : Lifetime → Lifetime}
    {v : Value} {T : String} {n : Nat} {cons : Bool}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {ws : List Value}
    {ηs : List Lifetime}
    (h : v.substLifetimes σ = .adt T n cons αs? τs ws ηs) :
    ∃ αs?' τs' ws₀ ηs₀, v = .adt T n cons αs?' τs' ws₀ ηs₀ ∧ ηs₀.map σ = ηs := by
  cases v with
  | adt T' n' cons' αs?' τs' ws₀ ηs₀ =>
      simp only [Value.substLifetimes, Value.adt.injEq] at h
      obtain ⟨rfl, rfl, rfl, -, -, -, hη⟩ := h
      exact ⟨αs?', τs', ws₀, ηs₀, rfl, hη⟩
  | deadMutBorrow | deadShrBorrow => simp only [Value.substLifetimes, reduceCtorEq] at h
  | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resLoan | resBorrow
  | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box
  | ifThenElse | fnPtr | ghost =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_resBorrow {σ : Lifetime → Lifetime} {v : Value}
    {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β : Option Lifetime}
    {τ_p τ_f_0 τ_f : BC.Value} {τ_s : List BC.Value}
    (h : v.substLifetimes σ = .resBorrow res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f) :
    ∃ α₀' α' τ'_p τ'_s β₀' β' τ'_f_0 τ'_f,
      v = .resBorrow res ℓ α₀' α' τ'_p τ'_s β₀' β' τ'_f_0 τ'_f ∧
        σ α₀' = α₀ ∧ σ α' = α ∧ β'.map σ = β := by
  cases v with
  | resBorrow res' ℓ' α₀' α' τ'_p τ'_s β₀' β' τ'_f_0 τ'_f =>
      simp only [Value.substLifetimes, Value.resBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, -, -, -, rfl, -, -⟩ := h
      exact ⟨α₀', α', τ'_p, τ'_s, β₀', β', τ'_f_0, τ'_f, rfl, rfl, rfl, rfl⟩
  | deadMutBorrow | deadShrBorrow => simp only [Value.substLifetimes, reduceCtorEq] at h
  | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resLoan | adt
  | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box
  | ifThenElse | fnPtr | ghost =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_adt {σ : Lifetime → Lifetime}
    {v : Value} {T : String} {n : Nat} {cons : Bool}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {ws : List Value}
    {ηs : List Lifetime}
    (h : v.substLifetimes σ = .adt T n cons αs? τs ws ηs) :
    ∃ αs?' τs' ws₀ ηs₀, v = .adt T n cons αs?' τs' ws₀ ηs₀ ∧
      ws₀.map (Value.substLifetimes σ) = ws := by
  cases v with
  | adt T' n' cons' αs?' τs' ws₀ ηs₀ =>
      simp only [Value.substLifetimes, Value.adt.injEq] at h
      obtain ⟨rfl, rfl, rfl, -, -, hw, -⟩ := h
      exact ⟨αs?', τs', ws₀, ηs₀, rfl, hw⟩
  | deadMutBorrow | deadShrBorrow => simp only [Value.substLifetimes, reduceCtorEq] at h
  | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resLoan | resBorrow
  | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box
  | ifThenElse | fnPtr | ghost =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

/-- Reflecting a capability-`deref` place evaluation of a substituted
    environment back to the original environment, for the preimage of the
    starting value. The cyclic jumps use the WF pairing of cyclic halves and
    the uniqueness of loans/borrows to recover the original stored sets. -/
private theorem PlaceEval.substLifetimes_inv
    (σ : Lifetime → Lifetime) {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    [hcompat : LftSubstCompat σ Γ] {Ω : Env} {allowDead : Bool}
    (hΓ' : Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) {g : Lifetime}
    {π π' : Path} {v v' : Value} {P : Projs} {k : Capa}
    (h : PlaceEval Γ' (Ω.substLifetimes σ)
      π v P k v' π')
    (hk : k = .deref (σ g)) {v₀ : Value} (hv₀ : v₀.substLifetimes σ = v)
    (hr : EnvRead Ω π v₀) :
    ∃ w, PlaceEval Γ Ω π v₀ P (.deref g) w π' := by
  obtain ⟨Γ'₀, hidden', hl, hfz, hcs⟩ := Γ'
  dsimp only at hΓ'
  subst hΓ'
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
      obtain ⟨α', τ_p', τ_c', β', τ_f', w₀, ηs₀, rfl, hw₀⟩ :=
        Value.substLifetimes_eq_activatedResLoan hv₀
      have hr' := PlaceEval.read_endpoint (Γ := Γ) (P := []) (k := .immut)
        (.enterActivatedResLoan rfl (.base rfl rfl)) hr
      obtain ⟨w, hw⟩ := ih hk hw₀ hr'
      exact ⟨w, .enterActivatedResLoan rfl hw⟩
  | enterGhost hv _ ih =>
      subst hv
      obtain ⟨w₀, ηs₀, rfl, hw₀⟩ := Value.substLifetimes_eq_ghost hv₀
      have hr' := PlaceEval.read_endpoint (Γ := Γ) (P := []) (k := .immut)
        (.enterGhost rfl (.base rfl rfl)) hr
      obtain ⟨w, hw⟩ := ih hk hw₀ hr'
      exact ⟨w, .enterGhost rfl hw⟩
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
      obtain ⟨αs?', τs', ws₀, ηs₀, rfl, hws⟩ := Value.substLifetimes_eq_adt hv₀
      subst hws
      rw [List.getElem?_map] at hlookup
      obtain ⟨w₀, hget, hw₀⟩ := Option.map_eq_some_iff.mp hlookup
      have hr' := PlaceEval.read_endpoint (Γ := Γ) (k := .immut)
        (.fieldAdt rfl hget rfl (.base rfl rfl)) hr
      obtain ⟨w, hw⟩ := ih hk hw₀ hr'
      exact ⟨w, .fieldAdt rfl hget rfl hw⟩

private theorem Env.WellFormedAndLive.substLifetimes {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Ω : Env} (σ : Lifetime → Lifetime) (hinj : Function.Injective σ)
    (hcompat : LftSubstCompat σ Γ)
    (hΓ' : Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ)
    (hH : Γ'.hidden = Γ.hidden.image σ)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (h : Env.WellFormedAndLive D Δ Γ Ω) :
    Env.WellFormedAndLive D Δ Γ' (Ω.substLifetimes σ) := by
  obtain ⟨Γ'₀, hidden', hl, hfz, hcs⟩ := Γ'
  dsimp only at hΓ' hH
  subst hΓ' hH
  let Γ' : LftCtx := ⟨BC.LftCtx.substLifetimesTight σ Γ, Γ.hidden.image σ, hl, hfz, hcs⟩
  show Env.WellFormedAndLive D Δ Γ' (Ω.substLifetimes σ)
  refine
    { declsWf := h.declsWf
      tyVarsWf := h.tyVarsWf.withLifetimes (by
        intro name τ hlookup
        exact BC.Value.AllFrozen.substCtx_fixed hcompat hfixes Γ.frozenLive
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
              tsb.map (BC.Value.substLifetimes σ), ?_, ?_, ?_⟩
            · simpa only [Value.substLifetimes] using EnvRead.substLifetimes σ hb
            · simpa only [Finset.image_empty, ExtSubtypeMode.rename] using BC.ExtSubtype.substLifetimes_ext σ hinj hp
            · simpa only [Finset.image_empty, ExtSubtypeMode.rename] using BC.ExtSubtype.substLifetimes_ext σ hinj hf
        | deadMutBorrow | deadShrBorrow => simp [Value.substLifetimes] at hv
        | bot opt _ =>
            cases opt with
            | none => simp [Value.substLifetimes] at hv
            | some => simp [Value.substLifetimes] at hv
        | lit | var | tuple | box | adt | mutLoan | mutBorrow | shrLoan | shrBorrow
        | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | resBorrow
        | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | ifThenElse | fnPtr | ghost =>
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
              tsl.map (BC.Value.substLifetimes σ), c.substLifetimes σ, ?_, ?_, ?_⟩
            · simpa only [Value.substLifetimes] using EnvRead.substLifetimes σ hl
            · simpa only [Finset.image_empty, ExtSubtypeMode.rename] using BC.ExtSubtype.substLifetimes_ext σ hinj hp
            · simpa only [Finset.image_empty, ExtSubtypeMode.rename] using BC.ExtSubtype.substLifetimes_ext σ hinj hf
        | deadMutBorrow | deadShrBorrow => simp [Value.substLifetimes] at hv
        | bot opt _ =>
            cases opt with
            | none => simp [Value.substLifetimes] at hv
            | some => simp [Value.substLifetimes] at hv
        | lit | var | tuple | box | adt | mutLoan | mutBorrow | shrLoan | shrBorrow
        | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | resLoan
        | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | ifThenElse | fnPtr | ghost =>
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
              tsb.map (BC.Value.substLifetimes σ), ?_, ?_, ?_⟩
            · simpa only [Value.substLifetimes] using EnvRead.substLifetimes σ hb
            · obtain ⟨τ_c, htc, hcc⟩ := ht
              refine ⟨τ_c.substLifetimes σ, ?_, BC.Compat.substLifetimes σ hcc⟩
              simpa only [Finset.image_empty] using HasType.substLifetimes σ htc
            · simpa only [Finset.image_empty, ExtSubtypeMode.rename] using BC.ExtSubtype.substLifetimes_ext σ hinj hf
        | deadMutBorrow | deadShrBorrow => simp [Value.substLifetimes] at hv
        | bot opt _ =>
            cases opt with
            | none => simp [Value.substLifetimes] at hv
            | some => simp [Value.substLifetimes] at hv
        | lit | var | tuple | box | adt | mutLoan | mutBorrow | shrLoan | shrBorrow
        | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | resLoan
        | activatedResLoan | activatedResBorrow | resBorrow | cyclicResBorrow | ifThenElse | fnPtr | ghost =>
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
              tsl.map (BC.Value.substLifetimes σ), c.substLifetimes σ, ?_, ?_, ?_⟩
            · simpa only [Value.substLifetimes] using EnvRead.substLifetimes σ hl
            · obtain ⟨τ_c, htc, hcc⟩ := ht
              refine ⟨τ_c.substLifetimes σ, ?_, BC.Compat.substLifetimes σ hcc⟩
              simpa only [Finset.image_empty] using HasType.substLifetimes σ htc
            · simpa only [Finset.image_empty, ExtSubtypeMode.rename] using BC.ExtSubtype.substLifetimes_ext σ hinj hf
        | deadMutBorrow | deadShrBorrow => simp [Value.substLifetimes] at hv
        | bot opt _ =>
            cases opt with
            | none => simp [Value.substLifetimes] at hv
            | some => simp [Value.substLifetimes] at hv
        | lit | var | tuple | box | adt | mutLoan | mutBorrow | shrLoan | shrBorrow
        | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | resLoan
        | activatedResLoan | activatedResBorrow | resBorrow | cyclicResLoan | ifThenElse | fnPtr | ghost =>
            simp [Value.substLifetimes] at hv
      cmbContent := by
        intro π_b ℓ A β τ_p_0 τ_p τ_c_0 τ_c v_c hread
        obtain ⟨v₀, hread₀, hv₀⟩ := EnvRead.substLifetimes_inv σ hread
        obtain ⟨A', β', τ_p'_0, τ_p', τ_c'_0, τ_c', v_c', rfl, rfl, hβ, hτ_p_0, hτ_p, hτ_c_0,
          hτ_c, hv_c⟩ := Value.substLifetimes_eq_cyclicMutBorrow hv₀
        obtain ⟨π_l, vis, α, τ_f, τs, hloan, htype⟩ := h.cmbContent hread₀
        have hloan' := EnvRead.substLifetimes σ hloan
        simp only [Value.substLifetimes] at hloan'
        refine ⟨π_l, vis, α.map σ, τ_f.substLifetimes σ,
          τs.map (BC.Value.substLifetimes σ), hloan', ?_⟩
        simpa only [hv_c, Finset.image_empty] using HasType.substLifetimes σ htype
      crlContent := by
        intro π vis ℓ A b₀ b f ts c hr
        obtain ⟨v₀, hr₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
        cases v₀ with
        | cyclicResLoan vis₀ ℓ₀ Α_c b₀₀ b₁ f₀ ts₀ c₀ =>
            simp only [Value.substLifetimes, Value.cyclicResLoan.injEq] at hv
            rcases hv with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            obtain ⟨ρ, bb, fb₀, fb, p, tsb, hb, ht⟩ := h.crlContent hr₀
            refine ⟨ρ, bb.map σ, fb₀.substLifetimes σ, fb.substLifetimes σ, p.substLifetimes σ,
              tsb.map (BC.Value.substLifetimes σ), ?_, ?_⟩
            · simpa only [Value.substLifetimes] using EnvRead.substLifetimes σ hb
            · simpa only [Finset.image_empty] using HasType.substLifetimes σ ht
        | deadMutBorrow | deadShrBorrow => simp [Value.substLifetimes] at hv
        | bot opt _ =>
            cases opt with
            | none => simp [Value.substLifetimes] at hv
            | some => simp [Value.substLifetimes] at hv
        | lit | var | tuple | box | adt | mutLoan | mutBorrow | shrLoan | shrBorrow
        | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | resLoan
        | activatedResLoan | activatedResBorrow | resBorrow | cyclicResBorrow | ifThenElse | fnPtr | ghost =>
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
    exact Value.WellFormed.substLifetimes h.declsWf σ hinj hcompat (Γ' := Γ') rfl rfl hfixes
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
      relatedMutb.substLifetimes σ hinj (Γ' := Γ') rfl hrel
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
      τs.map (BC.Value.substLifetimes σ),
      hloan', ?_⟩
    simpa only [hα_b₀, hτ_p] using
      relatedMutb.substLifetimes σ hinj (Γ' := Γ') rfl hrel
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
    simpa only [hτ_f] using BC.Compat.substLifetimes σ htype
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
      τs.map (BC.Value.substLifetimes σ),
      hloan', ?_⟩
    simpa only [hτ_c] using BC.Compat.substLifetimes σ htype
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
    obtain ⟨π_l, vis, β, v_l, hloan, hle, U, hαU, hU, hsub⟩ := h.sbToSl hread₀
    have hloan' := EnvRead.substLifetimes σ hloan
    simp only [Value.substLifetimes] at hloan'
    refine ⟨π_l, vis, β.map σ, v_l.substLifetimes σ, hloan', ?_, U.map (Option.map σ), ?_, ?_,
      ?_⟩
    · simpa only [Option.map_some, hα₀] using
        BC.LftLe.substLifetimesTight σ hle
    · intro u hu
      obtain ⟨u₀, hu₀, rfl⟩ := List.mem_map.mp hu
      simpa only [Option.map_some, hα₀] using
        BC.LftLe.substLifetimesTight σ (hαU u₀ hu₀)
    · -- TODO(exadt-w1): the bounds of a shared loan's content along a lifetime substitution:
      -- `Value.BoundAt Ω U v_l` renamed by `σ` (the bounding shared loan is renamed in place,
      -- `EnvRead.substLifetimes`; the logical read for a lifetime below the renamed bounds in a
      -- context is the renaming of one for the original bounds, pulled back along the
      -- injective `σ`, as for the views up to saturation in `SharedSubtypeVTB.substLifetimes`).
      sorry
    · simpa only [hτ₀, hα₀, ExtSubtypeMode.rename, Option.map_some] using
        SharedSubtypeVTB.substLifetimes σ (Γ' := Γ') rfl rfl hsub
  · intro p hp
    rw [Env.bindings_substLifetimes] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨b, v⟩ := q
    exact Value.AllValidLifetimes.substLifetimes hcompat
      (h.allLive (b, v) hq)

private theorem Env.AnonDroppable.substLifetimes {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Ω : Env} (σ : Lifetime → Lifetime)
    [hcompat : LftSubstCompat σ Γ]
    (hΓ' : Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ)
    (h : Env.AnonDroppable D Δ Γ Ω) :
    Env.AnonDroppable D Δ Γ' (Ω.substLifetimes σ) := by
  intro b v hmem hb
  rw [hΓ']
  rw [Env.bindings_substLifetimes] at hmem
  obtain ⟨q, hq, heq⟩ := List.mem_map.mp hmem
  obtain ⟨b₀, v₀⟩ := q
  simp only [Prod.mk.injEq] at heq
  obtain ⟨hbinder, hv⟩ := heq
  subst b
  subst v
  simpa using (Forgettable.substLifetimes σ
    (inside := false) (h hq hbinder))

private theorem Env.WellFormedAndLive.mono {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hΓ'Γ : BC.Ctx.Le Γ' Γ)
    (hfrozen : Γ.frozen ⊆ Γ'.frozen)
    (hhidEq : Γ'.hidden = Γ.hidden)
    (hDeadBack : ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α)
    (htyVarsFrozen : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ → τ.AllFrozen Γ')
    (htyVarsForget : ∀ {name : String},
      TyVarForget Δ name →
      ∃ τ, Δ.types name = some τ ∧
        BC.Forgettable D BC.TyVarCtx.empty Γ'.frozenOnly ∅ false τ)
    (h : Env.WellFormedAndLive D Δ Γ Ω) :
    Env.WellFormedAndLive D Δ Γ' Ω := by
  have hhidden : Γ.hidden ⊆ Γ'.hidden := hhidEq.symm.subset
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
        exact ⟨ρ, res_b, a, b, p', f₀', f', ts', hb, BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hp, BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hf⟩
      rbToRl := by
        intro π res_b ℓ a₀ a b₀ b p f_0 f ts hr
        obtain ⟨ρ, res, vis, α, β, p', f', ts', c, hl, hp, hf⟩ := h.rbToRl hr
        exact ⟨ρ, res, vis, α, β, p', f', ts', c, hl, BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hp, BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hf⟩
      crlToCrb := by
        intro π vis ℓ A b₀ b f ts c hr
        obtain ⟨ρ, β, f₀', f', p, ts', hb, ht, hf⟩ := h.crlToCrb hr
        exact ⟨ρ, β, f₀', f', p, ts', hb, ht.imp fun _ hp => ⟨hp.1.mono hΓΓ' hΓ'Γ, hp.2⟩, BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hf⟩
      crbToCrl := by
        intro π ℓ A b₀ β f_0 f p ts hr
        obtain ⟨ρ, vis, b, f', ts', c, hl, ht, hf⟩ := h.crbToCrl hr
        exact ⟨ρ, vis, b, f', ts', c, hl, ht.imp fun _ hp => ⟨hp.1.mono hΓΓ' hΓ'Γ, hp.2⟩, BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hf⟩
      crlContent := by
        intro π vis ℓ A b₀ b f ts c hr
        obtain ⟨ρ, β, f₀', f', p, ts', hb, ht⟩ := h.crlContent hr
        exact ⟨ρ, β, f₀', f', p, ts', hb, ht.mono hΓΓ' hΓ'Γ⟩
      cmbContent := by
        intro π_b ℓ A β τ_p_0 τ_p τ_c_0 τ_c v_c hread
        obtain ⟨π_l, vis, α, τ_f, τs, hloan, htype⟩ := h.cmbContent hread
        exact ⟨π_l, vis, α, τ_f, τs, hloan, htype.mono hΓΓ' hΓ'Γ⟩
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
      | mem hn => exact hDeadBack (some _) (.mem hn)
      | empty => exact .empty
    intro p hp
    exact (h.bindingsWf p hp).mono h.declsWf hΓΓ' hΓ'Γ hfrozen hhidden
      (fun _ => hDeadBack')
  · intro π_l vis ℓ α_l₀ α_l τ_f τs hread
    obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur,
      hborrow, hrel⟩ := h.mlToMb hread
    obtain ⟨_, hwb⟩ := h.readValue hborrow
    exact ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur,
      hborrow, hrel.mono h.declsWf hΓΓ' hwb.2.2.2.2⟩
  · intro π_b ℓ α_b₀ α_b τ_p_0 τ_p v_cur hread
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrel⟩ := h.mbToMl hread
    obtain ⟨_, hwb⟩ := h.readValue hread
    exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrel.mono h.declsWf hΓΓ' hwb.2.2.2.2⟩
  · intro π_l vis ℓ A α τ_f τs hread
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, htype⟩ := h.cmlToCmb hread
    exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, htype⟩
  · intro π_b ℓ A β τ_p_0 τ_p τ_c_0 τ_c v_c hread
    obtain ⟨π_l, vis, α, τ_f, τs, hloan, htype⟩ := h.cmbToCml hread
    exact ⟨π_l, vis, α, τ_f, τs, hloan, htype⟩
  · intro π_b ℓ α₀ τ₀ α τ hread
    obtain ⟨π_l, vis, β, v_l, hloan, hle, U, hαU, hU, hsub⟩ := h.sbToSl hread
    exact ⟨π_l, vis, β, v_l, hloan, hΓΓ'.lftLe hle, U, fun u hu => hΓΓ'.lftLe (hαU u hu), hU,
      SharedSubtypeVTB.UpToSat.ext hsub hΓΓ' (fun _ _ h => Or.inl (hΓ'Γ.lftLe h)) hhidEq⟩
  · intro p hp
    exact Value.AllValidLifetimes.monoLive hlive
      (h.allLive p hp)

private theorem allFrozen_freeze {Γ : LftCtx} {τ : BC.Value}
    (h : τ.AllFrozen Γ) : τ.AllFrozen Γ.freeze := by
  have hop : ∀ α, BC.LftFrozenOptOrBound Γ α → BC.LftFrozenOptOrBound Γ.freeze α := by
    intro α ha
    rcases α with _ | (α | k)
    · exact ha
    · exact Finset.mem_union_right _ ha
    · trivial
  induction τ using BC.Value.induct with
  | symbolic => simp only [BC.Value.AllFrozen]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨hop α h.1, hop β h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨hop α h.1, hop β h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | lit l => simp only [BC.Value.AllFrozen]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨fun α ha => Finset.mem_union_right _ (h.1 α ha),
        fun τ ht => ihs τ ht (h.2.1 τ ht), ih h.2.2⟩
  | var a => simp only [BC.Value.AllFrozen]
  | bot τ ih => simp only [BC.Value.AllFrozen]
  | tuple τs ih =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact fun τ ht => ih τ ht (h τ ht)
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨hop α h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨hop α h.1, ih h.2⟩
  | mutLoan α τ ih =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨hop α h.1, ih h.2⟩
  | shrLoan α τ ih =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨hop α h.1, ih h.2⟩
  | box τ ih =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ih h
  | adt T αs τs ih =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨fun α ha => hop α (h.1 α ha), fun τ ht => ih τ ht (h.2 τ ht)⟩
  | cons T n τs υs iht ihv =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact fun v hv => ihv v hv (h v hv)

/-- Freezing transports the complete strict environment invariant, including
    the concretization's frozen-context forget constraints. It imposes no
    droppability requirement on held argument values. -/
theorem Env.WellFormedAndLive.freeze {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (h : Env.WellFormedAndLive D Δ Γ Ω) :
    Env.WellFormedAndLive D Δ Γ.freeze Ω := by
  have hΓ : BC.Ctx.Le Γ Γ.freeze :=
    ⟨fun _ hc => .assum hc, fun _ hn => .mem hn⟩
  have hfr : Γ.frozen ⊆ Γ.freeze.frozen :=
    fun _ ha => Finset.mem_union_right _ ha
  have hle : BC.LftCtx.Le Γ.toLftCtx Γ.freeze.toLftCtx :=
    ⟨fun _ ha => ha, hfr, fun _ _ ha => hΓ.lftLe ha⟩
  have hdead : ∀ α, BC.LftDead Γ.freeze α → BC.LftDead Γ α := by
    intro α hd
    cases hd with
    | mem hn => exact .mem hn
    | empty => exact .empty
  have hforget : ∀ {name : String},
      TyVarForget Δ name →
      ∃ τ, Δ.types name = some τ ∧
        BC.Forgettable D BC.TyVarCtx.empty Γ.freeze.frozenOnly ∅ false τ := by
    intro name hf
    obtain ⟨τ, ht, hforget⟩ := h.tyVarsWf.forget hf
    exact ⟨τ, ht, FrozenForget.forget_frozenOnly_mono h.declsWf hle
      (h.tyVarsWf.typesWf ht) (h.tyVarsWf.frozen ht) hforget⟩
  have hΓback : BC.Ctx.Le Γ.freeze Γ :=
    ⟨fun _ hc => .assum hc, fun _ hn => .mem hn⟩
  exact h.mono hΓ hΓback hfr rfl (fun _ hd => hdead _ hd) (fun _ ha => ha)
    (fun ht => allFrozen_freeze (h.tyVarsWf.frozen ht)) hforget

theorem Env.SimInvariant.mono {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hΓ'Γ : BC.Ctx.Le Γ' Γ)
    (hfrozen : Γ.frozen ⊆ Γ'.frozen)
    (hhidden : Γ'.hidden = Γ.hidden)
    (hhcv : HiddenConstraintsValid Γ' Ω)
    (hDeadBack : ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α)
    (htyVarsFrozen : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ → τ.AllFrozen Γ')
    (htyVarsForget : ∀ {name : String},
      TyVarForget Δ name →
      ∃ τ, Δ.types name = some τ ∧
        BC.Forgettable D BC.TyVarCtx.empty Γ'.frozenOnly ∅ false τ)
    (h : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ Γ' [] Ω := by
  refine ⟨⟨h.core.wellFormedAndLive.mono hΓΓ' hΓ'Γ hfrozen hhidden
      hDeadBack hlive htyVarsFrozen htyVarsForget,
    Env.AnonDroppable.mono hΓΓ' hΓ'Γ
      h.core.anonDroppable,
    Env.OuterFramesFrozen.mono hfrozen hhidden.symm.subset h.core.outerFrozen⟩, h.closedCycles,
    h.borrowDepAcyclic, ?_, hhcv,
    h.cyclicSetsCovered.mono hΓΓ' hhidden hDeadBack hlive,
    h.shcClosed.congr (fun _ _ => ⟨hΓΓ'.lftLe, hΓ'Γ.lftLe⟩) hhidden⟩
  exact h.hiddenWf.mono hΓΓ' hhidden hlive

/-- `Γ'` extends `Γ` with hidden constraints (`Rv-SharedBorrow`'s
    `shared_hidden_constraints`, Reorg-AddHiddenConstraint): the same live, frozen and hidden
    lifetimes, the constraints of `Γ`, and new constraints `λ ≤ η` with `λ` not hidden and `η`
    hidden. Proof-only. -/
def LftCtx.HiddenExt (Γ Γ' : LftCtx) : Prop :=
  Γ'.live = Γ.live ∧ Γ'.frozen = Γ.frozen ∧ Γ'.hidden = Γ.hidden ∧
    Γ.constraints ⊆ Γ'.constraints ∧
    ∀ c ∈ Γ'.constraints, c ∉ Γ.constraints → c.shorter ∉ Γ.hidden ∧ c.longer ∈ Γ.hidden

theorem LftCtx.HiddenExt.ctxLe {Γ Γ' : LftCtx} (h : Γ.HiddenExt Γ') : BC.Ctx.Le Γ Γ' :=
  ⟨fun _ hc => BC.LftLe.assum (h.2.2.2.1 hc),
    fun x hx => BC.LftDead.mem (fun hl => hx (by
      show x ∈ Γ.live
      rw [← h.1]
      exact hl))⟩

/-- Adding hidden constraints gives the hidden lifetimes no new upper bound: a derivation in
    `Γ'` starting from a hidden lifetime only crosses hidden lifetimes (`Γ'.hiddenConstraints`;
    a hidden lifetime is live), and the added constraints start below a lifetime which is not
    hidden. -/
theorem LftCtx.HiddenExt.coneOn {Γ Γ' : LftCtx} (h : Γ.HiddenExt Γ') :
    ConeOn Γ.hidden Γ Γ' := by
  have key : ∀ {x y : Option Lifetime}, BC.LftLe Γ' x y → ∀ a, x = some a → a ∈ Γ.hidden →
      BC.LftLe Γ x y ∧ ∃ b, y = some b ∧ b ∈ Γ.hidden := by
    intro x y hxy
    induction hxy with
    | refl heq =>
        intro a hx ha
        exact ⟨.refl heq, a, heq ▸ hx, ha⟩
    | assum hc =>
        intro a hx ha
        cases hx
        rename_i a b
        by_cases hc₀ : (⟨a, b⟩ : BC.LftConstraint) ∈ Γ.constraints
        · exact ⟨.assum hc₀, b, rfl, Γ.hiddenConstraints _ hc₀ ha⟩
        · exact absurd ha (h.2.2.2.2 _ hc hc₀).1
    | trans _ _ ih₁ ih₂ =>
        intro a hx ha
        obtain ⟨h₁, b, hb, hbh⟩ := ih₁ a hx ha
        obtain ⟨h₂, c, hc, hch⟩ := ih₂ b hb hbh
        exact ⟨.trans h₁ h₂, c, hc, hch⟩
    | deadLe hd =>
        intro a hx ha
        subst hx
        cases hd with
        | mem hn =>
            refine absurd ?_ hn
            show a ∈ Γ'.live
            rw [h.1]
            exact Γ.hiddenLive ha
  intro γ hγ δ hδ
  exact (key hδ γ rfl hγ).1

/-- Adding hidden constraints derives new orderings only from a lifetime which is not hidden
    to a hidden one: a derivation in `Γ'` using an added constraint `λ ≤ η` (`λ` not hidden,
    `η` hidden) starts below `λ`, hence at a lifetime which is not hidden, and continues above
    `η`, hence ends at a hidden lifetime. -/
theorem LftCtx.HiddenExt.newHiddenFacts {Γ Γ' : LftCtx} (h : Γ.HiddenExt Γ') :
    Γ.NewHiddenFacts Γ' := by
  intro a b hab
  induction hab with
  | refl heq => exact Or.inl (.refl heq)
  | assum hc =>
      rename_i x y
      by_cases hc₀ : (⟨x, y⟩ : BC.LftConstraint) ∈ Γ.constraints
      case pos => exact Or.inl (.assum hc₀)
      case neg =>
        exact Or.inr ⟨⟨x, rfl, (h.2.2.2.2 _ hc hc₀).1⟩, y, rfl, (h.2.2.2.2 _ hc hc₀).2⟩
  | trans _ _ ih₁ ih₂ =>
      rename_i x z y _ _
      rcases ih₁ with h₁ | ⟨hx, z', hz, hz'⟩
      case inl =>
        rcases ih₂ with h₂ | ⟨⟨z'', hz, hz''⟩, hy⟩
        case inl => exact Or.inl (h₁.trans h₂)
        case inr =>
          cases x with
          | none => exact Or.inl (.deadLe BC.LftDead.empty)
          | some x =>
              subst hz
              by_cases hxh : x ∈ Γ.hidden
              case pos => exact absurd hxh (LftCtx.not_hidden_of_le h₁ hz'')
              case neg => exact Or.inr ⟨⟨x, rfl, hxh⟩, hy⟩
      case inr =>
        rcases ih₂ with h₂ | ⟨⟨z'', hz₂, hz''⟩, _⟩
        case inl =>
          subst hz
          exact Or.inr ⟨hx, LftCtx.hidden_le_hidden h₂ hz'⟩
        case inr =>
          rw [hz] at hz₂
          cases hz₂
          exact absurd hz' hz''
  | deadLe hd =>
      left
      refine .deadLe ?_
      cases hd with
      | empty => exact BC.LftDead.empty
      | mem hn =>
          refine BC.LftDead.mem (fun hl => hn ?_)
          show _ ∈ Γ'.live
          rw [h.1]
          exact hl

/-- **One-way transport of the strict well-formedness** along a weakening which gives the
    hidden lifetimes no new upper bound and kills nothing, for an environment whose hidden
    lifetimes are hidden in `Γ` (the counterpart of `Env.WellFormedAndLive.mono` without the
    reverse weakening). -/
private theorem Env.WellFormedAndLive.mono_cone {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hcone : ConeOn Γ.hidden Γ Γ')
    (hfrozen : Γ.frozen ⊆ Γ'.frozen)
    (hhidden : Γ.hidden ⊆ Γ'.hidden)
    (hDeadBack : ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α)
    (htyVarsFrozen : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ → τ.AllFrozen Γ')
    (htyVarsForget : ∀ {name : String},
      TyVarForget Δ name →
      ∃ τ, Δ.types name = some τ ∧
        BC.Forgettable D BC.TyVarCtx.empty Γ'.frozenOnly ∅ false τ)
    (hH : Ω.hiddenOf.toFinset ⊆ Γ.hidden)
    (hnew : Γ.NewHiddenFacts Γ') (hhidEq : Γ'.hidden = Γ.hidden)
    (h : Env.WellFormedAndLive D Δ Γ Ω) :
    Env.WellFormedAndLive D Δ Γ' Ω := by
  have hD := h.declsWf
  have hE : ConeOn Γ.hidden Γ Γ' := hcone
  have hidRead : ∀ {π : Path} {w : Value}, EnvRead Ω π w → ∀ x ∈ w.hiddenOf, x ∈ Γ.hidden :=
    fun hr x hx => hH (hr.hiddenOf_subset (Multiset.mem_toFinset.mpr hx))
  have tyT : ∀ {w : Value} {Α' : BC.LftSet} {τ : BC.Value} {Γ₀ : LftCtx} {Α₀ : BC.LftSet}
      {ad : Bool}, w.WellFormed D Δ Γ₀ Α₀ ad → (∀ x ∈ w.hiddenOf, x ∈ Γ.hidden) →
      HasType D Δ Γ Α' w τ → HasType D Δ Γ' Α' w τ :=
    fun hw hw' ht => HasTypeY.mono_cone hD ht (Γ' := .ext Γ') ⟨rfl, rfl, rfl, hΓΓ', hE⟩
      (LftSet.Retarget.refl' _) le_rfl hw' hw' ⟨_, _, _, hw⟩
  refine
    { declsWf := h.declsWf
      tyVarsWf := h.tyVarsWf.withLifetimes htyVarsFrozen htyVarsForget
      bindingsWf := ?bindingsWf
      mlToMb := ?mlToMb
      mbToMl := ?mbToMl
      cmlToCmb := ?cmlToCmb
      cmbToCml := ?cmbToCml
      rlToRb := ?rlToRb
      rbToRl := ?rbToRl
      crlToCrb := ?crlToCrb
      crbToCrl := ?crbToCrl
      crlContent := ?crlContent
      cmbContent := ?cmbContent
      loanUnique := h.loanUnique
      borrowUnique := h.borrowUnique
      symbolicAgreement := fun hr hr' => h.symbolicAgreement hr hr'
      symbolicConditionalAgreement := fun hr hr' => h.symbolicConditionalAgreement hr hr'
      conditionalAgreement := fun hr hr' => h.conditionalAgreement hr hr'
      sbToSl := ?sbToSl
      allLive := ?allLive }
  case bindingsWf =>
    have hDeadBack' : ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α := by
      intro α hd
      cases hd with
      | mem hn => exact hDeadBack (some _) (.mem hn)
      | empty => exact .empty
    intro p hp
    exact (h.bindingsWf p hp).mono_cone hD hΓΓ' hE hfrozen hhidden (fun _ => hDeadBack')
      (fun x hx => hH (Multiset.mem_toFinset.mpr (Env.mem_hiddenOf_bindings.mpr ⟨p, hp, hx⟩)))
  case mlToMb =>
    intro π_l vis ℓ α_l₀ α_l τ_f τs hread
    obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur,
      hborrow, hrel⟩ := h.mlToMb hread
    obtain ⟨_, hwb⟩ := h.readValue hborrow
    exact ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur,
      hborrow, hrel.mono h.declsWf hΓΓ' hwb.2.2.2.2⟩
  case mbToMl =>
    intro π_b ℓ α_b₀ α_b τ_p_0 τ_p v_cur hread
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrel⟩ := h.mbToMl hread
    obtain ⟨_, hwb⟩ := h.readValue hread
    exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrel.mono h.declsWf hΓΓ' hwb.2.2.2.2⟩
  case cmlToCmb =>
    intro π_l vis ℓ A α τ_f τs hread
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, htype⟩ := h.cmlToCmb hread
    exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, htype⟩
  case cmbToCml =>
    intro π_b ℓ A β τ_p_0 τ_p τ_c_0 τ_c v_c hread
    obtain ⟨π_l, vis, α, τ_f, τs, hloan, htype⟩ := h.cmbToCml hread
    exact ⟨π_l, vis, α, τ_f, τs, hloan, htype⟩
  case rlToRb =>
    intro π res vis ℓ a₀ b₀ β α p f ts c hr
    obtain ⟨ρ, res_b, a, b, p', f₀', f', ts', hb, hp, hf⟩ := h.rlToRb hr
    obtain ⟨_, hwl⟩ := h.readValue hr
    obtain ⟨_, hwb⟩ := h.readValue hb
    obtain ⟨-, -, -, -, -, -, -, -, -, hwp, -, -⟩ := hwl
    obtain ⟨-, -, -, -, -, -, -, -, hwf, -⟩ := hwb
    exact ⟨ρ, res_b, a, b, p', f₀', f', ts', hb, hp.mono_ext hD hΓΓ' hwp,
      hf.mono_ext hD hΓΓ' hwf⟩
  case rbToRl =>
    intro π res_b ℓ a₀ a b₀ b p f_0 f ts hr
    obtain ⟨ρ, res, vis, α, β, p', f', ts', c, hl, hp, hf⟩ := h.rbToRl hr
    obtain ⟨_, hwl⟩ := h.readValue hl
    obtain ⟨_, hwb⟩ := h.readValue hr
    obtain ⟨-, -, -, -, -, -, -, -, -, hwp, -, -⟩ := hwl
    obtain ⟨-, -, -, -, -, -, -, -, hwf, -⟩ := hwb
    exact ⟨ρ, res, vis, α, β, p', f', ts', c, hl, hp.mono_ext hD hΓΓ' hwp,
      hf.mono_ext hD hΓΓ' hwf⟩
  case crlToCrb =>
    intro π vis ℓ A b₀ b f ts c hr
    obtain ⟨ρ, β, f₀', f', p, ts', hb, ht, hf⟩ := h.crlToCrb hr
    obtain ⟨_, hwl⟩ := h.readValue hr
    obtain ⟨_, hwb⟩ := h.readValue hb
    have hvc := Value.hiddenOf_child_sub (e := .loan) rfl (hidRead hr)
    obtain ⟨-, -, -, hwc, -, -, -⟩ := hwl
    obtain ⟨-, -, -, -, -, hwf, -, -⟩ := hwb
    exact ⟨ρ, β, f₀', f', p, ts', hb, ht.imp fun _ hp => ⟨tyT hwc hvc hp.1, hp.2⟩,
      hf.mono_ext hD hΓΓ' hwf⟩
  case crbToCrl =>
    intro π ℓ A b₀ β f_0 f p ts hr
    obtain ⟨ρ, vis, b, f', ts', c, hl, ht, hf⟩ := h.crbToCrl hr
    obtain ⟨_, hwl⟩ := h.readValue hl
    obtain ⟨_, hwb⟩ := h.readValue hr
    have hvc := Value.hiddenOf_child_sub (e := .loan) rfl (hidRead hl)
    obtain ⟨-, -, -, hwc, -, -, -⟩ := hwl
    obtain ⟨-, -, -, -, -, hwf, -, -⟩ := hwb
    exact ⟨ρ, vis, b, f', ts', c, hl, ht.imp fun _ hp => ⟨tyT hwc hvc hp.1, hp.2⟩,
      hf.mono_ext hD hΓΓ' hwf⟩
  case crlContent =>
    intro π vis ℓ A b₀ b f ts c hr
    obtain ⟨ρ, β, f₀', f', p, ts', hb, ht⟩ := h.crlContent hr
    obtain ⟨_, hwl⟩ := h.readValue hr
    exact ⟨ρ, β, f₀', f', p, ts', hb,
      tyT hwl.2.2.2.1 (Value.hiddenOf_child_sub (e := .loan) rfl (hidRead hr)) ht⟩
  case cmbContent =>
    intro π_b ℓ A β τ_p_0 τ_p τ_c_0 τ_c v_c hread
    obtain ⟨π_l, vis, α, τ_f, τs, hloan, htype⟩ := h.cmbContent hread
    obtain ⟨_, hwb⟩ := h.readValue hread
    exact ⟨π_l, vis, α, τ_f, τs, hloan,
      tyT hwb.2.2.2.1 (Value.hiddenOf_child_sub (e := .cycle) rfl (hidRead hread)) htype⟩
  case sbToSl =>
    intro π_b ℓ α₀ τ₀ α τ hread
    obtain ⟨π_l, vis, β, v_l, hloan, hle, U, hαU, hU, hsub⟩ := h.sbToSl hread
    exact ⟨π_l, vis, β, v_l, hloan, hΓΓ'.lftLe hle, U, fun u hu => hΓΓ'.lftLe (hαU u hu), hU,
      SharedSubtypeVTB.UpToSat.ext hsub hΓΓ' hnew hhidEq⟩
  case allLive =>
    intro p hp
    exact Value.AllValidLifetimes.monoLive hlive
      (h.allLive p hp)

/-- **One-way transport of the core invariant along added hidden constraints** (approved
    Lean-only lemma; it replaces the reverse weakening `Ctx.Le Γ' Γ`, which is false: the
    added constraints are recorded because `Γ` does not derive them). -/
theorem Env.CoreSimInvariant.addHiddenConstraints {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {held : List Value} {Ω : Env}
    (hext : Γ.HiddenExt Γ') (hhwf : HiddenWf D Γ (Env.consAnonList held Ω))
    (h : Env.CoreSimInvariant D Δ Γ held Ω) : Env.CoreSimInvariant D Δ Γ' held Ω := by
  obtain ⟨hwf, hanon⟩ : Env.WellFormedAndLive D Δ Γ' (Env.consAnonList held Ω) ∧
      Env.AnonDroppable D Δ Γ' Ω := by
    have hD := h.wellFormedAndLive.declsWf
    have hwfΓ := h.wellFormedAndLive
    have hH : (Env.consAnonList held Ω).hiddenOf.toFinset ⊆ Γ.hidden := hhwf.2.1.2.2
    have hle := hext.ctxLe
    have hcone := hext.coneOn
    have hfrozen : Γ.frozen ⊆ Γ'.frozen := by rw [hext.2.1]
    have hhidden : Γ.hidden ⊆ Γ'.hidden := by rw [hext.2.2.1]
    have hDeadBack : ∀ γ : Option Lifetime, BC.LftDead Γ' γ → BC.LftDead Γ γ := by
      intro γ hdead
      cases γ with
      | none => exact BC.LftDead.empty
      | some x =>
          refine BC.LftDead.mem (fun hl => hdead.not_live ?_)
          show x ∈ Γ'.live
          rw [hext.1]
          exact hl
    have hliveF : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α := by
      intro α hα
      show α ∈ Γ'.live
      rw [hext.1]
      exact hα
    have hLe : BC.LftCtx.Le Γ.toLftCtx Γ'.toLftCtx :=
      ⟨fun _ ha => hliveF _ ha, hfrozen, fun _ _ ha => hle.lftLe ha⟩
    have htyVarsFrozen : ∀ {name : String} {τ : BC.Value},
        Δ.types name = some τ → τ.AllFrozen Γ' :=
      fun ht => BC.Value.AllFrozen.mono_frozen hfrozen (hwfΓ.tyVarsWf.frozen ht)
    have htyVarsForget : ∀ {name : String}, TyVarForget Δ name →
        ∃ τ, Δ.types name = some τ ∧
          BC.Forgettable D BC.TyVarCtx.empty Γ'.frozenOnly ∅ false τ := by
      intro name hc
      obtain ⟨τ, ht, hf⟩ := hwfΓ.tyVarsWf.forget hc
      exact ⟨τ, ht, FrozenForget.forget_frozenOnly_mono hD hLe
        (hwfΓ.tyVarsWf.typesWf ht) (hwfΓ.tyVarsWf.frozen ht) hf⟩
    refine ⟨hwfΓ.mono_cone hle hcone hfrozen hhidden hDeadBack hliveF htyVarsFrozen
      htyVarsForget hH hext.newHiddenFacts hext.2.2.1, ?_⟩
    intro b v hmem hb
    have hmem' : (b, v) ∈ (Env.consAnonList held Ω).bindings := by
      simp [Env.bindings_consAnonList, hmem]
    have hvH : ∀ x ∈ v.hiddenOf, x ∈ Γ.hidden := fun x hx =>
      hH (Multiset.mem_toFinset.mpr (Env.mem_hiddenOf_bindings.mpr ⟨(b, v), hmem', hx⟩))
    exact Forgettable.mono_cone hD (h.anonDroppable hmem hb) (Γ' := .ext Γ')
      ⟨rfl, rfl, rfl, hle, hcone⟩ (LftSet.Retarget.refl' _) hvH hvH
      ⟨_, _, _, hwfΓ.bindingsWf _ hmem'⟩
  exact ⟨hwf, hanon,
    Env.OuterFramesFrozen.mono (by rw [hext.2.1]) (by rw [hext.2.2.1]) h.outerFrozen⟩

/-- Adding hidden constraints (`LftCtx.HiddenExt`) preserves the simulation invariant, given
    the validity and the closure of the hidden constraints of the extended context. -/
theorem Env.SimInvariant.addHidden {Δ : TyVarCtx} {Γ Γ' : LftCtx} {held : List Value}
    {Ω : Env} (hext : Γ.HiddenExt Γ')
    (hhcv : HiddenConstraintsValid Γ' (Env.consAnonList held Ω))
    (hshc : ShcClosed Γ' (Env.consAnonList held Ω))
    (h : Env.SimInvariant D Δ Γ held Ω) : Env.SimInvariant D Δ Γ' held Ω := by
  have hle := hext.ctxLe
  have hlive : Γ'.live = Γ.live := hext.1
  have hhidden : Γ'.hidden = Γ.hidden := hext.2.2.1
  have hDeadBack : ∀ γ : Option Lifetime, BC.LftDead Γ' γ → BC.LftDead Γ γ := by
    intro γ hdead
    cases γ with
    | none => exact BC.LftDead.empty
    | some x =>
        refine BC.LftDead.mem (fun hl => hdead.not_live ?_)
        show x ∈ Γ'.live
        rw [hlive]
        exact hl
  have hliveF : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α := by
    intro α hα
    show α ∈ Γ'.live
    rw [hlive]
    exact hα
  refine ⟨h.core.addHiddenConstraints hext h.hiddenWf, h.closedCycles, h.borrowDepAcyclic, ?_,
    hhcv, h.cyclicSetsCovered.mono hle hhidden hDeadBack hliveF, hshc⟩
  exact h.hiddenWf.mono hle hhidden hliveF

theorem BC.Ctx.Le.addConstraint {Γ : BC.LftCtx}
    (c : BC.LftConstraint)
    (hα : c.shorter ∈ Γ.live := by grind)
    (hβ : c.longer ∈ Γ.live := by grind) :
    BC.Ctx.Le Γ (Γ.addConstraint c hα hβ) := by
  exact ⟨fun _ hd => BC.LftLe.assum (Finset.mem_insert_of_mem hd),
    fun _ hdead => BC.LftDead.mem hdead⟩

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
          tsl.map (BC.Value.substLifetimes σ), c.substLifetimes σ, ?_, hp⟩
        simpa only [Value.substLifetimes] using EnvRead.substLifetimes σ hl
    | deadMutBorrow | deadShrBorrow => simp [Value.substLifetimes] at hv
    | bot opt _ =>
        cases opt with
        | none => simp [Value.substLifetimes] at hv
        | some => simp [Value.substLifetimes] at hv
    | lit | var | tuple | box | adt | mutLoan | mutBorrow | shrLoan | shrBorrow
    | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | resLoan
    | activatedResLoan | activatedResBorrow | resBorrow | cyclicResLoan | ifThenElse | fnPtr | ghost =>
        simp [Value.substLifetimes] at hv

/-- Renaming the lifetimes along `σ` maps a filtered set into the filter of a renamed
    superset in the tight image of the context. -/
private theorem filterLe_image_substLifetimesTight {σ : Lifetime → Lifetime} {Γ : BC.LftCtx}
    [hcompat : LftSubstCompat σ Γ] {μ : Option Lifetime} {A B : BC.LftSet}
    (hAB : A.image (Option.map σ) ⊆ B) :
    (BC.LftSet.filterLe Γ μ A).image (Option.map σ) ⊆
      BC.LftSet.filterLe (BC.LftCtx.substLifetimesTight σ Γ) (μ.map σ) B := by
  intro β' hβ'
  obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hβ'
  obtain ⟨hv, hle, γ, hγ, hβγ⟩ := BC.LftSet.mem_filterLe.mp hβ
  refine BC.LftSet.mem_filterLe.mpr ⟨?_, BC.LftLe.substLifetimesTight σ hle,
    γ.map σ, hAB (Finset.mem_image_of_mem _ hγ), BC.LftLe.substLifetimesTight σ hβγ⟩
  rcases β with _ | b
  case none => exact hv.elim
  case some => exact BC.LftLive.substLifetimesTight hcompat hv

/-- **Renaming an outer-shared-loan walk** along an injective `σ`: the walk of `Ω` from `Α`
    is matched, along the same paths, by a walk of `σ(Ω)` from any superset of `σ(Α)`,
    accumulating a superset of the renamed set. -/
private theorem OuterSharedLoans.substLifetimes {σ : Lifetime → Lifetime} {Γ Γ' : LftCtx}
    {Ω : Env} [hcompat : LftSubstCompat σ Γ]
    (hT : Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ)
    {Α Α' : BC.LftSet} {π π' : Path} {v : Value} {P : Projs}
    (h : OuterSharedLoans Γ Ω Α π v P Α' π') :
    ∀ {B : BC.LftSet}, Α.image (Option.map σ) ⊆ B →
      ∃ B', OuterSharedLoans Γ' (Ω.substLifetimes σ) B π (v.substLifetimes σ) P B' π' ∧
        Α'.image (Option.map σ) ⊆ B' := by
  have hfilter : ∀ {μ : Option Lifetime} {A B : BC.LftSet},
      A.image (Option.map σ) ⊆ B →
      (BC.LftSet.filterLe Γ μ A).image (Option.map σ) ⊆ BC.LftSet.filterLe Γ' (μ.map σ) B := by
    intro μ A B hAB
    rw [hT]
    exact filterLe_image_substLifetimesTight hAB
  induction h with
  | base hP =>
    intro B hAB
    exact ⟨B, .base hP, hAB⟩
  | ifThenElse hv _ ih =>
    intro B hAB
    subst hv
    obtain ⟨B', hw, hs⟩ := ih hAB
    exact ⟨B', by simp only [Value.substLifetimes]; exact .ifThenElse rfl hw, hs⟩
  | derefBox hv hP _ ih =>
    intro B hAB
    subst hv
    obtain ⟨B', hw, hs⟩ := ih hAB
    exact ⟨B', by simp only [Value.substLifetimes]; exact .derefBox rfl hP hw, hs⟩
  | derefMutBorrow hv hP _ ih =>
    intro B hAB
    subst hv
    obtain ⟨B', hw, hs⟩ := ih (hfilter (μ := some _) hAB)
    exact ⟨B', by simp only [Value.substLifetimes]; exact .derefMutBorrow rfl hP hw, hs⟩
  | @enterSharedLoan Α Α' π π' v v₀ vis ℓ α P hv _ ih =>
    intro B hAB
    subst hv
    have hsub : (if vis then insert α Α else Α).image (Option.map σ) ⊆
        (if vis then insert (α.map σ) B else B) := by
      cases vis with
      | true =>
        simp only [if_true, Finset.image_insert]
        exact Finset.insert_subset_insert _ hAB
      | false => exact hAB
    obtain ⟨B', hw, hs⟩ := ih hsub
    exact ⟨B', by simp only [Value.substLifetimes]; exact .enterSharedLoan rfl hw, hs⟩
  | enterVirtualMutLoan hv _ ih =>
    intro B hAB
    subst hv
    obtain ⟨B', hw, hs⟩ := ih hAB
    exact ⟨B', by simp only [Value.substLifetimes]; exact .enterVirtualMutLoan rfl hw, hs⟩
  | enterFakeMutLoan hv _ ih =>
    intro B hAB
    subst hv
    obtain ⟨B', hw, hs⟩ := ih hAB
    exact ⟨B', by simp only [Value.substLifetimes]; exact .enterFakeMutLoan rfl hw, hs⟩
  | cyclicMutLoan hv hb _ ih =>
    intro B _
    subst hv
    have hb' := EnvRead.substLifetimes σ hb
    simp only [Value.substLifetimes] at hb'
    obtain ⟨B', hw, hs⟩ := ih (subset_refl _)
    exact ⟨B', by simp only [Value.substLifetimes]; exact .cyclicMutLoan rfl hb' hw, hs⟩
  | cyclicResBorrow hv hP hl _ ih =>
    intro B _
    subst hv
    have hl' := EnvRead.substLifetimes σ hl
    simp only [Value.substLifetimes] at hl'
    obtain ⟨B', hw, hs⟩ := ih (subset_refl _)
    exact ⟨B', by simp only [Value.substLifetimes]; exact .cyclicResBorrow rfl hP hl' hw, hs⟩
  | enterVirtualBottom hv _ ih =>
    intro B hAB
    subst hv
    obtain ⟨B', hw, hs⟩ := ih hAB
    exact ⟨B', by simp only [Value.substLifetimes]; exact .enterVirtualBottom rfl hw, hs⟩
  | enterActivatedResBorrow hv _ ih =>
    intro B hAB
    subst hv
    obtain ⟨B', hw, hs⟩ := ih hAB
    exact ⟨B', by simp only [Value.substLifetimes]; exact .enterActivatedResBorrow rfl hw, hs⟩
  | enterResLoan hv _ ih =>
    intro B hAB
    subst hv
    obtain ⟨B', hw, hs⟩ := ih (hfilter (μ := some _) hAB)
    exact ⟨B', by simp only [Value.substLifetimes]; exact .enterResLoan rfl hw, hs⟩
  | enterActivatedResLoan hv _ ih =>
    intro B hAB
    subst hv
    obtain ⟨B', hw, hs⟩ := ih hAB
    exact ⟨B', by simp only [Value.substLifetimes]; exact .enterActivatedResLoan rfl hw, hs⟩
  | enterGhost hv _ ih =>
    intro B hAB
    subst hv
    obtain ⟨B', hw, hs⟩ := ih hAB
    exact ⟨B', by simp only [Value.substLifetimes]; exact .enterGhost rfl hw, hs⟩
  | fieldTuple hv hi hP _ ih =>
    intro B hAB
    subst hv
    obtain ⟨B', hw, hs⟩ := ih hAB
    refine ⟨B', ?_, hs⟩
    simp only [Value.substLifetimes]
    exact .fieldTuple rfl (by rw [List.getElem?_map, hi]; rfl) hP hw
  | fieldAdt hv hf hP _ ih =>
    intro B hAB
    subst hv
    obtain ⟨B', hw, hs⟩ := ih hAB
    refine ⟨B', ?_, hs⟩
    simp only [Value.substLifetimes]
    exact .fieldAdt rfl (by rw [List.getElem?_map, hf]; rfl) hP hw


private theorem foldl_union_image {σ : Lifetime → Lifetime} (f g : Value → Finset Lifetime) :
    ∀ (vs : List Value) (acc : Finset Lifetime), (∀ w ∈ vs, f w = (g w).image σ) →
      vs.foldl (fun a w => a ∪ f w) (acc.image σ) =
        (vs.foldl (fun a w => a ∪ g w) acc).image σ
  | [], _, _ => rfl
  | w :: ws, acc, h => by
    simp only [List.foldl_cons]
    rw [h w List.mem_cons_self, ← Finset.image_union]
    exact foldl_union_image f g ws _ (fun u hu => h u (List.mem_cons_of_mem _ hu))

private theorem foldl_add_map {σ : Lifetime → Lifetime} (f g : Value → Multiset Lifetime) :
    ∀ (vs : List Value) (acc : Multiset Lifetime), (∀ w ∈ vs, f w = (g w).map σ) →
      vs.foldl (fun a w => a + f w) (acc.map σ) = (vs.foldl (fun a w => a + g w) acc).map σ
  | [], _, _ => rfl
  | w :: ws, acc, h => by
    simp only [List.foldl_cons]
    rw [h w List.mem_cons_self, ← Multiset.map_add]
    exact foldl_add_map f g ws _ (fun u hu => h u (List.mem_cons_of_mem _ hu))

/-- Renaming the lifetimes of a value renames its hidden ADT lifetimes. -/
private theorem Value.hiddenAdt_substLifetimes (σ : Lifetime → Lifetime) :
    ∀ v : Value, (v.substLifetimes σ).hiddenAdt = v.hiddenAdt.image σ
  | .lit _ _ => by simp [Value.substLifetimes, Value.hiddenAdt]
  | .var _ v => by
    simp only [Value.substLifetimes, Value.hiddenAdt]
    exact Value.hiddenAdt_substLifetimes σ v
  | .tuple vs => by
    simp only [Value.substLifetimes, Value.hiddenAdt, List.foldl_map]
    rw [← Finset.image_empty σ]
    exact foldl_union_image _ _ vs ∅ (fun w hw => Value.hiddenAdt_substLifetimes σ w)
  | .mutLoan .. => by simp [Value.substLifetimes, Value.hiddenAdt]
  | .mutBorrow _ _ _ _ _ v => by
    simp only [Value.substLifetimes, Value.hiddenAdt]
    exact Value.hiddenAdt_substLifetimes σ v
  | .deadMutBorrow .. => by simp [Value.substLifetimes, Value.hiddenAdt]
  | .cyclicMutLoan .. => by simp [Value.substLifetimes, Value.hiddenAdt]
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
    simp only [Value.substLifetimes, Value.hiddenAdt]
    exact Value.hiddenAdt_substLifetimes σ v
  | .virtualMutLoan _ _ v _ _ => by
    simp only [Value.substLifetimes, Value.hiddenAdt]
    exact Value.hiddenAdt_substLifetimes σ v
  | .fakeMutLoan _ v => by
    simp only [Value.substLifetimes, Value.hiddenAdt]
    exact Value.hiddenAdt_substLifetimes σ v
  | .shrLoan _ _ _ v => by
    simp only [Value.substLifetimes, Value.hiddenAdt]
    exact Value.hiddenAdt_substLifetimes σ v
  | .shrBorrow .. => by simp [Value.substLifetimes, Value.hiddenAdt]
  | .deadShrBorrow .. => by simp [Value.substLifetimes, Value.hiddenAdt]
  | .resBorrow .. => by simp [Value.substLifetimes, Value.hiddenAdt]
  | .activatedResBorrow _ _ _ _ v => by
    simp only [Value.substLifetimes, Value.hiddenAdt]
    exact Value.hiddenAdt_substLifetimes σ v
  | .cyclicResBorrow .. => by simp [Value.substLifetimes, Value.hiddenAdt]
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
    simp only [Value.substLifetimes, Value.hiddenAdt]
    exact Value.hiddenAdt_substLifetimes σ v
  | .activatedResLoan _ _ _ _ _ v _ => by
    simp only [Value.substLifetimes, Value.hiddenAdt]
    exact Value.hiddenAdt_substLifetimes σ v
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
    simp only [Value.substLifetimes, Value.hiddenAdt]
    exact Value.hiddenAdt_substLifetimes σ v
  | .box v => by
    simp only [Value.substLifetimes, Value.hiddenAdt]
    exact Value.hiddenAdt_substLifetimes σ v
  | .adt _ _ _ _ _ vs ηs => by
    simp only [Value.substLifetimes, Value.hiddenAdt, List.foldl_map]
    have h := foldl_union_image (σ := σ) (fun w => (w.substLifetimes σ).hiddenAdt)
      Value.hiddenAdt vs ∅ (fun w hw => Value.hiddenAdt_substLifetimes σ w)
    rw [Finset.image_empty] at h
    rw [h, Finset.image_union]
    congr 1
    ext x
    simp
  | .bot none _ => by simp [Value.substLifetimes, Value.hiddenAdt]
  | .bot (some v) _ => by
    simp only [Value.substLifetimes, Value.hiddenAdt]
    exact Value.hiddenAdt_substLifetimes σ v
  | .fnPtr .. => by simp [Value.substLifetimes, Value.hiddenAdt]
  | .ifThenElse _ _ v _ _ => by
    simp only [Value.substLifetimes, Value.hiddenAdt]
    exact Value.hiddenAdt_substLifetimes σ v
  | .ghost v _ => by
    simp only [Value.substLifetimes, Value.hiddenAdt]
    exact Value.hiddenAdt_substLifetimes σ v
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem hw; omega)

/-- Renaming the lifetimes of a value renames its retained lists. -/
private theorem Value.retained_substLifetimes (σ : Lifetime → Lifetime) :
    ∀ v : Value, (v.substLifetimes σ).retained = v.retained.map σ
  | .lit _ _ => by simp [Value.substLifetimes, Value.retained]
  | .var _ v => by
    simp only [Value.substLifetimes, Value.retained]
    exact Value.retained_substLifetimes σ v
  | .tuple vs => by
    simp only [Value.substLifetimes, Value.retained, List.foldl_map]
    rw [← Multiset.map_zero σ]
    exact foldl_add_map _ _ vs 0 (fun w hw => Value.retained_substLifetimes σ w)
  | .mutLoan .. => by simp [Value.substLifetimes, Value.retained]
  | .mutBorrow _ _ _ _ _ v => by
    simp only [Value.substLifetimes, Value.retained]
    exact Value.retained_substLifetimes σ v
  | .deadMutBorrow .. => by simp [Value.substLifetimes, Value.retained]
  | .cyclicMutLoan .. => by simp [Value.substLifetimes, Value.retained]
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
    simp only [Value.substLifetimes, Value.retained]
    exact Value.retained_substLifetimes σ v
  | .virtualMutLoan _ _ v _ _ => by
    simp only [Value.substLifetimes, Value.retained]
    exact Value.retained_substLifetimes σ v
  | .fakeMutLoan _ v => by
    simp only [Value.substLifetimes, Value.retained]
    exact Value.retained_substLifetimes σ v
  | .shrLoan _ _ _ v => by
    simp only [Value.substLifetimes, Value.retained]
    exact Value.retained_substLifetimes σ v
  | .shrBorrow .. => by simp [Value.substLifetimes, Value.retained]
  | .deadShrBorrow .. => by simp [Value.substLifetimes, Value.retained]
  | .resBorrow .. => by simp [Value.substLifetimes, Value.retained]
  | .activatedResBorrow _ _ _ _ v => by
    simp only [Value.substLifetimes, Value.retained]
    exact Value.retained_substLifetimes σ v
  | .cyclicResBorrow .. => by simp [Value.substLifetimes, Value.retained]
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
    simp only [Value.substLifetimes, Value.retained]
    exact Value.retained_substLifetimes σ v
  | .activatedResLoan _ _ _ _ _ v _ => by
    simp only [Value.substLifetimes, Value.retained, Multiset.map_add, Multiset.map_coe]
    rw [Value.retained_substLifetimes σ v]
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
    simp only [Value.substLifetimes, Value.retained]
    exact Value.retained_substLifetimes σ v
  | .box v => by
    simp only [Value.substLifetimes, Value.retained]
    exact Value.retained_substLifetimes σ v
  | .adt _ _ _ _ _ vs _ => by
    simp only [Value.substLifetimes, Value.retained, List.foldl_map]
    rw [← Multiset.map_zero σ]
    exact foldl_add_map _ _ vs 0 (fun w hw => Value.retained_substLifetimes σ w)
  | .bot none _ => by simp [Value.substLifetimes, Value.retained]
  | .bot (some v) _ => by
    simp only [Value.substLifetimes, Value.retained]
    exact Value.retained_substLifetimes σ v
  | .fnPtr .. => by simp [Value.substLifetimes, Value.retained]
  | .ifThenElse _ _ v _ _ => by
    simp only [Value.substLifetimes, Value.retained]
    exact Value.retained_substLifetimes σ v
  | .ghost v _ => by
    simp only [Value.substLifetimes, Value.retained, Multiset.map_add, Multiset.map_coe]
    rw [Value.retained_substLifetimes σ v]
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem hw; omega)

private theorem mem_foldl_add_iff {β : Type} (f : β → Multiset Lifetime) :
    ∀ (l : List β) (acc : Multiset Lifetime) (x : Lifetime),
      x ∈ l.foldl (fun a b => a + f b) acc ↔ x ∈ acc ∨ ∃ b ∈ l, x ∈ f b
  | [], acc, x => by simp
  | b :: l, acc, x => by
    simp only [List.foldl_cons]
    rw [mem_foldl_add_iff f l, Multiset.mem_add]
    constructor
    · rintro ((h | h) | ⟨c, hc, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨b, List.mem_cons_self, h⟩
      · exact Or.inr ⟨c, List.mem_cons_of_mem _ hc, h⟩
    · rintro (h | ⟨c, hc, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨c, hc, h⟩

/-- A hidden lifetime of a renamed value is the image of a hidden lifetime of the value. -/
private theorem Value.mem_hiddenOf_substLifetimes {σ : Lifetime → Lifetime} {v : Value}
    {x : Lifetime} (hx : x ∈ (v.substLifetimes σ).hiddenOf) : ∃ y ∈ v.hiddenOf, σ y = x := by
  simp only [Value.hiddenOf, Value.hiddenAdt_substLifetimes, Value.retained_substLifetimes,
    Multiset.mem_add, Finset.mem_val, Finset.mem_image, Multiset.mem_map] at hx ⊢
  rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · exact ⟨y, Or.inl hy, rfl⟩
  · exact ⟨y, Or.inr hy, rfl⟩

/-- A hidden lifetime of a renamed environment is the image of a hidden lifetime of it. -/
private theorem Env.mem_hiddenOf_substLifetimes {σ : Lifetime → Lifetime} {Ω : Env}
    {x : Lifetime} (hx : x ∈ (Env.substLifetimes σ Ω).hiddenOf) : ∃ y ∈ Ω.hiddenOf, σ y = x := by
  unfold Env.hiddenOf at hx ⊢
  rw [Env.bindings_substLifetimes, List.foldl_map, mem_foldl_add_iff] at hx
  rcases hx with hx | ⟨⟨b, w⟩, hb, hx⟩
  · simp at hx
  · obtain ⟨y, hy, rfl⟩ := Value.mem_hiddenOf_substLifetimes hx
    refine ⟨y, ?_, rfl⟩
    rw [mem_foldl_add_iff]
    exact Or.inr ⟨(b, w), hb, hy⟩

/-- `cross` commutes with an injective renaming that preserves and reflects the orderings. -/
private theorem ExtSubtypeMode.cross_rename {σ : Lifetime → Lifetime} {Γ Γ' : BC.LftCtx}
    (hiff : ∀ a b : Lifetime, BC.LftLe Γ' (some (σ a)) (some (σ b)) ↔ BC.LftLe Γ (some a) (some b))
    (m : BC.ExtSubtypeMode) (α₀ : Lifetime) :
    BC.ExtSubtypeMode.cross Γ' (ExtSubtypeMode.rename σ m) (some (σ α₀)) =
      ExtSubtypeMode.rename σ (BC.ExtSubtypeMode.cross Γ m (some α₀)) := by
  cases m with
  | regular => rfl
  | fnptr => rfl
  | sharedStrict => rfl
  | sharedExists ρ =>
      cases ρ with
      | none =>
          simp only [ExtSubtypeMode.rename, Option.map_none, BC.ExtSubtypeMode.cross,
            if_pos (BC.LftLe.deadLe BC.LftDead.empty)]
      | some ρ =>
          simp only [ExtSubtypeMode.rename, Option.map_some, BC.ExtSubtypeMode.cross]
          by_cases h₁ : BC.LftLe Γ (some ρ) (some α₀)
          · rw [if_pos ((hiff ρ α₀).mpr h₁), if_pos h₁]
            rfl
          · rw [if_neg (fun h => h₁ ((hiff ρ α₀).mp h)), if_neg h₁]
            by_cases h₂ : BC.LftLe Γ (some α₀) (some ρ)
            · rw [if_pos ((hiff α₀ ρ).mpr h₂), if_pos h₂]
              rfl
            · rw [if_neg (fun h => h₂ ((hiff α₀ ρ).mp h)), if_neg h₂]

/-- A constraint recorded for the renamed value in the renamed mode is the renaming of a
    constraint recorded for the value. -/
private theorem Value.sharedHiddenConstraints_substLifetimes {σ : Lifetime → Lifetime}
    {Γ Γ' : LftCtx}
    (hiff : ∀ a b : Lifetime, BC.LftLe Γ' (some (σ a)) (some (σ b)) ↔ BC.LftLe Γ (some a) (some b)) :
    ∀ (m : BC.ExtSubtypeMode) (v : Value) (c' : BC.LftConstraint),
      c' ∈ Value.sharedHiddenConstraints Γ' (ExtSubtypeMode.rename σ m) (v.substLifetimes σ) →
      ∃ c ∈ Value.sharedHiddenConstraints Γ m v, c' = c.substLifetimes σ := by
  have key : ∀ n, ∀ (v : Value), sizeOf v < n → ∀ (m : BC.ExtSubtypeMode)
      (c' : BC.LftConstraint),
      c' ∈ Value.sharedHiddenConstraints Γ' (ExtSubtypeMode.rename σ m) (v.substLifetimes σ) →
      ∃ c ∈ Value.sharedHiddenConstraints Γ m v, c' = c.substLifetimes σ := by
    intro n
    induction n with
    | zero => intro v hv; omega
    | succ n ih =>
        intro v hv m c' hc
        by_cases hm : m = .sharedStrict
        · subst hm
          simp [ExtSubtypeMode.rename, Value.sharedHiddenConstraints] at hc
        have hm' : ExtSubtypeMode.rename σ m ≠ .sharedStrict := by
          cases m with
          | sharedStrict => exact absurd rfl hm
          | regular => simp [ExtSubtypeMode.rename]
          | fnptr => simp [ExtSubtypeMode.rename]
          | sharedExists ρ => simp [ExtSubtypeMode.rename]
        have hfold : ∀ (m' : BC.ExtSubtypeMode) (vs : List Value), sizeOf vs < sizeOf v →
            c' ∈ (vs.map (Value.substLifetimes σ)).foldl
                (fun acc w => acc ∪ Value.sharedHiddenConstraints Γ' (ExtSubtypeMode.rename σ m') w) ∅ →
            ∃ c ∈ vs.foldl (fun acc w => acc ∪ Value.sharedHiddenConstraints Γ m' w) ∅,
              c' = c.substLifetimes σ := by
          intro m' vs hvs h
          rw [List.foldl_map] at h
          rcases (mem_foldl_union _ vs ∅ c').mp h with h | ⟨w, hw, hcw⟩
          · exact absurd h (Finset.notMem_empty c')
          · have := List.sizeOf_lt_of_mem hw
            obtain ⟨c, hcm, rfl⟩ := ih w (by omega) m' c' hcw
            exact ⟨c, (mem_foldl_union _ vs ∅ c).mpr (Or.inr ⟨w, hw, hcm⟩), rfl⟩
        cases v with
        | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
        | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan | fnPtr =>
            simp [Value.substLifetimes, Value.sharedHiddenConstraints] at hc
        | bot v_b τ =>
            cases v_b with
            | none => simp [Value.substLifetimes, Value.sharedHiddenConstraints] at hc
            | some w =>
                simp only [Value.substLifetimes, Value.sharedHiddenConstraints] at hc
                obtain ⟨c, hcw, rfl⟩ := ih w (by simp at hv; omega) m c' hc
                refine ⟨c, ?_, rfl⟩
                simp only [Value.sharedHiddenConstraints]
                exact hcw
        | box w =>
            simp only [Value.substLifetimes, Value.sharedHiddenConstraints] at hc
            obtain ⟨c, hcw, rfl⟩ := ih w (by simp at hv; omega) m c' hc
            refine ⟨c, ?_, rfl⟩
            simp only [Value.sharedHiddenConstraints]
            exact hcw
        | virtualMutLoan α₀ α w τ_f τs =>
            simp only [Value.substLifetimes, Value.sharedHiddenConstraints] at hc
            obtain ⟨c, hcw, rfl⟩ := ih w (by simp at hv; omega) m c' hc
            refine ⟨c, ?_, rfl⟩
            simp only [Value.sharedHiddenConstraints]
            exact hcw
        | fakeMutLoan α w =>
            simp only [Value.substLifetimes, Value.sharedHiddenConstraints] at hc
            obtain ⟨c, hcw, rfl⟩ := ih w (by simp at hv; omega) m c' hc
            refine ⟨c, ?_, rfl⟩
            simp only [Value.sharedHiddenConstraints]
            exact hcw
        | shrLoan vis ℓ α w =>
            simp only [Value.substLifetimes, Value.sharedHiddenConstraints] at hc
            obtain ⟨c, hcw, rfl⟩ := ih w (by simp at hv; omega) m c' hc
            refine ⟨c, ?_, rfl⟩
            simp only [Value.sharedHiddenConstraints]
            exact hcw
        | activatedResBorrow α τ_p β τ_f w =>
            simp only [Value.substLifetimes, Value.sharedHiddenConstraints] at hc
            obtain ⟨c, hcw, rfl⟩ := ih w (by simp at hv; omega) m c' hc
            refine ⟨c, ?_, rfl⟩
            simp only [Value.sharedHiddenConstraints]
            exact hcw
        | activatedResLoan α τ_p τ_c β τ_f w ηs =>
            simp only [Value.substLifetimes, Value.sharedHiddenConstraints] at hc
            obtain ⟨c, hcw, rfl⟩ := ih w (by simp at hv; omega) m c' hc
            refine ⟨c, ?_, rfl⟩
            simp only [Value.sharedHiddenConstraints]
            exact hcw
        | ghost w ηs =>
            simp only [Value.substLifetimes, Value.sharedHiddenConstraints] at hc
            obtain ⟨c, hcw, rfl⟩ := ih w (by simp at hv; omega) m c' hc
            refine ⟨c, ?_, rfl⟩
            simp only [Value.sharedHiddenConstraints]
            exact hcw
        | ifThenElse s' b w τ_i_0 τ =>
            simp only [Value.substLifetimes, Value.sharedHiddenConstraints] at hc
            obtain ⟨c, hcw, rfl⟩ := ih w (by simp at hv; omega) m c' hc
            refine ⟨c, ?_, rfl⟩
            simp only [Value.sharedHiddenConstraints]
            exact hcw
        | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
            simp only [Value.substLifetimes, Value.sharedHiddenConstraints] at hc
            rw [ExtSubtypeMode.cross_rename hiff] at hc
            obtain ⟨c, hcw, rfl⟩ := ih w (by simp at hv; omega) _ c' hc
            refine ⟨c, ?_, rfl⟩
            simp only [Value.sharedHiddenConstraints]
            exact hcw
        | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs =>
            simp only [Value.substLifetimes, Value.sharedHiddenConstraints] at hc
            rw [ExtSubtypeMode.cross_rename hiff] at hc
            obtain ⟨c, hcw, rfl⟩ := ih w (by simp at hv; omega) _ c' hc
            refine ⟨c, ?_, rfl⟩
            simp only [Value.sharedHiddenConstraints]
            exact hcw
        | tuple vs =>
            simp only [Value.substLifetimes, Value.sharedHiddenConstraints] at hc
            obtain ⟨c, hcw, rfl⟩ := hfold m vs (by simp) hc
            refine ⟨c, ?_, rfl⟩
            simp only [Value.sharedHiddenConstraints]
            exact hcw
        | adt T n cons αs? τs vs ηs =>
            match m, hm with
            | .sharedExists (some ρ), _ =>
                simp only [ExtSubtypeMode.rename, Option.map_some, Value.substLifetimes,
                  Value.sharedHiddenConstraints, Finset.mem_union] at hc
                rcases hc with hc | hc
                · simp only [List.map_map, List.mem_toFinset, List.mem_map, Function.comp_apply]
                    at hc
                  obtain ⟨η, hη, rfl⟩ := hc
                  refine ⟨⟨ρ, η⟩, ?_, rfl⟩
                  simp only [Value.sharedHiddenConstraints, Finset.mem_union, List.mem_toFinset,
                    List.mem_map]
                  exact Or.inl ⟨η, hη, rfl⟩
                · obtain ⟨c, hcw, rfl⟩ := hfold (.sharedExists (some ρ)) vs (by simp; omega) hc
                  refine ⟨c, ?_, rfl⟩
                  simp only [Value.sharedHiddenConstraints, Finset.mem_union]
                  exact Or.inr hcw
            | .sharedExists none, _ =>
                simp [ExtSubtypeMode.rename, Value.substLifetimes, Value.sharedHiddenConstraints] at hc
            | .regular, _ =>
                simp [ExtSubtypeMode.rename, Value.substLifetimes, Value.sharedHiddenConstraints] at hc
            | .fnptr, _ =>
                simp [ExtSubtypeMode.rename, Value.substLifetimes, Value.sharedHiddenConstraints] at hc
  intro m v c' hc
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _) m c' hc

/-- An optional lifetime variable renamed to an embedded free lifetime is itself an embedded free
    lifetime. -/
private theorem LftVar.map_rename_eq_ofOpt {σ : Lifetime → Lifetime} {a : Option BC.LftVar}
    {α : Option Lifetime} (h : a.map (BC.LftVar.rename σ) = BC.LftVar.ofOpt α) :
    ∃ α₀, a = BC.LftVar.ofOpt α₀ ∧ α₀.map σ = α := by
  cases a with
  | none =>
    cases α with
    | none => exact ⟨none, rfl, rfl⟩
    | some => simp [BC.LftVar.ofOpt] at h
  | some x =>
    cases x with
    | free y =>
      cases α with
      | none => simp [BC.LftVar.ofOpt] at h
      | some z =>
        simp only [Option.map_some, BC.LftVar.rename, BC.LftVar.ofOpt, Option.some.injEq,
          BC.LftVar.free.injEq] at h
        exact ⟨some y, rfl, by rw [Option.map_some, h]⟩
    | bound b =>
      cases α with
      | none => simp [BC.LftVar.ofOpt] at h
      | some z => simp [BC.LftVar.ofOpt, BC.LftVar.rename] at h

/-- `ReadTy` on a renamed type reads the renaming of a read of the original type. -/
private theorem ReadTy.substLifetimes_inv (σ : Lifetime → Lifetime) {v τ : BC.Value}
    {P : PathElems} (h : ReadTy v P τ) :
    ∀ {τ₀ : BC.Value}, v = τ₀.substLifetimes σ →
      ∃ τ₀', ReadTy τ₀ P τ₀' ∧ τ₀'.substLifetimes σ = τ := by
  induction h with
  | base hp he =>
    intro τ₀ hτ₀
    subst he hτ₀
    exact ⟨τ₀, .base hp rfl, rfl⟩
  | derefBox hv hp _ ih =>
    intro τ₀ hτ₀
    rw [hτ₀] at hv
    cases τ₀ with
    | box t =>
      simp only [BC.Value.substLifetimes, BC.Value.box.injEq] at hv
      obtain ⟨τ₀', hr, he⟩ := ih hv.symm
      exact ⟨τ₀', .derefBox rfl hp hr, he⟩
    | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | adt | cons | bot | fnPtr | symbolic | ifThenElse => simp [BC.Value.substLifetimes] at hv
  | derefMutBorrow hv hp _ ih =>
    intro τ₀ hτ₀
    rw [hτ₀] at hv
    cases τ₀ with
    | mutBorrow a p c =>
      simp only [BC.Value.substLifetimes, BC.Value.mutBorrow.injEq, BC.LftVar.monadLift_eq_ofOpt] at hv
      obtain ⟨ha, -, hc⟩ := hv
      obtain ⟨α₀, rfl, -⟩ := LftVar.map_rename_eq_ofOpt ha
      obtain ⟨τ₀', hr, he⟩ := ih hc.symm
      exact ⟨τ₀', .derefMutBorrow (α := α₀) (τ_p := p) (by simp only [BC.LftVar.monadLift_eq_ofOpt]) hp hr, he⟩
    | lit | var | tuple | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box | adt | cons | bot | fnPtr | symbolic | ifThenElse => simp [BC.Value.substLifetimes] at hv
  | cycleMutBorrow hv hp _ ih =>
    intro τ₀ hτ₀
    rw [hτ₀] at hv
    cases τ₀ with
    | mutBorrow a p c =>
      simp only [BC.Value.substLifetimes, BC.Value.mutBorrow.injEq, BC.LftVar.monadLift_eq_ofOpt] at hv
      obtain ⟨ha, -, hc⟩ := hv
      obtain ⟨α₀, rfl, -⟩ := LftVar.map_rename_eq_ofOpt ha
      obtain ⟨τ₀', hr, he⟩ := ih hc.symm
      exact ⟨τ₀', .cycleMutBorrow (α := α₀) (τ_p := p) (by simp only [BC.LftVar.monadLift_eq_ofOpt]) hp hr, he⟩
    | lit | var | tuple | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box | adt | cons | bot | fnPtr | symbolic | ifThenElse => simp [BC.Value.substLifetimes] at hv
  | mutLoan hv hp _ ih =>
    intro τ₀ hτ₀
    rw [hτ₀] at hv
    cases τ₀ with
    | mutLoan a t =>
      simp only [BC.Value.substLifetimes, BC.Value.mutLoan.injEq, BC.LftVar.monadLift_eq_ofOpt] at hv
      obtain ⟨ha, ht⟩ := hv
      obtain ⟨α₀, rfl, -⟩ := LftVar.map_rename_eq_ofOpt ha
      obtain ⟨τ₀', hr, he⟩ := ih ht.symm
      exact ⟨τ₀', .mutLoan (α := α₀) (by simp only [BC.LftVar.monadLift_eq_ofOpt]) hp hr, he⟩
    | lit | var | tuple | mutBorrow | shrBorrow | shrLoan | resBorrow | resLoan | box | adt | cons | bot | fnPtr | symbolic | ifThenElse => simp [BC.Value.substLifetimes] at hv
  | derefShrBorrow hv hp _ ih =>
    intro τ₀ hτ₀
    rw [hτ₀] at hv
    cases τ₀ with
    | shrBorrow a t =>
      simp only [BC.Value.substLifetimes, BC.Value.shrBorrow.injEq, BC.LftVar.monadLift_eq_ofOpt] at hv
      obtain ⟨ha, ht⟩ := hv
      obtain ⟨α₀, rfl, -⟩ := LftVar.map_rename_eq_ofOpt ha
      obtain ⟨τ₀', hr, he⟩ := ih ht.symm
      exact ⟨τ₀', .derefShrBorrow (α := α₀) (by simp only [BC.LftVar.monadLift_eq_ofOpt]) hp hr, he⟩
    | lit | var | tuple | mutBorrow | mutLoan | shrLoan | resBorrow | resLoan | box | adt | cons | bot | fnPtr | symbolic | ifThenElse => simp [BC.Value.substLifetimes] at hv
  | shrLoan hv hp _ ih =>
    intro τ₀ hτ₀
    rw [hτ₀] at hv
    cases τ₀ with
    | shrLoan a t =>
      simp only [BC.Value.substLifetimes, BC.Value.shrLoan.injEq, BC.LftVar.monadLift_eq_ofOpt] at hv
      obtain ⟨ha, ht⟩ := hv
      obtain ⟨α₀, rfl, -⟩ := LftVar.map_rename_eq_ofOpt ha
      obtain ⟨τ₀', hr, he⟩ := ih ht.symm
      exact ⟨τ₀', .shrLoan (α := α₀) (by simp only [BC.LftVar.monadLift_eq_ofOpt]) hp hr, he⟩
    | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | resBorrow | resLoan | box | adt | cons | bot | fnPtr | symbolic | ifThenElse => simp [BC.Value.substLifetimes] at hv
  | resLoan hv hp _ ih =>
    intro τ₀ hτ₀
    rw [hτ₀] at hv
    cases τ₀ with
    | resLoan a p c b f =>
      simp only [BC.Value.substLifetimes, BC.Value.resLoan.injEq, BC.LftVar.monadLift_eq_ofOpt] at hv
      obtain ⟨ha, -, hc, hb, -⟩ := hv
      obtain ⟨α₀, rfl, -⟩ := LftVar.map_rename_eq_ofOpt ha
      obtain ⟨β₀, rfl, -⟩ := LftVar.map_rename_eq_ofOpt hb
      obtain ⟨τ₀', hr, he⟩ := ih hc.symm
      exact ⟨τ₀', .resLoan (α := α₀) (β := β₀) (τ_p := p) (τ_f := f) (by simp only [BC.LftVar.monadLift_eq_ofOpt]) hp hr, he⟩
    | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | box | adt | cons | bot | fnPtr | symbolic | ifThenElse => simp [BC.Value.substLifetimes] at hv
  | fieldTuple hv hi hp _ ih =>
    intro τ₀ hτ₀
    rw [hτ₀] at hv
    cases τ₀ with
    | tuple ts =>
      simp only [BC.Value.substLifetimes, BC.Value.tuple.injEq] at hv
      subst hv
      rw [List.getElem?_map] at hi
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hi
      obtain ⟨τ₀', hr, he⟩ := ih rfl
      exact ⟨τ₀', .fieldTuple rfl ht hp hr, he⟩
    | lit | var | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box | adt | cons | bot | fnPtr | symbolic | ifThenElse => simp [BC.Value.substLifetimes] at hv
  | fieldCons hv hi hp _ ih =>
    intro τ₀ hτ₀
    rw [hτ₀] at hv
    cases τ₀ with
    | cons T n ts us =>
      simp only [BC.Value.substLifetimes, BC.Value.cons.injEq] at hv
      obtain ⟨rfl, rfl, -, hus⟩ := hv
      subst hus
      rw [List.getElem?_map] at hi
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hi
      obtain ⟨τ₀', hr, he⟩ := ih rfl
      exact ⟨τ₀', .fieldCons rfl hu hp hr, he⟩
    | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box | adt | bot | fnPtr | symbolic | ifThenElse => simp [BC.Value.substLifetimes] at hv
  | ifThenElseThen hv hp _ ih =>
    intro τ₀ hτ₀
    rw [hτ₀] at hv
    cases τ₀ with
    | ifThenElse s t₁ t₂ =>
      simp only [BC.Value.substLifetimes, BC.Value.ifThenElse.injEq] at hv
      obtain ⟨rfl, h₁, -⟩ := hv
      obtain ⟨τ₀', hr, he⟩ := ih h₁.symm
      exact ⟨τ₀', .ifThenElseThen rfl hp hr, he⟩
    | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box | adt | cons | bot | fnPtr | symbolic => simp [BC.Value.substLifetimes] at hv
  | ifThenElseElse hv hp _ ih =>
    intro τ₀ hτ₀
    rw [hτ₀] at hv
    cases τ₀ with
    | ifThenElse s t₁ t₂ =>
      simp only [BC.Value.substLifetimes, BC.Value.ifThenElse.injEq] at hv
      obtain ⟨rfl, -, h₂⟩ := hv
      obtain ⟨τ₀', hr, he⟩ := ih h₂.symm
      exact ⟨τ₀', .ifThenElseElse rfl hp hr, he⟩
    | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box | adt | cons | bot | fnPtr | symbolic => simp [BC.Value.substLifetimes] at hv

/-- The stored contents and views of a renamed environment are the renamings of those of
    the environment. -/
private theorem StoredContentView.substLifetimes_inv (σ : Lifetime → Lifetime) {Ω : Env}
    {v_c : Value} {τ_v : BC.Value} (h : StoredContentView (Ω.substLifetimes σ) v_c τ_v) :
    ∃ u_c τ₀, StoredContentView Ω u_c τ₀ ∧ u_c.substLifetimes σ = v_c ∧
      τ₀.substLifetimes σ = τ_v := by
  cases h with
  | virtualMutLoan hr hτ =>
    obtain ⟨w, hw, he⟩ := EnvRead.substLifetimes_inv σ hr
    obtain ⟨_, _, u, τ_f, τs, rfl, hu⟩ := Value.substLifetimes_eq_virtualMutLoan he
    simp only [Value.substLifetimes, Value.virtualMutLoan.injEq] at he
    obtain ⟨-, -, -, hf, hs⟩ := he
    subst hf hs
    obtain ⟨τ₀, hm, rfl⟩ := List.mem_map.mp
      (show _ ∈ (τ_f :: τs).map (BC.Value.substLifetimes σ) from hτ)
    exact ⟨u, τ₀, .virtualMutLoan hw hm, hu, rfl⟩
  | mutLoan hr hr' hτ =>
    obtain ⟨w, hw, he⟩ := EnvRead.substLifetimes_inv σ hr
    obtain ⟨_, _, τ_f, τs, rfl, -, -, hf, hs⟩ := Value.substLifetimes_eq_mutLoan he
    obtain ⟨w', hw', he'⟩ := EnvRead.substLifetimes_inv σ hr'
    obtain ⟨_, _, _, _, u, rfl, -, -, -, -, hu⟩ := Value.substLifetimes_eq_mutBorrow he'
    subst hf hs
    obtain ⟨τ₀, hm, rfl⟩ := List.mem_map.mp
      (show _ ∈ (τ_f :: τs).map (BC.Value.substLifetimes σ) from hτ)
    exact ⟨u, τ₀, .mutLoan hw hw' hm, hu, rfl⟩
  | cyclicMutLoan hr hr' hτ =>
    obtain ⟨w, hw, he⟩ := EnvRead.substLifetimes_inv σ hr
    obtain ⟨_, _, τ_f, τs, rfl, -, -, hf, hs⟩ := Value.substLifetimes_eq_cyclicMutLoan he
    obtain ⟨w', hw', he'⟩ := EnvRead.substLifetimes_inv σ hr'
    obtain ⟨_, _, _, _, _, _, u, rfl, -, -, -, -, -, -, hu⟩ :=
      Value.substLifetimes_eq_cyclicMutBorrow he'
    subst hf hs
    obtain ⟨τ₀, hm, rfl⟩ := List.mem_map.mp
      (show _ ∈ (τ_f :: τs).map (BC.Value.substLifetimes σ) from hτ)
    exact ⟨u, τ₀, .cyclicMutLoan hw hw' hm, hu, rfl⟩
  | resLoan hr hτ =>
    obtain ⟨w, hw, he⟩ := EnvRead.substLifetimes_inv σ hr
    obtain ⟨_, _, _, u, _, _, τ_f, τs, rfl, -, hu⟩ := Value.substLifetimes_eq_resLoan he
    simp only [Value.substLifetimes, Value.resLoan.injEq] at he
    obtain ⟨-, -, -, -, -, -, -, -, -, hf, hs⟩ := he
    subst hf hs
    obtain ⟨τ₀, hm, rfl⟩ := List.mem_map.mp
      (show _ ∈ (τ_f :: τs).map (BC.Value.substLifetimes σ) from hτ)
    exact ⟨u, τ₀, .resLoan hw hm, hu, rfl⟩
  | resLoanResBorrow hr hr' hτ =>
    obtain ⟨w, hw, he⟩ := EnvRead.substLifetimes_inv σ hr
    obtain ⟨_, _, _, u, _, _, _, _, rfl, -, hu⟩ := Value.substLifetimes_eq_resLoan he
    obtain ⟨w', hw', he'⟩ := EnvRead.substLifetimes_inv σ hr'
    obtain ⟨_, _, τ_p, τs, _, _, _, _, rfl, -, -, -⟩ := Value.substLifetimes_eq_resBorrow he'
    simp only [Value.substLifetimes, Value.resBorrow.injEq] at he'
    obtain ⟨-, -, -, -, hp, hs, -⟩ := he'
    subst hp hs
    obtain ⟨τ₀, hm, rfl⟩ := List.mem_map.mp
      (show _ ∈ (τ_p :: τs).map (BC.Value.substLifetimes σ) from hτ)
    exact ⟨u, τ₀, .resLoanResBorrow hw hw' hm, hu, rfl⟩
  | cyclicResLoan hr hτ =>
    obtain ⟨w, hw, he⟩ := EnvRead.substLifetimes_inv σ hr
    obtain ⟨_, _, _, τ_f, τs, u, rfl, -, -, hu⟩ := Value.substLifetimes_eq_cyclicResLoan he
    simp only [Value.substLifetimes, Value.cyclicResLoan.injEq] at he
    obtain ⟨-, -, -, -, -, hf, hs, -⟩ := he
    subst hf hs
    obtain ⟨τ₀, hm, rfl⟩ := List.mem_map.mp
      (show _ ∈ (τ_f :: τs).map (BC.Value.substLifetimes σ) from hτ)
    exact ⟨u, τ₀, .cyclicResLoan hw hm, hu, rfl⟩
  | cyclicResLoanCyclicResBorrow hr hr' hτ =>
    obtain ⟨w, hw, he⟩ := EnvRead.substLifetimes_inv σ hr
    obtain ⟨_, _, _, _, _, u, rfl, -, -, hu⟩ := Value.substLifetimes_eq_cyclicResLoan he
    obtain ⟨w', hw', he'⟩ := EnvRead.substLifetimes_inv σ hr'
    obtain ⟨_, _, _, _, _, τ_p, τs, rfl, -, -⟩ := Value.substLifetimes_eq_cyclicResBorrow he'
    simp only [Value.substLifetimes, Value.cyclicResBorrow.injEq] at he'
    obtain ⟨-, -, -, -, -, -, hp, hs⟩ := he'
    subst hp hs
    obtain ⟨τ₀, hm, rfl⟩ := List.mem_map.mp
      (show _ ∈ (τ_p :: τs).map (BC.Value.substLifetimes σ) from hτ)
    exact ⟨u, τ₀, .cyclicResLoanCyclicResBorrow hw hw' hm, hu, rfl⟩
  | activatedResBorrow hr hτ =>
    obtain ⟨w, hw, he⟩ := EnvRead.substLifetimes_inv σ hr
    obtain ⟨α, τ_p, β, τ_f, u, rfl, hu⟩ := Value.substLifetimes_eq_activatedResBorrow he
    simp only [Value.substLifetimes, Value.activatedResBorrow.injEq] at he
    obtain ⟨-, hp, hb, hf, -⟩ := he
    subst hτ hp hb hf
    exact ⟨u, .mutBorrow β τ_f τ_p, .activatedResBorrow hw rfl, hu, by
      simp only [BC.Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.map_rename_ofOpt]⟩

private theorem HiddenRBOkβ.substLifetimes_of {Γ Γ' : LftCtx} {σ : Lifetime → Lifetime}
    (hinj : Function.Injective σ)
    (hle' : ∀ {a b : Option Lifetime}, BC.LftLe Γ a b → BC.LftLe Γ' (a.map σ) (b.map σ))
    (hhid : ∀ {x : Lifetime}, σ x ∈ Γ'.hidden → x ∈ Γ.hidden)
    (hliveσ : ∀ γ ∈ Γ.toBC.live, σ γ ∈ Γ'.toBC.live)
    {a₀ : Lifetime} {β : Option Lifetime} (h : HiddenRBOkβ Γ a₀ β) :
    HiddenRBOkβ Γ' (σ a₀) (β.map σ) := by
  obtain ⟨hβhid, hβ⟩ := h
  refine ⟨fun b hb hm => ?_, ?_⟩
  · cases β with
    | none => cases hb
    | some b' =>
        simp only [Option.map_some, Option.some.injEq] at hb
        subst hb
        rw [hβhid b' rfl (hhid hm)]
  · rcases hβ with hd | hl | ⟨γ, hγ, hne, h₁, h₂⟩
    · exact Or.inl (BC.LftDead.leDead .empty (hle' (b := none) (.deadLe hd)))
    · exact Or.inr (Or.inl (hle' hl))
    · refine Or.inr (Or.inr ⟨σ γ, hliveσ γ hγ, ?_, hle' h₁, hle' h₂⟩)
      intro heq
      cases β with
      | none => cases heq
      | some b' =>
          simp only [Option.map_some, Option.some.injEq] at heq
          exact hne (by rw [hinj heq])

private theorem HiddenRBOk.substLifetimes_of {Γ Γ' : LftCtx} {σ : Lifetime → Lifetime}
    (hinj : Function.Injective σ)
    (hle' : ∀ {a b : Option Lifetime}, BC.LftLe Γ a b → BC.LftLe Γ' (a.map σ) (b.map σ))
    (hhid : ∀ {x : Lifetime}, σ x ∈ Γ'.hidden → x ∈ Γ.hidden)
    (hliveσ : ∀ γ ∈ Γ.toBC.live, σ γ ∈ Γ'.toBC.live)
    {a₀ a : Lifetime} {β : Option Lifetime} (h : HiddenRBOk Γ a₀ a β) :
    HiddenRBOk Γ' (σ a₀) (σ a) (β.map σ) := by
  obtain ⟨⟨hαle, hαhid⟩, hβ⟩ := h
  exact ⟨⟨hle' hαle, fun hm => by rw [hαhid (hhid hm)]⟩,
    HiddenRBOkβ.substLifetimes_of hinj hle' hhid hliveσ hβ⟩

theorem Env.SimInvariant.substLifetimes {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Ω : Env} (σ : Lifetime → Lifetime) (hinj : Function.Injective σ)
    (hcompat : LftSubstCompat σ Γ)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hΓ' : LftCtx.IsSubst σ Γ Γ')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ Γ' [] (Ω.substLifetimes σ) := by
  /- **The frozen lifetimes are carried through.** The tight image keeps the
     `σ`-image of a frozen lifetime frozen: it is in `σ '' Γ.frozen` by
     construction, and every one of its `σ`-preimages is live by
     `LftSubstCompat.live`, which is what `BC.LftCtx.substSet` asks. This is the
     reference's argument for `Reorg-CollapseLifetimes` and
     `Reorg-SubstLifetimes` (`doc/Proofs/llbca.typ`, § Environments), and it
     does not even need their `∀ α ∈ Γ.frozen, σ(α) = α` premise: the invariant
     follows the renaming. The hidden lifetimes follow `σ` (`LftCtx.IsSubst`). -/
  have hfrozenLive : Γ.frozen ⊆ Γ.live := Γ.frozenLive
  obtain ⟨hT, hH⟩ := hΓ'
  rw [← BC.LftCtx.substLifetimesTight_eq hcompat hfrozenLive] at hT
  have hliveF : ∀ α : Lifetime,
      BC.LftLive Γ.frozenOnly α →
      BC.LftLive
        (BC.LftCtx.substLifetimesTight σ Γ).frozenOnly (σ α) := by
    intro α hα
    refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨α, hα, rfl⟩,
      (BC.LftCtx.mem_substSet _ _ _).mpr ⟨⟨α, hfrozenLive hα, rfl⟩, ?_⟩⟩
    intro γ hγ
    exact hcompat.live γ α hγ (hfrozenLive hα)
  have hlive : ∀ α : Lifetime,
      BC.LftLive Γ.frozenOrHidden α → BC.LftLive Γ'.frozenOrHidden (σ α) := by
    intro α hα
    simp only [BC.LftLive, LftCtx.frozenOrHidden, Finset.mem_union] at hα ⊢
    rcases hα with hα | hα
    · left
      rw [hT]
      exact hliveF α hα
    · right
      rw [hH]
      exact Finset.mem_image_of_mem σ hα
  have hfrozen : Env.OuterFramesFrozen Γ' (Ω.substLifetimes σ) := by
    intro p hp
    rw [Env.outFrames_bindings_substLifetimes] at hp
    obtain ⟨q, hq, hpq⟩ := List.mem_map.mp hp
    subst hpq
    change Value.AllValidLifetimes _ (Value.eraseHiddenLoanLifetimes _).eraseCyclicSets
    rw [Value.eraseHidden_substLifetimes, Value.eraseCyclicSets_substLifetimes]
    exact Value.AllValidLifetimes.substLive hlive (hinv.core.outerFrozen q hq)
  have hbound : (Ω.substLifetimes σ).BorrowBound (fun a b => BorrowDep Ω a b 0) :=
    Env.BorrowBound.substLifetimes Ω.borrowBound_self σ
  refine ⟨⟨Env.WellFormedAndLive.substLifetimes
      σ hinj hcompat hT hH hfixes hinv.core.wellFormedAndLive,
    Env.AnonDroppable.substLifetimes σ hT hinv.core.anonDroppable,
    hfrozen⟩,
    Env.ClosedCycles.substLifetimes σ hinv.closedCycles,
    hbound.acyclic_of_origin hinv.borrowDepAcyclic, ?_, ?_, ?_, ?_⟩
  · -- `hidden_wf`: the reads of `σ(Ω)` are the renamed reads of `Ω` and the hidden lists are
    -- renamed with them; `σ` is injective, so lengths, `Nodup`, disjointness and the
    -- disjointness of the named images from the hidden lifetimes are kept.
    obtain ⟨hw1, ⟨hw2, hw3, hw4⟩, hw5, hw6, hw7⟩ := hinv.hiddenWf
    have hinvAdt : ∀ {π : Path} {T : String} {n : Nat} {cons : Bool}
        {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
        {ηs : List Lifetime}, EnvRead (Ω.substLifetimes σ) π (.adt T n cons αs? τs vs ηs) →
        ∃ αs₀? τs₀ vs₀ ηs₀, EnvRead Ω π (.adt T n cons αs₀? τs₀ vs₀ ηs₀) ∧
          ηs₀.map σ = ηs := by
      intro π T n cons αs? τs vs ηs hr
      obtain ⟨v₀, hr₀, he⟩ := EnvRead.substLifetimes_inv σ hr
      obtain ⟨αs₀?, τs₀, vs₀, ηs₀, rfl, hη⟩ := Value.substLifetimes_eq_adt_hidden he
      exact ⟨αs₀?, τs₀, vs₀, ηs₀, hr₀, hη⟩
    refine ⟨fun π T n cons αs? τs vs ηs hr => ?_, ⟨fun π T n cons αs? τs vs ηs hr => ?_,
      fun π π' T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs' hr hr' hne => ?_, ?_⟩, ?_, ?_,
      ?_⟩
    case refine_7 =>
      have hle' : ∀ {a b : Option Lifetime}, BC.LftLe Γ a b →
          BC.LftLe Γ' (a.map σ) (b.map σ) := by
        intro a b h
        have h' := BC.LftLe.substLifetimesTight σ h
        rw [← hT] at h'
        exact h'
      have hhid : ∀ {x : Lifetime}, σ x ∈ Γ'.hidden → x ∈ Γ.hidden := by
        intro x hx
        rw [hH] at hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
        exact hinj hyx ▸ hy
      have hliveσ : ∀ γ ∈ Γ.toBC.live, σ γ ∈ Γ'.toBC.live := by
        intro γ hγ
        simp only [LftCtx.toBC, Finset.mem_sdiff] at hγ ⊢
        refine ⟨?_, fun hm => hγ.2 (hhid hm)⟩
        show σ γ ∈ Γ'.toLftCtx.live
        rw [hT]
        exact (BC.LftCtx.mem_substSet _ _ _).mpr
          ⟨⟨γ, hγ.1, rfl⟩, fun δ hδ => hcompat.live δ γ hδ hγ.1⟩
      intro v_c τ_v hv Pi_v Pi_t he res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f τ_r hr ht
      obtain ⟨u_c, τ₀, hu, rfl, rfl⟩ := StoredContentView.substLifetimes_inv σ hv
      obtain ⟨r₀, hr₀, hre⟩ := Read.substLifetimes_inv σ _ hr
      obtain ⟨α₀', _, _, _, _, _, _, _, rfl, rfl, -, -⟩ := Value.substLifetimes_eq_resBorrow hre
      obtain ⟨τ₀', ht₀, rfl⟩ := ReadTy.substLifetimes_inv σ ht rfl
      obtain ⟨hrb, hmb⟩ := hw7 u_c τ₀ hu Pi_v Pi_t he _ _ _ _ _ _ _ _ _ _ τ₀' hr₀ ht₀
      refine ⟨fun a' τ'_p β' τ'_f he₁ => ?_, fun β' τ'_p τ'_c he₁ => ?_⟩
      · cases τ₀' with
        | resBorrow a p b f =>
          simp only [BC.Value.substLifetimes, BC.Value.resBorrow.injEq,
            BC.LftVar.monadLift_eq_ofOpt] at he₁
          obtain ⟨ha, -, hb, -⟩ := he₁
          obtain ⟨a₁, rfl, ha₁⟩ := LftVar.map_rename_eq_ofOpt (α := some a') ha
          obtain ⟨b₁, rfl, rfl⟩ := LftVar.map_rename_eq_ofOpt hb
          cases a₁ with
          | none => cases ha₁
          | some a₂ =>
            simp only [Option.map_some, Option.some.injEq] at ha₁
            subst ha₁
            exact HiddenRBOk.substLifetimes_of hinj hle' hhid hliveσ
              (hrb a₂ p b₁ f (by simp only [BC.LftVar.monadLift_eq_ofOpt]; rfl))
        | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resLoan | box | adt | cons | bot | fnPtr | symbolic | ifThenElse => simp [BC.Value.substLifetimes] at he₁
      · cases τ₀' with
        | mutBorrow b p c =>
          simp only [BC.Value.substLifetimes, BC.Value.mutBorrow.injEq,
            BC.LftVar.monadLift_eq_ofOpt] at he₁
          obtain ⟨hb, -, -⟩ := he₁
          obtain ⟨b₁, rfl, rfl⟩ := LftVar.map_rename_eq_ofOpt hb
          exact HiddenRBOkβ.substLifetimes_of hinj hle' hhid hliveσ
            (hmb b₁ p c (by simp only [BC.LftVar.monadLift_eq_ofOpt]))
        | lit | var | tuple | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box | adt | cons | bot | fnPtr | symbolic | ifThenElse => simp [BC.Value.substLifetimes] at he₁
    case refine_1 =>
      obtain ⟨_, _, _, ηs₀, hr₀, rfl⟩ := hinvAdt hr
      obtain ⟨T_d, hd, hlen⟩ := hw1 _ _ _ _ _ _ _ _ hr₀
      refine ⟨T_d, hd, ?_⟩
      rcases hlen with hlen | ⟨rfl, hc⟩
      case inl => exact Or.inl (by rw [List.length_map]; exact hlen)
      case inr => exact Or.inr ⟨rfl, hc⟩
    case refine_2 =>
      obtain ⟨_, _, _, ηs₀, hr₀, rfl⟩ := hinvAdt hr
      exact (hw2 _ _ _ _ _ _ _ _ hr₀).map hinj
    case refine_3 =>
      obtain ⟨_, _, _, ηs₀, hr₀, rfl⟩ := hinvAdt hr
      obtain ⟨_, _, _, ηs₀', hr₀', rfl⟩ := hinvAdt hr'
      have hd := hw3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr₀ hr₀' hne
      have hm : ∀ l : List Lifetime, (l.map σ).toFinset = l.toFinset.image σ := by
        intro l
        ext x
        simp
      rw [hm, hm]
      exact (Finset.disjoint_image hinj).mpr hd
    case refine_4 =>
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Env.mem_hiddenOf_substLifetimes (Multiset.mem_toFinset.mp hx)
      rw [hH]
      exact Finset.mem_image_of_mem σ (hw4 (Multiset.mem_toFinset.mpr hy))
    case refine_5 =>
      intro x w hmem
      change (BC.Binder.named x, w) ∈ (Env.substLifetimes σ Ω).bindings at hmem
      rw [Env.bindings_substLifetimes] at hmem
      obtain ⟨⟨b, w₀⟩, hmem₀, he⟩ := List.mem_map.mp hmem
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [Value.toBC_substLifetimes, BC.Value.lifetimes_substLifetimes, hH,
        ← Finset.image_inter _ _ hinj, hw5 x w₀ (by exact hmem₀), Finset.image_empty]
    case refine_6 =>
      have hle' : ∀ {a b : Option Lifetime}, BC.LftLe Γ a b →
          BC.LftLe Γ' (a.map σ) (b.map σ) := by
        intro a b h
        have h' := BC.LftLe.substLifetimesTight σ h
        rw [← hT] at h'
        exact h'
      have hhid : ∀ {x : Lifetime}, σ x ∈ Γ'.hidden → x ∈ Γ.hidden := by
        intro x hx
        rw [hH] at hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
        exact hinj hyx ▸ hy
      intro π res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr
      obtain ⟨v₀, hr₀, he⟩ := EnvRead.substLifetimes_inv σ hr
      obtain ⟨α₀', α', τ'_p, τ'_s, β₀', β', τ'_f_0, τ'_f, rfl, rfl, rfl, rfl⟩ :=
        Value.substLifetimes_eq_resBorrow he
      obtain ⟨⟨hαle, hαhid⟩, hβhid, hβ⟩ := hw6 _ _ _ _ _ _ _ _ _ _ _ hr₀
      refine ⟨⟨hle' hαle, fun hm => by rw [hαhid (hhid hm)]⟩, fun b hb hm => ?_, ?_⟩
      · cases β' with
        | none => cases hb
        | some b' =>
            simp only [Option.map_some, Option.some.injEq] at hb
            subst hb
            rw [hβhid b' rfl (hhid hm)]
      · rcases hβ with hd | hl | ⟨γ, hγ, hne, h₁, h₂⟩
        · exact Or.inl (BC.LftDead.leDead .empty (hle' (b := none) (.deadLe hd)))
        · exact Or.inr (Or.inl (hle' hl))
        · refine Or.inr (Or.inr ⟨σ γ, ?_, ?_, hle' h₁, hle' h₂⟩)
          · simp only [LftCtx.toBC, Finset.mem_sdiff] at hγ ⊢
            refine ⟨?_, fun hm => hγ.2 (hhid hm)⟩
            show σ γ ∈ Γ'.toLftCtx.live
            rw [hT]
            exact (BC.LftCtx.mem_substSet _ _ _).mpr
              ⟨⟨γ, hγ.1, rfl⟩, fun δ hδ => hcompat.live δ γ hδ hγ.1⟩
          · intro heq
            cases β' with
            | none => cases heq
            | some b' =>
                simp only [Option.map_some, Option.some.injEq] at heq
                exact hne (by rw [hinj heq])
  · -- `hidden_constraints_valid`: a hidden constraint of `Γ'` is the image of a hidden
    -- constraint of `Γ` (`σ` injective), justified by the renamed shared loan, ADT value and
    -- borrow / loan lifetimes.
    have hle' : ∀ {a b : Option Lifetime}, BC.LftLe Γ a b → BC.LftLe Γ' (a.map σ) (b.map σ) := by
      intro a b h
      have h' := BC.LftLe.substLifetimesTight σ h
      rw [← hT] at h'
      exact h'
    intro c hc
    obtain ⟨hcΓ', hlong⟩ := Finset.mem_filter.mp hc
    have hcons : c ∈ (BC.LftCtx.substLifetimesTight σ Γ).constraints := by
      rw [← hT]
      exact hcΓ'
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hcons
    have hlong₀ : c₀.longer ∈ Γ.hidden := by
      rw [hH] at hlong
      obtain ⟨y, hy, hyσ⟩ := Finset.mem_image.mp hlong
      exact hinj hyσ ▸ hy
    obtain ⟨π_l, vis, ℓ, ρ, v_l, v, hr, hle, ⟨T, n, cons, αs?, τs, vs, ηs, rfl, hη⟩, hlog⟩ := hinv.hiddenConstraintsValid c₀ (Finset.mem_filter.mpr ⟨hc₀, hlong₀⟩)
    have hr' : EnvRead (Ω.substLifetimes σ) π_l (.shrLoan vis ℓ (ρ.map σ) (v_l.substLifetimes σ)) := by
      have h := EnvRead.substLifetimes σ (Ω := Ω) hr
      simp only [Value.substLifetimes] at h
      exact h
    have hseg : ∀ {a a' r : Value} {P : PathElems}, a' = a.substLifetimes σ → Read a P r →
        HiddenPathConds Γ c₀.shorter a P →
        ∃ P' r', Read a' P' r' ∧ HiddenPathConds Γ' (σ c₀.shorter) a' P' ∧
          r' = r.substLifetimes σ := by
      intro a a' r P hR hread hP
      subst hR
      obtain ⟨hmb, hrl⟩ := hP
      refine ⟨P, _, Read.substLifetimes σ hread, ⟨?_, ?_⟩, rfl⟩
      case refine_1 =>
        intro P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c hP hb
        obtain ⟨w₀, hb₀, hw₀⟩ := Read.substLifetimes_inv σ P₁ hb
        obtain ⟨α₀', α', τ_p_0', τ_p', v_c', rfl, hα₀, -⟩ := Value.substLifetimes_eq_mutBorrow hw₀
        rw [← hα₀]
        exact hle' (hmb P₁ P₂ ℓ' α₀' α' τ_p_0' τ_p' v_c' hP hb₀)
      case refine_2 =>
        intro P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs' hP hb
        obtain ⟨w₀, hb₀, hw₀⟩ := Read.substLifetimes_inv σ P₁ hb
        obtain ⟨α₀', α', τ_p', w₀', β₀', β', τ_f', τs'', rfl, hα₀, -⟩ :=
          Value.substLifetimes_eq_resLoan hw₀
        rw [← hα₀]
        exact hle' (hrl P₁ P₂ res ℓ' α₀' α' τ_p' w₀' vis' β₀' β' τ_f' τs'' hP hb₀)
    have hcml : ∀ {vis : Bool} {ℓ : LoanId} {Α : BC.LftSet} {α : Option Lifetime}
        {τ_f : BC.Value} {τs : List BC.Value} {w' : Value},
        w' = (Value.cyclicMutLoan vis ℓ Α α τ_f τs).substLifetimes σ →
        ∃ vis' Α' α' τ_f' τs', w' = .cyclicMutLoan vis' ℓ Α' α' τ_f' τs' := by
      intro vis ℓ Α α τ_f τs w' hR
      subst hR
      simp only [Value.substLifetimes]
      exact ⟨_, _, _, _, _, rfl⟩
    have hcmb : ∀ {π : Path} {ℓ : LoanId} {Α : BC.LftSet} {β : Option Lifetime}
        {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value},
        EnvRead Ω π (.cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c) →
        ∃ π' Α' β' τ_p_0' τ_p' τ_c_0' τ_c' v_c',
          EnvRead (Ω.substLifetimes σ) π' (.cyclicMutBorrow ℓ Α' β' τ_p_0' τ_p' τ_c_0' τ_c' v_c') ∧
          v_c' = v_c.substLifetimes σ := by
      intro π ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c hb
      have h := EnvRead.substLifetimes σ (Ω := Ω) hb
      simp only [Value.substLifetimes] at h
      exact ⟨π, _, _, _, _, _, _, _, h, rfl⟩
    have hcrb : ∀ {ℓ : LoanId} {Α : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
        {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value} {w' : Value},
        w' = (Value.cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs).substLifetimes σ →
        ∃ Α' β' τ_f_0' τ_f' τ_p' τs', w' = .cyclicResBorrow ℓ Α' (σ β₀) β' τ_f_0' τ_f' τ_p' τs' := by
      intro ℓ Α β₀ β τ_f_0 τ_f τ_p τs w' hR
      subst hR
      simp only [Value.substLifetimes]
      exact ⟨_, _, _, _, _, _, rfl⟩
    have hcrl : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {Α : BC.LftSet} {β₀ β : Lifetime}
        {τ_f : BC.Value} {τs : List BC.Value} {v_c : Value},
        EnvRead Ω π (.cyclicResLoan vis ℓ Α β₀ β τ_f τs v_c) →
        ∃ π' vis' Α' β' τ_f' τs' v_c',
          EnvRead (Ω.substLifetimes σ) π' (.cyclicResLoan vis' ℓ Α' (σ β₀) β' τ_f' τs' v_c') ∧
          v_c' = v_c.substLifetimes σ := by
      intro π vis ℓ Α β₀ β τ_f τs v_c hl
      have h := EnvRead.substLifetimes σ (Ω := Ω) hl
      simp only [Value.substLifetimes] at h
      exact ⟨π, _, _, _, _, _, _, h, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hlog.transport σ (fun a a' => a' = a.substLifetimes σ)
      (fun a a' => a' = a.substLifetimes σ)
      (fun _ h => hle' h) hseg hcml hcmb hcrb hcrl rfl
    exact ⟨π_l, vis, ℓ, ρ.map σ, v_l.substLifetimes σ, _, hr', hle' hle,
      ⟨T, n, cons, αs?.map (fun αs => αs.map (fun α => α.map σ)),
        τs.map (BC.Value.substLifetimes σ), vs.map (Value.substLifetimes σ), ηs.map σ,
        by simp only [Value.substLifetimes], List.mem_map_of_mem hη⟩, hx⟩
  · -- `cyclic_sets_covered`: a cyclic pair of `σ(Ω)` is the image of one of `Ω` (`σ` injective
    -- identifies the two stored sets), its anchor walk renames with it
    -- (`OuterSharedLoans.substLifetimes`), and so does the cover: dead lifetimes stay dead,
    -- and a BC-visible lifetime is not renamed onto a hidden one.
    have hle' : ∀ {a b : Option Lifetime}, BC.LftLe Γ a b → BC.LftLe Γ' (a.map σ) (b.map σ) := by
      intro a b h
      have h' := BC.LftLe.substLifetimesTight σ h
      rw [← hT] at h'
      exact h'
    have hdead' : ∀ {a : Option Lifetime}, BC.LftDead Γ a → BC.LftDead Γ' (a.map σ) := by
      intro a h
      have h' := BC.LftDead.substLifetimesTight σ h
      rw [← hT] at h'
      exact h'
    have hvis' : ∀ {δ : Lifetime}, δ ∈ Γ.toBC.live → σ δ ∈ Γ'.toBC.live := by
      intro δ hδ
      simp only [LftCtx.toBC, Finset.mem_sdiff] at hδ ⊢
      refine ⟨?_, fun hh => hδ.2 ?_⟩
      · have hl := BC.LftLive.substLifetimesTight hcompat hδ.1
        rw [← hT] at hl
        exact hl
      · rw [hH] at hh
        obtain ⟨y, hy, hyσ⟩ := Finset.mem_image.mp hh
        exact hinj hyσ ▸ hy
    have himg : Function.Injective (Finset.image (Option.map σ) : BC.LftSet → BC.LftSet) :=
      Finset.image_injective (Option.map_injective hinj)
    have hcov := hinv.cyclicSetsCovered
    refine ⟨fun π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c π_l vis α τ_f τs hb hl => ?_,
      fun π_l vis ℓ Α_c β₀ β τ_f τs v_c π_b β_b τ_b_0 τ_b τ_p τs' hl hb => ?_⟩
    case refine_1 =>
      obtain ⟨w_b, hb₀, hw_b⟩ := EnvRead.substLifetimes_inv σ hb
      obtain ⟨Α_c₁, β', τ_p_0', τ_p', τ_c_0', τ_c', v_c', rfl, hΑ₁, -⟩ :=
        Value.substLifetimes_eq_cyclicMutBorrow hw_b
      obtain ⟨w_l, hl₀, hw_l⟩ := EnvRead.substLifetimes_inv σ hl
      obtain ⟨Α_c₂, α', τ_f', τs₂, rfl, hΑ₂, -⟩ := Value.substLifetimes_eq_cyclicMutLoan hw_l
      have h12 : Α_c₂ = Α_c₁ := himg (hΑ₂.trans hΑ₁.symm)
      subst h12 hΑ₁
      obtain ⟨π_src, v_src, P_src, Α_l, hsrc, hwalk, hcover⟩ :=
        hcov.1 π_b ℓ Α_c₂ β' τ_p_0' τ_p' τ_c_0' τ_c' v_c' π_l vis α' τ_f' τs₂ hb₀ hl₀
      obtain ⟨B', hwalk', hsub⟩ :=
        OuterSharedLoans.substLifetimes hT hwalk (B := ∅) (by simp)
      refine ⟨π_src, v_src.substLifetimes σ, P_src, B', EnvRead.substLifetimes σ hsrc,
        hwalk', fun γ' hγ' => ?_⟩
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hγ'
      rcases hcover γ hγ with hd | hin | ⟨δ, hδ, hγδ, hδv⟩
      case inl => exact Or.inl (hdead' hd)
      case inr.inl => exact Or.inr (Or.inl (hsub (Finset.mem_image_of_mem _ hin)))
      case inr.inr =>
        exact Or.inr (Or.inr ⟨σ δ, hsub (Finset.mem_image_of_mem (Option.map σ) hδ),
          hle' hγδ, hvis' hδv⟩)
    case refine_2 =>
      obtain ⟨w_l, hl₀, hw_l⟩ := EnvRead.substLifetimes_inv σ hl
      obtain ⟨Α_c₁, β₀₁, β', τ_f', τs₁, w₀, rfl, hΑ₁, hβ₁, -⟩ :=
        Value.substLifetimes_eq_cyclicResLoan hw_l
      obtain ⟨w_b, hb₀, hw_b⟩ := EnvRead.substLifetimes_inv σ hb
      obtain ⟨Α_c₂, β₀₂, β_b', τ_b_0', τ_b', τ_p', τs₂, rfl, hΑ₂, hβ₂⟩ :=
        Value.substLifetimes_eq_cyclicResBorrow hw_b
      have h12 : Α_c₂ = Α_c₁ := himg (hΑ₂.trans hΑ₁.symm)
      have hβ12 : β₀₂ = β₀₁ := hinj (hβ₂.trans hβ₁.symm)
      subst h12 hβ12 hΑ₁ hβ₁
      obtain ⟨π_src, v_src, P_src, Α_b, hsrc, hwalk, hcover⟩ :=
        hcov.2 π_l vis ℓ Α_c₂ β₀₂ β' τ_f' τs₁ w₀ π_b β_b' τ_b_0' τ_b' τ_p' τs₂ hl₀ hb₀
      obtain ⟨B', hwalk', hsub⟩ :=
        OuterSharedLoans.substLifetimes hT hwalk (B := ∅) (by simp)
      have hfsub : (BC.LftSet.filterLe Γ (some β₀₂) Α_b).image (Option.map σ) ⊆
          BC.LftSet.filterLe Γ' (some (σ β₀₂)) B' := by
        rw [hT]
        exact filterLe_image_substLifetimesTight (μ := some β₀₂) hsub
      refine ⟨π_src, v_src.substLifetimes σ, P_src, B', EnvRead.substLifetimes σ hsrc,
        hwalk', fun γ' hγ' => ?_⟩
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hγ'
      rcases hcover γ hγ with hd | hin | ⟨δ, hδ, hγδ, hδv⟩
      case inl => exact Or.inl (hdead' hd)
      case inr.inl => exact Or.inr (Or.inl (hfsub (Finset.mem_image_of_mem _ hin)))
      case inr.inr =>
        exact Or.inr (Or.inr ⟨σ δ, hfsub (Finset.mem_image_of_mem (Option.map σ) hδ),
          hle' hγδ, hvis' hδv⟩)
  · -- `shc_closed`: the shared borrows and loans of `σ(Ω)` are the renamed ones of `Ω`, and a
    -- constraint recorded in `σ(Ω)` is the renaming of one recorded in `Ω` (`σ` preserves and
    -- reflects the orderings, `LftSubstCompat`).
    have hle' : ∀ {a b : Option Lifetime}, BC.LftLe Γ a b → BC.LftLe Γ' (a.map σ) (b.map σ) := by
      intro a b h
      have h' := BC.LftLe.substLifetimesTight σ h
      rw [← hT] at h'
      exact h'
    have hiff : ∀ a b : Lifetime,
        BC.LftLe Γ' (some (σ a)) (some (σ b)) ↔ BC.LftLe Γ (some a) (some b) := by
      intro a b
      constructor
      · intro h
        rw [hT] at h
        have := hcompat
        exact BC.LftLe.substLifetimesTight_inv h
      · intro h
        exact hle' h
    intro π_b ℓ α₀' τ₀ α τ π_l vis ρ' v_l' hb hh hl c' hc'
    obtain ⟨w_b, hb₀, hw_b⟩ := EnvRead.substLifetimes_inv σ hb
    obtain ⟨α₀, τ₀₀, α₁, τ₁, rfl, rfl, -, -, -⟩ := Value.substLifetimes_eq_shrBorrow hw_b
    obtain ⟨w_l, hl₀, hw_l⟩ := EnvRead.substLifetimes_inv σ hl
    obtain ⟨ρ, u, rfl, rfl, rfl⟩ := Value.substLifetimes_eq_shrLoan hw_l
    have hh₀ : α₀ ∉ Γ.hidden := fun hm => hh (by rw [hH]; exact Finset.mem_image_of_mem σ hm)
    have hc'' : c' ∈ Value.sharedHiddenConstraints Γ'
        (ExtSubtypeMode.rename σ (.sharedExists (some α₀))) (u.substLifetimes σ) := hc'
    obtain ⟨c, hc, rfl⟩ := Value.sharedHiddenConstraints_substLifetimes hiff _ u c' hc''
    exact hle' (hinv.shcClosed π_b ℓ α₀ τ₀₀ α₁ τ₁ π_l vis ρ u hb₀ hh₀ hl₀ c hc)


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
  | cyclicResBorrow | fnPtr | ghost => simp only [Value.substLifetimes, reduceCtorEq] at he
  | var name' payload =>
      simp only [Value.substLifetimes, Value.var.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact Value.Frozen.substLifetimes hfixed (hvars hroot)
  | lit l => simp only [Value.substLifetimes, reduceCtorEq] at he
  | tuple vs => simp only [Value.substLifetimes, reduceCtorEq] at he
  | mutLoan vis ℓ α₀ α τf τs => simp only [Value.substLifetimes, reduceCtorEq] at he
  | mutBorrow ℓ α₀ α τp_0 τp v => simp only [Value.substLifetimes, reduceCtorEq] at he
  | deadMutBorrow α τ_p_0 τp τ_c_0 τc => simp only [Value.substLifetimes, reduceCtorEq] at he
  | cyclicMutLoan vis ℓ Α_c α τf τs => simp only [Value.substLifetimes, reduceCtorEq] at he
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τp τ_c_0 τc v => simp only [Value.substLifetimes, reduceCtorEq] at he
  | virtualMutLoan α₀ α v τf τs => simp only [Value.substLifetimes, reduceCtorEq] at he
  | fakeMutLoan α v => simp only [Value.substLifetimes, reduceCtorEq] at he
  | shrLoan vis ℓ α v => simp only [Value.substLifetimes, reduceCtorEq] at he
  | shrBorrow ℓ α₀ τ₀ α τ => simp only [Value.substLifetimes, reduceCtorEq] at he
  | deadShrBorrow α τ₀ τ => simp only [Value.substLifetimes, reduceCtorEq] at he
  | box v => simp only [Value.substLifetimes, reduceCtorEq] at he
  | adt T n cons αs τs vs => simp only [Value.substLifetimes, reduceCtorEq] at he
  | bot v τ =>
      cases v with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at he
      | some v => simp only [Value.substLifetimes, reduceCtorEq] at he

/-- `Value.renameLifetimes_var_frozen` along a map sending the frozen lifetimes of `Γ₀` to
    frozen lifetimes of `Γ₂`. -/
theorem Value.renameLifetimes_var_frozen₂
    {Γ₀ Γ₂ : BC.LftCtx} {σ : Lifetime → Lifetime} {v : Value}
    (hmaps : ∀ α ∈ Γ₀.frozen, σ α ∈ Γ₂.frozen)
    (hvars : ∀ {P name w}, Read v P (.var name w) → w.Frozen Γ₀) :
    ∀ {P name w}, Read (v.substLifetimes σ) P (.var name w) → w.Frozen Γ₂ := by
  intro P name w hr
  obtain ⟨root, hroot, he⟩ := Read.substLifetimes_inv σ P hr
  cases root with
  | ifThenElse => simp only [Value.substLifetimes, reduceCtorEq] at he
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | fnPtr | ghost => simp only [Value.substLifetimes, reduceCtorEq] at he
  | var name' payload =>
      simp only [Value.substLifetimes, Value.var.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact Value.Frozen.substLifetimes₂ hmaps (hvars hroot)
  | lit l => simp only [Value.substLifetimes, reduceCtorEq] at he
  | tuple vs => simp only [Value.substLifetimes, reduceCtorEq] at he
  | mutLoan vis ℓ α₀ α τf τs => simp only [Value.substLifetimes, reduceCtorEq] at he
  | mutBorrow ℓ α₀ α τp_0 τp v => simp only [Value.substLifetimes, reduceCtorEq] at he
  | deadMutBorrow α τ_p_0 τp τ_c_0 τc => simp only [Value.substLifetimes, reduceCtorEq] at he
  | cyclicMutLoan vis ℓ Α_c α τf τs => simp only [Value.substLifetimes, reduceCtorEq] at he
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τp τ_c_0 τc v => simp only [Value.substLifetimes, reduceCtorEq] at he
  | virtualMutLoan α₀ α v τf τs => simp only [Value.substLifetimes, reduceCtorEq] at he
  | fakeMutLoan α v => simp only [Value.substLifetimes, reduceCtorEq] at he
  | shrLoan vis ℓ α v => simp only [Value.substLifetimes, reduceCtorEq] at he
  | shrBorrow ℓ α₀ τ₀ α τ => simp only [Value.substLifetimes, reduceCtorEq] at he
  | deadShrBorrow α τ₀ τ => simp only [Value.substLifetimes, reduceCtorEq] at he
  | box v => simp only [Value.substLifetimes, reduceCtorEq] at he
  | adt T n cons αs τs vs => simp only [Value.substLifetimes, reduceCtorEq] at he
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
    exact BC.Value.AllFrozen.substCtx_fixed hcompat hfixes Γ.frozenLive (h.frozen ht)
  · intro name hc
    obtain ⟨τ, ht, hf⟩ := h.forget hc
    exact ⟨τ, ht, hf.mono (BC.Ctx.Le.frozenOnly_subst_fixed hcompat hfixes Γ.frozenLive)⟩

theorem BC.Compat.renameLifetimes (σ : Lifetime → Lifetime) {τ τ' : BC.Value}
    (h : BC.Compat D τ τ') :
    BC.Compat D (τ.substLifetimes σ) (τ'.substLifetimes σ) :=
  BC.Compat.substLifetimes σ h

theorem BC.Value.shape_renameLifetimes (σ : Lifetime → Lifetime) (τ : BC.Value) :
    (τ.substLifetimes σ).shape = τ.shape :=
  BC.Value.shape_substLifetimes σ τ

private theorem weak_rename_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v : Value} (hD : D.WellFormed) (σ : Lifetime → Lifetime) (h : v.WeakWellFormed D Δ) :
    BC.Compat D (v.substLifetimes σ).toBC v.toBC := by
  rw [Value.toBC_substLifetimes]
  exact BC.Compat.ofShapeRec (BC.Value.WellFormedL.substLifetimes σ h.toBC)
    h.toBC (BC.Value.ClosedIn.substLifetimes σ _ h.toBC_closed) h.toBC_closed
    (BC.Value.shape_substLifetimes σ v.toBC)

mutual

theorem Value.WeakWellFormed.renameLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) (σ : Lifetime → Lifetime) {v : Value}
    (hw : v.WeakWellFormed D Δ) : (v.substLifetimes σ).WeakWellFormed D Δ := by
  cases v with
  | ifThenElse s b inner τ_i_0 τ =>
      simp only [Value.substLifetimes, Value.WeakWellFormed] at hw ⊢
      exact ⟨Value.WeakWellFormed.renameLifetimes hD σ hw.1,
        BC.Value.WellFormed.renameLifetimes σ hw.2.1, CompatType.substLifetimes σ hw.2.2.1,
        BC.Compat.substLifetimes σ hw.2.2.2.1, BC.Value.WellFormed.renameLifetimes σ hw.2.2.2.2⟩
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      refine ⟨Value.WeakWellFormed.renameLifetimes hD σ hw.1,
        CompatType.substLifetimes σ hw.2.1, BC.Compat.substLifetimes σ hw.2.2.1,
        BC.Value.WellFormed.renameLifetimes σ hw.2.2.2.1,
        BC.Value.WellFormed.renameLifetimes σ hw.2.2.2.2.1, ?_⟩
      intro t ht
      obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
      exact ⟨BC.Value.WellFormed.renameLifetimes σ (hw.2.2.2.2.2 t hm).1,
        BC.Compat.substLifetimes σ (hw.2.2.2.2.2 t hm).2⟩
  | resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      refine ⟨BC.Compat.substLifetimes σ hw.1,
        BC.Value.WellFormed.renameLifetimes σ hw.2.1,
        BC.Value.WellFormed.renameLifetimes σ hw.2.2.1,
        BC.Compat.substLifetimes σ hw.2.2.2.1,
        BC.Value.WellFormed.renameLifetimes σ hw.2.2.2.2.1, ?_⟩
      intro t ht
      obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
      exact ⟨BC.Value.WellFormed.renameLifetimes σ (hw.2.2.2.2.2 t hm).1,
        BC.Compat.substLifetimes σ (hw.2.2.2.2.2 t hm).2⟩
  | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      refine ⟨BC.Compat.substLifetimes σ hw.1,
        BC.Value.WellFormed.renameLifetimes σ hw.2.1,
        BC.Compat.substLifetimes σ hw.2.2.1,
        BC.Value.WellFormed.renameLifetimes σ hw.2.2.2.1,
        BC.Value.WellFormed.renameLifetimes σ hw.2.2.2.2.1, ?_⟩
      intro t ht
      obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
      exact ⟨BC.Value.WellFormed.renameLifetimes σ (hw.2.2.2.2.2 t hm).1,
        BC.Compat.substLifetimes σ (hw.2.2.2.2.2 t hm).2⟩
  | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      refine ⟨Value.WeakWellFormed.renameLifetimes hD σ hw.1,
        BC.Value.WellFormed.renameLifetimes σ hw.2.1, ?_⟩
      intro t ht
      obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
      exact ⟨BC.Value.WellFormed.renameLifetimes σ (hw.2.2 t hm).1,
        BC.Compat.substLifetimes σ (hw.2.2 t hm).2⟩
  | activatedResLoan α p c β f l | activatedResBorrow α p β f l =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      refine ⟨?_, Value.WeakWellFormed.renameLifetimes hD σ hw.2.1, ?_⟩
      · simpa only [BC.Value.substLifetimes, bindFree_map_rename] using
          BC.Value.WellFormed.renameLifetimes σ hw.1
      · simpa only [BC.Value.substLifetimes, bindFree_map_rename] using
          CompatType.substLifetimes σ hw.2.2
  | lit lv => simp [Value.substLifetimes, Value.WeakWellFormed]
  | fnPtr f τs τ_fn τ_fn_0 =>
      -- the instantiated signature is compared by shapes, which renaming keeps
      simp only [Value.substLifetimes, Value.WeakWellFormed] at hw ⊢
      obtain ⟨hwτs, hwfn, f_d, hf, ⟨βs, κs, hκ, hsig⟩, hlτ, hfn₀, hwfn₀⟩ := hw
      have hwτs' : ∀ τ ∈ τs.map (BC.Value.substLifetimes σ),
          BC.Value.WellFormed D Δ.toBC τ := by
        intro τ hτ
        obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
        exact BC.Value.WellFormed.renameLifetimes σ (hwτs τ₀ hτ₀)
      have hshape : (τs.map (BC.Value.substLifetimes σ)).map BC.Value.shape =
          τs.map BC.Value.shape := by
        simp only [List.map_map, Function.comp_def, BC.Value.substLifetimes_eq_mapOpt,
          BC.Value.shape_mapOptLifetimes]
      refine ⟨hwτs', BC.Value.WellFormed.renameLifetimes σ hwfn, f_d, hf, ⟨βs, κs, hκ, ?_⟩,
        by simpa only [List.length_map] using hlτ, BC.Compat.substLifetimes σ hfn₀,
        BC.Value.WellFormed.renameLifetimes σ hwfn₀⟩
      refine BC.FunDecl.sig_compat_of_shape hD hf βs κs
        (by simpa only [List.length_map] using hlτ) (fun τ hτ => (hwτs' τ hτ).toLayout)
        (BC.Value.WellFormed.renameLifetimes σ hwfn) ?_
      rw [f_d.sig_shape βs βs κs κs hshape, BC.Compat.toShape hsig,
        BC.Value.substLifetimes_eq_mapOpt, BC.Value.shape_mapOptLifetimes]
  | var a v =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      obtain ⟨τ, hl, ht, hc, hv⟩ := hw
      exact ⟨τ, hl, ht, (weak_rename_compat hD σ hv).trans hc,
        Value.WeakWellFormed.renameLifetimes hD σ hv⟩
  | tuple vs =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      exact Values.WeakWellFormed.renameLifetimes hD σ hw
  | box v | fakeMutLoan α v | shrLoan vis ℓ α v | ghost v _ =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      exact Value.WeakWellFormed.renameLifetimes hD σ (v := v) hw
  | mutLoan vis ℓ α₀ α τ ts | cyclicMutLoan vis ℓ Α_c α τ ts =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      refine ⟨BC.Value.WellFormed.renameLifetimes σ hw.1, ?_⟩
      intro t ht
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
      exact ⟨BC.Value.WellFormed.renameLifetimes σ (hw.2 t₀ ht₀).1,
        BC.Compat.substLifetimes σ (hw.2 t₀ ht₀).2⟩
  | mutBorrow ℓ α₀ α τ_0 τ v =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      exact ⟨CompatType.substLifetimes σ hw.1,
        Value.WeakWellFormed.renameLifetimes hD σ hw.2.1,
        BC.Value.WellFormed.renameLifetimes σ hw.2.2.1,
        BC.Compat.substLifetimes σ hw.2.2.2.1,
        BC.Value.WellFormed.renameLifetimes σ hw.2.2.2.2⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 tp τ_c_0 tc v =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      refine ⟨BC.Compat.substLifetimes σ hw.1, ?_,
        Value.WeakWellFormed.renameLifetimes hD σ hw.2.2.1,
        BC.Value.WellFormed.renameLifetimes σ hw.2.2.2.1,
        BC.Value.WellFormed.renameLifetimes σ hw.2.2.2.2.1,
        BC.Compat.substLifetimes σ hw.2.2.2.2.2.1,
        BC.Value.WellFormed.renameLifetimes σ hw.2.2.2.2.2.2.1,
        BC.Compat.substLifetimes σ hw.2.2.2.2.2.2.2.1,
        BC.Value.WellFormed.renameLifetimes σ hw.2.2.2.2.2.2.2.2⟩
      simpa only [BC.Value.substLifetimes] using CompatType.substLifetimes σ hw.2.1
  | virtualMutLoan α₀ α v τ ts =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      refine ⟨Value.WeakWellFormed.renameLifetimes hD σ hw.1,
        CompatType.substLifetimes σ hw.2.1,
        BC.Value.WellFormed.renameLifetimes σ hw.2.2.1, ?_⟩
      intro t ht
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
      exact ⟨BC.Value.WellFormed.renameLifetimes σ (hw.2.2.2 t₀ ht₀).1,
        BC.Compat.substLifetimes σ (hw.2.2.2 t₀ ht₀).2⟩
  | deadMutBorrow α τ_p_0 tp τ_c_0 tc =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      exact ⟨BC.Compat.substLifetimes σ hw.1,
        BC.Value.WellFormed.renameLifetimes σ hw.2.1,
        BC.Value.WellFormed.renameLifetimes σ hw.2.2.1,
        BC.Compat.substLifetimes σ hw.2.2.2.1,
        BC.Value.WellFormed.renameLifetimes σ hw.2.2.2.2.1,
        BC.Compat.substLifetimes σ hw.2.2.2.2.2.1,
        BC.Value.WellFormed.renameLifetimes σ hw.2.2.2.2.2.2⟩
  | deadShrBorrow α τ₀ τ =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      exact ⟨BC.Value.WellFormed.renameLifetimes σ hw.1,
        BC.Compat.substLifetimes σ hw.2.1, BC.Value.WellFormed.renameLifetimes σ hw.2.2⟩
  | bot ov τ =>
      cases ov with
      | none =>
          simp only [Value.substLifetimes, Value.WeakWellFormed]
          exact BC.Value.WellFormed.renameLifetimes σ hw
      | some v =>
          simp only [Value.substLifetimes, Value.WeakWellFormed]
          exact ⟨CompatType.substLifetimes σ hw.1,
            Value.WeakWellFormed.renameLifetimes hD σ hw.2.1,
            BC.Value.WellFormed.renameLifetimes σ hw.2.2⟩
  | shrBorrow ℓ α₀ τ₀ α τ =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      exact ⟨BC.Compat.substLifetimes σ hw.1,
        BC.Value.WellFormed.renameLifetimes σ hw.2.1,
        BC.Value.WellFormed.renameLifetimes σ hw.2.2⟩
  | adt T n cons αs ts vs ηs =>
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
          (αs := αs.getD (List.replicate Td.lifetimes.length none)) (τs := ts)
          (γs := ηs.map some) (σ := σ) rfl
        have hη : (ηs.map σ).map some = (ηs.map some).map (Option.map σ) := by
          simp [List.map_map, Function.comp_def]
        rw [hlfts, hη, hcomm]
        obtain ⟨hlen, hfields⟩ :=
          hf (Td.fieldTypes n (αs.getD (List.replicate Td.lifetimes.length none)) ts
            (ηs.map some)) rfl
        refine ⟨by simpa using hlen, ?_⟩
        intro i hi hif
        have hc := CompatType.substLifetimes σ
          (hfields i (by simpa using hi) (by simpa using hif))
        simpa only [List.getElem_map] using hc
      · intro τ hτ
        obtain ⟨sourceTy, hsourceTy, rfl⟩ := List.mem_map.mp hτ
        exact BC.Value.WellFormed.renameLifetimes σ (hargs sourceTy hsourceTy)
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
    {Γ : LftCtx} {Ω : Env} (σ : Lifetime → Lifetime)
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
      ts.map (BC.Value.substLifetimes σ), hl', ?_⟩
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
      ts.map (BC.Value.substLifetimes σ), hl', ?_⟩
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
        | deadMutBorrow | deadShrBorrow => simp only [Value.substLifetimes, reduceCtorEq] at hvb
        | bot ov tp =>
            cases ov with
            | none => simp only [Value.substLifetimes, reduceCtorEq] at hvb
            | some v => simp only [Value.substLifetimes, reduceCtorEq] at hvb
        | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan
        | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
        | activatedResBorrow | cyclicResBorrow | resLoan
        | activatedResLoan | cyclicResLoan | box | adt | ifThenElse | fnPtr | ghost =>
            simp only [Value.substLifetimes, reduceCtorEq] at hvb
    | deadMutBorrow | deadShrBorrow => simp only [Value.substLifetimes, reduceCtorEq] at hvl
    | bot ov tp =>
        cases ov with
        | none => simp only [Value.substLifetimes, reduceCtorEq] at hvl
        | some v => simp only [Value.substLifetimes, reduceCtorEq] at hvl
    | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan
    | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
    | resBorrow | activatedResBorrow | cyclicResBorrow
    | activatedResLoan | cyclicResLoan | box | adt | ifThenElse | fnPtr | ghost =>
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
        | deadMutBorrow | deadShrBorrow => simp only [Value.substLifetimes, reduceCtorEq] at hvb
        | bot ov tp =>
            cases ov with
            | none => simp only [Value.substLifetimes, reduceCtorEq] at hvb
            | some v => simp only [Value.substLifetimes, reduceCtorEq] at hvb
        | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan
        | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
        | resBorrow | activatedResBorrow | resLoan
        | activatedResLoan | cyclicResLoan | box | adt | ifThenElse | fnPtr | ghost =>
            simp only [Value.substLifetimes, reduceCtorEq] at hvb
    | deadMutBorrow | deadShrBorrow => simp only [Value.substLifetimes, reduceCtorEq] at hvl
    | bot ov tp =>
        cases ov with
        | none => simp only [Value.substLifetimes, reduceCtorEq] at hvl
        | some v => simp only [Value.substLifetimes, reduceCtorEq] at hvl
    | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan
    | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
    | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan
    | activatedResLoan | box | adt | ifThenElse | fnPtr | ghost =>
        simp only [Value.substLifetimes, reduceCtorEq] at hvl

theorem Env.ClosedCycles.renameLifetimes (σ : Lifetime → Lifetime)
    {Ω : Env} (h : Ω.ClosedCycles) : (Ω.substLifetimes σ).ClosedCycles :=
  Env.ClosedCycles.substLifetimes σ h

end BorrowCheck.LLBCA

end
