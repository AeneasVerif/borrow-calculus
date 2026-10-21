module

public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.Tactics.PolarityCirc
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstCompat
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstExtend
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstMixedPol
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
public import BorrowCheck.BC.Proofs.LayoutEquivalent
public import BorrowCheck.BC.Proofs.LayoutEquivalentCapabilities
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FrozenForgetTransport
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.LLBCA.Proofs.EraseHidden
public import BorrowCheck.LLBCA.Proofs.EraseCyclicSets

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Compatibility with a machine context gives compatibility with its typing context. -/
instance LftSubstCompat.killGhosts {σ : Lifetime → Lifetime} {Γ : LftCtx}
    [hc : LftSubstCompat σ Γ.toLftCtx] : LftSubstCompat σ Γ.killGhosts :=
  hc.killSet Γ.ghosts

/-- The renamed typing context is stronger than the typing context of the renamed
    machine context (whose ghosts are the renamed ghosts). -/
theorem LftCtx.substLifetimesTight_killGhosts_le {σ : Lifetime → Lifetime} {Γ : LftCtx}
    [hc : LftSubstCompat σ Γ.toLftCtx] :
    BC.Ctx.Le (BC.LftCtx.substLifetimesTight σ Γ.killGhosts)
      (LftCtx.substLifetimesTight σ Γ).killGhosts := by
  classical
  constructor
  · intro c hcmem
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hcmem
    obtain ⟨hc₀Γ, hnot⟩ := Finset.mem_filter.mp hc₀
    apply BC.LftLe.assum
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨c₀, hc₀Γ, rfl⟩, ?_⟩
    rintro ⟨g', hg', hle⟩
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hg'
    refine hnot ⟨g, hg, ?_⟩
    rcases hle with hle | hle
    · exact Or.inl (BC.LftLe.substLifetimesTight_inv hle)
    · exact Or.inr (BC.LftLe.substLifetimesTight_inv hle)
  · intro x hx
    apply BC.LftDead.mem
    intro hlive
    apply hx
    obtain ⟨hxlive, hnot⟩ := Finset.mem_filter.mp hlive
    obtain ⟨⟨γ, -, hσγ⟩, hall⟩ := (BC.LftCtx.mem_substSet _ _ _).mp hxlive
    have hkill : ∀ δ, σ δ = x → δ ∈ Γ.killGhosts.live := by
      intro δ hδ
      refine Finset.mem_filter.mpr ⟨hall δ hδ, fun ⟨g, hg, hle⟩ =>
        hnot ⟨σ g, Finset.mem_image_of_mem σ hg, ?_⟩⟩
      have h' := BC.LftLe.substLifetimesTight σ (Γ := Γ.toLftCtx) hle
      rw [Option.map_some, Option.map_some, hδ] at h'
      exact h'
    exact (BC.LftCtx.mem_substSet _ _ _).mpr ⟨⟨γ, hkill γ hσγ, hσγ⟩, hkill⟩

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
                    (τs.map (BC.Value.substLifetimes σ)) =
                  (T_d.fieldTypes m (List.replicate T_d.lifetimes.length none) τs).map
                    (BC.Value.substLifetimes σ) := by
              simpa only [List.map_replicate, Option.map_none] using
                (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ)
                  (T_d := T_d) (n := m)
                  (αs := List.replicate T_d.lifetimes.length none) (τs := τs) rfl)
            simp only [BC.Value.substLifetimes]
            refine BC.Value.WellFormedL.cons_iff.mpr
              ⟨listKey τs hargs (by
                  simp only [BC.Value.size] at hsize; omega),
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
                simp only [BC.Value.size] at hsize; omega)
  exact key (τ.size + 1) h (Nat.lt_succ_self _)

/-- Renaming lifetimes preserves BC well-formedness. -/
private theorem BC.Value.WellFormed.substLifetimes {Δ : BC.TyVarCtx}
    (σ : Lifetime → Lifetime) {τ : BC.Value}
    (h : BC.Value.WellFormed D Δ τ) :
    BC.Value.WellFormed D Δ (τ.substLifetimes σ) := by
  rw [BorrowCheck.BC.Value.WellFormed.iff_closed_L] at h ⊢
  exact ⟨BC.Value.ClosedIn.substLifetimes σ τ h.1, BC.Value.WellFormedL.substLifetimes σ h.2⟩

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
  refine ⟨@BC.SharedSubtype.rec D Δ.toBC
      (fun Γ τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hcompat : LftSubstCompat σ Γ],
      BC.SharedSubtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ p τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hcompat : LftSubstCompat σ Γ],
      BC.SharedSubtypeV D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ) p
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ Α τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hcompat : LftSubstCompat σ Γ],
      BC.Subtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
        (Α.image (Option.map σ))
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ p τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hcompat : LftSubstCompat σ Γ],
      BC.SubtypeV D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ) p
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ Α inside τ _ =>
      ∀ {σ : Lifetime → Lifetime} [hcompat : LftSubstCompat σ Γ],
      BC.Forgettable D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
        (Α.image (Option.map σ)) inside (τ.substLifetimes σ))
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fvar ?fbox ?ftuple ?flit ?fmutBorrow ?fshrBorrow
      ?fmutLoan ?fshrLoan ?fresBorrow ?fresLoan ?fadt ?fcons ?fstruct ?fbot ?ffnPtr
      ?fsymbolic ?fifThenElse,
    @BC.Subtype.rec D Δ.toBC
      (fun Γ τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hcompat : LftSubstCompat σ Γ],
      BC.SharedSubtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ p τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hcompat : LftSubstCompat σ Γ],
      BC.SharedSubtypeV D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ) p
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ Α τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hcompat : LftSubstCompat σ Γ],
      BC.Subtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
        (Α.image (Option.map σ))
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ p τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hcompat : LftSubstCompat σ Γ],
      BC.SubtypeV D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ) p
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ Α inside τ _ =>
      ∀ {σ : Lifetime → Lifetime} [hcompat : LftSubstCompat σ Γ],
      BC.Forgettable D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
        (Α.image (Option.map σ)) inside (τ.substLifetimes σ))
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fvar ?fbox ?ftuple ?flit ?fmutBorrow ?fshrBorrow
      ?fmutLoan ?fshrLoan ?fresBorrow ?fresLoan ?fadt ?fcons ?fstruct ?fbot ?ffnPtr
      ?fsymbolic ?fifThenElse⟩
  case sLiteralValue =>
      intros
      rename_i hs ht σ _
      subst hs; subst ht
      simpa [BC.Value.substLifetimes, BC.Literal.Val.toType] using
        (BC.SharedSubtype.literalValue (D := D) (Δ := Δ.toBC)
          (Γ := BC.LftCtx.substLifetimesTight σ _) rfl rfl)
  case sSymbolicElim =>
      intros
      rename_i hs ht σ _
      subst hs; subst ht
      simp only [BC.Value.substLifetimes]
      exact .symbolicElim rfl rfl
  case sSymbolicSubtype =>
      intros
      rename_i hs ht hsub ih σ _
      subst hs; subst ht
      simp only [BC.Value.substLifetimes] at ih ⊢
      exact .symbolicSubtype rfl rfl ih
  case sIfThenElse =>
      intros
      rename_i hs ht h₀ h₁ ih₀ ih₁ σ _
      subst hs; subst ht
      simp only [BC.Value.substLifetimes]
      exact .ifThenElse rfl rfl ih₀ ih₁
  case sResLoan =>
      intros
      rename_i hv hw ha hb hp hc hf ihc ihf σ _
      subst_vars
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .resLoan rfl rfl (BC.LftLe.substLifetimesTight σ ha) (BC.LftLe.substLifetimesTight σ hb)
        (BC.Compat.substLifetimes σ hp) ihc ihf
  case sResBorrow =>
      intros
      rename_i hv hw ha hb _ _ ihp ihf σ _
      subst_vars
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .resBorrow rfl rfl (BC.LftLe.substLifetimesTight σ ha) (BC.LftLe.substLifetimesTight σ hb)
        ihp ihf
  case sResLoanActivate =>
      intros
      rename_i hv hw hd hpc hcf σ _
      subst_vars
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .resLoanActivate rfl rfl (BC.LftDead.substLifetimesTight σ hd)
        (BC.Compat.substLifetimes σ hpc) (BC.Compat.substLifetimes σ hcf)
  case sResBorrowActivate =>
      intros
      rename_i hv hw hd σ _
      subst_vars
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .resBorrowActivate rfl rfl (BC.LftDead.substLifetimesTight σ hd)
  case sResLoanDeadRight =>
      intros
      rename_i hv hw hd hpc hcf σ _
      subst_vars
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .resLoanDeadRight rfl rfl (BC.LftDead.substLifetimesTight σ hd)
        (BC.Compat.substLifetimes σ hpc) (BC.Compat.substLifetimes σ hcf)
  case sResBorrowRight =>
      intros
      rename_i hv hw σ _
      subst_vars
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .resBorrowRight rfl rfl
  case sRefl =>
      intros
      rename_i heq σ _
      subst_vars
      exact .refl rfl
  case sTransRule =>
      intros
      rename_i h₀ h₁ ih₀ ih₁ σ _
      exact .transRule ih₀ ih₁
  case sMutBorrow =>
      intros
      rename_i h₀ h₁ hle _ _ ihp ih σ _
      subst_vars
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .mutBorrow rfl rfl
        (BC.LftLe.substLifetimesTight σ hle) ihp ih
  case sShrBorrow =>
      intros
      rename_i h₀ h₁ hle _ ih σ _
      subst_vars
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .shrBorrow rfl rfl
        (BC.LftLe.substLifetimesTight σ hle) ih
  case sMutLoan =>
      intros
      rename_i h₀ h₁ hle _ ih σ _
      subst_vars
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .mutLoan rfl rfl
        (BC.LftLe.substLifetimesTight σ hle) ih
  case sShrLoan =>
      intros
      rename_i h₀ h₁ _ ih σ _
      subst_vars
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .shrLoan rfl rfl ih
  case sBox =>
      intros
      rename_i h₀ h₁ _ ih σ _
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .box rfl rfl ih
  case sTuple =>
      intros
      rename_i h₀ h₁ hlen hcomponents ih σ _
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .tuple rfl rfl (by simpa) (fun i hi => by
        have hcomponent := ih i (by simpa using hi) (σ := σ)
        simpa only [List.getElem_map] using hcomponent)
  case sBot =>
      intros
      rename_i h₀ h₁ hc σ _
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .bot rfl rfl (BC.Compat.substLifetimes σ hc)
  case sMutLoanDeadLeft =>
      intros
      rename_i h₀ h₁ hdead _ ih σ _
      subst_vars
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .mutLoanDeadLeft rfl rfl
        (BC.LftDead.substLifetimesTight σ hdead) ih
  case sShrLoanLeft =>
      intros
      rename_i h₀ h₁ _ ih σ _
      subst_vars
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .shrLoanLeft rfl rfl ih
  case sMutLoanRight =>
      intros
      rename_i h₀ h₁ _ ih σ _
      subst_vars
      have ih := ih (σ := σ) (hcompat := inferInstance)
      rw [BC.LftCtx.substLifetimesTight_kill σ] at ih
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .mutLoanRight rfl rfl ih
  case sShrLoanRight =>
      intros
      rename_i h₀ h₁ _ ih σ _
      subst_vars
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .shrLoanRight rfl rfl ih
  case sAdt =>
      intros
      rename_i h₀ h₁ hd hlenα hlfts hlenτ _ ih σ _
      subst_vars
      simp only [BC.Value.substLifetimes, map_rename_map_ofOpt]
      refine .adt rfl rfl hd (by simpa)
        (fun i hi => ?_) (by simpa) (fun j hj => ?_)
      · have hlft := hlfts i (by simpa using hi)
        simpa only [List.getElem_map] using
          BC.LftComp.substLifetimesTight σ hlft
      · have harg := ih (σ := σ) j (by simpa using hj)
        simpa only [List.getElem_map] using harg
  case sCons =>
      intros
      rename_i h₀ h₁ hlenτ hargs hlenυ _ ihυ σ _
      subst_vars
      simp only [BC.Value.substLifetimes]
      refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_)
        (by simpa) (fun k hk => ?_)
      · simpa only [List.getElem_map] using
          BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hfield := ihυ (σ := σ) k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  case sConsAdt =>
      intros
      rename_i h₀ h₁ hd hα hlenτ hargs hn hfields hlenυ hsubs ihυ σ _
      subst h₀; subst h₁
      simp only [BC.Value.substLifetimes, map_rename_map_ofOpt]
      refine .consAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ) ?_ hn
        (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
        (by simpa) (fun k hk => ?_)
      · intro j hj
        simpa only [List.getElem_map] using
          BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hfield := ihυ (σ := σ) k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  case sAdtStruct =>
      intros
      rename_i h₀ h₁ hd hα hone hlenτ hargs hfields hlenυ hsubs ihυ σ _
      subst h₀; subst h₁
      simp only [BC.Value.substLifetimes, map_rename_map_ofOpt]
      refine .adtStruct rfl rfl hd (by simpa using hα) hone (by simpa using hlenτ) ?_
        (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
        (by simpa) (fun k hk => ?_)
      · intro j hj
        simpa only [List.getElem_map] using
          BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hfield := ihυ (σ := σ) k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  case sCovariant =>
      intros
      rename_i _ ih σ _
      exact .covariant ih
  case sContravariant =>
      intros
      rename_i _ ih σ _
      exact .contravariant ih
  case sInvariant =>
      intros
      rename_i _ _ ih ih' σ _
      exact .invariant ih ih'
  case literalValue =>
      intro Γ Α v₀ v₁ lit hs ht σ hcompat
      subst hs; subst ht
      simpa [BC.Value.substLifetimes, BC.Literal.Val.toType] using
        (BC.Subtype.literalValue (D := D) (Δ := Δ.toBC)
          (Γ := BC.LftCtx.substLifetimesTight σ Γ) (Α := Α.image (Option.map σ)) rfl rfl)
  case symbolicElim =>
      intros
      rename_i hs ht σ hcompat
      subst hs; subst ht
      simp only [BC.Value.substLifetimes]
      exact .symbolicElim rfl rfl
  case symbolicSubtype =>
      intros
      rename_i hs ht hsub ih σ hcompat
      subst hs; subst ht
      simp only [BC.Value.substLifetimes] at ih ⊢
      exact .symbolicSubtype rfl rfl ih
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
      intro Γ Α v₀ v₁ α α' β β' p p' c c' f f' hv hw ha hb hp hc hf ihp ihc ihf σ hcompat
      subst hv; subst hw
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .resLoan rfl rfl (BC.LftLe.substLifetimesTight σ ha) (BC.LftLe.substLifetimesTight σ hb)
        (by simpa using ihp)
        ((ihc (hcompat := hcompat)).change_alpha (BC.LftSet.filterLe_image_subst σ)) ihf
  case resBorrow =>
      intro Γ Α v₀ v₁ α α' β β' p p' f f' hv hw ha hb hp hf ihp ihf σ hcompat
      subst hv; subst hw
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .resBorrow rfl rfl (BC.LftLe.substLifetimesTight σ ha) (BC.LftLe.substLifetimesTight σ hb)
        ((ihp (hcompat := hcompat)).change_alpha (BC.LftSet.filterLe_image_subst σ))
        (by simpa using ihf)
  case resLoanActivate =>
      intro Γ Α v₀ v₁ α β p c f hv hw hd hcf hfg ihfg σ hcompat
      subst hv; subst hw
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .resLoanActivate rfl rfl (BC.LftDead.substLifetimesTight σ hd)
        (BC.Compat.substLifetimes σ hcf)
        (by simpa only [BC.Value.substLifetimes, Finset.image_empty, ← bindFree_map_rename] using ihfg)
  case resBorrowActivate =>
      intro Γ Α v₀ v₁ α β p f hv hw hd σ hcompat
      subst hv; subst hw
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .resBorrowActivate rfl rfl (BC.LftDead.substLifetimesTight σ hd)
  case resLoanDeadRight =>
      intro Γ Α v₀ v₁ α β p c f hv hw hd hpc hcf σ hcompat
      subst hv; subst hw
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .resLoanDeadRight rfl rfl (BC.LftDead.substLifetimesTight σ hd)
        (BC.Compat.substLifetimes σ hpc) (BC.Compat.substLifetimes σ hcf)
  case resBorrowRight =>
      intro Γ Α v₀ v₁ α β p f hv hw σ hcompat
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
      rename_i h₀ h₁ hmem hle _ ih σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .shrLoanSubsumed rfl rfl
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
      rename_i h₀ h₁ _ hc ih σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes]
      exact .bot rfl rfl ih (BC.Compat.substLifetimes σ hc)
  case mutLoanDeadLeft =>
      intros
      rename_i h₀ h₁ hdead _ ih σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .mutLoanDeadLeft rfl rfl
        (BC.LftDead.substLifetimesTight σ hdead) ih
  case shrLoanDeadLeft =>
      intros
      rename_i h₀ h₁ hdead _ ih σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .shrLoanDeadLeft rfl rfl
        (BC.LftDead.substLifetimesTight σ hdead) ih
  case mutLoanRight =>
      intros
      rename_i h₀ h₁ _ _ ihinner ihforget σ hcompat
      subst h₀
      subst h₁
      have ihinner := ihinner (σ := σ) (hcompat := inferInstance)
      rw [BC.LftCtx.substLifetimesTight_kill σ] at ihinner
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .mutLoanRight rfl rfl ihinner ihforget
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
      rename_i h₀ h₁ hd hα hlenτ hargs hn hfields hlenυ hsubs ihυ σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes, map_rename_map_ofOpt]
      refine .consAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ) ?_ hn
        (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
        (by simpa) (fun k hk => ?_)
      · intro j hj
        simpa only [List.getElem_map] using
          BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hfield := ihυ (σ := σ) k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  case adtStruct =>
      intros
      rename_i h₀ h₁ hd hα hone hlenτ hargs hfields hlenυ hsubs ihυ σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes, map_rename_map_ofOpt]
      refine .adtStruct rfl rfl hd (by simpa using hα) hone (by simpa using hlenτ) ?_
        (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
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
      simp only [Finset.image_empty] at ihsub ihinner
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .mutBorrow rfl ihsub ihinner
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
      rename_i hτ hd hlenα hlenτ hone hτf _ ih σ hcompat
      subst hτ
      simp only [BC.Value.substLifetimes, map_rename_map_ofOpt]
      refine .struct rfl hd (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ) hone
        (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hτf) (fun k hk => ?_)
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

  case sFnPtr =>
      /- The opened premises are renamed along a renaming `σ'` agreeing with `σ` on
         the lifetimes of the pointers and sending `β⃗` to fresh `γ⃗`
         (`LftSubstCompat.fnPtr_renaming`); its image of the extended context is the
         extension of the renamed context. -/
      intro Γ Γ' v₀ v₁ n C C' τs τs' τ τ' βs hv₀ hv₁ hlen hfr hC' hΓ' hC hsat _ _ ihargs ihret
        σ hcompat
      subst hv₀ hv₁ hΓ'
      have hcomp₀ := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C) (τs := τs) (τ := τ)
      have hcomp₁ := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C') (τs := τs')
        (τ := τ')
      let R := (BC.Value.fnPtr n C τs τ).allLifetimes ∪ (BC.Value.fnPtr n C' τs' τ').allLifetimes
      have hR : ∀ x ∈ BC.LftVarConstraint.lifetimes C', x ∈ R :=
        fun x hx => Finset.mem_union_right _ (hcomp₁.1 x hx)
      obtain ⟨γs, σ', hγs, hmap, hagree, hc', hctx⟩ :=
        hcompat.fnPtr_renaming hR (by rw [← Finset.union_assoc]; exact hfr)
      have hCσ : ∀ D : List BC.LftVarConstraint, (∀ x ∈ BC.LftVarConstraint.lifetimes D, x ∈ R) →
          BC.LftVarConstraint.substLifetimes σ D = BC.LftVarConstraint.substLifetimes σ' D := by
        intro D hD
        simp only [BC.LftVarConstraint.substLifetimes]
        exact (BC.LftVarConstraint.map_rename_congr D fun x hx => hagree x (hD x hx)).symm
      have hRC : ∀ x ∈ BC.LftVarConstraint.lifetimes C, x ∈ R :=
        fun x hx => Finset.mem_union_left _ (hcomp₀.1 x hx)
      have hopen : ∀ x : BC.Value, (∀ y ∈ x.allLifetimes, y ∈ R) →
          (x.openBody (βs.map some)).substLifetimes σ' =
            (x.substLifetimes σ).openBody (γs.map some) := fun x hx => by
        rw [BC.Value.substLifetimes_openBody, hmap,
          BC.Value.substLifetimes_congr x (fun y hy => hagree y (hx y hy))]
      have hfr' : BC.Fresh n γs ((BC.LftCtx.substLifetimes σ Γ).lifetimes ∪
          ((BC.Value.fnPtr n C τs τ).substLifetimes σ).allLifetimes ∪
          ((BC.Value.fnPtr n C' τs' τ').substLifetimes σ).allLifetimes) := by
        refine hγs.mono fun x hx => ?_
        rw [BC.Value.allLifetimes_substLifetimes, BC.Value.allLifetimes_substLifetimes] at hx
        rcases Finset.mem_union.mp hx with hx | hx
        · rcases Finset.mem_union.mp hx with hx | hx
          · exact Finset.mem_union_left _ hx
          · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem σ (Finset.mem_union_left _ hy))
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem σ (Finset.mem_union_right _ hy))
      rw [hcompat.tight_eq]
      rw [BC.Value.substLifetimes_fnPtr, BC.Value.substLifetimes_fnPtr] at hfr' ⊢
      refine .fnPtr rfl rfl (by simpa only [List.length_map] using hlen) hfr' ?_ rfl ?_ ?_ ?_ ?_
      · rw [hCσ C' hR, ← hmap, ← BC.LftVarConstraint.substLifetimes_openBody,
          BC.LftVarConstraint.closed_substLifetimes_iff]
        exact hC'
      · rw [hCσ C hRC, ← hmap, ← BC.LftVarConstraint.substLifetimes_openBody,
          BC.LftVarConstraint.closed_substLifetimes_iff]
        exact hC
      · intro c hc
        rw [hCσ C hRC, ← hmap, ← BC.LftVarConstraint.substLifetimes_openFree] at hc
        obtain ⟨c₀, hc₀, rfl⟩ := BC.LftOptConstraint.mem_substLifetimes.mp hc
        rw [← hctx]
        exact BC.LftLe.substLifetimesTight σ' (hc := hc') (hsat c₀ hc₀)
      · intro k hk
        have hk' : k < τs.length := by simpa only [List.length_map] using hk
        have ih := ihargs k hk' (σ := σ') (hcompat := hc')
        rw [hctx, hopen _ (fun y hy => Finset.mem_union_right _
            (hcomp₁.2.1 _ (List.getElem_mem _) y hy)),
          hopen _ (fun y hy => Finset.mem_union_left _
            (hcomp₀.2.1 _ (List.getElem_mem _) y hy))] at ih
        simpa only [List.getElem_map] using ih
      · have ih := ihret (σ := σ') (hcompat := hc')
        rw [hctx, hopen _ (fun y hy => Finset.mem_union_left _ (hcomp₀.2.2 y hy)),
          hopen _ (fun y hy => Finset.mem_union_right _ (hcomp₁.2.2 y hy))] at ih
        exact ih
  case fnPtr =>
      /- As `sFnPtr`. -/
      intro Γ Γ' Α v₀ v₁ n C C' τs τs' τ τ' βs hv₀ hv₁ hlen hfr hC' hΓ' hC hsat _ _ ihargs ihret
        σ hcompat
      subst hv₀ hv₁ hΓ'
      have hcomp₀ := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C) (τs := τs) (τ := τ)
      have hcomp₁ := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C') (τs := τs')
        (τ := τ')
      let R := (BC.Value.fnPtr n C τs τ).allLifetimes ∪ (BC.Value.fnPtr n C' τs' τ').allLifetimes
      have hR : ∀ x ∈ BC.LftVarConstraint.lifetimes C', x ∈ R :=
        fun x hx => Finset.mem_union_right _ (hcomp₁.1 x hx)
      obtain ⟨γs, σ', hγs, hmap, hagree, hc', hctx⟩ :=
        hcompat.fnPtr_renaming hR (by rw [← Finset.union_assoc]; exact hfr)
      have hCσ : ∀ D : List BC.LftVarConstraint, (∀ x ∈ BC.LftVarConstraint.lifetimes D, x ∈ R) →
          BC.LftVarConstraint.substLifetimes σ D = BC.LftVarConstraint.substLifetimes σ' D := by
        intro D hD
        simp only [BC.LftVarConstraint.substLifetimes]
        exact (BC.LftVarConstraint.map_rename_congr D fun x hx => hagree x (hD x hx)).symm
      have hRC : ∀ x ∈ BC.LftVarConstraint.lifetimes C, x ∈ R :=
        fun x hx => Finset.mem_union_left _ (hcomp₀.1 x hx)
      have hopen : ∀ x : BC.Value, (∀ y ∈ x.allLifetimes, y ∈ R) →
          (x.openBody (βs.map some)).substLifetimes σ' =
            (x.substLifetimes σ).openBody (γs.map some) := fun x hx => by
        rw [BC.Value.substLifetimes_openBody, hmap,
          BC.Value.substLifetimes_congr x (fun y hy => hagree y (hx y hy))]
      have hfr' : BC.Fresh n γs ((BC.LftCtx.substLifetimes σ Γ).lifetimes ∪
          ((BC.Value.fnPtr n C τs τ).substLifetimes σ).allLifetimes ∪
          ((BC.Value.fnPtr n C' τs' τ').substLifetimes σ).allLifetimes) := by
        refine hγs.mono fun x hx => ?_
        rw [BC.Value.allLifetimes_substLifetimes, BC.Value.allLifetimes_substLifetimes] at hx
        rcases Finset.mem_union.mp hx with hx | hx
        · rcases Finset.mem_union.mp hx with hx | hx
          · exact Finset.mem_union_left _ hx
          · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem σ (Finset.mem_union_left _ hy))
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem σ (Finset.mem_union_right _ hy))
      rw [hcompat.tight_eq]
      rw [BC.Value.substLifetimes_fnPtr, BC.Value.substLifetimes_fnPtr] at hfr' ⊢
      refine .fnPtr rfl rfl (by simpa only [List.length_map] using hlen) hfr' ?_ rfl ?_ ?_ ?_ ?_
      · rw [hCσ C' hR, ← hmap, ← BC.LftVarConstraint.substLifetimes_openBody,
          BC.LftVarConstraint.closed_substLifetimes_iff]
        exact hC'
      · rw [hCσ C hRC, ← hmap, ← BC.LftVarConstraint.substLifetimes_openBody,
          BC.LftVarConstraint.closed_substLifetimes_iff]
        exact hC
      · intro c hc
        rw [hCσ C hRC, ← hmap, ← BC.LftVarConstraint.substLifetimes_openFree] at hc
        obtain ⟨c₀, hc₀, rfl⟩ := BC.LftOptConstraint.mem_substLifetimes.mp hc
        rw [← hctx]
        exact BC.LftLe.substLifetimesTight σ' (hc := hc') (hsat c₀ hc₀)
      · intro k hk
        have hk' : k < τs.length := by simpa only [List.length_map] using hk
        have ih := ihargs k hk' (σ := σ') (hcompat := hc')
        rw [hctx, hopen _ (fun y hy => Finset.mem_union_right _
            (hcomp₁.2.1 _ (List.getElem_mem _) y hy)),
          hopen _ (fun y hy => Finset.mem_union_left _
            (hcomp₀.2.1 _ (List.getElem_mem _) y hy)), Finset.image_empty] at ih
        simpa only [List.getElem_map] using ih
      · have ih := ihret (σ := σ') (hcompat := hc')
        rw [hctx, hopen _ (fun y hy => Finset.mem_union_left _ (hcomp₀.2.2 y hy)),
          hopen _ (fun y hy => Finset.mem_union_right _ (hcomp₁.2.2 y hy)),
          Finset.image_empty] at ih
        exact ih
  case ffnPtr =>
      intros
      rename_i hv σ hcompat
      subst hv
      simp only [BC.Value.substLifetimes]
      exact .fnPtr rfl

private theorem BC.SharedSubtype.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {τ τ' : BC.Value}
    [hcompat : LftSubstCompat σ Γ]
    (h : BC.SharedSubtype D Δ.toBC Γ τ τ') :
    BC.SharedSubtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
      (τ.substLifetimes σ) (τ'.substLifetimes σ) :=
  (BC.substLifetimesBlock (Δ := Δ)).1 h (σ := σ)

/-- Renaming the typing context of a machine context gives the typing context of the
    renamed machine context. -/
theorem LftSubstCompat.killGhosts_subst {σ : Lifetime → Lifetime} {Γ : LLBCA.LftCtx}
    (hc : LftSubstCompat σ Γ.toLftCtx) :
    BC.LftCtx.substLifetimesTight σ Γ.killGhosts (hc := hc.killSet Γ.ghosts) =
      (LftCtx.substLifetimes σ Γ).killGhosts :=
  (hc.killSet Γ.ghosts).tight_eq.trans (hc.killSet_subst Γ.ghosts)

/-- Renaming commutes with killing a lifetime, on LLBCα contexts. -/
theorem LftCtx.substLifetimesTight_kill_eq (σ : Lifetime → Lifetime)
    (Γ : LLBCA.LftCtx) [hc : LftSubstCompat σ Γ.toLftCtx] (α : Option Lifetime) :
    LLBCA.LftCtx.substLifetimesTight σ (Γ.kill α) =
      (LLBCA.LftCtx.substLifetimesTight σ Γ).kill (α.map σ) := by
  have hctx : (LLBCA.LftCtx.substLifetimesTight σ (Γ.kill α)).toLftCtx =
      ((LLBCA.LftCtx.substLifetimesTight σ Γ).kill (α.map σ)).toLftCtx :=
    BC.LftCtx.substLifetimesTight_kill σ Γ.toLftCtx α
  have hgh : (LLBCA.LftCtx.substLifetimesTight σ (Γ.kill α)).ghosts =
      ((LLBCA.LftCtx.substLifetimesTight σ Γ).kill (α.map σ)).ghosts := by
    ext x
    change x ∈ (Γ.ghosts ∩ (Γ.toLftCtx.kill α).live).image σ ↔
      x ∈ Γ.ghosts.image σ ∩ ((LLBCA.LftCtx.substLifetimesTight σ Γ).kill (α.map σ)).live
    rw [Finset.mem_image, Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨hg, hgl⟩ := Finset.mem_inter.mp hg
      refine ⟨⟨g, hg, rfl⟩, ?_⟩
      change BC.LftLive ((LLBCA.LftCtx.substLifetimesTight σ Γ).kill (α.map σ)).toLftCtx (σ g)
      rw [← hctx]
      exact BC.LftLive.substLifetimesTight (LftSubstCompat.kill (Γ := Γ.toLftCtx) α) hgl
    · rintro ⟨⟨g, hg, rfl⟩, hl⟩
      refine ⟨g, Finset.mem_inter.mpr ⟨hg, ?_⟩, rfl⟩
      change BC.LftLive ((LLBCA.LftCtx.substLifetimesTight σ Γ).kill (α.map σ)).toLftCtx (σ g)
        at hl
      rw [← hctx] at hl
      exact BC.LftLive.substLifetimesTight_inv (hc := LftSubstCompat.kill (Γ := Γ.toLftCtx) α) hl
  have han : (LLBCA.LftCtx.substLifetimesTight σ (Γ.kill α)).anchors =
      ((LLBCA.LftCtx.substLifetimesTight σ Γ).kill (α.map σ)).anchors := by
    have hback : ∀ b ∈ Γ.frozen,
        σ b ∈ ((LLBCA.LftCtx.substLifetimesTight σ Γ).kill (α.map σ)).toLftCtx.frozen →
        b ∈ (Γ.toLftCtx.kill α).frozen := by
      intro b hb hxf
      have hl : BC.LftLive ((LLBCA.LftCtx.substLifetimesTight σ Γ).kill (α.map σ)).toLftCtx
          (σ b) := ((LLBCA.LftCtx.substLifetimesTight σ Γ).kill (α.map σ)).frozenLive hxf
      rw [← hctx] at hl
      have hl' := BC.LftLive.substLifetimesTight_inv
        (hc := LftSubstCompat.kill (Γ := Γ.toLftCtx) α) hl
      cases α with
      | none => exact hb
      | some c => exact LftCtx.mem_killSet_frozen hb hl'
    ext ⟨x, y⟩
    constructor
    · intro hx
      have hfz := (LLBCA.LftCtx.substLifetimesTight σ (Γ.kill α)).anchorsFrozen _ hx
      obtain ⟨⟨g, a⟩, ha, he⟩ := Finset.mem_image.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, (Finset.mem_filter.mp ha).1, he⟩, ?_⟩
      change x ∈ ((LLBCA.LftCtx.substLifetimesTight σ Γ).kill (α.map σ)).toLftCtx.frozen ∧
        y ∈ ((LLBCA.LftCtx.substLifetimesTight σ Γ).kill (α.map σ)).toLftCtx.frozen
      rw [← hctx]
      exact hfz
    · intro hx
      obtain ⟨hxa, hxf⟩ := Finset.mem_filter.mp hx
      obtain ⟨⟨g, a⟩, ha, he⟩ := Finset.mem_image.mp hxa
      simp only [Prod.map, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact Finset.mem_image.mpr ⟨(g, a), Finset.mem_filter.mpr ⟨ha,
        hback g (Γ.anchorsFrozen _ ha).1 hxf.1, hback a (Γ.anchorsFrozen _ ha).2 hxf.2⟩, rfl⟩
  exact LftCtx.ext' hctx hgh han

/-- Renaming commutes with killing a lifetime, on the typing contexts. -/
theorem LftCtx.substLifetimesTight_kill_killGhosts (σ : Lifetime → Lifetime)
    (Γ : LLBCA.LftCtx) [hc : LftSubstCompat σ Γ.toLftCtx] (α : Option Lifetime) :
    BC.Ctx.Le (LLBCA.LftCtx.substLifetimesTight σ (Γ.kill α)).killGhosts
      ((LLBCA.LftCtx.substLifetimesTight σ Γ).kill (α.map σ)).killGhosts := by
  rw [LftCtx.substLifetimesTight_kill_eq]
  exact BC.Ctx.Le.refl _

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
      simp only [Finset.image_empty] at hsub' ihinner
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .mutBorrow rfl hsub' ihinner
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
      rename_i hτ hd hlenα hlenτ hone hτf _ ih hcompat
      subst hτ
      simp only [BC.Value.substLifetimes, map_rename_map_ofOpt]
      refine .struct rfl hd (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ) hone
        (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hτf) (fun k hk => ?_)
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


/-- **Renaming `⊢_G ≤&`** along a permutation. -/
private theorem SharedSubtypeMixed.substLifetimesTight {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {τ τ' : BC.Value} (h : SharedSubtypeMixed D Δ Γ G .circ τ τ')
    (σ : BC.Lifetime → BC.Lifetime) [LftSubstCompat σ Γ.toLftCtx] {Γ' : LftCtx}
    (hΓ' : Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx) :
    SharedSubtypeMixed D Δ Γ' (G.image σ) .circ (τ.substLifetimes σ) (τ'.substLifetimes σ) := by
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε τ τ' _ => ε = .circ → ∀ (σ : BC.Lifetime → BC.Lifetime) [LftSubstCompat σ Γ.toLftCtx]
      (Γ' : LftCtx), Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx →
      SharedSubtypeMixed D Δ Γ' (G.image σ) .circ (τ.substLifetimes σ) (τ'.substLifetimes σ))
    (motive_2 := fun Γ G ε p τ τ' _ => ε = .circ → ∀ (σ : BC.Lifetime → BC.Lifetime) [LftSubstCompat σ Γ.toLftCtx]
      (Γ' : LftCtx), Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx →
      SharedSubtypeMixedV D Δ Γ' (G.image σ) .circ p (τ.substLifetimes σ) (τ'.substLifetimes σ))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ _ h rfl σ inferInstance Γ' hΓ'
  case refl => pn_circ_intros; rename_i heq _ _ _ _; subst heq; exact .refl rfl
  case transRule =>
    pn_circ_intros; rename_i ih₀ ih₁ σ _ Γ' hΓ'
    exact .transRule (ih₀ σ Γ' hΓ') (ih₁ σ Γ' hΓ')
  case literalValue =>
    pn_circ_intros; rename_i hs ht σ _ Γ' hΓ'
    subst hs; subst ht
    simpa [BC.Value.substLifetimes, BC.Literal.Val.toType] using
      (SharedSubtypeMixed.literalValue (D := D) (Δ := Δ) (Γ := Γ') (G := _) rfl rfl)
  case mutBorrow =>
    pn_circ_intros; rename_i he0 he1 hle _ _ ihp ihc σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutBorrow rfl rfl (hΓ' ▸ BC.LftLe.substLifetimesTight σ hle) (ihp σ Γ' hΓ') (ihc σ Γ' hΓ')
  case shrBorrow =>
    pn_circ_intros; rename_i he0 he1 hle _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrBorrow rfl rfl (hΓ' ▸ BC.LftLe.substLifetimesTight σ hle) (ih σ Γ' hΓ')
  case mutLoan =>
    pn_circ_intros; rename_i he0 he1 hle _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoan rfl rfl (hΓ' ▸ BC.LftLe.substLifetimesTight σ hle) (ih σ Γ' hΓ')
  case shrLoan =>
    pn_circ_intros; rename_i he0 he1 _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoan rfl rfl (ih σ Γ' hΓ')
  case resBorrow =>
    pn_circ_intros; rename_i he0 he1 hα hβ _ _ ihp ihf σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resBorrow rfl rfl (hΓ' ▸ BC.LftLe.substLifetimesTight σ hα)
      (hΓ' ▸ BC.LftLe.substLifetimesTight σ hβ) (ihp σ Γ' hΓ') (ihf σ Γ' hΓ')
  case resBorrowActivate =>
    pn_circ_intros; rename_i he0 he1 hd σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resBorrowActivate rfl rfl (hΓ' ▸ BC.LftDead.substLifetimesTight σ hd)
  case resBorrowRight =>
    pn_circ_intros; rename_i he0 he1 σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resBorrowRight rfl rfl
  case resLoan =>
    pn_circ_intros; rename_i he0 he1 hα hβ hp _ _ ihc ihf σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resLoan rfl rfl (hΓ' ▸ BC.LftLe.substLifetimesTight σ hα)
      (hΓ' ▸ BC.LftLe.substLifetimesTight σ hβ) (BC.Compat.substLifetimes σ hp)
      (ihc σ Γ' hΓ') (ihf σ Γ' hΓ')
  case resLoanActivate =>
    pn_circ_intros; rename_i he0 he1 hd hpc hcf σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resLoanActivate rfl rfl (hΓ' ▸ BC.LftDead.substLifetimesTight σ hd)
      (BC.Compat.substLifetimes σ hpc) (BC.Compat.substLifetimes σ hcf)
  case resLoanDeadRight =>
    pn_circ_intros; rename_i he0 he1 hd hpc hcf σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resLoanDeadRight rfl rfl (hΓ' ▸ BC.LftDead.substLifetimesTight σ hd)
      (BC.Compat.substLifetimes σ hpc) (BC.Compat.substLifetimes σ hcf)
  case box =>
    pn_circ_intros; rename_i he0 he1 _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    exact .box rfl rfl (ih σ Γ' hΓ')
  case bot =>
    pn_circ_intros; rename_i he0 he1 hc σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    exact .bot rfl rfl (BC.Compat.substLifetimes σ hc)
  case mutLoanDeadLeft =>
    pn_circ_intros; rename_i he0 he1 hd _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoanDeadLeft rfl rfl (hΓ' ▸ BC.LftDead.substLifetimesTight σ hd) (ih σ Γ' hΓ')
  case shrLoanLeft =>
    pn_circ_intros; rename_i he0 he1 _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoanLeft rfl rfl (ih σ Γ' hΓ')
  case mutLoanRight =>
    pn_circ_intros; rename_i Γ G _ _ α _ _ he0 he1 _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    refine .mutLoanRight rfl rfl (ih σ (Γ'.kill (α.map σ)) ?_)
    change (Γ'.toLftCtx).kill (α.map σ) = BC.LftCtx.substLifetimesTight σ (Γ.toLftCtx.kill α)
    rw [hΓ', BC.LftCtx.substLifetimesTight_kill σ]
  case shrLoanRight =>
    pn_circ_intros; rename_i he0 he1 _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoanRight rfl rfl (ih σ Γ' hΓ')
  case tuple =>
    pn_circ_intros; rename_i he0 he1 hlen _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    exact .tuple rfl rfl (by simpa) (fun i hi => by
      have hcomponent := ih i (by simpa using hi) σ Γ' hΓ'
      simpa only [List.getElem_map] using hcomponent)
  case adt =>
    pn_circ_intros; rename_i he0 he1 hd hlenα hlenτ hlfts _ _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .adt rfl rfl hd (by simpa) (by simpa) (fun i hi => ?_) (fun j hj => ?_)
      (fun _ _ hne => absurd rfl hne)
    · have hlft := hlfts i (by simpa using hi)
      simpa only [List.getElem_map, hΓ'] using BC.LftComp.substLifetimesTight σ hlft
    · have harg := ih j (by simpa using hj) σ Γ' hΓ'
      simpa only [List.getElem_map] using harg
  case cons =>
    pn_circ_intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihυ σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_)
      (by simpa) (fun k hk => ?_)
    · simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
    · have hfield := ihυ k (by simpa using hk) σ Γ' hΓ'
      simpa only [List.getElem_map] using hfield
  case consAdt =>
    pn_circ_intros; rename_i he0 he1 hd hα hlenτ hargs hn hfields hlenυ _ ihυ σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .consAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ) ?_ hn
      (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
      (by simpa) (fun k hk => ?_)
    · intro j hj
      simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
    · have hfield := ihυ k (by simpa using hk) σ Γ' hΓ'
      simpa only [List.getElem_map] using hfield
  case adtStruct =>
    pn_circ_intros; rename_i he0 he1 hd hα hone hlenτ hargs hfields hlenυ _ ihυ σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .adtStruct rfl rfl hd (by simpa using hα) hone (by simpa using hlenτ) ?_
      (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
      (by simpa) (fun k hk => ?_)
    · intro j hj
      simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
    · have hfield := ihυ k (by simpa using hk) σ Γ' hΓ'
      simpa only [List.getElem_map] using hfield
  case fnPtr =>
    pn_circ_intros; rename_i Γ G _ _ _ _ _ _ _ _ _ he0 he1 hfn σ _ Γ' hΓ'
    subst he0 he1
    have : LftSubstCompat σ (Γ.toLftCtx.killSet G) := LftSubstCompat.killSet inferInstance G
    have hle : BC.Ctx.Le (BC.LftCtx.substLifetimesTight σ (Γ.toLftCtx.killSet G))
        (Γ'.toLftCtx.killSet (G.image σ)) := by
      rw [hΓ']
      exact BC.LftCtx.substLifetimesTight_killSet_le σ Γ.toLftCtx G
    have hK := ((BC.substLifetimesBlock (D := D) (Δ := Δ)).1 hfn (σ := σ)).mono hle
    simp only [BC.Value.substLifetimes] at hK ⊢
    exact .fnPtr rfl rfl rfl hK
  case fnPtrPos => pn_circ_absurd
  case fnPtrLink => pn_circ_absurd
  case fnPtrNegKill => pn_circ_absurd
  case fnPtrNegLocal => pn_circ_absurd
  case symbolicElim =>
    pn_circ_intros; rename_i hs ht σ _ Γ' hΓ'
    subst hs ht
    simp only [BC.Value.substLifetimes]
    exact .symbolicElim rfl rfl
  case symbolicSubtype =>
    pn_circ_intros; rename_i hs ht _ ih σ _ Γ' hΓ'
    subst hs ht
    have ih := ih σ Γ' hΓ'
    simp only [BC.Value.substLifetimes] at ih ⊢
    exact .symbolicSubtype rfl rfl ih
  case ifThenElse =>
    pn_circ_intros; rename_i hs ht _ _ ih₀ ih₁ σ _ Γ' hΓ'
    subst hs ht
    simp only [BC.Value.substLifetimes]
    exact .ifThenElse rfl rfl (ih₀ σ Γ' hΓ') (ih₁ σ Γ' hΓ')
  case covariant => pn_circ_intros; rename_i _ ih σ _ Γ' hΓ'; exact .covariant (ih σ Γ' hΓ')
  case contravariant => pn_circ_intros; rename_i _ ih σ _ Γ' hΓ'; exact .contravariant (ih σ Γ' hΓ')
  case invariant =>
    pn_circ_intros; rename_i _ _ ih ih' σ _ Γ' hΓ'
    exact .invariant (ih σ Γ' hΓ') (ih' σ Γ' hΓ')

/-- Proven together: renaming mixed subtyping and mixed forgettability along a permutation. -/
private theorem substTightBlock {D : BC.DeclCtx} {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {τ τ' : BC.Value},
      SubtypeMixed D Δ Γ G ε Α τ τ' → ε = .circ →
      ∀ (σ : BC.Lifetime → BC.Lifetime) [LftSubstCompat σ Γ.toLftCtx] (Γ' : LftCtx),
        Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx →
        SubtypeMixed D Δ Γ' (G.image σ) .circ (Α.image (Option.map σ)) (τ.substLifetimes σ)
          (τ'.substLifetimes σ)) ∧
    (∀ {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value},
      ForgettableMixed D Δ Γ G ε Α inside τ → ε = .circ →
      ∀ (σ : BC.Lifetime → BC.Lifetime) [LftSubstCompat σ Γ.toLftCtx] (Γ' : LftCtx),
        Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx →
        ForgettableMixed D Δ Γ' (G.image σ) .circ (Α.image (Option.map σ)) inside
          (τ.substLifetimes σ)) := by
  have hfilter : ∀ {Γ : LftCtx} (σ : BC.Lifetime → BC.Lifetime) [LftSubstCompat σ Γ.toLftCtx]
      {Γ' : LftCtx}, Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx →
      ∀ (μ : Option BC.Lifetime) (Α : BC.LftSet),
      ∀ β ∈ (BC.LftSet.filterLe Γ.toLftCtx μ Α).image (Option.map σ),
        β ∈ BC.LftSet.filterLe Γ'.toLftCtx (μ.map σ) (Α.image (Option.map σ)) ∨
        BC.LftDead Γ'.toLftCtx β := by
    intro Γ σ _ Γ' hΓ' μ Α
    rw [hΓ']
    exact BC.LftSet.filterLe_image_subst σ
  refine ⟨@SubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε Α τ τ' _ => ε = .circ → ∀ (σ : BC.Lifetime → BC.Lifetime) [LftSubstCompat σ Γ.toLftCtx]
      (Γ' : LftCtx), Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx →
      SubtypeMixed D Δ Γ' (G.image σ) .circ (Α.image (Option.map σ)) (τ.substLifetimes σ)
        (τ'.substLifetimes σ))
    (motive_2 := fun Γ G ε p τ τ' _ => ε = .circ → ∀ (σ : BC.Lifetime → BC.Lifetime) [LftSubstCompat σ Γ.toLftCtx]
      (Γ' : LftCtx), Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx →
      SubtypeMixedV D Δ Γ' (G.image σ) .circ p (τ.substLifetimes σ) (τ'.substLifetimes σ))
    (motive_3 := fun Γ G ε Α inside τ _ => ε = .circ → ∀ (σ : BC.Lifetime → BC.Lifetime) [LftSubstCompat σ Γ.toLftCtx]
      (Γ' : LftCtx), Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx →
      ForgettableMixed D Δ Γ' (G.image σ) .circ (Α.image (Option.map σ)) inside
        (τ.substLifetimes σ))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse,
    @ForgettableMixed.rec D Δ
    (motive_1 := fun Γ G ε Α τ τ' _ => ε = .circ → ∀ (σ : BC.Lifetime → BC.Lifetime) [LftSubstCompat σ Γ.toLftCtx]
      (Γ' : LftCtx), Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx →
      SubtypeMixed D Δ Γ' (G.image σ) .circ (Α.image (Option.map σ)) (τ.substLifetimes σ)
        (τ'.substLifetimes σ))
    (motive_2 := fun Γ G ε p τ τ' _ => ε = .circ → ∀ (σ : BC.Lifetime → BC.Lifetime) [LftSubstCompat σ Γ.toLftCtx]
      (Γ' : LftCtx), Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx →
      SubtypeMixedV D Δ Γ' (G.image σ) .circ p (τ.substLifetimes σ) (τ'.substLifetimes σ))
    (motive_3 := fun Γ G ε Α inside τ _ => ε = .circ → ∀ (σ : BC.Lifetime → BC.Lifetime) [LftSubstCompat σ Γ.toLftCtx]
      (Γ' : LftCtx), Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx →
      ForgettableMixed D Δ Γ' (G.image σ) .circ (Α.image (Option.map σ)) inside
        (τ.substLifetimes σ))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse⟩
  case refl => pn_circ_intros; rename_i heq _ _ _ _; subst heq; exact .refl rfl
  case transRule =>
    pn_circ_intros; rename_i ih₀ ih₁ σ _ Γ' hΓ'
    exact .transRule (ih₀ σ Γ' hΓ') (ih₁ σ Γ' hΓ')
  case literalValue =>
    pn_circ_intros; rename_i hs ht σ _ Γ' hΓ'
    subst hs; subst ht
    simpa [BC.Value.substLifetimes, BC.Literal.Val.toType] using
      (SubtypeMixed.literalValue (D := D) (Δ := Δ) (Γ := Γ') (G := _) (Α := _) rfl rfl)
  case mutBorrow =>
    pn_circ_intros; rename_i Γ _ _ _ _ α _ _ _ _ _ he0 he1 hle _ _ ihp ihc σ _ Γ' hΓ'
    subst he0 he1
    have ihp := ihp σ Γ' hΓ'
    simp only [Finset.image_empty] at ihp
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutBorrow rfl rfl (hΓ' ▸ BC.LftLe.substLifetimesTight σ hle) ihp
      ((ihc σ Γ' hΓ').change_alpha (hfilter σ hΓ' α _))
  case shrBorrow =>
    pn_circ_intros; rename_i he0 he1 hle hs σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrBorrow rfl rfl (hΓ' ▸ BC.LftLe.substLifetimesTight σ hle) (hs.substLifetimesTight σ hΓ')
  case mutLoan =>
    pn_circ_intros; rename_i he0 he1 hle _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoan rfl rfl (hΓ' ▸ BC.LftLe.substLifetimesTight σ hle) (ih σ Γ' hΓ')
  case resBorrow =>
    pn_circ_intros; rename_i Γ _ _ _ _ _ _ β _ _ _ _ _ he0 he1 hα hβ _ _ ihp ihf σ _ Γ' hΓ'
    subst he0 he1
    have ihf := ihf σ Γ' hΓ'
    simp only [Finset.image_empty] at ihf
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resBorrow rfl rfl (hΓ' ▸ BC.LftLe.substLifetimesTight σ hα)
      (hΓ' ▸ BC.LftLe.substLifetimesTight σ hβ)
      ((ihp σ Γ' hΓ').change_alpha (hfilter σ hΓ' β _)) ihf
  case resBorrowActivate =>
    pn_circ_intros; rename_i he0 he1 hd σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resBorrowActivate rfl rfl (hΓ' ▸ BC.LftDead.substLifetimesTight σ hd)
  case resBorrowRight =>
    pn_circ_intros; rename_i he0 he1 σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resBorrowRight rfl rfl
  case resLoan =>
    pn_circ_intros; rename_i Γ _ _ _ _ α _ _ _ _ _ _ _ _ _ he0 he1 hα hβ _ _ _ ihp ihc ihf σ _ Γ' hΓ'
    subst he0 he1
    have ihp := ihp σ Γ' hΓ'
    simp only [Finset.image_empty] at ihp
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resLoan rfl rfl (hΓ' ▸ BC.LftLe.substLifetimesTight σ hα)
      (hΓ' ▸ BC.LftLe.substLifetimesTight σ hβ) ihp
      ((ihc σ Γ' hΓ').change_alpha (hfilter σ hΓ' α _)) (ihf σ Γ' hΓ')
  case resLoanActivate =>
    pn_circ_intros; rename_i he0 he1 hd hcf _ hfg σ _ Γ' hΓ'
    subst he0 he1
    have hfg := hfg σ Γ' hΓ'
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind, Finset.image_empty] at hfg ⊢
    exact .resLoanActivate rfl rfl (hΓ' ▸ BC.LftDead.substLifetimesTight σ hd)
      (BC.Compat.substLifetimes σ hcf) hfg
  case resLoanDeadRight =>
    pn_circ_intros; rename_i he0 he1 hd hpc hcf σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resLoanDeadRight rfl rfl (hΓ' ▸ BC.LftDead.substLifetimesTight σ hd)
      (BC.Compat.substLifetimes σ hpc) (BC.Compat.substLifetimes σ hcf)
  case shrLoan =>
    pn_circ_intros; rename_i he0 he1 hle _ ih σ _ Γ' hΓ'
    subst he0 he1
    have ih := ih σ Γ' hΓ'
    simp only [Finset.image_insert] at ih
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoan rfl rfl (hΓ' ▸ BC.LftLe.substLifetimesTight σ hle) ih
  case shrLoanSubsumed =>
    pn_circ_intros; rename_i he0 he1 hmem hle _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoanSubsumed rfl rfl (Finset.mem_image_of_mem (Option.map σ) hmem)
      (hΓ' ▸ BC.LftLe.substLifetimesTight σ hle) (ih σ Γ' hΓ')
  case box =>
    pn_circ_intros; rename_i he0 he1 _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    exact .box rfl rfl (ih σ Γ' hΓ')
  case bot =>
    pn_circ_intros; rename_i he0 he1 _ hc hfg σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    exact .bot rfl rfl (hfg σ Γ' hΓ') (BC.Compat.substLifetimes σ hc)
  case mutLoanDeadLeft =>
    pn_circ_intros; rename_i he0 he1 hd _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoanDeadLeft rfl rfl (hΓ' ▸ BC.LftDead.substLifetimesTight σ hd) (ih σ Γ' hΓ')
  case shrLoanDeadLeft =>
    pn_circ_intros; rename_i he0 he1 hd _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoanDeadLeft rfl rfl (hΓ' ▸ BC.LftDead.substLifetimesTight σ hd) (ih σ Γ' hΓ')
  case mutLoanRight =>
    pn_circ_intros; rename_i Γ _ _ _ _ α _ _ he0 he1 _ _ ih hfg σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    refine .mutLoanRight rfl rfl (ih σ (Γ'.kill (α.map σ)) ?_) (hfg σ Γ' hΓ')
    change (Γ'.toLftCtx).kill (α.map σ) = BC.LftCtx.substLifetimesTight σ (Γ.toLftCtx.kill α)
    rw [hΓ', BC.LftCtx.substLifetimesTight_kill σ]
  case mutLoanSame =>
    pn_circ_intros; rename_i he0 he1 _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoanSame rfl rfl (ih σ Γ' hΓ')
  case shrLoanRight =>
    pn_circ_intros; rename_i he0 he1 _ ih σ _ Γ' hΓ'
    subst he0 he1
    have ih := ih σ Γ' hΓ'
    simp only [Finset.image_insert] at ih
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoanRight rfl rfl ih
  case tuple =>
    pn_circ_intros; rename_i he0 he1 hlen _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    exact .tuple rfl rfl (by simpa) (fun i hi => by
      have hcomponent := ih i (by simpa using hi) σ Γ' hΓ'
      simpa only [List.getElem_map] using hcomponent)
  case adt =>
    pn_circ_intros; rename_i he0 he1 hd hlenα hlenτ hlfts _ _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .adt rfl rfl hd (by simpa) (by simpa) (fun i hi => ?_) (fun j hj => ?_)
      (fun _ _ h => absurd rfl h)
    · have hlft := hlfts i (by simpa using hi)
      simpa only [List.getElem_map, hΓ'] using BC.LftComp.substLifetimesTight σ hlft
    · have harg := ih j (by simpa using hj) σ Γ' hΓ'
      simpa only [List.getElem_map] using harg
  case cons =>
    pn_circ_intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihυ σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_)
      (by simpa) (fun k hk => ?_)
    · simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
    · have hfield := ihυ k (by simpa using hk) σ Γ' hΓ'
      simpa only [List.getElem_map] using hfield
  case consAdt =>
    pn_circ_intros; rename_i he0 he1 hd hα hlenτ hargs hn hfields hlenυ _ ihυ σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .consAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ) ?_ hn
      (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
      (by simpa) (fun k hk => ?_)
    · intro j hj
      simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
    · have hfield := ihυ k (by simpa using hk) σ Γ' hΓ'
      simpa only [List.getElem_map] using hfield
  case adtStruct =>
    pn_circ_intros; rename_i he0 he1 hd hα hone hlenτ hargs hfields hlenυ _ ihυ σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .adtStruct rfl rfl hd (by simpa using hα) hone (by simpa using hlenτ) ?_
      (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
      (by simpa) (fun k hk => ?_)
    · intro j hj
      simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
    · have hfield := ihυ k (by simpa using hk) σ Γ' hΓ'
      simpa only [List.getElem_map] using hfield
  case fnPtr =>
    pn_circ_intros; rename_i Γ G _ _ _ _ _ _ _ _ _ _ he0 he1 hfn σ _ Γ' hΓ'
    subst he0 he1
    have : LftSubstCompat σ (Γ.toLftCtx.killSet G) := LftSubstCompat.killSet inferInstance G
    have hle : BC.Ctx.Le (BC.LftCtx.substLifetimesTight σ (Γ.toLftCtx.killSet G))
        (Γ'.toLftCtx.killSet (G.image σ)) := by
      rw [hΓ']
      exact BC.LftCtx.substLifetimesTight_killSet_le σ Γ.toLftCtx G
    have hK := ((BC.substLifetimesBlock (D := D) (Δ := Δ)).2 hfn (σ := σ)).mono hle
    simp only [BC.Value.substLifetimes] at hK ⊢
    exact .fnPtr rfl rfl rfl hK
  case fnPtrPos => pn_circ_absurd
  case fnPtrLink => pn_circ_absurd
  case fnPtrNegKill => pn_circ_absurd
  case fnPtrNegLocal => pn_circ_absurd
  case symbolicElim =>
    pn_circ_intros; rename_i hs ht σ _ Γ' hΓ'
    subst hs ht
    simp only [BC.Value.substLifetimes]
    exact .symbolicElim rfl rfl
  case symbolicSubtype =>
    pn_circ_intros; rename_i hs ht _ ih σ _ Γ' hΓ'
    subst hs ht
    have ih := ih σ Γ' hΓ'
    simp only [BC.Value.substLifetimes] at ih ⊢
    exact .symbolicSubtype rfl rfl ih
  case ifThenElse =>
    pn_circ_intros; rename_i hs ht _ _ ih₀ ih₁ σ _ Γ' hΓ'
    subst hs ht
    simp only [BC.Value.substLifetimes]
    exact .ifThenElse rfl rfl (ih₀ σ Γ' hΓ') (ih₁ σ Γ' hΓ')
  case covariant =>
    pn_circ_intros; rename_i _ ih σ _ Γ' hΓ'
    have ih := ih σ Γ' hΓ'
    simp only [Finset.image_empty] at ih
    exact .covariant ih
  case contravariant =>
    pn_circ_intros; rename_i _ ih σ _ Γ' hΓ'
    have ih := ih σ Γ' hΓ'
    simp only [Finset.image_empty] at ih
    exact .contravariant ih
  case invariant =>
    pn_circ_intros; rename_i _ _ ih ih' σ _ Γ' hΓ'
    have ih := ih σ Γ' hΓ'
    have ih' := ih' σ Γ' hΓ'
    simp only [Finset.image_empty] at ih ih'
    exact .invariant ih ih'
  case fVar =>
    pn_circ_intros; rename_i hτ hc σ _ Γ' hΓ'
    subst hτ
    simp only [BC.Value.substLifetimes]
    exact .var rfl hc
  case fBox =>
    pn_circ_intros; rename_i hτ _ ih σ _ Γ' hΓ'
    subst hτ
    simp only [BC.Value.substLifetimes]
    exact .box rfl (ih σ Γ' hΓ')
  case fLit =>
    pn_circ_intros; rename_i hτ σ _ Γ' hΓ'
    subst hτ
    simp only [BC.Value.substLifetimes]
    exact .lit rfl
  case fShrBorrow =>
    pn_circ_intros; rename_i hτ σ _ Γ' hΓ'
    subst hτ
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrBorrow rfl
  case fBot =>
    pn_circ_intros; rename_i hτ σ _ Γ' hΓ'
    subst hτ
    simp only [BC.Value.substLifetimes]
    exact .bot rfl
  case fFnPtr =>
    pn_circ_intros; rename_i hτ σ _ Γ' hΓ'
    subst hτ
    rw [BC.Value.substLifetimes_fnPtr]
    exact .fnPtr rfl
  case fTuple =>
    pn_circ_intros; rename_i hτ _ ih σ _ Γ' hΓ'
    subst hτ
    simp only [BC.Value.substLifetimes]
    exact .tuple rfl (fun i hi => by
      have hcomponent := ih i (by simpa using hi) σ Γ' hΓ'
      simpa only [List.getElem_map] using hcomponent)
  case fMutLoan =>
    pn_circ_intros; rename_i hτ _ hallow ih σ _ Γ' hΓ'
    subst hτ
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoan rfl (ih σ Γ' hΓ')
      (hallow.imp_right fun hd => hΓ' ▸ BC.LftDead.substLifetimesTight σ hd)
  case fShrLoan =>
    pn_circ_intros; rename_i hτ _ hallow ih σ _ Γ' hΓ'
    subst hτ
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    refine .shrLoan rfl (ih σ Γ' hΓ') ?_
    rcases hallow with hin | hdead | ⟨γ, hγ, hle⟩
    · exact Or.inl hin
    · exact Or.inr (Or.inl (hΓ' ▸ BC.LftDead.substLifetimesTight σ hdead))
    · exact Or.inr (Or.inr ⟨γ.map σ, Finset.mem_image_of_mem (Option.map σ) hγ,
        hΓ' ▸ BC.LftLe.substLifetimesTight σ hle⟩)
  case fMutBorrow =>
    pn_circ_intros; rename_i Γ _ _ _ _ β _ _ hτ _ _ ihsub ihinner σ _ Γ' hΓ'
    subst hτ
    have ihsub := ihsub σ (Γ'.kill (β.map σ)) (by
      change (Γ'.toLftCtx).kill (β.map σ) = BC.LftCtx.substLifetimesTight σ (Γ.toLftCtx.kill β)
      rw [hΓ', BC.LftCtx.substLifetimesTight_kill σ])
    have ihinner := ihinner σ Γ' hΓ'
    simp only [Finset.image_empty] at ihsub ihinner
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutBorrow rfl ihsub ihinner
  case fResBorrow =>
    pn_circ_intros; rename_i hτ _ ih σ _ Γ' hΓ'
    subst hτ
    have ih := ih σ Γ' hΓ'
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind] at ih ⊢
    exact .resBorrow rfl ih
  case fResLoan =>
    pn_circ_intros; rename_i hτ _ _ ihc ihf σ _ Γ' hΓ'
    subst hτ
    have ihc := ihc σ Γ' hΓ'
    have ihf := ihf σ Γ' hΓ'
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind] at ihc ihf ⊢
    exact .resLoan rfl ihc ihf
  case fAdt =>
    pn_circ_intros; rename_i hτ hd hlenα hlenτ hlft _ _ ih σ _ Γ' hΓ'
    subst hτ
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
      (by simpa only [List.length_map] using hlenτ)
      (hΓ' ▸ BC.AdtLftForgettable.substLifetimes σ hlft) (fun j hj hC => ?_)
      (fun _ _ h => absurd rfl h)
    have harg := ih j (by simpa using hj) hC σ Γ' hΓ'
    simp only [Finset.image_empty] at harg
    simpa only [List.getElem_map] using harg
  case fCons =>
    pn_circ_intros; rename_i hτ hd hlenτ hn hlenυ _ ih σ _ Γ' hΓ'
    subst hτ
    simp only [BC.Value.substLifetimes]
    refine .cons rfl hd (by simpa only [List.length_map] using hlenτ) hn
      (by simpa only [List.length_map] using hlenυ) (fun k hk => ?_)
    have hfield := ih k (by simpa using hk) σ Γ' hΓ'
    simpa only [List.getElem_map] using hfield
  case fStruct =>
    pn_circ_intros; rename_i hτ hd hlenα hlenτ hone hτf _ ih σ _ Γ' hΓ'
    subst hτ
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .struct rfl hd (by simpa only [List.length_map] using hlenα)
      (by simpa only [List.length_map] using hlenτ) hone
      (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hτf) (fun k hk => ?_)
    have hfield := ih k (by simpa using hk) σ Γ' hΓ'
    simpa only [List.getElem_map] using hfield
  case fSymbolic =>
    pn_circ_intros; rename_i hτ σ _ Γ' hΓ'
    subst hτ
    simp only [BC.Value.substLifetimes]
    exact .symbolic rfl
  case fIfThenElse =>
    pn_circ_intros; rename_i hτ _ _ ih₀ ih₁ σ _ Γ' hΓ'
    subst hτ
    simp only [BC.Value.substLifetimes]
    exact .ifThenElse rfl (ih₀ σ Γ' hΓ') (ih₁ σ Γ' hΓ')

/-- **Renaming `⊢_G ≤`** along a permutation (the enclosing shared-loan set is renamed
    too). -/
private theorem SubtypeMixed.substLifetimesTight {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G .circ Α τ τ')
    (σ : BC.Lifetime → BC.Lifetime) [LftSubstCompat σ Γ.toLftCtx] {Γ' : LftCtx}
    (hΓ' : Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx) :
    SubtypeMixed D Δ Γ' (G.image σ) .circ (Α.image (Option.map σ)) (τ.substLifetimes σ)
      (τ'.substLifetimes σ) :=
  substTightBlock.1 h rfl σ Γ' hΓ'

/-- **Renaming `⊢_G^inside ≤ ⊥`** along a permutation. -/
private theorem ForgettableMixed.substLifetimesTight {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G .circ Α inside τ)
    (σ : BC.Lifetime → BC.Lifetime) [LftSubstCompat σ Γ.toLftCtx] {Γ' : LftCtx}
    (hΓ' : Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx) :
    ForgettableMixed D Δ Γ' (G.image σ) .circ (Α.image (Option.map σ)) inside
      (τ.substLifetimes σ) :=
  substTightBlock.2 h rfl σ Γ' hΓ'


/-- **Renaming `⊢_G^ε ≤&`** along a compatible renaming, at every polarity (the protection
    context of `+Γ_b`, `±Γ_b` and `−Γ_b` is renamed too). -/
private theorem SharedSubtypeMixed.substLifetimesTight_pol {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {τ τ' : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε τ τ')
    (σ : BC.Lifetime → BC.Lifetime) [LftSubstCompat σ Γ.toLftCtx] {Γ' : LftCtx} {ε' : Polarity}
    (hΓ' : Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx)
    (hε : Polarity.SubstRel σ ε ε') :
    SharedSubtypeMixed D Δ Γ' (G.image σ) ε' (τ.substLifetimes σ) (τ'.substLifetimes σ) := by
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε τ τ' _ => ∀ (σ : BC.Lifetime → BC.Lifetime) [LftSubstCompat σ Γ.toLftCtx]
      (Γ' : LftCtx) (ε' : Polarity), Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx →
      Polarity.SubstRel σ ε ε' →
      SharedSubtypeMixed D Δ Γ' (G.image σ) ε' (τ.substLifetimes σ) (τ'.substLifetimes σ))
    (motive_2 := fun Γ G ε p τ τ' _ => ∀ (σ : BC.Lifetime → BC.Lifetime) [LftSubstCompat σ Γ.toLftCtx]
      (Γ' : LftCtx) (ε' : Polarity), Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx →
      Polarity.SubstRel σ ε ε' →
      SharedSubtypeMixedV D Δ Γ' (G.image σ) ε' p (τ.substLifetimes σ) (τ'.substLifetimes σ))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ _ h σ inferInstance Γ' ε' hΓ' hε
  case refl => intros; rename_i heq _ _ _ _ _ _; subst heq; exact .refl rfl
  case transRule =>
    intros; rename_i ih₀ ih₁ σ _ Γ' ε' hΓ' hε
    exact .transRule (ih₀ σ Γ' ε' hΓ' hε) (ih₁ σ Γ' ε' hΓ' hε)
  case literalValue =>
    intros; rename_i hs ht σ _ Γ' ε' hΓ' hε
    subst hs; subst ht
    simpa [BC.Value.substLifetimes, BC.Literal.Val.toType] using
      (SharedSubtypeMixed.literalValue (D := D) (Δ := Δ) (Γ := Γ') (G := _) rfl rfl)
  case mutBorrow =>
    intros; rename_i he0 he1 hle _ _ ihp ihc σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutBorrow rfl rfl (hΓ' ▸ BC.LftLe.substLifetimesTight σ hle) (ihp σ Γ' ε' hΓ' hε) (ihc σ Γ' ε' hΓ' hε)
  case shrBorrow =>
    intros; rename_i he0 he1 hle _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrBorrow rfl rfl (hΓ' ▸ BC.LftLe.substLifetimesTight σ hle) (ih σ Γ' ε' hΓ' hε)
  case mutLoan =>
    intros; rename_i he0 he1 hle _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoan rfl rfl (hΓ' ▸ BC.LftLe.substLifetimesTight σ hle) (ih σ Γ' ε' hΓ' hε)
  case shrLoan =>
    intros; rename_i he0 he1 _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoan rfl rfl (ih σ Γ' ε' hΓ' hε)
  case resBorrow =>
    intros; rename_i he0 he1 hα hβ _ _ ihp ihf σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resBorrow rfl rfl (hΓ' ▸ BC.LftLe.substLifetimesTight σ hα)
      (hΓ' ▸ BC.LftLe.substLifetimesTight σ hβ) (ihp σ Γ' ε' hΓ' hε) (ihf σ Γ' ε' hΓ' hε)
  case resBorrowActivate =>
    intros; rename_i he0 he1 hd σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resBorrowActivate rfl rfl (hΓ' ▸ BC.LftDead.substLifetimesTight σ hd)
  case resBorrowRight =>
    intros; rename_i he0 he1 σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resBorrowRight rfl rfl
  case resLoan =>
    intros; rename_i he0 he1 hα hβ hp _ _ ihc ihf σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resLoan rfl rfl (hΓ' ▸ BC.LftLe.substLifetimesTight σ hα)
      (hΓ' ▸ BC.LftLe.substLifetimesTight σ hβ) (BC.Compat.substLifetimes σ hp)
      (ihc σ Γ' ε' hΓ' hε) (ihf σ Γ' ε' hΓ' hε)
  case resLoanActivate =>
    intros; rename_i he0 he1 hd hpc hcf σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resLoanActivate rfl rfl (hΓ' ▸ BC.LftDead.substLifetimesTight σ hd)
      (BC.Compat.substLifetimes σ hpc) (BC.Compat.substLifetimes σ hcf)
  case resLoanDeadRight =>
    intros; rename_i he0 he1 hd hpc hcf σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resLoanDeadRight rfl rfl (hΓ' ▸ BC.LftDead.substLifetimesTight σ hd)
      (BC.Compat.substLifetimes σ hpc) (BC.Compat.substLifetimes σ hcf)
  case box =>
    intros; rename_i he0 he1 _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    exact .box rfl rfl (ih σ Γ' ε' hΓ' hε)
  case bot =>
    intros; rename_i he0 he1 hc σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    exact .bot rfl rfl (BC.Compat.substLifetimes σ hc)
  case mutLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoanDeadLeft rfl rfl (hΓ' ▸ BC.LftDead.substLifetimesTight σ hd) (ih σ Γ' ε' hΓ' hε)
  case shrLoanLeft =>
    intros; rename_i he0 he1 _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoanLeft rfl rfl (ih σ Γ' ε' hΓ' hε)
  case mutLoanRight =>
    intros; rename_i Γ G _ _ _ α _ _ he0 he1 _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    refine .mutLoanRight rfl rfl (ih σ (Γ'.kill (α.map σ)) ε' ?_ hε)
    change (Γ'.toLftCtx).kill (α.map σ) = BC.LftCtx.substLifetimesTight σ (Γ.toLftCtx.kill α)
    rw [hΓ', BC.LftCtx.substLifetimesTight_kill σ]
  case shrLoanRight =>
    intros; rename_i he0 he1 _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoanRight rfl rfl (ih σ Γ' ε' hΓ' hε)
  case tuple =>
    intros; rename_i he0 he1 hlen _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    exact .tuple rfl rfl (by simpa) (fun i hi => by
      have hcomponent := ih i (by simpa using hi) σ Γ' ε' hΓ' hε
      simpa only [List.getElem_map] using hcomponent)
  case adt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hlfts _ hbc ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .adt rfl rfl hd (by simpa) (by simpa) (fun i hi => ?_) (fun j hj => ?_)
      (fun j hj hne hg => ?_)
    · have hlft := hlfts i (by simpa using hi)
      simpa only [List.getElem_map, hΓ'] using BC.LftComp.substLifetimesTight σ hlft
    · have harg := ih j (by simpa using hj) σ Γ' ε' hΓ' hε
      simpa only [List.getElem_map] using harg
    · have harg := (hbc j (by simpa using hj) (fun h => hne (by subst h; exact hε)) hg).map
        (f := fun τ => τ.substLifetimes σ) (fun hxy => by
          simpa using (BC.substLifetimesBlock (D := D) (Δ := Δ)).1 hxy (σ := σ))
      rw [hΓ']; simpa only [List.getElem_map] using harg
  case cons =>
    intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihυ σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_)
      (by simpa) (fun k hk => ?_)
    · simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
    · have hfield := ihυ k (by simpa using hk) σ Γ' ε' hΓ' hε
      simpa only [List.getElem_map] using hfield
  case consAdt =>
    intros; rename_i he0 he1 hd hα hlenτ hargs hn hfields hlenυ _ ihυ σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .consAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ) ?_ hn
      (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
      (by simpa) (fun k hk => ?_)
    · intro j hj
      simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
    · have hfield := ihυ k (by simpa using hk) σ Γ' ε' hΓ' hε
      simpa only [List.getElem_map] using hfield
  case adtStruct =>
    intros; rename_i he0 he1 hd hα hone hlenτ hargs hfields hlenυ _ ihυ σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .adtStruct rfl rfl hd (by simpa using hα) hone (by simpa using hlenτ) ?_
      (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
      (by simpa) (fun k hk => ?_)
    · intro j hj
      simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
    · have hfield := ihυ k (by simpa using hk) σ Γ' ε' hΓ' hε
      simpa only [List.getElem_map] using hfield
  case fnPtr =>
    intros; rename_i Γ G _ _ _ _ _ _ _ _ _ _ hεc he0 he1 hfn σ _ Γ' ε' hΓ' hε
    subst hεc he0 he1
    have : LftSubstCompat σ (Γ.toLftCtx.killSet G) := LftSubstCompat.killSet inferInstance G
    have hle : BC.Ctx.Le (BC.LftCtx.substLifetimesTight σ (Γ.toLftCtx.killSet G))
        (Γ'.toLftCtx.killSet (G.image σ)) := by
      rw [hΓ']
      exact BC.LftCtx.substLifetimesTight_killSet_le σ Γ.toLftCtx G
    have hK := ((BC.substLifetimesBlock (D := D) (Δ := Δ)).1 hfn (σ := σ)).mono hle
    simp only [BC.Value.substLifetimes] at hK ⊢
    exact .fnPtr hε rfl rfl hK
  case fnPtrPos =>
    intros; rename_i Γ Γ₁ Γ_b G ε _ _ n C C' τs τs' τ τ' βs hεm hv₀ hv₁ hlen hfr hC' hΓ₁ hC hsat _ _
      ihargs ihret σ _ Γn εn hΓn hεn
    subst hv₀ hv₁ hΓ₁
    obtain ⟨Γ_bn, hb, hεn', hbn, hanc⟩ : ∃ (Γ_bn : LftCtx) (hb : LftSubstCompat σ Γ_b.toLftCtx),
        εn ∈ ({.pos Γ_bn, .pm Γ_bn} : Set Polarity) ∧
        Γ_bn.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ_b.toLftCtx (hc := hb) ∧
        ∀ g r, r ∈ Γ_b.frozen → (g, r) ∈ Γ_b.anchors → (σ g, σ r) ∈ Γ_bn.anchors := by
      have hεm' : ε = .pos Γ_b ∨ ε = .pm Γ_b := by simpa using hεm
      rcases hεm' with rfl | rfl
      · obtain ⟨Γ_bn, hb, rfl, hbn, hanc⟩ := hεn
        exact ⟨Γ_bn, hb, by simp, hbn, hanc⟩
      · obtain ⟨Γ_bn, hb, rfl, hbn, hanc⟩ := hεn
        exact ⟨Γ_bn, hb, by simp, hbn, hanc⟩
    obtain ⟨σ', hfr', hag, hagb, hGimg, ⟨hb', hbn'⟩, hc', hΓnew⟩ :=
      LftSubstCompat.fnPtrPos_tight (G := G) hb hΓn hbn hfr
    have hv : (BC.Value.fnPtr n C τs τ).substLifetimes σ =
        (BC.Value.fnPtr n C τs τ).substLifetimes σ' :=
      BC.Value.substLifetimes_congr _ fun x hx => (hag x (Finset.mem_union_left _ hx)).symm
    have hv' : (BC.Value.fnPtr n C' τs' τ').substLifetimes σ =
        (BC.Value.fnPtr n C' τs' τ').substLifetimes σ' :=
      BC.Value.substLifetimes_congr _ fun x hx => (hag x (Finset.mem_union_right _ hx)).symm
    rw [hv, hv', ← hGimg]
    rw [BC.Value.substLifetimes_fnPtr, BC.Value.substLifetimes_fnPtr] at hfr' ⊢
    refine .fnPtrPos hεn' rfl rfl (by simpa only [List.length_map] using hlen) hfr' ?_ rfl ?_ ?_
      ?_ ?_
    · rw [← BC.LftVarConstraint.substLifetimes_openBody,
        BC.LftVarConstraint.closed_substLifetimes_iff]
      exact hC'
    · rw [← BC.LftVarConstraint.substLifetimes_openBody,
        BC.LftVarConstraint.closed_substLifetimes_iff]
      exact hC
    · intro c hc
      rw [← BC.LftVarConstraint.substLifetimes_openFree] at hc
      obtain ⟨c₀, hc₀, rfl⟩ := BC.LftOptConstraint.mem_substLifetimes.mp hc
      rw [hΓnew]
      exact BC.LftLe.substLifetimesTight σ' (hsat c₀ hc₀)
    · intro k hk
      have hk' : k < τs.length := by simpa only [List.length_map] using hk
      have ih := ihargs k hk' σ' _ (.neg Γ_bn) hΓnew ⟨Γ_bn, hb', rfl, hbn', fun g r hr ha => by
        have hg := Γ_b.frozenLive (Γ_b.anchorsFrozen _ ha).1
        rw [hagb r (by simp [BC.LftCtx.lifetimes, hr]), hagb g (by simp [BC.LftCtx.lifetimes, hg])]
        exact hanc g r hr ha⟩
      rw [BC.Value.substLifetimes_openBody, BC.Value.substLifetimes_openBody] at ih
      simpa only [List.getElem_map] using ih
    · have ih := ihret σ' _ (.pos Γ_bn) hΓnew ⟨Γ_bn, hb', rfl, hbn', fun g r hr ha => by
        have hg := Γ_b.frozenLive (Γ_b.anchorsFrozen _ ha).1
        rw [hagb r (by simp [BC.LftCtx.lifetimes, hr]), hagb g (by simp [BC.LftCtx.lifetimes, hg])]
        exact hanc g r hr ha⟩
      rw [BC.Value.substLifetimes_openBody, BC.Value.substLifetimes_openBody] at ih
      exact ih
  case fnPtrLink =>
    intros; rename_i he0 he1 _ ih σ _ Γn εn hΓn hεn
    obtain ⟨Γ_bn, hb, rfl, hbn, hanc⟩ := hεn
    exact .fnPtrLink (by rw [he0, BC.Value.substLifetimes_fnPtr])
      (by rw [he1, BC.Value.substLifetimes_fnPtr])
      (ih σ Γn (.neg Γ_bn) hΓn ⟨Γ_bn, hb, rfl, hbn, hanc⟩)
  case fnPtrNegKill =>
    intros; rename_i Γ Γ_b G G₀ _ _ _ _ _ _ _ _ _ he0 he1 hG₀ hfn hpure hprot σ _ Γn εn hΓn hεn
    obtain ⟨Γ_bn, hb, rfl, hbn, hanc⟩ := hεn
    have : LftSubstCompat σ (Γ.toLftCtx.killSet G₀) := LftSubstCompat.killSet inferInstance G₀
    have hle : BC.Ctx.Le (BC.LftCtx.substLifetimesTight σ (Γ.toLftCtx.killSet G₀))
        (Γn.toLftCtx.killSet (G₀.image σ)) := by
      rw [hΓn]
      exact BC.LftCtx.substLifetimesTight_killSet_le σ Γ.toLftCtx G₀
    have hK := ((BC.substLifetimesBlock (D := D) (Δ := Δ)).1 hfn (σ := σ)).mono hle
    exact .fnPtrNegKill (by rw [he0, BC.Value.substLifetimes_fnPtr])
      (by rw [he1, BC.Value.substLifetimes_fnPtr]) (Finset.image_subset_image hG₀) hK
      (hpure.substLifetimes σ)
      (Protected.substLifetimesTight σ (hb := hb) hbn hanc hΓn hprot)
  case fnPtrNegLocal =>
    intros; rename_i he0 he1 hfn σ _ Γn εn hΓn hεn
    obtain ⟨Γ_bn, hb, rfl, hbn, hanc⟩ := hεn
    have hK := (BC.substLifetimesBlock (D := D) (Δ := Δ)).1 hfn (σ := σ)
    rw [← hΓn] at hK
    exact .fnPtrNegLocal (by rw [he0, BC.Value.substLifetimes_fnPtr])
      (by rw [he1, BC.Value.substLifetimes_fnPtr]) hK
  case symbolicElim =>
    intros; rename_i hs ht σ _ Γ' ε' hΓ' hε
    subst hs ht
    simp only [BC.Value.substLifetimes]
    exact .symbolicElim rfl rfl
  case symbolicSubtype =>
    intros; rename_i hs ht _ ih σ _ Γ' ε' hΓ' hε
    subst hs ht
    have ih := ih σ Γ' ε' hΓ' hε
    simp only [BC.Value.substLifetimes] at ih ⊢
    exact .symbolicSubtype rfl rfl ih
  case ifThenElse =>
    intros; rename_i hs ht _ _ ih₀ ih₁ σ _ Γ' ε' hΓ' hε
    subst hs ht
    simp only [BC.Value.substLifetimes]
    exact .ifThenElse rfl rfl (ih₀ σ Γ' ε' hΓ' hε) (ih₁ σ Γ' ε' hΓ' hε)
  case covariant => intros; rename_i _ ih σ _ Γ' ε' hΓ' hε; exact .covariant (ih σ Γ' ε' hΓ' hε)
  case contravariant => intros; rename_i _ ih σ _ Γ' ε' hΓ' hε; exact .contravariant (ih σ Γ' ε' hΓ' hε)
  case invariant =>
    intros; rename_i _ _ ih ih' σ _ Γ' ε' hΓ' hε
    exact .invariant (ih σ Γ' ε' hΓ' hε) (ih' σ Γ' ε' hΓ' hε)

/-- Proven together: renaming mixed subtyping and mixed forgettability along a compatible
    renaming, at every polarity (spec § 6 PS-8). -/
private theorem substTightPolBlock {D : BC.DeclCtx} {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {τ τ' : BC.Value},
      SubtypeMixed D Δ Γ G ε Α τ τ' →
      ∀ (σ : BC.Lifetime → BC.Lifetime) [LftSubstCompat σ Γ.toLftCtx] (Γ' : LftCtx) (ε' : Polarity),
        Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx → Polarity.SubstRel σ ε ε' →
        SubtypeMixed D Δ Γ' (G.image σ) ε' (Α.image (Option.map σ)) (τ.substLifetimes σ)
          (τ'.substLifetimes σ)) ∧
    (∀ {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value},
      ForgettableMixed D Δ Γ G ε Α inside τ →
      ∀ (σ : BC.Lifetime → BC.Lifetime) [LftSubstCompat σ Γ.toLftCtx] (Γ' : LftCtx) (ε' : Polarity),
        Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx → Polarity.SubstRel σ ε ε' →
        ForgettableMixed D Δ Γ' (G.image σ) ε' (Α.image (Option.map σ)) inside
          (τ.substLifetimes σ)) := by
  have hfilter : ∀ {Γ : LftCtx} (σ : BC.Lifetime → BC.Lifetime) [LftSubstCompat σ Γ.toLftCtx]
      {Γ' : LftCtx}, Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx →
      ∀ (μ : Option BC.Lifetime) (Α : BC.LftSet),
      ∀ β ∈ (BC.LftSet.filterLe Γ.toLftCtx μ Α).image (Option.map σ),
        β ∈ BC.LftSet.filterLe Γ'.toLftCtx (μ.map σ) (Α.image (Option.map σ)) ∨
        BC.LftDead Γ'.toLftCtx β := by
    intro Γ σ _ Γ' hΓ' μ Α
    rw [hΓ']
    exact BC.LftSet.filterLe_image_subst σ
  refine ⟨@SubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε Α τ τ' _ => ∀ (σ : BC.Lifetime → BC.Lifetime) [LftSubstCompat σ Γ.toLftCtx]
      (Γ' : LftCtx) (ε' : Polarity), Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx →
      Polarity.SubstRel σ ε ε' →
      SubtypeMixed D Δ Γ' (G.image σ) ε' (Α.image (Option.map σ)) (τ.substLifetimes σ)
        (τ'.substLifetimes σ))
    (motive_2 := fun Γ G ε p τ τ' _ => ∀ (σ : BC.Lifetime → BC.Lifetime) [LftSubstCompat σ Γ.toLftCtx]
      (Γ' : LftCtx) (ε' : Polarity), Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx →
      Polarity.SubstRel σ ε ε' →
      SubtypeMixedV D Δ Γ' (G.image σ) ε' p (τ.substLifetimes σ) (τ'.substLifetimes σ))
    (motive_3 := fun Γ G ε Α inside τ _ => ∀ (σ : BC.Lifetime → BC.Lifetime) [LftSubstCompat σ Γ.toLftCtx]
      (Γ' : LftCtx) (ε' : Polarity), Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx →
      Polarity.SubstRel σ ε ε' →
      ForgettableMixed D Δ Γ' (G.image σ) ε' (Α.image (Option.map σ)) inside
        (τ.substLifetimes σ))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse,
    @ForgettableMixed.rec D Δ
    (motive_1 := fun Γ G ε Α τ τ' _ => ∀ (σ : BC.Lifetime → BC.Lifetime) [LftSubstCompat σ Γ.toLftCtx]
      (Γ' : LftCtx) (ε' : Polarity), Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx →
      Polarity.SubstRel σ ε ε' →
      SubtypeMixed D Δ Γ' (G.image σ) ε' (Α.image (Option.map σ)) (τ.substLifetimes σ)
        (τ'.substLifetimes σ))
    (motive_2 := fun Γ G ε p τ τ' _ => ∀ (σ : BC.Lifetime → BC.Lifetime) [LftSubstCompat σ Γ.toLftCtx]
      (Γ' : LftCtx) (ε' : Polarity), Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx →
      Polarity.SubstRel σ ε ε' →
      SubtypeMixedV D Δ Γ' (G.image σ) ε' p (τ.substLifetimes σ) (τ'.substLifetimes σ))
    (motive_3 := fun Γ G ε Α inside τ _ => ∀ (σ : BC.Lifetime → BC.Lifetime) [LftSubstCompat σ Γ.toLftCtx]
      (Γ' : LftCtx) (ε' : Polarity), Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx →
      Polarity.SubstRel σ ε ε' →
      ForgettableMixed D Δ Γ' (G.image σ) ε' (Α.image (Option.map σ)) inside
        (τ.substLifetimes σ))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse⟩
  case refl => intros; rename_i heq _ _ _ _ _ _; subst heq; exact .refl rfl
  case transRule =>
    intros; rename_i ih₀ ih₁ σ _ Γ' ε' hΓ' hε
    exact .transRule (ih₀ σ Γ' ε' hΓ' hε) (ih₁ σ Γ' ε' hΓ' hε)
  case literalValue =>
    intros; rename_i hs ht σ _ Γ' ε' hΓ' hε
    subst hs; subst ht
    simpa [BC.Value.substLifetimes, BC.Literal.Val.toType] using
      (SubtypeMixed.literalValue (D := D) (Δ := Δ) (Γ := Γ') (G := _) (Α := _) rfl rfl)
  case mutBorrow =>
    intros; rename_i Γ _ _ _ _ _ α _ _ _ _ _ he0 he1 hle _ _ ihp ihc σ _ Γ' ε' hΓ' hε
    subst he0 he1
    have ihp := ihp σ Γ' ε' hΓ' hε
    simp only [Finset.image_empty] at ihp
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutBorrow rfl rfl (hΓ' ▸ BC.LftLe.substLifetimesTight σ hle) ihp
      ((ihc σ Γ' ε' hΓ' hε).change_alpha_pol (hfilter σ hΓ' α _))
  case shrBorrow =>
    intros; rename_i he0 he1 hle hs σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrBorrow rfl rfl (hΓ' ▸ BC.LftLe.substLifetimesTight σ hle) (hs.substLifetimesTight_pol σ hΓ' hε)
  case mutLoan =>
    intros; rename_i he0 he1 hle _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoan rfl rfl (hΓ' ▸ BC.LftLe.substLifetimesTight σ hle) (ih σ Γ' ε' hΓ' hε)
  case resBorrow =>
    intros; rename_i Γ _ _ _ _ _ _ _ β _ _ _ _ _ he0 he1 hα hβ _ _ ihp ihf σ _ Γ' ε' hΓ' hε
    subst he0 he1
    have ihf := ihf σ Γ' ε' hΓ' hε
    simp only [Finset.image_empty] at ihf
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resBorrow rfl rfl (hΓ' ▸ BC.LftLe.substLifetimesTight σ hα)
      (hΓ' ▸ BC.LftLe.substLifetimesTight σ hβ)
      ((ihp σ Γ' ε' hΓ' hε).change_alpha_pol (hfilter σ hΓ' β _)) ihf
  case resBorrowActivate =>
    intros; rename_i he0 he1 hd σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resBorrowActivate rfl rfl (hΓ' ▸ BC.LftDead.substLifetimesTight σ hd)
  case resBorrowRight =>
    intros; rename_i he0 he1 σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resBorrowRight rfl rfl
  case resLoan =>
    intros; rename_i Γ _ _ _ _ _ α _ _ _ _ _ _ _ _ _ he0 he1 hα hβ _ _ _ ihp ihc ihf σ _ Γ' ε' hΓ' hε
    subst he0 he1
    have ihp := ihp σ Γ' ε' hΓ' hε
    simp only [Finset.image_empty] at ihp
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resLoan rfl rfl (hΓ' ▸ BC.LftLe.substLifetimesTight σ hα)
      (hΓ' ▸ BC.LftLe.substLifetimesTight σ hβ) ihp
      ((ihc σ Γ' ε' hΓ' hε).change_alpha_pol (hfilter σ hΓ' α _)) (ihf σ Γ' ε' hΓ' hε)
  case resLoanActivate =>
    intros; rename_i he0 he1 hd hcf _ hfg σ _ Γ' ε' hΓ' hε
    subst he0 he1
    have hfg := hfg σ Γ' ε' hΓ' hε
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind, Finset.image_empty] at hfg ⊢
    exact .resLoanActivate rfl rfl (hΓ' ▸ BC.LftDead.substLifetimesTight σ hd)
      (BC.Compat.substLifetimes σ hcf) hfg
  case resLoanDeadRight =>
    intros; rename_i he0 he1 hd hpc hcf σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resLoanDeadRight rfl rfl (hΓ' ▸ BC.LftDead.substLifetimesTight σ hd)
      (BC.Compat.substLifetimes σ hpc) (BC.Compat.substLifetimes σ hcf)
  case shrLoan =>
    intros; rename_i he0 he1 hle _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    have ih := ih σ Γ' ε' hΓ' hε
    simp only [Finset.image_insert] at ih
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoan rfl rfl (hΓ' ▸ BC.LftLe.substLifetimesTight σ hle) ih
  case shrLoanSubsumed =>
    intros; rename_i he0 he1 hmem hle _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoanSubsumed rfl rfl (Finset.mem_image_of_mem (Option.map σ) hmem)
      (hΓ' ▸ BC.LftLe.substLifetimesTight σ hle) (ih σ Γ' ε' hΓ' hε)
  case box =>
    intros; rename_i he0 he1 _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    exact .box rfl rfl (ih σ Γ' ε' hΓ' hε)
  case bot =>
    intros; rename_i he0 he1 _ hc hfg σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    exact .bot rfl rfl (hfg σ Γ' ε' hΓ' hε) (BC.Compat.substLifetimes σ hc)
  case mutLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoanDeadLeft rfl rfl (hΓ' ▸ BC.LftDead.substLifetimesTight σ hd) (ih σ Γ' ε' hΓ' hε)
  case shrLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoanDeadLeft rfl rfl (hΓ' ▸ BC.LftDead.substLifetimesTight σ hd) (ih σ Γ' ε' hΓ' hε)
  case mutLoanRight =>
    intros; rename_i Γ _ _ _ _ _ α _ _ he0 he1 _ _ ih hfg σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    refine .mutLoanRight rfl rfl (ih σ (Γ'.kill (α.map σ)) ε' ?_ hε) (hfg σ Γ' ε' hΓ' hε)
    change (Γ'.toLftCtx).kill (α.map σ) = BC.LftCtx.substLifetimesTight σ (Γ.toLftCtx.kill α)
    rw [hΓ', BC.LftCtx.substLifetimesTight_kill σ]
  case mutLoanSame =>
    intros; rename_i he0 he1 _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoanSame rfl rfl (ih σ Γ' ε' hΓ' hε)
  case shrLoanRight =>
    intros; rename_i he0 he1 _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    have ih := ih σ Γ' ε' hΓ' hε
    simp only [Finset.image_insert] at ih
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoanRight rfl rfl ih
  case tuple =>
    intros; rename_i he0 he1 hlen _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    exact .tuple rfl rfl (by simpa) (fun i hi => by
      have hcomponent := ih i (by simpa using hi) σ Γ' ε' hΓ' hε
      simpa only [List.getElem_map] using hcomponent)
  case adt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hlfts _ hbc ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .adt rfl rfl hd (by simpa) (by simpa) (fun i hi => ?_) (fun j hj => ?_)
      (fun j hj hne hg => ?_)
    · have hlft := hlfts i (by simpa using hi)
      simpa only [List.getElem_map, hΓ'] using BC.LftComp.substLifetimesTight σ hlft
    · have harg := ih j (by simpa using hj) σ Γ' ε' hΓ' hε
      simpa only [List.getElem_map] using harg
    · have harg := (hbc j (by simpa using hj) (fun h => hne (by subst h; exact hε)) hg).map
        (f := fun τ => τ.substLifetimes σ) (fun hxy => by
          simpa using (BC.substLifetimesBlock (D := D) (Δ := Δ)).2 hxy (σ := σ))
      rw [hΓ']; simpa only [List.getElem_map] using harg
  case cons =>
    intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihυ σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_)
      (by simpa) (fun k hk => ?_)
    · simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
    · have hfield := ihυ k (by simpa using hk) σ Γ' ε' hΓ' hε
      simpa only [List.getElem_map] using hfield
  case consAdt =>
    intros; rename_i he0 he1 hd hα hlenτ hargs hn hfields hlenυ _ ihυ σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .consAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ) ?_ hn
      (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
      (by simpa) (fun k hk => ?_)
    · intro j hj
      simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
    · have hfield := ihυ k (by simpa using hk) σ Γ' ε' hΓ' hε
      simpa only [List.getElem_map] using hfield
  case adtStruct =>
    intros; rename_i he0 he1 hd hα hone hlenτ hargs hfields hlenυ _ ihυ σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .adtStruct rfl rfl hd (by simpa using hα) hone (by simpa using hlenτ) ?_
      (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
      (by simpa) (fun k hk => ?_)
    · intro j hj
      simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
    · have hfield := ihυ k (by simpa using hk) σ Γ' ε' hΓ' hε
      simpa only [List.getElem_map] using hfield
  case fnPtr =>
    intros; rename_i Γ G _ _ _ _ _ _ _ _ _ _ _ hεc he0 he1 hfn σ _ Γ' ε' hΓ' hε
    subst hεc he0 he1
    have : LftSubstCompat σ (Γ.toLftCtx.killSet G) := LftSubstCompat.killSet inferInstance G
    have hle : BC.Ctx.Le (BC.LftCtx.substLifetimesTight σ (Γ.toLftCtx.killSet G))
        (Γ'.toLftCtx.killSet (G.image σ)) := by
      rw [hΓ']
      exact BC.LftCtx.substLifetimesTight_killSet_le σ Γ.toLftCtx G
    have hK := ((BC.substLifetimesBlock (D := D) (Δ := Δ)).2 hfn (σ := σ)).mono hle
    simp only [BC.Value.substLifetimes] at hK ⊢
    exact .fnPtr hε rfl rfl hK
  case fnPtrPos =>
    intros; rename_i Γ Γ₁ Γ_b G ε _ _ _ n C C' τs τs' τ τ' βs hεm hv₀ hv₁ hlen hfr hC' hΓ₁ hC hsat _ _
      ihargs ihret σ _ Γn εn hΓn hεn
    subst hv₀ hv₁ hΓ₁
    obtain ⟨Γ_bn, hb, hεn', hbn, hanc⟩ : ∃ (Γ_bn : LftCtx) (hb : LftSubstCompat σ Γ_b.toLftCtx),
        εn ∈ ({.pos Γ_bn, .pm Γ_bn} : Set Polarity) ∧
        Γ_bn.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ_b.toLftCtx (hc := hb) ∧
        ∀ g r, r ∈ Γ_b.frozen → (g, r) ∈ Γ_b.anchors → (σ g, σ r) ∈ Γ_bn.anchors := by
      have hεm' : ε = .pos Γ_b ∨ ε = .pm Γ_b := by simpa using hεm
      rcases hεm' with rfl | rfl
      · obtain ⟨Γ_bn, hb, rfl, hbn, hanc⟩ := hεn
        exact ⟨Γ_bn, hb, by simp, hbn, hanc⟩
      · obtain ⟨Γ_bn, hb, rfl, hbn, hanc⟩ := hεn
        exact ⟨Γ_bn, hb, by simp, hbn, hanc⟩
    obtain ⟨σ', hfr', hag, hagb, hGimg, ⟨hb', hbn'⟩, hc', hΓnew⟩ :=
      LftSubstCompat.fnPtrPos_tight (G := G) hb hΓn hbn hfr
    have hv : (BC.Value.fnPtr n C τs τ).substLifetimes σ =
        (BC.Value.fnPtr n C τs τ).substLifetimes σ' :=
      BC.Value.substLifetimes_congr _ fun x hx => (hag x (Finset.mem_union_left _ hx)).symm
    have hv' : (BC.Value.fnPtr n C' τs' τ').substLifetimes σ =
        (BC.Value.fnPtr n C' τs' τ').substLifetimes σ' :=
      BC.Value.substLifetimes_congr _ fun x hx => (hag x (Finset.mem_union_right _ hx)).symm
    rw [hv, hv', ← hGimg]
    rw [BC.Value.substLifetimes_fnPtr, BC.Value.substLifetimes_fnPtr] at hfr' ⊢
    refine .fnPtrPos hεn' rfl rfl (by simpa only [List.length_map] using hlen) hfr' ?_ rfl ?_ ?_
      ?_ ?_
    · rw [← BC.LftVarConstraint.substLifetimes_openBody,
        BC.LftVarConstraint.closed_substLifetimes_iff]
      exact hC'
    · rw [← BC.LftVarConstraint.substLifetimes_openBody,
        BC.LftVarConstraint.closed_substLifetimes_iff]
      exact hC
    · intro c hc
      rw [← BC.LftVarConstraint.substLifetimes_openFree] at hc
      obtain ⟨c₀, hc₀, rfl⟩ := BC.LftOptConstraint.mem_substLifetimes.mp hc
      rw [hΓnew]
      exact BC.LftLe.substLifetimesTight σ' (hsat c₀ hc₀)
    · intro k hk
      have hk' : k < τs.length := by simpa only [List.length_map] using hk
      have ih := ihargs k hk' σ' _ (.neg Γ_bn) hΓnew ⟨Γ_bn, hb', rfl, hbn', fun g r hr ha => by
        have hg := Γ_b.frozenLive (Γ_b.anchorsFrozen _ ha).1
        rw [hagb r (by simp [BC.LftCtx.lifetimes, hr]), hagb g (by simp [BC.LftCtx.lifetimes, hg])]
        exact hanc g r hr ha⟩
      rw [BC.Value.substLifetimes_openBody, BC.Value.substLifetimes_openBody,
        Finset.image_empty] at ih
      simpa only [List.getElem_map] using ih
    · have ih := ihret σ' _ (.pos Γ_bn) hΓnew ⟨Γ_bn, hb', rfl, hbn', fun g r hr ha => by
        have hg := Γ_b.frozenLive (Γ_b.anchorsFrozen _ ha).1
        rw [hagb r (by simp [BC.LftCtx.lifetimes, hr]), hagb g (by simp [BC.LftCtx.lifetimes, hg])]
        exact hanc g r hr ha⟩
      rw [BC.Value.substLifetimes_openBody, BC.Value.substLifetimes_openBody,
        Finset.image_empty] at ih
      exact ih
  case fnPtrLink =>
    intros; rename_i he0 he1 _ ih σ _ Γn εn hΓn hεn
    obtain ⟨Γ_bn, hb, rfl, hbn, hanc⟩ := hεn
    exact .fnPtrLink (by rw [he0, BC.Value.substLifetimes_fnPtr])
      (by rw [he1, BC.Value.substLifetimes_fnPtr])
      (ih σ Γn (.neg Γ_bn) hΓn ⟨Γ_bn, hb, rfl, hbn, hanc⟩)
  case fnPtrNegKill =>
    intros; rename_i Γ Γ_b G G₀ _ _ _ _ _ _ _ _ _ _ he0 he1 hG₀ hfn hpure hprot σ _ Γn εn hΓn hεn
    obtain ⟨Γ_bn, hb, rfl, hbn, hanc⟩ := hεn
    have : LftSubstCompat σ (Γ.toLftCtx.killSet G₀) := LftSubstCompat.killSet inferInstance G₀
    have hle : BC.Ctx.Le (BC.LftCtx.substLifetimesTight σ (Γ.toLftCtx.killSet G₀))
        (Γn.toLftCtx.killSet (G₀.image σ)) := by
      rw [hΓn]
      exact BC.LftCtx.substLifetimesTight_killSet_le σ Γ.toLftCtx G₀
    have hK := ((BC.substLifetimesBlock (D := D) (Δ := Δ)).2 hfn (σ := σ)).mono hle
    exact .fnPtrNegKill (by rw [he0, BC.Value.substLifetimes_fnPtr])
      (by rw [he1, BC.Value.substLifetimes_fnPtr]) (Finset.image_subset_image hG₀) hK
      (hpure.substLifetimes σ)
      (Protected.substLifetimesTight σ (hb := hb) hbn hanc hΓn hprot)
  case fnPtrNegLocal =>
    intros; rename_i he0 he1 hfn σ _ Γn εn hΓn hεn
    obtain ⟨Γ_bn, hb, rfl, hbn, hanc⟩ := hεn
    have hK := (BC.substLifetimesBlock (D := D) (Δ := Δ)).2 hfn (σ := σ)
    rw [← hΓn] at hK
    exact .fnPtrNegLocal (by rw [he0, BC.Value.substLifetimes_fnPtr])
      (by rw [he1, BC.Value.substLifetimes_fnPtr]) hK
  case symbolicElim =>
    intros; rename_i hs ht σ _ Γ' ε' hΓ' hε
    subst hs ht
    simp only [BC.Value.substLifetimes]
    exact .symbolicElim rfl rfl
  case symbolicSubtype =>
    intros; rename_i hs ht _ ih σ _ Γ' ε' hΓ' hε
    subst hs ht
    have ih := ih σ Γ' ε' hΓ' hε
    simp only [BC.Value.substLifetimes] at ih ⊢
    exact .symbolicSubtype rfl rfl ih
  case ifThenElse =>
    intros; rename_i hs ht _ _ ih₀ ih₁ σ _ Γ' ε' hΓ' hε
    subst hs ht
    simp only [BC.Value.substLifetimes]
    exact .ifThenElse rfl rfl (ih₀ σ Γ' ε' hΓ' hε) (ih₁ σ Γ' ε' hΓ' hε)
  case covariant =>
    intros; rename_i _ ih σ _ Γ' ε' hΓ' hε
    have ih := ih σ Γ' ε' hΓ' hε
    simp only [Finset.image_empty] at ih
    exact .covariant ih
  case contravariant =>
    intros; rename_i _ ih σ _ Γ' ε' hΓ' hε
    have ih := ih σ Γ' ε' hΓ' hε
    simp only [Finset.image_empty] at ih
    exact .contravariant ih
  case invariant =>
    intros; rename_i _ _ ih ih' σ _ Γ' ε' hΓ' hε
    have ih := ih σ Γ' ε' hΓ' hε
    have ih' := ih' σ Γ' ε' hΓ' hε
    simp only [Finset.image_empty] at ih ih'
    exact .invariant ih ih'
  case fVar =>
    intros; rename_i hτ hc σ _ Γ' ε' hΓ' hε
    subst hτ
    simp only [BC.Value.substLifetimes]
    exact .var rfl hc
  case fBox =>
    intros; rename_i hτ _ ih σ _ Γ' ε' hΓ' hε
    subst hτ
    simp only [BC.Value.substLifetimes]
    exact .box rfl (ih σ Γ' ε' hΓ' hε)
  case fLit =>
    intros; rename_i hτ σ _ Γ' ε' hΓ' hε
    subst hτ
    simp only [BC.Value.substLifetimes]
    exact .lit rfl
  case fShrBorrow =>
    intros; rename_i hτ σ _ Γ' ε' hΓ' hε
    subst hτ
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrBorrow rfl
  case fBot =>
    intros; rename_i hτ σ _ Γ' ε' hΓ' hε
    subst hτ
    simp only [BC.Value.substLifetimes]
    exact .bot rfl
  case fFnPtr =>
    intros; rename_i hτ σ _ Γ' ε' hΓ' hε
    subst hτ
    rw [BC.Value.substLifetimes_fnPtr]
    exact .fnPtr rfl
  case fTuple =>
    intros; rename_i hτ _ ih σ _ Γ' ε' hΓ' hε
    subst hτ
    simp only [BC.Value.substLifetimes]
    exact .tuple rfl (fun i hi => by
      have hcomponent := ih i (by simpa using hi) σ Γ' ε' hΓ' hε
      simpa only [List.getElem_map] using hcomponent)
  case fMutLoan =>
    intros; rename_i hτ _ hallow ih σ _ Γ' ε' hΓ' hε
    subst hτ
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoan rfl (ih σ Γ' ε' hΓ' hε)
      (hallow.imp_right fun hd => hΓ' ▸ BC.LftDead.substLifetimesTight σ hd)
  case fShrLoan =>
    intros; rename_i hτ _ hallow ih σ _ Γ' ε' hΓ' hε
    subst hτ
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    refine .shrLoan rfl (ih σ Γ' ε' hΓ' hε) ?_
    rcases hallow with hin | hdead | ⟨γ, hγ, hle⟩
    · exact Or.inl hin
    · exact Or.inr (Or.inl (hΓ' ▸ BC.LftDead.substLifetimesTight σ hdead))
    · exact Or.inr (Or.inr ⟨γ.map σ, Finset.mem_image_of_mem (Option.map σ) hγ,
        hΓ' ▸ BC.LftLe.substLifetimesTight σ hle⟩)
  case fMutBorrow =>
    intros; rename_i Γ _ _ _ _ _ β _ _ hτ _ _ ihsub ihinner σ _ Γ' ε' hΓ' hε
    subst hτ
    have ihsub := ihsub σ (Γ'.kill (β.map σ)) ε' (by
      change (Γ'.toLftCtx).kill (β.map σ) = BC.LftCtx.substLifetimesTight σ (Γ.toLftCtx.kill β)
      rw [hΓ', BC.LftCtx.substLifetimesTight_kill σ]) hε
    have ihinner := ihinner σ Γ' ε' hΓ' hε
    simp only [Finset.image_empty] at ihsub ihinner
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutBorrow rfl ihsub ihinner
  case fResBorrow =>
    intros; rename_i hτ _ ih σ _ Γ' ε' hΓ' hε
    subst hτ
    have ih := ih σ Γ' ε' hΓ' hε
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind] at ih ⊢
    exact .resBorrow rfl ih
  case fResLoan =>
    intros; rename_i hτ _ _ ihc ihf σ _ Γ' ε' hΓ' hε
    subst hτ
    have ihc := ihc σ Γ' ε' hΓ' hε
    have ihf := ihf σ Γ' ε' hΓ' hε
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind] at ihc ihf ⊢
    exact .resLoan rfl ihc ihf
  case fAdt =>
    intros; rename_i hτ hd hlenα hlenτ hlft _ hbc ih σ _ Γ' ε' hΓ' hε
    subst hτ
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
      (by simpa only [List.length_map] using hlenτ)
      (hΓ' ▸ BC.AdtLftForgettable.substLifetimes σ hlft) (fun j hj hC => ?_)
      (fun j hj hne hC hg => ?_)
    · have harg := ih j (by simpa using hj) hC σ Γ' ε' hΓ' hε
      simp only [Finset.image_empty] at harg
      simpa only [List.getElem_map] using harg
    · have harg := BC.Forgettable.substLifetimes σ
        (hbc j (by simpa using hj) (fun h => hne (by subst h; exact hε)) hC hg)
      rw [hΓ']; simpa only [List.getElem_map, Finset.image_empty] using harg
  case fCons =>
    intros; rename_i hτ hd hlenτ hn hlenυ _ ih σ _ Γ' ε' hΓ' hε
    subst hτ
    simp only [BC.Value.substLifetimes]
    refine .cons rfl hd (by simpa only [List.length_map] using hlenτ) hn
      (by simpa only [List.length_map] using hlenυ) (fun k hk => ?_)
    have hfield := ih k (by simpa using hk) σ Γ' ε' hΓ' hε
    simpa only [List.getElem_map] using hfield
  case fStruct =>
    intros; rename_i hτ hd hlenα hlenτ hone hτf _ ih σ _ Γ' ε' hΓ' hε
    subst hτ
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .struct rfl hd (by simpa only [List.length_map] using hlenα)
      (by simpa only [List.length_map] using hlenτ) hone
      (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hτf) (fun k hk => ?_)
    have hfield := ih k (by simpa using hk) σ Γ' ε' hΓ' hε
    simpa only [List.getElem_map] using hfield
  case fSymbolic =>
    intros; rename_i hτ σ _ Γ' ε' hΓ' hε
    subst hτ
    simp only [BC.Value.substLifetimes]
    exact .symbolic rfl
  case fIfThenElse =>
    intros; rename_i hτ _ _ ih₀ ih₁ σ _ Γ' ε' hΓ' hε
    subst hτ
    simp only [BC.Value.substLifetimes]
    exact .ifThenElse rfl (ih₀ σ Γ' ε' hΓ' hε) (ih₁ σ Γ' ε' hΓ' hε)

/-- **Renaming `⊢_G^ε ≤`** along a compatible renaming, at every polarity. -/
private theorem SubtypeMixed.substLifetimesTight_pol {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G ε Α τ τ')
    (σ : BC.Lifetime → BC.Lifetime) [LftSubstCompat σ Γ.toLftCtx] {Γ' : LftCtx} {ε' : Polarity}
    (hΓ' : Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx)
    (hε : Polarity.SubstRel σ ε ε') :
    SubtypeMixed D Δ Γ' (G.image σ) ε' (Α.image (Option.map σ)) (τ.substLifetimes σ)
      (τ'.substLifetimes σ) :=
  substTightPolBlock.1 h σ Γ' ε' hΓ' hε


private theorem SubtypeGhost.substT {Δ : TyVarCtx} (σ : Lifetime → Lifetime) {Γ : LftCtx}
    [LftSubstCompat σ Γ.toLftCtx] {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeGhost D Δ Γ Α τ τ') :
    SubtypeGhost D Δ (LftCtx.substLifetimesTight σ Γ) (Α.image (Option.map σ))
      (τ.substLifetimes σ) (τ'.substLifetimes σ) :=
  SubtypeMixed.substLifetimesTight h σ rfl

private theorem SharedSubtypeGhost.substT {Δ : TyVarCtx} (σ : Lifetime → Lifetime)
    {Γ : LftCtx} [LftSubstCompat σ Γ.toLftCtx] {τ τ' : BC.Value}
    (h : SharedSubtypeGhost D Δ Γ τ τ') :
    SharedSubtypeGhost D Δ (LftCtx.substLifetimesTight σ Γ)
      (τ.substLifetimes σ) (τ'.substLifetimes σ) :=
  SharedSubtypeMixed.substLifetimesTight h σ rfl

/-- `SharedSubtypeGhost.substT` for a view read at `±Γ_b` (RC-18), the protection context
    renamed alongside (as for the pins, `PinProt.substT`). -/
private theorem SharedSubtypeGhostPol.substT {Δ : TyVarCtx} (σ : Lifetime → Lifetime)
    {Γ Γ_b : LftCtx} [LftSubstCompat σ Γ.toLftCtx] [hcb : LftSubstCompat σ Γ_b.toLftCtx]
    {τ τ' : BC.Value} (h : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) τ τ') :
    SharedSubtypeGhostPol D Δ (LftCtx.substLifetimesTight σ Γ)
      (.pm (LftCtx.substLifetimesTight σ Γ_b)) (τ.substLifetimes σ) (τ'.substLifetimes σ) :=
  SharedSubtypeMixed.substLifetimesTight_pol h σ (Γ' := LftCtx.substLifetimesTight σ Γ)
    (ε' := .pm (LftCtx.substLifetimesTight σ Γ_b)) rfl
    ⟨_, hcb, rfl, rfl, fun g r _ ha => Finset.mem_image_of_mem (Prod.map σ σ) ha⟩

/-- `SharedSubtypeGhost.substT` for the core comparison (RC-20). -/
private theorem SharedSubtypeCore.substT {Δ : TyVarCtx} (σ : Lifetime → Lifetime)
    {Γ : LftCtx} [LftSubstCompat σ Γ.toLftCtx] {τ τ' : BC.Value}
    (h : SharedSubtypeCore D Δ Γ τ τ') :
    SharedSubtypeCore D Δ (LftCtx.substLifetimesTight σ Γ)
      (τ.substLifetimes σ) (τ'.substLifetimes σ) := by
  obtain ⟨m, he, hc, hm, hs⟩ := h
  exact ⟨m.substLifetimes σ, by rw [fnErase_substLifetimes, fnErase_substLifetimes, he],
    BC.Compat.substLifetimes σ hc, BC.Value.WellFormed.renameLifetimes σ hm,
    SharedSubtypeGhost.substT σ hs⟩

private theorem ForgettableGhost.substT {Δ : TyVarCtx} (σ : Lifetime → Lifetime)
    {Γ : LftCtx} [LftSubstCompat σ Γ.toLftCtx] {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : ForgettableGhost D Δ Γ Α inside τ) :
    ForgettableGhost D Δ (LftCtx.substLifetimesTight σ Γ) (Α.image (Option.map σ)) inside
      (τ.substLifetimes σ) :=
  ForgettableMixed.substLifetimesTight h σ rfl

/-- **Renaming a `±` link** along a compatible renaming (spec § 6 PS-8), with its protection context
    `Γ_b` renamed too (RC-8: the payload of a virtual mutable loan is read in `kill(Γ, α₀)`,
    protected in `Γ`). -/
private theorem SubtypeMixed.substLifetimesTight_pm_prot {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ_b : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G (.pm Γ_b) Α τ τ')
    (σ : BC.Lifetime → BC.Lifetime) [LftSubstCompat σ Γ.toLftCtx]
    [LftSubstCompat σ Γ_b.toLftCtx] {Γ' Γ_b' : LftCtx}
    (hΓ' : Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx)
    (hΓ_b' : Γ_b'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ_b.toLftCtx)
    (hA : ∀ g r, r ∈ Γ_b.frozen → (g, r) ∈ Γ_b.anchors → (σ g, σ r) ∈ Γ_b'.anchors := by first | (intro g r _ ha; exact Finset.mem_image_of_mem (Prod.map _ _) ha) | assumption) :
    SubtypeMixed D Δ Γ' (G.image σ) (.pm Γ_b') (Α.image (Option.map σ)) (τ.substLifetimes σ)
      (τ'.substLifetimes σ) :=
  substTightPolBlock.1 h σ Γ' (.pm Γ_b') hΓ' ⟨Γ_b', inferInstance, rfl, hΓ_b', hA⟩

/-- **Renaming a `±` link** along a compatible renaming (spec § 6 PS-8). -/
private theorem SubtypeMixed.substLifetimesTight_pm {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G (.pm Γ) Α τ τ')
    (σ : BC.Lifetime → BC.Lifetime) [LftSubstCompat σ Γ.toLftCtx] {Γ' : LftCtx}
    (hΓ' : Γ'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx)
    (hA : ∀ g r, r ∈ Γ.frozen → (g, r) ∈ Γ.anchors → (σ g, σ r) ∈ Γ'.anchors := by first | (intro g r _ ha; exact Finset.mem_image_of_mem (Prod.map _ _) ha) | assumption) :
    SubtypeMixed D Δ Γ' (G.image σ) (.pm Γ') (Α.image (Option.map σ)) (τ.substLifetimes σ)
      (τ'.substLifetimes σ) :=
  SubtypeMixed.substLifetimesTight_pm_prot h σ hΓ' hΓ' hA

/-- **Renaming the forget clause of a pin** (RC-21) along a compatible, possibly merging
    renaming `σ`: the `γ`-instance at a target `γ` comes from the one at a lifetime `γ₀` fresh
    for everything, renamed along `σ` extended by `γ₀ ↦ γ` (the pattern of the `γ`-instances in
    `Value.WellFormed.fnPtr_substLifetimes`; no validity is needed, the opened lifetimes being
    re-chosen away from the type argument, `gammaClause_rechoose_gen`). -/
private theorem PinForgetCl.substLifetimes {Δ : TyVarCtx} (hD : D.WellFormed)
    (σ : Lifetime → Lifetime) {Γ : LLBCA.LftCtx} (hcompat : LftSubstCompat σ Γ)
    {f_d : BC.FunDecl} {n : Nat} {S : BC.Value} {us : List BC.Value}
    (h : PinForgetCl D Δ Γ.toLftCtx f_d n S us) :
    PinForgetCl D Δ (Γ.substLifetimes σ).toLftCtx f_d n (S.substLifetimes σ)
      (us.map (BC.Value.substLifetimes σ)) := by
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
  intro γ hγT j τ_j hj hfc
  obtain ⟨τ₀, hτ₀, rfl⟩ := hmapGet us j τ_j hj
  have hγT' : γ ∉ (Γ.substLifetimes σ).live := BC.LftCtx.fresh_iff.mp hγT
  obtain ⟨γs₀, hγs₀⟩ := BC.Fresh.exists (Γ.lifetimes ∪
    S.allLifetimes ∪ τ₀.allLifetimes) 1
  obtain ⟨γ₀, rfl⟩ := List.length_eq_one_iff.mp hγs₀.1
  have hγ₀X := hγs₀.not_mem (List.mem_singleton_self γ₀)
  simp only [Finset.mem_union, not_or, BC.LftCtx.mem_lifetimes_iff_live] at hγ₀X
  obtain ⟨⟨hγ₀Γ, hγ₀C⟩, hγ₀τ⟩ := hγ₀X
  obtain ⟨C₀, τs_fn, τ', βs₀', hsig, hτ₀w, hfr₀', hfg₀'⟩ :=
    h γ₀ (BC.LftCtx.fresh_iff.mpr hγ₀Γ) j τ₀ hτ₀ hfc
  obtain ⟨hCv, -, -⟩ := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C₀)
    (τs := τs_fn) (τ := τ')
  rw [← hsig] at hCv
  set τ'₀ := Value.collapse (Γ.extend βs₀' (BC.LftVarConstraint.openFree (βs₀'.map some) C₀))
    γ₀ τ₀ with hτ'₀
  have hw' : BC.Value.WellFormed D Δ.toBC τ'₀ := by
    rw [hτ'₀, Value.collapse_eq_bc]
    exact BC.Value.WellFormed.collapse hD hτ₀w
  -- re-choose the opened lifetimes away from the layout lifetimes of the type argument
  obtain ⟨βs₀, hfr₀, hinst, hfg⟩ := gammaClause_rechoose_gen (D := D) (Δ := Δ.toBC) (Γ := Γ)
    (γ := γ₀) (X := S.allLifetimes ∪ τ'₀.allLifetimes ∪ τ₀.allLifetimes)
    τ₀.allLifetimes (P := f_d.forgetClause j = true)
    (fun x hx => Finset.mem_union_right _ (BC.Value.lifetimes_subset_allLifetimes τ₀ hx))
    (fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ (hCv x hx)))
    (hfr₀'.mono fun x hx => by
      have hc := fun h : x ∈ τ'₀.allLifetimes => collapse_allLifetimes_sub h
      simp only [Finset.mem_union, Finset.mem_singleton] at hx hc ⊢
      tauto) hτ'₀.symm (fun _ => hfg₀')
  obtain ⟨ωs, hωs⟩ := BC.Fresh.exists (Γ.live.image σ ∪ {γ}) 1
  obtain ⟨ω, rfl⟩ := List.length_eq_one_iff.mp hωs.1
  have hω := hωs.not_mem (List.mem_singleton_self ω)
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hω
  obtain ⟨γs₃, σ', hγs₃, hmap₃, hagree₃, hΓ₃, hc'', hctx₃⟩ :=
    hcompat.fnPtr_renaming_avoid (C' := C₀)
      (R := {γ₀} ∪ S.allLifetimes ∪ τ'₀.allLifetimes ∪
        τ₀.allLifetimes) {γ, ω}
      (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (hCv x hx))))
      (hfr₀.mono fun x hx => by
        simp only [Finset.mem_union, Finset.mem_singleton] at hx ⊢
        tauto)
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
  obtain ⟨σγ', hσγ'₀, hagreeγ', hcγ', himg', -⟩ :=
    hc''.freshBelow_renaming_at hγ₀E (hnotE γ hγT' hγγs) (hnotE ω hω.1 hωγs) hω.2
  have hσγlive : ∀ a, BC.LftLive (Γ.extend βs₀
      (BC.LftVarConstraint.openFree (βs₀.map some) C₀)) a → σγ' a = σ' a := fun a ha =>
    hagreeγ' a (fun he => hγ₀E (he ▸ ha))
      (fun he => hnotE γ hγT' hγγs (he ▸ Finset.mem_image_of_mem σ' ha))
  have hτ₀R : ∀ x ∈ τ₀.allLifetimes, x ∈ {γ₀} ∪ S.allLifetimes ∪
      τ'₀.allLifetimes ∪ τ₀.allLifetimes := fun x hx => Finset.mem_union_right _ hx
  have hlτ₀ : ∀ x ∈ τ₀.lifetimes, x ∈ τ₀.allLifetimes := fun x hx =>
    BC.Value.lifetimes_subset_allLifetimes τ₀ hx
  -- the target extension is the renamed source extension
  have hEσ : (Γ.substLifetimes σ).toLftCtx.extend γs₃
      (BC.LftVarConstraint.openFree (γs₃.map some) (BC.LftVarConstraint.substLifetimes σ C₀)) =
      (Γ.extend βs₀ (BC.LftVarConstraint.openFree (βs₀.map some) C₀)).substLifetimes σ' := by
    rw [LftCtx.toLftCtx_substLifetimes, ← hctx₃, hc''.tight_eq]
  -- the collapse of the renamed type argument, as a renaming of a source image
  let σh : Lifetime → Lifetime := fun x => if x = γ₀ then γ else σ x
  let Eσ := (Γ.substLifetimes σ).toLftCtx.extend γs₃
      (BC.LftVarConstraint.openFree (γs₃.map some) (BC.LftVarConstraint.substLifetimes σ C₀))
  let g₁ : Option Lifetime → Option Lifetime := fun α =>
    if BC.collapseLft Eσ γ (α.map σh) = some γ then some γ₀ else α
  have hg₁ : ∀ α, BC.collapseLft Eσ γ (Option.map σh α) = Option.map σh (g₁ α) := by
    intro α
    by_cases h : BC.collapseLft Eσ γ (α.map σh) = some γ
    · simp only [g₁, if_pos h, h, Option.map_some, σh, if_true]
    · simp only [g₁, if_neg h]
      by_cases hd : BC.LftDead Eσ (α.map σh)
      · exact absurd (BC.collapseLft_of_dead hd) h
      · exact BC.collapseLft_of_not_dead hd
  have hσh : τ₀.substLifetimes σ = τ₀.substLifetimes σh :=
    BC.Value.substLifetimes_congr τ₀ fun x hx => by
      have hx₀ : x ≠ γ₀ := fun he => hγ₀τ (he ▸ hx)
      simp only [σh, if_neg hx₀]
  have hB : Value.collapse Eσ γ (τ₀.substLifetimes σ) =
      (τ₀.mapOptLifetimesNoLayout g₁).mapOptLifetimes (Option.map σh) := by
    rw [Value.collapse_eq_bc, hσh, BC.Value.substLifetimes_eq_mapOpt]
    exact BC.Value.mapOptLifetimesNoLayout_mapOpt hg₁ τ₀
  have hA : τ'₀.substLifetimes σγ' =
      (τ₀.mapOptLifetimesNoLayout (BC.collapseLft (Γ.extend βs₀
        (BC.LftVarConstraint.openFree (βs₀.map some) C₀)) γ₀)).mapOptLifetimes
        (Option.map σγ') := by
    rw [← hinst, Value.collapse_eq_bc, BC.Value.substLifetimes_eq_mapOpt]
    rfl
  have hAB : BC.Value.LayoutEquivalent D (τ'₀.substLifetimes σγ')
      (Value.collapse Eσ γ (τ₀.substLifetimes σ)) := by
    rw [hA, hB]
    refine BC.Value.layoutEquivalent_mapNoLayout_mapOpt hD τ₀ hτ₀w.toL hτ₀w.closed _ _ _ _
      ?_ fun x hx => ?_
    · rw [← hg₁]
      simp [hσγ'₀]
    · rw [← hg₁]
      have hx₀ : x ≠ γ₀ := fun he => hγ₀τ (he ▸ hlτ₀ x hx)
      have hxR := hτ₀R x (hlτ₀ x hx)
      have hdiff : BC.LftDead Eσ (some (σ x)) ↔ BC.LftDead (Γ.extend βs₀
          (BC.LftVarConstraint.openFree (βs₀.map some) C₀)) (some x) := by
        change BC.LftDead (Γ.substLifetimes σ |>.toLftCtx.extend γs₃
          (BC.LftVarConstraint.openFree (γs₃.map some)
            (BC.LftVarConstraint.substLifetimes σ C₀))) (some (σ x)) ↔ _
        rw [hEσ, ← hagree₃ x hxR]
        exact hc''.dead_iff (a := some x)
      simp only [Option.map_some, σh, if_neg hx₀]
      by_cases hd : BC.LftDead (Γ.extend βs₀
          (BC.LftVarConstraint.openFree (βs₀.map some) C₀)) (some x)
      · rw [BC.collapseLft_of_dead hd, BC.collapseLft_of_dead (hdiff.mpr hd)]
        simp [hσγ'₀]
      · rw [BC.collapseLft_of_not_dead hd, BC.collapseLft_of_not_dead (fun h => hd (hdiff.mp h))]
        have hxl : BC.LftLive (Γ.extend βs₀
            (BC.LftVarConstraint.openFree (βs₀.map some) C₀)) x := by
          by_contra hn
          exact hd (.mem hn)
        simp [hσγlive x hxl, hagree₃ x hxR]
  have hAw : BC.Value.WellFormed D Δ.toBC (τ'₀.substLifetimes σγ') :=
    BC.Value.WellFormed.renameLifetimes σγ' (hinst ▸ hw')
  have hBw : BC.Value.WellFormed D Δ.toBC (Value.collapse Eσ γ (τ₀.substLifetimes σ)) := by
    rw [Value.collapse_eq_bc]
    exact BC.Value.WellFormed.collapse hD (BC.Value.WellFormed.renameLifetimes σ hτ₀w)
  refine ⟨BC.LftVarConstraint.substLifetimes σ C₀, _, _, γs₃,
    by rw [hsig, BC.Value.substLifetimes_fnPtr], BC.Value.WellFormed.renameLifetimes σ hτ₀w,
    ?_, ?_⟩
  · refine hγs₃.mono fun x hx => ?_
    simp only [Finset.mem_union, Finset.mem_singleton] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
    · subst hx
      exact Finset.mem_union_right _ (by simp)
    · rw [BC.Value.allLifetimes_substLifetimes] at hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem σ
        (by simp only [Finset.mem_union, Finset.mem_singleton]; tauto)))
    · rw [BC.Value.allLifetimes_substLifetimes] at hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem σ
        (by simp only [Finset.mem_union, Finset.mem_singleton]; tauto)))
  · -- forget clause
    have hF₁ := BC.Forgettable.substLifetimes (Δ := Δ) σγ' (hcompat := hcγ') (hfg hfc)
    rw [hcγ'.tight_eq, himg', ← hc''.tight_eq, hctx₃, Finset.image_empty] at hF₁
    exact BC.Value.LayoutEquivalent.forgettable hD hAB hAw hBw.toL hBw.closed hF₁

/-- **Renaming a pin** along a compatible, possibly merging renaming (spec § 6 PS-8: `Pin` is
    stable under `LftRenaming`). The `±` derivation is renamed by `σ`
    (`SharedSubtypeMixed.substLifetimesTight_pol`); the instantiated signature, whose free
    lifetimes avoid the opening names `β⃗`, is renamed equally by the modification `σ'` of `σ`
    sending `β⃗` to names `γ⃗` fresh for the renamed context and no other lifetime into `γ⃗`
    (`FunDecl.sig_substLifetimes_of`), so the renamed pin opens at `γ⃗` with the lifetime
    arguments `σ'(κ⃗)`; the re-instantiation is renamed pointwise and the callability along `σ`
    (`CallableAt.mapOpt`). -/
private theorem PinProt.substT {Δ : TyVarCtx} (hD : D.WellFormed) (σ : Lifetime → Lifetime)
    {Γ Γ_b : LftCtx}
    [hc : LftSubstCompat σ Γ.toLftCtx] [hcb : LftSubstCompat σ Γ_b.toLftCtx] {f : String}
    {τs : List BC.Value} {τ : BC.Value}
    {allowDead : Bool} (h : PinProt D Δ Γ Γ_b f τs τ allowDead) :
    PinProt D Δ (LftCtx.substLifetimesTight σ Γ) (LftCtx.substLifetimesTight σ Γ_b) f
      (τs.map (BC.Value.substLifetimes σ)) (τ.substLifetimes σ) allowDead := by
  obtain ⟨f_d, n, C, τs_k, τ_o, βs, κs, τs', hf, rfl, hfr, hlenκ, hlen, hre, hsub, hcall,
    hcl⟩ := h
  set κs₂ := if allowDead then κs.map Γ.endLft else κs with hκs₂
  set τs₂ := if allowDead then τs'.map (BC.Value.endDeadLifetimes Γ) else τs' with hτs₂
  let X : Finset Lifetime := (f_d.sig βs κs τs').allLifetimes ∪
    (f_d.sig βs κs₂ τs₂).allLifetimes ∪ BC.Values.allLifetimes τs' ∪ (κs.filterMap id).toFinset
  obtain ⟨γs, hγs⟩ := BC.Fresh.exists ((LftCtx.substLifetimesTight σ Γ).lifetimes ∪
    (LftCtx.substLifetimesTight σ Γ_b).lifetimes ∪
    BC.Values.allLifetimes (τs.map (BC.Value.substLifetimes σ)) ∪ X.image σ) n
  obtain ⟨ωs, hωs⟩ := BC.Fresh.exists γs.toFinset 1
  obtain ⟨ω, rfl⟩ := List.length_eq_one_iff.mp hωs.1
  have hωγ : ω ∉ γs := fun h => hωs.not_mem (List.mem_singleton_self ω)
    (List.mem_toFinset.mpr h)
  have hlenβ : βs.length = γs.length := by rw [hfr.1, hγs.1]
  let σ' : Lifetime → Lifetime := fun x => if h : x ∈ βs then
      γs[βs.idxOf x]'(by rw [← hlenβ]; exact List.idxOf_lt_length_iff.mpr h)
    else if σ x ∈ γs then ω else σ x
  have hσ'out : ∀ x, x ∉ βs → σ' x = if σ x ∈ γs then ω else σ x := fun x hx => by
    simp only [σ', hx, dite_false]
  have hmap : βs.map σ' = γs := by
    apply List.ext_getElem (by simp [hlenβ])
    intro i h₁ h₂
    simp only [List.getElem_map, σ', dif_pos (List.getElem_mem _)]
    congr 1
    exact hfr.2.1.idxOf_getElem i _
  have hout : ∀ x, x ∉ βs → σ' x ∉ γs := fun x hx => by
    rw [hσ'out x hx]
    split
    · exact hωγ
    · assumption
  have hidx : ∀ a, (βs.map σ').idxOf? (σ' a) = βs.idxOf? a :=
    fun a => BC.List.idxOf?_map_of_out βs (hmap ▸ hγs.2.1) a (fun ha => hmap ▸ hout a ha)
  have hagree : ∀ x ∈ X, x ∉ βs → σ' x = σ x := fun x hx hxβ => by
    rw [hσ'out x hxβ, if_neg (fun h => hγs.not_mem h
      (Finset.mem_union_right _ (Finset.mem_image_of_mem σ hx)))]
  have hsigβ : ∀ κs₀ τs₀, ∀ x ∈ (f_d.sig βs κs₀ τs₀).allLifetimes, x ∉ βs := fun κs₀ τs₀ x hx hxβ =>
    BC.FunDecl.not_mem_allLifetimes_sig f_d βs κs₀ τs₀ (Or.inl hxβ) hx
  have hτs'β : ∀ v ∈ τs', ∀ x ∈ v.allLifetimes, x ∉ βs := by
    intro v hv x hx hxβ
    obtain ⟨τ₀, hτ₀, hr⟩ := ReinstDead.mem hlen hre hv
    rcases BC.Value.LftRel.allLifetimes (P := fun a => a ∈ Γ_b.ghosts) (fun y y' a hy hy' => by
        rcases hy with rfl | ⟨-, hy⟩
        · exact Or.inl hy'
        · subst hy'
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, reduceCtorEq,
            Option.some.injEq, false_or] at hy
          obtain ⟨g, hg, rfl⟩ := hy
          exact Or.inr hg) hr hx with hx | hx
    · exact hfr.not_mem hxβ (Finset.mem_union_right _
        (BC.Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨τ₀, hτ₀, hx⟩)))
    · exact hfr.not_mem hxβ (Finset.mem_union_left _ (Finset.mem_union_right _
        ((BC.LftCtx.mem_lifetimes_iff_live _).mpr (Γ_b.ghostsLive hx))))
  -- the instantiated signatures are renamed equally by `σ` and `σ'`
  have hsigσ : ∀ κs₀ τs₀, (∀ x ∈ (f_d.sig βs κs₀ τs₀).allLifetimes, x ∈ X) →
      (∀ v ∈ τs₀, ∀ x ∈ v.allLifetimes, x ∈ X ∧ x ∉ βs) →
      (f_d.sig βs κs₀ τs₀).substLifetimes σ =
        f_d.sig γs (κs₀.map (Option.map σ')) (τs₀.map (BC.Value.substLifetimes σ)) := by
    intro κs₀ τs₀ hX hτX
    rw [← BC.Value.substLifetimes_congr _ (fun x hx => hagree x (hX x hx) (hsigβ κs₀ τs₀ x hx)),
      BC.FunDecl.sig_substLifetimes_of hidx, hmap]
    congr 1
    exact List.map_congr_left fun v hv => BC.Value.substLifetimes_congr v fun x hx =>
      hagree x (hτX v hv x hx).1 (hτX v hv x hx).2
  have hτs'X : ∀ v ∈ τs', ∀ x ∈ v.allLifetimes, x ∈ X ∧ x ∉ βs := fun v hv x hx =>
    ⟨Finset.mem_union_left _ (Finset.mem_union_right _
      (BC.Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨v, hv, hx⟩))), hτs'β v hv x hx⟩
  have hdeadT : ∀ α : Option Lifetime,
      BC.LftDead (LftCtx.substLifetimesTight σ Γ).toLftCtx (α.map σ) ↔ BC.LftDead Γ.toLftCtx α := by
    rintro (_ | a)
    · exact ⟨fun _ => .empty, fun _ => .empty⟩
    · simp only [Option.map_some, BC.LftDead.some_iff]
      exact ⟨fun h hl => h (BC.LftLive.substLifetimesTight hc hl),
        fun h hl => h (BC.LftLive.substLifetimesTight_inv hl)⟩
  have hliveOpt : ∀ a : Option Lifetime, BC.LftLiveOpt Γ.toLftCtx a →
      BC.LftLiveOpt (LftCtx.substLifetimesTight σ Γ).toLftCtx (a.map σ) := by
    rintro (_ | a) ha
    · trivial
    · exact BC.LftLive.substLifetimesTight hc ha
  rw [BC.Value.substLifetimes_fnPtr]
  refine ⟨f_d, n, _, _, _, γs, κs.map (Option.map σ'), τs'.map (BC.Value.substLifetimes σ), hf, rfl,
    hγs.mono fun x hx => Finset.mem_union_left _ hx, by simp [hlenκ], by simp [hlen],
    fun j hj => ?_, ?_, ?_, ?_⟩
  · -- the re-instantiation, renamed pointwise
    simp only [List.getElem_map]
    unfold ReinstDead
    rw [BC.Value.substLifetimes_eq_mapOpt, BC.Value.substLifetimes_eq_mapOpt]
    refine BC.Value.LftRel.mapOpt (Option.map σ) (fun x x' hx => ?_) (hre j (by simpa using hj))
    rcases hx with rfl | ⟨hx, hx'⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨fun hl => ?_, ?_⟩
      · rcases x with _ | a
        · exact hl
        · have hd := BC.LftDead.substLifetimesTight σ (hc := hcb.killSet Γ_b.ghosts)
            (BC.LftDead.some_iff.mpr hx)
          exact hl.not_dead
            ((BC.LftCtx.substLifetimesTight_killSet_le σ Γ_b.toLftCtx Γ_b.ghosts).lftDead hd)
      · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hx' ⊢
        rcases hx' with rfl | ⟨g, hg, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨σ g, ⟨g, hg, rfl⟩, rfl⟩
  · -- the `±` derivation, renamed along `σ`
    have hs := SharedSubtypeMixed.substLifetimesTight_pol hsub σ
      (Γ' := LftCtx.substLifetimesTight σ Γ) (ε' := .pm (LftCtx.substLifetimesTight σ Γ_b)) rfl
      ⟨_, hcb, rfl, rfl, fun g r _ ha => Finset.mem_image_of_mem (Prod.map σ σ) ha⟩
    rw [hsigσ κs τs' (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ hx))) hτs'X, BC.Value.substLifetimes_fnPtr] at hs
    exact hs
  · -- the callability, along `σ`
    have hτs₂X : ∀ v ∈ τs₂, ∀ x ∈ v.allLifetimes, x ∈ X ∧ x ∉ βs := by
      intro v hv x hx
      by_cases had : allowDead = true
      · rw [hτs₂, if_pos had] at hv
        obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv
        exact hτs'X v₀ hv₀ x (by_contra fun hn => not_mem_allLifetimes_endDead hn hx)
      · rw [hτs₂, if_neg had] at hv
        exact hτs'X v hv x hx
    have hc' := BC.Value.CallableAt.mapOpt hcall (Γ' := (LftCtx.substLifetimesTight σ Γ).toLftCtx)
      (g := Option.map σ) hliveOpt
    rw [← BC.Value.substLifetimes_eq_mapOpt, hsigσ κs₂ τs₂ (fun x hx => Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ hx))) hτs₂X] at hc'
    have hκeq : κs₂.map (Option.map σ') = if allowDead then
        (κs.map (Option.map σ')).map (LftCtx.substLifetimesTight σ Γ).endLft
        else κs.map (Option.map σ') := by
      by_cases had : allowDead = true
      · rw [hκs₂, if_pos had, if_pos had, List.map_map, List.map_map]
        refine List.map_congr_left fun κ hκ => ?_
        simp only [Function.comp_apply]
        rcases κ with _ | a
        · rw [show Γ.toLftCtx.endLft none = none from if_pos .empty]
          exact (if_pos .empty).symm
        · by_cases ha : a ∈ βs
          · have hσa : σ' a ∈ γs := hmap ▸ List.mem_map_of_mem ha
            have hd : BC.LftDead Γ.toLftCtx (some a) := BC.LftDead.some_iff.mpr fun hl =>
              hfr.not_mem ha (Finset.mem_union_left _ (Finset.mem_union_left _
                ((BC.LftCtx.mem_lifetimes_iff_live _).mpr hl)))
            have hd' : BC.LftDead (LftCtx.substLifetimesTight σ Γ).toLftCtx (some (σ' a)) :=
              BC.LftDead.some_iff.mpr fun hl => hγs.not_mem hσa (Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_union_left _
                  ((BC.LftCtx.mem_lifetimes_iff_live _).mpr hl))))
            rw [show Γ.toLftCtx.endLft (some a) = none from if_pos hd]
            exact (if_pos hd').symm
          · have ha' : σ' a = σ a := hagree a (Finset.mem_union_right _
              (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨some a, hκ, rfl⟩))) ha
            by_cases hd : BC.LftDead Γ.toLftCtx (some a)
            · rw [show Γ.toLftCtx.endLft (some a) = none from if_pos hd]
              show none = (LftCtx.substLifetimesTight σ Γ).toLftCtx.endLft (some (σ' a))
              rw [ha']
              exact (if_pos ((hdeadT (some a)).mpr hd)).symm
            · rw [show Γ.toLftCtx.endLft (some a) = some a from if_neg hd]
              show some (σ' a) = (LftCtx.substLifetimesTight σ Γ).toLftCtx.endLft (some (σ' a))
              rw [ha']
              exact (if_neg (fun h => hd ((hdeadT (some a)).mp h))).symm
      · rw [hκs₂, if_neg had, if_neg had]
    have hτeq : τs₂.map (BC.Value.substLifetimes σ) = if allowDead then
        (τs'.map (BC.Value.substLifetimes σ)).map
          (BC.Value.endDeadLifetimes (LftCtx.substLifetimesTight σ Γ))
        else τs'.map (BC.Value.substLifetimes σ) := by
      by_cases had : allowDead = true
      · rw [hτs₂, if_pos had, if_pos had, List.map_map, List.map_map]
        refine List.map_congr_left fun v _ => ?_
        simp only [Function.comp_apply]
        rw [BC.Value.substLifetimes_eq_mapOpt, BC.Value.substLifetimes_eq_mapOpt]
        unfold BC.Value.endDeadLifetimes
        refine (BC.Value.mapOptLifetimesNoLayout_mapOpt (fun α => ?_) v).symm
        by_cases hd : BC.LftDead Γ.toLftCtx α
        · rw [if_pos hd, if_pos ((hdeadT α).mpr hd)]
          rfl
        · rw [if_neg hd, if_neg (fun h => hd ((hdeadT α).mp h))]
      · rw [hτs₂, if_neg had, if_neg had]
    rw [hκeq, hτeq] at hc'
    exact hc'
  · -- the forget clause (RC-21), renamed along `σ`
    have hcl' := PinForgetCl.substLifetimes hD σ hc hcl
    rw [hsigσ κs τs' (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ hx))) hτs'X] at hcl'
    rw [LftCtx.substLifetimesTight_eq hc Γ.frozenLive]
    exact hcl'


private theorem Pin.substT {Δ : TyVarCtx} (hD : D.WellFormed) (σ : Lifetime → Lifetime) {Γ : LftCtx}
    [LftSubstCompat σ Γ.toLftCtx] {f : String} {τs : List BC.Value} {τ : BC.Value}
    {allowDead : Bool} (h : Pin D Δ Γ f τs τ allowDead) :
    Pin D Δ (LftCtx.substLifetimesTight σ Γ) f (τs.map (BC.Value.substLifetimes σ))
      (τ.substLifetimes σ) allowDead :=
  PinProt.substT hD σ h

private theorem SubtypeGhostPol.substT_pm {Δ : TyVarCtx} (σ : Lifetime → Lifetime)
    {Γ : LftCtx} [LftSubstCompat σ Γ.toLftCtx] {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeGhostPol D Δ Γ (.pm Γ) Α τ τ') :
    SubtypeGhostPol D Δ (LftCtx.substLifetimesTight σ Γ) (.pm (LftCtx.substLifetimesTight σ Γ)) (Α.image (Option.map σ))
      (τ.substLifetimes σ) (τ'.substLifetimes σ) :=
  SubtypeMixed.substLifetimesTight_pm h σ rfl

/-- A mixed subtyping read at `kill(Γ, β)` with the ghosts of `Γ` (the shape of the
    `MutableBorrow`/`ReservedLoan` premises of the LLBCα judgements). -/
private theorem SubtypeMixed.substT_kill {Δ : TyVarCtx} (σ : Lifetime → Lifetime)
    {Γ : LftCtx} [LftSubstCompat σ Γ.toLftCtx] (β : Option Lifetime) {Α : BC.LftSet}
    {τ τ' : BC.Value} (h : SubtypeMixed D Δ (Γ.kill β) Γ.ghosts .circ Α τ τ') :
    SubtypeMixed D Δ ((LftCtx.substLifetimesTight σ Γ).kill (β.map σ))
      (LftCtx.substLifetimesTight σ Γ).ghosts .circ (Α.image (Option.map σ))
      (τ.substLifetimes σ) (τ'.substLifetimes σ) :=
  SubtypeMixed.substLifetimesTight h σ (by
    change (BC.LftCtx.substLifetimesTight σ Γ.toLftCtx).kill (β.map σ) =
      BC.LftCtx.substLifetimesTight σ (Γ.toLftCtx.kill β)
    exact (BC.LftCtx.substLifetimesTight_kill σ Γ.toLftCtx β).symm)

private theorem subtypeSequence.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : LftCtx} {Α : BC.LftSet} {τ_f : BC.Value} {τs : List BC.Value}
    [hcompat : LftSubstCompat σ Γ.toLftCtx]
    (h : subtypeSequence D Δ Γ Α τ_f τs) :
    subtypeSequence D Δ (LftCtx.substLifetimesTight σ Γ)
      (Α.image (Option.map σ))
      (τ_f.substLifetimes σ)
      (τs.map (BC.Value.substLifetimes σ)) := by
  induction τs generalizing τ_f with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨SubtypeGhostPol.substT_pm σ h.1,
        ih h.2⟩

private theorem CompatType.substLifetimes
    (σ : Lifetime → Lifetime) {v : Value} {τ : BC.Value}
    (h : CompatType D v τ) :
    CompatType D (v.substLifetimes σ) (τ.substLifetimes σ) := by
  have he := ToBC.substLifetimes σ (v := v) rfl
  simpa only [CompatType, he] using BC.Compat.substLifetimes σ h

private theorem HasTypeGhost.substT {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : LftCtx} {Α : BC.LftSet} {v : Value} {τ : BC.Value}
    [hcompat : LftSubstCompat σ Γ.toLftCtx]
    (h : HasTypeGhost D Δ Γ Α v τ) :
    HasTypeGhost D Δ (LftCtx.substLifetimesTight σ Γ) (Α.image (Option.map σ))
      (v.substLifetimes σ) (τ.substLifetimes σ) := by
  have he := ToBC.substLifetimes σ (v := v) rfl
  simpa only [HasTypeGhost, HasTypeMixed, he] using SubtypeGhost.substT σ h

/-- `HasTypeGhost.substT` at a killed context. -/
private theorem HasTypeGhost.substT_kill {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : LftCtx} {Α : BC.LftSet} {v : Value} {τ : BC.Value}
    [hcompat : LftSubstCompat σ Γ.toLftCtx] (β : Option Lifetime)
    (h : HasTypeGhost D Δ (Γ.kill β) Α v τ) :
    HasTypeGhost D Δ ((LftCtx.substLifetimesTight σ Γ).kill (β.map σ)) (Α.image (Option.map σ))
      (v.substLifetimes σ) (τ.substLifetimes σ) := by
  have h' := HasTypeGhost.substT σ h
  rwa [LftCtx.substLifetimesTight_kill_eq] at h'

private theorem HasTypeGhostPol.substT_pm {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : LftCtx} {Α : BC.LftSet} {v : Value} {τ : BC.Value}
    [hcompat : LftSubstCompat σ Γ.toLftCtx]
    (h : HasTypeGhostPol D Δ Γ (.pm Γ) Α v τ) :
    HasTypeGhostPol D Δ (LftCtx.substLifetimesTight σ Γ) (.pm (LftCtx.substLifetimesTight σ Γ)) (Α.image (Option.map σ))
      (v.substLifetimes σ) (τ.substLifetimes σ) := by
  have he := ToBC.substLifetimes σ (v := v) rfl
  simpa only [HasTypeGhostPol, HasTypeMixed, he] using SubtypeGhostPol.substT_pm σ h

/-- `HasTypeGhostPol.substT_pm` at a killed context. -/
private theorem HasTypeGhostPol.substT_kill_pm {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : LftCtx} {Α : BC.LftSet} {v : Value} {τ : BC.Value}
    [hcompat : LftSubstCompat σ Γ.toLftCtx] (β : Option Lifetime)
    (h : HasTypeGhostPol D Δ (Γ.kill β) (.pm Γ) Α v τ) :
    HasTypeGhostPol D Δ ((LftCtx.substLifetimesTight σ Γ).kill (β.map σ)) (.pm (LftCtx.substLifetimesTight σ Γ))
      (Α.image (Option.map σ)) (v.substLifetimes σ) (τ.substLifetimes σ) := by
  have he := ToBC.substLifetimes σ (v := v) rfl
  have h' : HasTypeGhostPol D Δ (LftCtx.substLifetimesTight σ (Γ.kill β))
      (.pm (LftCtx.substLifetimesTight σ Γ)) (Α.image (Option.map σ)) (v.substLifetimes σ)
      (τ.substLifetimes σ) := by
    simpa only [HasTypeGhostPol, HasTypeMixed, he] using
      SubtypeMixed.substLifetimesTight_pm_prot h σ (Γ' := LftCtx.substLifetimesTight σ (Γ.kill β))
        (Γ_b' := LftCtx.substLifetimesTight σ Γ) rfl rfl
  rwa [LftCtx.substLifetimesTight_kill_eq] at h'

private theorem Forgettable.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}
    [hcompat : LftSubstCompat σ Γ.toLftCtx]
    {v : Value} (h : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ (LftCtx.substLifetimesTight σ Γ) (Α.image (Option.map σ))
      inside (v.substLifetimes σ) := by
  suffices H : (Polarity.circ = .circ) → ∀ (hc : LftSubstCompat σ Γ.toLftCtx),
      Forgettable D Δ (LftCtx.substLifetimesTight σ Γ) (Α.image (Option.map σ))
        inside (v.substLifetimes σ) from H rfl hcompat
  apply ForgettablePol.rec (t := h)
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun Γ ε Α inside v _ => ε = .circ → ∀ (hc : LftSubstCompat σ Γ.toLftCtx),
      Forgettable D Δ (LftCtx.substLifetimesTight σ Γ) (Α.image (Option.map σ))
        inside (v.substLifetimes σ))
  case fnPtr => intros; trivial
  case fnPtr =>
      intros
      rename_i hv _ _
      subst hv
      simp only [Value.substLifetimes]
      exact .fnPtr rfl
  case literalValue | symbolicElim | symbolicSubtype | ifThenElse =>
    intros; trivial
  case ifThenElse =>
    intro Γ ε Α inside source child s b τ_i_0 τ hv hc ht ih0 rfl hc
    have ih := ih0 rfl hc
    subst hv
    simp only [Value.substLifetimes]
    exact .ifThenElse rfl ih (ForgettableGhost.substT σ ht)
  case resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow
  | activatedResLoanLeft | activatedResBorrowLeft | activatedResLoanRight | activatedResBorrowRight =>
    intros; trivial
  case resLoan =>
    intro Γ ε Α inside v c res vis ℓ a₀ b₀ α β p f ts hv ht hc hf ih0 rfl hc
    have ih := ih0 rfl hc
    subst hv
    have hf' := ForgettableGhost.substT σ hf
    have ht' := SubtypeMixed.substT_kill σ α ht
    rw [← ToBC.substLifetimes σ (v := c) rfl] at ht'
    simp only [Value.substLifetimes]
    exact .resLoan rfl
      (by simpa only [HasTypeMixed, Finset.image_empty, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.map_rename_ofOpt] using ht')
      (by simpa only [Finset.image_empty] using ih)
      (by simpa only [BC.Value.substLifetimes, latestFuture_substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftVar.map_rename_ofOpt] using hf')
  case resBorrow =>
    intro Γ ε Α inside res_b v ℓ a₀ α b₀ β p f₀ f ts hv hf rfl _
    subst hv
    simp only [Value.substLifetimes]
    exact .resBorrow rfl (by
      simpa only [BC.Value.substLifetimes, latestFuture_substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftVar.map_rename_ofOpt] using
        ForgettableGhost.substT σ hf)
  case cyclicResLoan =>
    intro Γ ε Α inside v c vis ℓ A b₀ β f ts hv hf rfl _
    subst hv
    simp only [Value.substLifetimes]
    exact .cyclicResLoan rfl (by
      simpa only [BC.Value.substLifetimes, latestFuture_substLifetimes, Option.map_some,
        BC.LftVar.rename] using
        ForgettableGhost.substT σ hf)
  case cyclicResBorrow =>
    intro Γ ε Α inside v ℓ A b₀ β f₀ f p ts hv hf rfl _
    subst hv
    simp only [Value.substLifetimes]
    exact .cyclicResBorrow rfl (by
      simpa only [BC.Value.substLifetimes, latestFuture_substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftVar.map_rename_ofOpt] using
        ForgettableGhost.substT σ hf)
  case activatedResLoan =>
    intro Γ ε Α inside v c α β p t f hv hf hc ih0 rfl hc
    have ih := ih0 rfl hc
    subst hv
    simp only [Value.substLifetimes]
    exact .activatedResLoan rfl
      (by simpa only [BC.Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.map_rename_ofOpt] using
        ForgettableGhost.substT σ hf) ih
  case activatedResBorrow =>
    intro Γ ε Α inside v c α β p f hv hf hc ih0 rfl hc
    have ih := ih0 rfl hc
    subst hv
    simp only [Value.substLifetimes]
    exact .activatedResBorrow rfl
      (by simpa only [BC.Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.map_rename_ofOpt] using
        ForgettableGhost.substT σ hf) ih
  case refl => intros; trivial
  case transRule => intros; trivial
  case adt => intros; trivial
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
  case virtualMutLoanRight => intros; trivial
  case fakeMutLoanRight => intros; trivial
  case shrLoanRight => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case cyclicMutLoan => intros; trivial
  case lit =>
    intro Γ ε Α inside v q lv hv rfl _
    subst hv
    simp only [Value.substLifetimes]
    exact .lit rfl
  case var =>
    intro Γ ε Α inside v v_inner name hv hconstraint rfl _
    subst hv
    simp only [Value.substLifetimes]
    exact .var rfl hconstraint
  case tuple =>
    intro Γ ε Α inside v vs hv hcomponents ih rfl hc
    subst hv
    simp only [Value.substLifetimes]
    exact .tuple rfl (fun i hi => by
      have hcomponent := ih i (by simpa using hi) rfl hc
      simpa only [List.getElem_map] using hcomponent)
  case mutBorrow =>
    intro Γ ε Α inside v v_c ℓ β₀ β τ_p_0 τ_p hv hsub
      _ ih0 rfl hc
    have ih := ih0 rfl hc
    subst hv
    have hsub' := SubtypeMixed.substT_kill σ β hsub
    rw [← ToBC.substLifetimes σ (v := v_c) rfl] at hsub'
    simp only [Finset.image_empty] at ih
    simp only [Value.substLifetimes]
    exact .mutBorrow rfl (by simpa only [Finset.image_empty, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.map_rename_ofOpt] using hsub') ih
  case deadMutBorrow =>
    intro Γ ε Α inside v β τ_p_0 τ_p τ_c_0 τ_c hv hforget rfl _
    subst hv
    have hforget' := ForgettableGhost.substT σ hforget
    simp only [Value.substLifetimes]
    exact .deadMutBorrow rfl (by simpa only [BC.Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.map_rename_ofOpt] using hforget')
  case mutLoan =>
    intro Γ ε Α inside v vis ℓ β₀ β τ_f τs hv hforget rfl _
    subst hv
    simp only [Value.substLifetimes]
    exact .mutLoan rfl (by
      simpa [BC.Value.substLifetimes, BC.LftVar.rename,
        latestFuture_substLifetimes] using
        ForgettableGhost.substT σ hforget)
  case cyclicMutLoan =>
    intro Γ ε Α inside v vis ℓ A β τ_f τs hv hforget rfl _
    subst hv
    simp only [Value.substLifetimes]
    exact .cyclicMutLoan rfl (by
      simpa [BC.Value.substLifetimes, BC.LftVar.rename,
        latestFuture_substLifetimes] using
        ForgettableGhost.substT σ hforget)
  case cyclicMutBorrow =>
    intro Γ ε Α inside v v_c ℓ A β τ_p_0 τ_p τ_c_0 τ_c hv hsub hforgetC rfl _
    subst hv
    have hsub' := SubtypeGhost.substT σ hsub
    simp only [Finset.image_empty] at hsub'
    simp only [Value.substLifetimes]
    exact .cyclicMutBorrow rfl hsub'
      (ForgettableGhost.substT σ hforgetC)
  case virtualMutLoan =>
    intro Γ ε Α inside v v_inner β₀ β τ_f τs hv hforget _ ih0 rfl hc
    have ih := ih0 rfl hc
    subst hv
    simp only [Value.substLifetimes]
    exact .virtualMutLoan rfl (by
      simpa [BC.Value.substLifetimes, BC.LftVar.rename,
        latestFuture_substLifetimes] using
        ForgettableGhost.substT σ hforget) ih
  case fakeMutLoan =>
    intro Γ ε Α inside v v_inner β hv hallow _ ih0 rfl hc
    have ih := ih0 rfl hc
    subst hv
    simp only [Value.substLifetimes]
    exact .fakeMutLoan rfl
      (hallow.imp_right (fun hd => by
        simpa only [BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.map_rename_ofOpt] using BC.LftDead.substLifetimesTight σ hd)) ih
  case shrLoan =>
    /- Forgettable-SharedLoan: the subsumption disjunct travels with the index,
       as in the BC-side case. -/
    intro Γ ε Α inside v v_inner vis ℓ β hv hallow _ ih0 rfl hc
    have ih := ih0 rfl hc
    subst hv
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
    intro Γ ε Α inside v ℓ β₀ τ₀ β τ hv rfl _
    subst hv
    simp only [Value.substLifetimes]
    exact .shrBorrow rfl
  case deadShrBorrow =>
    intro Γ ε Α inside v β τ₀ τ hv rfl _
    subst hv
    simp only [Value.substLifetimes]
    exact .deadShrBorrow rfl
  case box =>
    intro Γ ε Α inside v v_inner hv _ ih0 rfl hc
    have ih := ih0 rfl hc
    subst hv
    simp only [Value.substLifetimes]
    exact .box rfl ih
  case adt =>
    intro Γ ε Α inside v T T_d n cns αs τs vs
      hv hd hshape hlenτ hm hlenvs hclause hfields ih rfl hc
    subst hv
    simp only [Value.substLifetimes]
    refine .adt rfl hd (by simpa only [Option.map_eq_none_iff] using hshape)
      (by simpa using hlenτ) hm
      (by simpa using hlenvs)
      (fun hc => ?_) (fun k hk => by
      have hs := ih k (by simpa using hk) rfl hc
      simpa only [List.getElem_map] using hs)
    obtain ⟨lfts, he, hα, hhead⟩ := hclause hc
    exact ⟨lfts.map (Option.map σ), by simp only [he, Option.map_some],
      by simpa only [List.length_map] using hα,
      by simpa [BC.Value.substLifetimes, Function.comp_def, BC.LftVar.map_rename_ofOpt] using
        ForgettableGhost.substT σ hhead⟩
  case bot =>
    intro Γ ε Α inside v v_inner τ hv rfl _
    subst hv
    cases v_inner with
    | none =>
        simp only [Value.substLifetimes]
        exact .bot rfl
    | some w =>
        simp only [Value.substLifetimes]
        exact .bot rfl

private theorem ForgettableGhostPol.substT_pm {Δ : TyVarCtx} (σ : Lifetime → Lifetime)
    {Γ : LftCtx} [LftSubstCompat σ Γ.toLftCtx] {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : ForgettableGhostPol D Δ Γ (.pm Γ) Α inside τ) :
    ForgettableGhostPol D Δ (LftCtx.substLifetimesTight σ Γ) (.pm (LftCtx.substLifetimesTight σ Γ))
      (Α.image (Option.map σ)) inside (τ.substLifetimes σ) :=
  substTightPolBlock.2 h σ _ _ rfl
    ⟨_, inferInstance, rfl, rfl, fun _ _ _ ha => Finset.mem_image_of_mem (Prod.map _ _) ha⟩

/-- `SubtypeMixed.substT_kill` for a premise protected in `Γ` (RC-16a). -/
private theorem SubtypeMixed.substT_kill_pm {Δ : TyVarCtx} (σ : Lifetime → Lifetime)
    {Γ : LftCtx} [LftSubstCompat σ Γ.toLftCtx] (β : Option Lifetime) {Α : BC.LftSet}
    {τ τ' : BC.Value} (h : SubtypeMixed D Δ (Γ.kill β) Γ.ghosts (.pm Γ) Α τ τ') :
    SubtypeMixed D Δ ((LftCtx.substLifetimesTight σ Γ).kill (β.map σ))
      (LftCtx.substLifetimesTight σ Γ).ghosts (.pm (LftCtx.substLifetimesTight σ Γ))
      (Α.image (Option.map σ)) (τ.substLifetimes σ) (τ'.substLifetimes σ) :=
  SubtypeMixed.substLifetimesTight_pm_prot h σ (by
    change (BC.LftCtx.substLifetimesTight σ Γ.toLftCtx).kill (β.map σ) =
      BC.LftCtx.substLifetimesTight σ (Γ.toLftCtx.kill β)
    exact (BC.LftCtx.substLifetimesTight_kill σ Γ.toLftCtx β).symm) rfl

private theorem ForgettablePol.substLifetimes_pm {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}
    [hcompat : LftSubstCompat σ Γ.toLftCtx]
    {v : Value} (h : ForgettablePol D Δ Γ (.pm Γ) Α inside v) :
    ForgettablePol D Δ (LftCtx.substLifetimesTight σ Γ) (.pm (LftCtx.substLifetimesTight σ Γ))
      (Α.image (Option.map σ)) inside (v.substLifetimes σ) := by
  suffices H : (Polarity.pm Γ = .pm Γ) → ∀ (hc : LftSubstCompat σ Γ.toLftCtx),
      ForgettablePol D Δ (LftCtx.substLifetimesTight σ Γ) (.pm (LftCtx.substLifetimesTight σ Γ))
        (Α.image (Option.map σ)) inside (v.substLifetimes σ) from H rfl hcompat
  apply ForgettablePol.rec (t := h)
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun Γ ε Α inside v _ => ε = .pm Γ → ∀ (hc : LftSubstCompat σ Γ.toLftCtx),
      ForgettablePol D Δ (LftCtx.substLifetimesTight σ Γ) (.pm (LftCtx.substLifetimesTight σ Γ))
        (Α.image (Option.map σ)) inside (v.substLifetimes σ))
  case fnPtr => intros; trivial
  case fnPtr =>
      intros
      rename_i hv _ _
      subst hv
      simp only [Value.substLifetimes]
      exact .fnPtr rfl
  case literalValue | symbolicElim | symbolicSubtype | ifThenElse =>
    intros; trivial
  case ifThenElse =>
    intro Γ ε Α inside source child s b τ_i_0 τ hv hc ht ih0 rfl hc
    have ih := ih0 rfl hc
    subst hv
    simp only [Value.substLifetimes]
    exact .ifThenElse rfl ih (ForgettableGhostPol.substT_pm σ ht)
  case resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow
  | activatedResLoanLeft | activatedResBorrowLeft | activatedResLoanRight | activatedResBorrowRight =>
    intros; trivial
  case resLoan =>
    intro Γ ε Α inside v c res vis ℓ a₀ b₀ α β p f ts hv ht hc hf ih0 rfl hc
    have ih := ih0 rfl hc
    subst hv
    have hf' := ForgettableGhostPol.substT_pm σ hf
    have ht' := SubtypeMixed.substT_kill_pm σ α ht
    rw [← ToBC.substLifetimes σ (v := c) rfl] at ht'
    simp only [Value.substLifetimes]
    exact .resLoan rfl
      (by simpa only [HasTypeMixed, Finset.image_empty, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.map_rename_ofOpt] using ht')
      (by simpa only [Finset.image_empty] using ih)
      (by simpa only [BC.Value.substLifetimes, latestFuture_substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftVar.map_rename_ofOpt] using hf')
  case resBorrow =>
    intro Γ ε Α inside res_b v ℓ a₀ α b₀ β p f₀ f ts hv hf rfl _
    subst hv
    simp only [Value.substLifetimes]
    exact .resBorrow rfl (by
      simpa only [BC.Value.substLifetimes, latestFuture_substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftVar.map_rename_ofOpt] using
        ForgettableGhostPol.substT_pm σ hf)
  case cyclicResLoan =>
    intro Γ ε Α inside v c vis ℓ A b₀ β f ts hv hf rfl _
    subst hv
    simp only [Value.substLifetimes]
    exact .cyclicResLoan rfl (by
      simpa only [BC.Value.substLifetimes, latestFuture_substLifetimes, Option.map_some,
        BC.LftVar.rename] using
        ForgettableGhostPol.substT_pm σ hf)
  case cyclicResBorrow =>
    intro Γ ε Α inside v ℓ A b₀ β f₀ f p ts hv hf rfl _
    subst hv
    simp only [Value.substLifetimes]
    exact .cyclicResBorrow rfl (by
      simpa only [BC.Value.substLifetimes, latestFuture_substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftVar.map_rename_ofOpt] using
        ForgettableGhostPol.substT_pm σ hf)
  case activatedResLoan =>
    intro Γ ε Α inside v c α β p t f hv hf hc ih0 rfl hc
    have ih := ih0 rfl hc
    subst hv
    simp only [Value.substLifetimes]
    exact .activatedResLoan rfl
      (by simpa only [BC.Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.map_rename_ofOpt] using
        ForgettableGhostPol.substT_pm σ hf) ih
  case activatedResBorrow =>
    intro Γ ε Α inside v c α β p f hv hf hc ih0 rfl hc
    have ih := ih0 rfl hc
    subst hv
    simp only [Value.substLifetimes]
    exact .activatedResBorrow rfl
      (by simpa only [BC.Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.map_rename_ofOpt] using
        ForgettableGhostPol.substT_pm σ hf) ih
  case refl => intros; trivial
  case transRule => intros; trivial
  case adt => intros; trivial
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
  case virtualMutLoanRight => intros; trivial
  case fakeMutLoanRight => intros; trivial
  case shrLoanRight => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case cyclicMutLoan => intros; trivial
  case lit =>
    intro Γ ε Α inside v q lv hv rfl _
    subst hv
    simp only [Value.substLifetimes]
    exact .lit rfl
  case var =>
    intro Γ ε Α inside v v_inner name hv hconstraint rfl _
    subst hv
    simp only [Value.substLifetimes]
    exact .var rfl hconstraint
  case tuple =>
    intro Γ ε Α inside v vs hv hcomponents ih rfl hc
    subst hv
    simp only [Value.substLifetimes]
    exact .tuple rfl (fun i hi => by
      have hcomponent := ih i (by simpa using hi) rfl hc
      simpa only [List.getElem_map] using hcomponent)
  case mutBorrow =>
    intro Γ ε Α inside v v_c ℓ β₀ β τ_p_0 τ_p hv hsub
      _ ih0 rfl hc
    have ih := ih0 rfl hc
    subst hv
    have hsub' := SubtypeMixed.substT_kill_pm σ β hsub
    rw [← ToBC.substLifetimes σ (v := v_c) rfl] at hsub'
    simp only [Finset.image_empty] at ih
    simp only [Value.substLifetimes]
    exact .mutBorrow rfl (by simpa only [Finset.image_empty, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.map_rename_ofOpt] using hsub') ih
  case deadMutBorrow =>
    intro Γ ε Α inside v β τ_p_0 τ_p τ_c_0 τ_c hv hforget rfl _
    subst hv
    have hforget' := ForgettableGhostPol.substT_pm σ hforget
    simp only [Value.substLifetimes]
    exact .deadMutBorrow rfl (by simpa only [BC.Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.map_rename_ofOpt] using hforget')
  case mutLoan =>
    intro Γ ε Α inside v vis ℓ β₀ β τ_f τs hv hforget rfl _
    subst hv
    simp only [Value.substLifetimes]
    exact .mutLoan rfl (by
      simpa [BC.Value.substLifetimes, BC.LftVar.rename,
        latestFuture_substLifetimes] using
        ForgettableGhostPol.substT_pm σ hforget)
  case cyclicMutLoan =>
    intro Γ ε Α inside v vis ℓ A β τ_f τs hv hforget rfl _
    subst hv
    simp only [Value.substLifetimes]
    exact .cyclicMutLoan rfl (by
      simpa [BC.Value.substLifetimes, BC.LftVar.rename,
        latestFuture_substLifetimes] using
        ForgettableGhostPol.substT_pm σ hforget)
  case cyclicMutBorrow =>
    intro Γ ε Α inside v v_c ℓ A β τ_p_0 τ_p τ_c_0 τ_c hv hsub hforgetC rfl _
    subst hv
    have hsub' := SubtypeGhostPol.substT_pm σ hsub
    simp only [Finset.image_empty] at hsub'
    simp only [Value.substLifetimes]
    exact .cyclicMutBorrow rfl hsub'
      (ForgettableGhostPol.substT_pm σ hforgetC)
  case virtualMutLoan =>
    intro Γ ε Α inside v v_inner β₀ β τ_f τs hv hforget _ ih0 rfl hc
    have ih := ih0 rfl hc
    subst hv
    simp only [Value.substLifetimes]
    exact .virtualMutLoan rfl (by
      simpa [BC.Value.substLifetimes, BC.LftVar.rename,
        latestFuture_substLifetimes] using
        ForgettableGhostPol.substT_pm σ hforget) ih
  case fakeMutLoan =>
    intro Γ ε Α inside v v_inner β hv hallow _ ih0 rfl hc
    have ih := ih0 rfl hc
    subst hv
    simp only [Value.substLifetimes]
    exact .fakeMutLoan rfl
      (hallow.imp_right (fun hd => by
        simpa only [BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.map_rename_ofOpt] using BC.LftDead.substLifetimesTight σ hd)) ih
  case shrLoan =>
    /- Forgettable-SharedLoan: the subsumption disjunct travels with the index,
       as in the BC-side case. -/
    intro Γ ε Α inside v v_inner vis ℓ β hv hallow _ ih0 rfl hc
    have ih := ih0 rfl hc
    subst hv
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
    intro Γ ε Α inside v ℓ β₀ τ₀ β τ hv rfl _
    subst hv
    simp only [Value.substLifetimes]
    exact .shrBorrow rfl
  case deadShrBorrow =>
    intro Γ ε Α inside v β τ₀ τ hv rfl _
    subst hv
    simp only [Value.substLifetimes]
    exact .deadShrBorrow rfl
  case box =>
    intro Γ ε Α inside v v_inner hv _ ih0 rfl hc
    have ih := ih0 rfl hc
    subst hv
    simp only [Value.substLifetimes]
    exact .box rfl ih
  case adt =>
    intro Γ ε Α inside v T T_d n cns αs τs vs
      hv hd hshape hlenτ hm hlenvs hclause hfields ih rfl hc
    subst hv
    simp only [Value.substLifetimes]
    refine .adt rfl hd (by simpa only [Option.map_eq_none_iff] using hshape)
      (by simpa using hlenτ) hm
      (by simpa using hlenvs)
      (fun hc => ?_) (fun k hk => by
      have hs := ih k (by simpa using hk) rfl hc
      simpa only [List.getElem_map] using hs)
    obtain ⟨lfts, he, hα, hhead⟩ := hclause hc
    exact ⟨lfts.map (Option.map σ), by simp only [he, Option.map_some],
      by simpa only [List.length_map] using hα,
      by simpa [BC.Value.substLifetimes, Function.comp_def, BC.LftVar.map_rename_ofOpt] using
        ForgettableGhostPol.substT_pm σ hhead⟩
  case bot =>
    intro Γ ε Α inside v v_inner τ hv rfl _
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
    {Γ : BC.LftCtx} {σ : Lifetime → Lifetime} {τ : BC.Value}
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hfrozen : BCValueAllFrozenDeep Γ τ) :
    BCValueAllFrozenDeep Γ (τ.substLifetimes σ) := by
  rw [BC.Value.substLifetimes_eq_mapOpt]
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
  have hbc : ∀ {τs : List BC.Value},
        (∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ) →
        ∀ ρ ∈ τs.map (BC.Value.substLifetimes σ),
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
          | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimes, Value.Frozen]
              exact ⟨hopt hfrozen.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.2.2⟩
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
          | deadShrBorrow α τ₀ τ =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimes, Value.Frozen]
              exact ⟨hopt hfrozen.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2⟩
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
  exact key (sizeOf v + 1) (Nat.lt_succ_self _) hfrozen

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
  have hsub := hle.subtypeRec hD Δ.toBC Γ' ∅ (hwf'.closed _) (hwf.closed _) hwf'.toL hwf.toL
  exact ⟨hsub.1, hsub.2, BC.Subtype.toSharedRec hD hsub.1 hwf'.toL,
    BC.Subtype.toSharedRec hD hsub.2 hwf.toL⟩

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
    callability is transported along the renaming (`CallableAt.mapOpt`); the forget
    clauses through the modified renaming of the opened context
    (`LftSubstCompat.fnPtr_renaming`); the `γ`-instances from those at a lifetime `γ₀`
    fresh for everything, renamed along `σ` extended by `γ₀ ↦ γ`
    (`LftSubstCompat.freshBelow_renaming`). The validity of the pointer's lifetimes is
    needed: a dead lifetime of the type arguments or of the pinned type could be
    identified with others (investigation report, item 6). -/
private theorem Value.WellFormed.fnPtr_substLifetimes {Δ : TyVarCtx} (hD : D.WellFormed)
    (σ : Lifetime → Lifetime)
    {Γ : LLBCA.LftCtx}
    (hcompat : LftSubstCompat σ Γ)
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead)
    (hvv : (Value.fnPtr f τs τ_fn τ_fn_0).AllValidLifetimes Γ) :
    ((Value.fnPtr f τs τ_fn τ_fn_0).substLifetimes σ).WellFormed D Δ
      (LftCtx.substLifetimesTight σ Γ) (Α.image (Option.map σ))
      allowDead := by
  obtain ⟨-, -, hv₀⟩ := hvv
  obtain ⟨f_d, hf, hlτ, n, C₀, τs_fn, τ', heq, hpin0, hpin, hwτ, hwfs, hsym, hvalid, hmove,
    hforget, hcall, hγ, hw₀, hshape⟩ := h
  subst heq
  have hpin0T := Pin.substT (Δ := Δ) hD σ hpin0
  have hpinT := Pin.substT (Δ := Δ) hD σ hpin
  rw [LftCtx.substLifetimesTight_eq hcompat Γ.frozenLive] at hpin0T hpinT
  rw [LftCtx.substLifetimesTight_eq hcompat Γ.frozenLive]
  simp only [Value.substLifetimes]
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
    · have hd' := hcompat.dead_iff.mpr hd
      rw [if_pos hd]
      simp [LftCtx.toLftCtx_substLifetimes, hd']
    · have hd' : ¬ BC.LftDead (BC.LftCtx.substLifetimes σ Γ.toLftCtx) (α.map σ) :=
        fun h' => hd (hcompat.dead_iff.mp h')
      rw [if_neg hd]
      simp [LftCtx.toLftCtx_substLifetimes, hd']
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
  have hSw : ∀ τ ∈ S, BC.Value.WellFormed D Δ.toBC τ := by
    intro τ hτ
    by_cases had : allowDead = true
    · simp only [S, had, if_true] at hτ
      obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
      exact BC.Value.wellFormed_mapOptLifetimesNoLayout hD _ (hwfs τ₀ hτ₀)
    · simp only [S, had, if_false, Bool.false_eq_true] at hτ
      exact hwfs τ hτ
  rw [BC.Value.substLifetimes_fnPtr] at hpin0T ⊢
  refine ⟨f_d, hf, by simpa using hlτ, n, BC.LftVarConstraint.substLifetimes σ C₀,
    τs_fn.map (BC.Value.substLifetimes σ), τ'.substLifetimes σ, rfl, hpin0T, hpinT,
    BC.Value.WellFormed.renameLifetimes σ hwτ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · -- callability of the instantiation of the mode
    rw [hS]
    intro τ hτ
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    rw [hτσ]
    exact BC.Value.CallableAt.mapOpt (hcall τ₀ hτ₀) hliveOpt
  · -- the `γ`-instances
    rw [hS]
    intro γ hγT j τ_j hj
    obtain ⟨τ₀, hτ₀, rfl⟩ := hmapGet S j τ_j hj
    have hτ₀mem : τ₀ ∈ S := List.mem_of_getElem? hτ₀
    have hlive₀ := BC.Value.lifetimes_allLive (hvalid τ₀ hτ₀mem)
    have hγT' : γ ∉ (Γ.substLifetimes σ).live := BC.LftCtx.fresh_iff.mp hγT
    obtain ⟨γs₀, hγs₀⟩ := BC.Fresh.exists (Γ.lifetimes ∪
      (BC.Value.fnPtr n C₀ τs_fn τ').allLifetimes ∪ τ₀.allLifetimes) 1
    obtain ⟨γ₀, rfl⟩ := List.length_eq_one_iff.mp hγs₀.1
    have hγ₀X := hγs₀.not_mem (List.mem_singleton_self γ₀)
    simp only [Finset.mem_union, not_or, BC.LftCtx.mem_lifetimes_iff_live] at hγ₀X
    obtain ⟨⟨hγ₀Γ, hγ₀C⟩, hγ₀τ⟩ := hγ₀X
    obtain ⟨βs₀', hfr₀', hw', hmv, hfg₀⟩ :=
      hγ γ₀ (BC.LftCtx.fresh_iff.mpr hγ₀Γ) j τ₀ hτ₀
    set τ'₀ := Value.collapse (Γ.extend βs₀' (BC.LftVarConstraint.openFree (βs₀'.map some) C₀))
      γ₀ τ₀ with hτ'₀
    -- re-choose the opened lifetimes away from the layout lifetimes of the type argument
    obtain ⟨βs₀, hfr₀, hinst, hfg⟩ := gammaClause_rechoose (D := D) (Δ := Δ.toBC) (Γ := Γ)
      (γ := γ₀) (X := (BC.Value.fnPtr n C₀ τs_fn τ').allLifetimes ∪ τ'₀.allLifetimes)
      τ₀.allLifetimes (P := f_d.forgetClause j = true)
      (fun x hx => (BC.LftCtx.mem_lifetimes_iff_live Γ).mpr (hlive₀ x hx))
      (fun x hx => Finset.mem_union_right _ hx) (fun x hx => Finset.mem_union_left _ (hCv x hx))
      (by rwa [← Finset.union_assoc]) hτ'₀.symm hfg₀
    obtain ⟨ωs, hωs⟩ := BC.Fresh.exists (Γ.live.image σ ∪ {γ}) 1
    obtain ⟨ω, rfl⟩ := List.length_eq_one_iff.mp hωs.1
    have hω := hωs.not_mem (List.mem_singleton_self ω)
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hω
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
    obtain ⟨σγ', hσγ'₀, hagreeγ', hcγ', himg', -⟩ :=
      hc''.freshBelow_renaming_at hγ₀E (hnotE γ hγT' hγγs) (hnotE ω hω.1 hωγs) hω.2
    have hσγlive : ∀ a, BC.LftLive (Γ.extend βs₀
        (BC.LftVarConstraint.openFree (βs₀.map some) C₀)) a → σγ' a = σ' a := fun a ha =>
      hagreeγ' a (fun he => hγ₀E (he ▸ ha))
        (fun he => hnotE γ hγT' hγγs (he ▸ Finset.mem_image_of_mem σ' ha))
    have hτ₀R : ∀ x ∈ τ₀.allLifetimes, x ∈ {γ₀} ∪ (BC.Value.fnPtr n C₀ τs_fn τ').allLifetimes ∪
        τ'₀.allLifetimes ∪ τ₀.allLifetimes := fun x hx => Finset.mem_union_right _ hx
    have hlτ₀ : ∀ x ∈ τ₀.lifetimes, x ∈ τ₀.allLifetimes := fun x hx =>
      BC.Value.lifetimes_subset_allLifetimes τ₀ hx
    -- the target extension is the renamed source extension
    have hEσ : (Γ.substLifetimes σ).toLftCtx.extend γs₃
        (BC.LftVarConstraint.openFree (γs₃.map some) (BC.LftVarConstraint.substLifetimes σ C₀)) =
        (Γ.extend βs₀ (BC.LftVarConstraint.openFree (βs₀.map some) C₀)).substLifetimes σ' := by
      rw [LftCtx.toLftCtx_substLifetimes, ← hctx₃, hc''.tight_eq]
    -- the collapse of the renamed type argument, as a renaming of a source image
    let σh : Lifetime → Lifetime := fun x => if x = γ₀ then γ else σ x
    let Eσ := (Γ.substLifetimes σ).toLftCtx.extend γs₃
        (BC.LftVarConstraint.openFree (γs₃.map some) (BC.LftVarConstraint.substLifetimes σ C₀))
    let g₁ : Option Lifetime → Option Lifetime := fun α =>
      if BC.collapseLft Eσ γ (α.map σh) = some γ then some γ₀ else α
    have hg₁ : ∀ α, BC.collapseLft Eσ γ (Option.map σh α) = Option.map σh (g₁ α) := by
      intro α
      by_cases h : BC.collapseLft Eσ γ (α.map σh) = some γ
      · simp only [g₁, if_pos h, h, Option.map_some, σh, if_true]
      · simp only [g₁, if_neg h]
        by_cases hd : BC.LftDead Eσ (α.map σh)
        · exact absurd (BC.collapseLft_of_dead hd) h
        · exact BC.collapseLft_of_not_dead hd
    have hσh : τ₀.substLifetimes σ = τ₀.substLifetimes σh :=
      BC.Value.substLifetimes_congr τ₀ fun x hx => by
        have hx₀ : x ≠ γ₀ := fun he => hγ₀τ (he ▸ hx)
        simp only [σh, if_neg hx₀]
    have hB : Value.collapse Eσ γ (τ₀.substLifetimes σ) =
        (τ₀.mapOptLifetimesNoLayout g₁).mapOptLifetimes (Option.map σh) := by
      rw [Value.collapse_eq_bc, hσh, BC.Value.substLifetimes_eq_mapOpt]
      exact BC.Value.mapOptLifetimesNoLayout_mapOpt hg₁ τ₀
    have hA : τ'₀.substLifetimes σγ' =
        (τ₀.mapOptLifetimesNoLayout (BC.collapseLft (Γ.extend βs₀
          (BC.LftVarConstraint.openFree (βs₀.map some) C₀)) γ₀)).mapOptLifetimes
          (Option.map σγ') := by
      rw [← hinst, Value.collapse_eq_bc, BC.Value.substLifetimes_eq_mapOpt]
      rfl
    have hτ₀w : BC.Value.WellFormed D Δ.toBC τ₀ := hSw τ₀ hτ₀mem
    have hAB : BC.Value.LayoutEquivalent D (τ'₀.substLifetimes σγ')
        (Value.collapse Eσ γ (τ₀.substLifetimes σ)) := by
      rw [hA, hB]
      refine BC.Value.layoutEquivalent_mapNoLayout_mapOpt hD τ₀ hτ₀w.toL hτ₀w.closed _ _ _ _
        ?_ fun x hx => ?_
      · rw [← hg₁]
        simp [hσγ'₀]
      · rw [← hg₁]
        have hx₀ : x ≠ γ₀ := fun he => hγ₀τ (he ▸ hlτ₀ x hx)
        have hxR := hτ₀R x (hlτ₀ x hx)
        have hdiff : BC.LftDead Eσ (some (σ x)) ↔ BC.LftDead (Γ.extend βs₀
            (BC.LftVarConstraint.openFree (βs₀.map some) C₀)) (some x) := by
          change BC.LftDead (Γ.substLifetimes σ |>.toLftCtx.extend γs₃
            (BC.LftVarConstraint.openFree (γs₃.map some)
              (BC.LftVarConstraint.substLifetimes σ C₀))) (some (σ x)) ↔ _
          rw [hEσ, ← hagree₃ x hxR]
          exact hc''.dead_iff (a := some x)
        simp only [Option.map_some, σh, if_neg hx₀]
        by_cases hd : BC.LftDead (Γ.extend βs₀
            (BC.LftVarConstraint.openFree (βs₀.map some) C₀)) (some x)
        · rw [BC.collapseLft_of_dead hd, BC.collapseLft_of_dead (hdiff.mpr hd)]
          simp [hσγ'₀]
        · rw [BC.collapseLft_of_not_dead hd, BC.collapseLft_of_not_dead (fun h => hd (hdiff.mp h))]
          have hxl : BC.LftLive (Γ.extend βs₀
              (BC.LftVarConstraint.openFree (βs₀.map some) C₀)) x := by
            by_contra hn
            exact hd (.mem hn)
          simp [hσγlive x hxl, hagree₃ x hxR]
    have hAw : BC.Value.WellFormed D Δ.toBC (τ'₀.substLifetimes σγ') :=
      BC.Value.WellFormed.renameLifetimes σγ' (hinst ▸ hw')
    have hBw : BC.Value.WellFormed D Δ.toBC (Value.collapse Eσ γ (τ₀.substLifetimes σ)) := by
      rw [Value.collapse_eq_bc]
      exact BC.Value.WellFormed.collapse hD (BC.Value.WellFormed.renameLifetimes σ hτ₀w)
    refine ⟨γs₃, ?_⟩
    dsimp only
    refine ⟨?_, hBw, fun hm => ?_, fun hc => ?_⟩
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
      · by_cases hxγ : x = γ
        · subst hxγ
          exact Finset.mem_union_right _ (by simp)
        · have hx' : x ∈ (τ₀.substLifetimes σ).allLifetimes := by
            by_contra hn
            rw [Value.collapse_eq_bc] at hx
            refine BC.Value.not_mem_allLifetimes_mapOptNoLayout (fun o ho => ?_) _ hn hx
            unfold BC.collapseLft at ho
            split at ho
            · injection ho with ho
              exact absurd ho.symm hxγ
            · exact ho
          rw [BC.Value.allLifetimes_substLifetimes] at hx'
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem σ (hτ₀R y hy)))
    · -- move clause
      refine (hAB.isMoveable Δ.toBC).mp ?_
      rw [BC.Value.substLifetimes_eq_mapOpt]
      exact BC.Value.isMoveable.mapOpt rfl _ (hinst ▸ hmv hm)
    · -- forget clause
      have hF₁ := BC.Forgettable.substLifetimes (Δ := Δ) σγ' (hcompat := hcγ') (hfg hc)
      rw [hcγ'.tight_eq, himg', ← hc''.tight_eq, hctx₃, Finset.image_empty] at hF₁
      exact BC.Value.LayoutEquivalent.forgettable hD hAB hAw hBw.toL hBw.closed hF₁
  · rw [← BC.Value.substLifetimes_fnPtr]
    exact BC.Value.WellFormed.renameLifetimes σ hw₀
  · obtain ⟨n₂, C₂, τs₂, τ₂, rfl⟩ := hshape
    exact ⟨_, _, _, _, BC.Value.substLifetimes_fnPtr σ n₂ C₂ τs₂ τ₂⟩

private theorem Value.WellFormed.substLifetimes (hD : D.WellFormed) {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : LLBCA.LftCtx}
    (hcompat : LftSubstCompat σ Γ)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hfrozenLive : Γ.frozen ⊆ Γ.live)
    (htyFrozen : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ → τ.AllFrozen Γ)
    {Α : BC.LftSet} {allowDead : Bool}
    {v : Value} (h : v.WellFormed D Δ Γ Α allowDead) (hval : v.AllValidLifetimes Γ) :
    (v.substLifetimes σ).WellFormed D Δ
      (LftCtx.substLifetimesTight σ Γ) (Α.image (Option.map σ)) allowDead := by
  have key : ∀ n (v : Value) (Α : BC.LftSet) (allowDead : Bool), sizeOf v < n →
      Value.AllValidLifetimes Γ v → Value.WellFormed D Δ Γ Α v allowDead →
      Value.WellFormed D Δ (LftCtx.substLifetimesTight σ Γ)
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
              SharedSubtypeGhost.substT σ h.2.2.2.1,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2.2⟩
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
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2.2.2.2.2.2.2.1,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
            · exact (ih c _ allowDead (by simp at hsize; omega) hval.2.2.2.2.1 h.2.2.2.1).change_alpha
                (BC.LftSet.filterLe_image_subst_retarget σ)
            · intro he
              obtain ⟨hd, ht, hf⟩ := h.2.2.2.2.2.2.2.1 he
              refine ⟨BC.LftDead.substLifetimesTight σ hd, ?_, ?_⟩
              · simpa only [Finset.image_empty] using HasTypeGhostPol.substT_pm σ ht
              · simpa only [Finset.image_empty] using ForgettablePol.substLifetimes_pm σ hf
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
            · exact (subtypeSequence.substLifetimes σ h.2.2.2.2.1).retarget_alpha
                (BC.LftSet.filterLe_image_subst_retarget σ)
            · simpa only [latestFuture_substLifetimes] using
                BC.Compat.substLifetimes σ h.2.2.2.2.2.1
            · simpa only [Finset.image_empty] using
                SubtypeGhostPol.substT_pm σ h.2.2.2.2.2.2.1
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
                HasTypeGhostPol.substT_pm σ h.2.2.2
        | activatedResBorrow α p β f b =>
            simp only [Value.substLifetimes, Value.WellFormed, BC.LftVar.monadLift_eq_ofOpt,
              ← BC.LftVar.map_rename_ofOpt] at h ⊢
            refine ⟨?_, ih b Α allowDead (by simp at hsize; omega) hval.2.2.1 h.2.1,
              ?_⟩
            · simpa only [BC.Value.substLifetimes] using
                BC.Value.WellFormed.renameLifetimes σ h.1
            · simpa only [BC.Value.substLifetimes] using
                HasTypeGhostPol.substT_pm σ h.2.2
        | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            refine ⟨BC.LftLe.substLifetimesTight σ h.1,
              fun he => BC.LftDead.substLifetimesTight σ (h.2.1 he),
              subtypeSequence.substLifetimes σ h.2.2.1, ?_, ?_,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2.2.2.1, ?_⟩
            · exact ih c Α_c true (by simp at hsize; omega) hval.2.2.2.1 h.2.2.2.1
            · simpa only [Finset.image_empty] using
                ForgettablePol.substLifetimes_pm σ h.2.2.2.2.1
            · intro t ht
              obtain ⟨t, hmem, rfl⟩ := List.mem_map.mp ht
              exact BC.Value.WellFormed.renameLifetimes σ (h.2.2.2.2.2.2 t hmem)
        | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
            simp only [Value.substLifetimes, Value.WellFormed, 
              ] at h ⊢
            refine ⟨BC.LftLe.substLifetimesTight σ h.1,
              (CyclicCover.substLifetimes σ h.2.1).retarget
                (BC.LftSet.filterLe_image_subst_retarget σ), ?_, ?_, ?_,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2.2.2.1,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2.2.2.2.1, ?_⟩
            · simpa only [latestFuture_substLifetimes] using
                BC.Compat.substLifetimes σ h.2.2.1
            · simpa only [Finset.image_empty] using
                SubtypeGhostPol.substT_pm σ h.2.2.2.1
            · exact (subtypeSequence.substLifetimes σ h.2.2.2.2.1).retarget_alpha
                (BC.LftSet.filterLe_image_subst_retarget σ)
            · intro t ht
              obtain ⟨t, hmem, rfl⟩ := List.mem_map.mp ht
              exact BC.Value.WellFormed.renameLifetimes σ (h.2.2.2.2.2.2.2 t hmem)
        | lit =>
            simp only [Value.substLifetimes, Value.WellFormed]
        | fnPtr f τs τ_fn τ_fn_0 =>
            exact Value.WellFormed.fnPtr_substLifetimes hD σ hcompat h hval
        | var name inner =>
            obtain ⟨τ, hlookup, hwfInner, htype, hfrozen, hwfτ, hforget⟩ := h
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
              HasTypeGhost.substT σ htype
            have htype' :
                HasTypeGhost D Δ (LftCtx.substLifetimesTight σ Γ)
                  (Α.image (Option.map σ)) (inner.substLifetimes σ) τ :=
              SubtypeMixed.transRule htypeSub (SubtypeMixed.of_bc
                (BC.Value.AllFrozen.substEquiv hD hfixes
                  (htyFrozen hlookup) hwfτ).1.of_empty_alpha)
            have hfrozen' :
                (inner.substLifetimes σ).Frozen
                  (BC.LftCtx.substLifetimesTight σ Γ) :=
              hfrozenSub.mono (fun _ hα =>
                hcompat.mem_frozen hfixes hfrozenLive hα)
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
                Values.WellFormed D Δ (LftCtx.substLifetimesTight σ Γ)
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
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2.1, ?_⟩
            intro υ hυ
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ
            exact BC.Value.WellFormed.renameLifetimes σ (h.2.2.2.2 w hw)
        | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
            simp only [Value.substLifetimes, Value.WellFormed, 
              ] at h ⊢
            have hinner := (ih v _ _ (by simp_all; omega) hval.2.2.2.2 h.2.2.2.1).change_alpha
              (BC.LftSet.filterLe_image_subst_retarget σ)
            exact ⟨BC.LftLe.substLifetimesTight σ h.1,
              CompatType.substLifetimes σ h.2.1,
              by simpa only [Finset.image_empty] using
                SubtypeGhost.substT σ h.2.2.1,
              hinner,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2.2⟩
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
            simp only [Value.substLifetimes, Value.WellFormed, 
              ] at h ⊢
            exact ⟨BC.Compat.substLifetimes σ h.1,
              BC.LftDead.substLifetimesTight σ h.2.1,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.1,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2.1,
              by simpa only [Finset.image_empty] using
                SubtypeGhost.substT σ h.2.2.2.2.1,
              SharedSubtypeCore.substT σ h.2.2.2.2.2.1,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2.2.2.2⟩
        | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
            simp only [Value.substLifetimes, Value.WellFormed, 
              ] at h ⊢
            refine ⟨fun hhidden =>
                BC.LftDead.substLifetimesTight σ (h.1 hhidden),
              CyclicCover.substLifetimes σ h.2.1,
              subtypeSequence.substLifetimes σ h.2.2.1,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2.1, ?_⟩
            intro υ hυ
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ
            exact BC.Value.WellFormed.renameLifetimes σ (h.2.2.2.2 w hw)
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
            simp only [Value.substLifetimes, Value.WellFormed, 
              ] at h ⊢
            have hty := HasTypeGhostPol.substT_pm σ h.2.2.1
            have hinner := ih v Α_c _ (by simp_all; omega) hval.2.2.2.2.2.2 h.2.2.2.1
            simp only [Finset.image_empty] at hty
            exact ⟨BC.Compat.substLifetimes σ h.1,
              BC.LftDead.substLifetimesTight σ h.2.1,
              hty,
              hinner,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2.2.1,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2.2.2.1,
              by simpa only [Finset.image_empty] using
                SubtypeGhost.substT σ h.2.2.2.2.2.2.1,
              SharedSubtypeCore.substT σ h.2.2.2.2.2.2.2.1,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2.2.2.2.2.2⟩
        | virtualMutLoan α₀ α v τ_f τs =>
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            have hty :=
              HasTypeGhostPol.substT_kill_pm σ _ h.2.2.1
            have hforgetInner :=
              ForgettablePol.substLifetimes_pm σ h.2.2.2.2.1
            simp only [Finset.image_empty] at hforgetInner
            refine ⟨ih v Α _ (by simp_all; omega) hval.2.2.1 h.1,
              BC.LftLe.substLifetimesTight σ h.2.1,
              hty,
              subtypeSequence.substLifetimes σ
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
            exact ⟨BC.LftLe.substLifetimesTight σ h.1,
              SharedSubtypeGhostPol.substT σ h.2.1,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.1,
              BC.Value.WellFormed.renameLifetimes σ h.2.2.2⟩
        | deadShrBorrow α τ₀ τ =>
            simp only [Value.substLifetimes, Value.WellFormed, 
              ] at h ⊢
            exact ⟨BC.LftDead.substLifetimesTight σ h.1,
              BC.Value.WellFormed.renameLifetimes σ h.2.1,
              SharedSubtypeGhostPol.substT σ h.2.2.1,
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
                exact ⟨ForgettablePol.substLifetimes_pm σ h.1,
                  CompatType.substLifetimes σ h.2.1,
                  ih v Α _ (by simp_all; omega) hval h.2.2.1,
                  BC.Value.WellFormed.renameLifetimes σ h.2.2.2⟩
        | adt T nn cns αs τs vs =>
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            obtain ⟨⟨T_d, hd, hshape, hlenα, hlenτ, hnlt, hf⟩,
              hvals⟩ := h
            have hvalues : ∀ vs : List Value, Values.AllValidLifetimes Γ vs →
                Values.WellFormed D Δ Γ Α vs allowDead → sizeOf vs < n →
                Values.WellFormed D Δ (LftCtx.substLifetimesTight σ Γ)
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
                have htk := HasTypeGhostPol.substT_pm σ
                  (htyped hcns k (by simpa using hk) (by simpa using hk'))
                simpa only [List.getElem_map] using htk
            · intro τ hτ
              obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
              exact BC.Value.WellFormed.renameLifetimes σ (hvals.2 τ₀ hτ₀)
  exact key (sizeOf v + 1) v Α allowDead (Nat.lt_succ_self _) hval h

private theorem SharedSubtypeVTP.substLifetimes {Δ : TyVarCtx} (hD : D.WellFormed)
    (σ : Lifetime → Lifetime)
    {Γ_b Γ : LLBCA.LftCtx} {v : Value} {τ : BC.Value}
    [hcompatb : LftSubstCompat σ Γ_b] [hcompat : LftSubstCompat σ Γ]
    (h : SharedSubtypeVTP Γ_b D Δ Γ v τ) :
    SharedSubtypeVTP (LftCtx.substLifetimesTight σ Γ_b) D Δ (LftCtx.substLifetimesTight σ Γ)
      (v.substLifetimes σ) (τ.substLifetimes σ) := by
  induction h generalizing hcompat with
  | symbolicElim hv ht hs ih =>
      subst hv; subst ht
      simp only [Value.substLifetimes, BC.Value.substLifetimes] at ih ⊢
      exact .symbolicElim rfl rfl ih
  | symbolicSubtype hv ht hs ih =>
      subst hv; subst ht
      simp only [Value.substLifetimes, BC.Value.substLifetimes] at ih ⊢
      exact .symbolicSubtype rfl rfl ih
  | ifThenElseTrue hv ht hc hi ih =>
      subst hv; subst ht
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .ifThenElseTrue rfl rfl ih (SharedSubtypeGhost.substT σ hi)
  | ifThenElseFalse hv ht hi hc ih =>
      subst hv; subst ht
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .ifThenElseFalse rfl rfl (SharedSubtypeGhost.substT σ hi) ih
  | resLoan hv ha hb hp hc hm hs ih =>
      subst hv
      simp only [Value.substLifetimes]
      have hs' := SharedSubtypeGhostPol.substT σ hs
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename] at hs'
      exact .resLoan rfl (BC.LftLe.substLifetimesTight σ ha)
        (BC.LftLe.substLifetimesTight σ hb) (BC.Compat.substLifetimes σ hp)
        ih (List.mem_map.mpr ⟨_, hm, rfl⟩) hs'
  | resBorrow hv ha hb hm hf hs =>
      subst hv
      simp only [Value.substLifetimes]
      have hs' := SharedSubtypeGhostPol.substT σ hs
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename] at hs'
      exact .resBorrow rfl (BC.LftLe.substLifetimesTight σ ha)
        (BC.LftLe.substLifetimesTight σ hb) (List.mem_map.mpr ⟨_, hm, rfl⟩)
        (SharedSubtypeGhostPol.substT σ hf) hs'
  | cyclicResLoan hv hb hm hs =>
      subst hv
      simp only [Value.substLifetimes]
      have hs' := SharedSubtypeGhostPol.substT σ hs
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename] at hs'
      exact .cyclicResLoan rfl (BC.LftLe.substLifetimesTight σ hb)
        (List.mem_map.mpr ⟨_, hm, rfl⟩) hs'
  | cyclicResBorrow hv ht hb hm hf hc =>
      subst hv; subst ht
      simp only [Value.substLifetimes, BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .cyclicResBorrow rfl rfl (BC.LftLe.substLifetimesTight σ hb)
        (List.mem_map.mpr ⟨_, hm, rfl⟩) (SharedSubtypeGhostPol.substT σ hf)
        (SharedSubtypeGhostPol.substT σ hc)
  | activatedResLoan hv ht hd hp hc hi ih =>
      subst hv; subst ht
      simp only [Value.substLifetimes, BC.Value.substLifetimes, ← bindFree_map_rename]
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename] at ih
      exact .activatedResLoan rfl rfl (BC.LftDead.substLifetimesTight σ hd)
        (BC.Compat.substLifetimes σ hp) (SharedSubtypeGhost.substT σ hc) ih
  | activatedResBorrow hv ht hi ih =>
      subst hv; subst ht
      simp only [Value.substLifetimes, BC.Value.substLifetimes, ← bindFree_map_rename]
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename] at ih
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
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename] at ih
      exact .resLoanDeadRight rfl (BC.LftDead.substLifetimesTight σ hd)
        (BC.Compat.substLifetimes σ hp) (BC.Compat.substLifetimes σ hf) ih
  | resBorrowRight ht hi ih =>
      subst ht
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename] at ih
      exact .resBorrowRight rfl ih
  | lit hv hτ hs =>
      subst_vars
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .lit rfl rfl (by simpa only [BC.Value.substLifetimes] using
        SharedSubtypeGhost.substT σ hs)
  | fnPtr hv hτ hs =>
      subst_vars
      simp only [Value.substLifetimes]
      have hs' := PinProt.substT (Δ := Δ) hD σ hs
      exact .fnPtr rfl (by simp only [BC.Value.substLifetimes]; exact rfl) hs'
  | var hv hτ hcontains =>
      subst_vars
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .var rfl rfl hcontains
  | tuple hv hτ hlen hcomponents ih =>
      subst_vars
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .tuple rfl rfl (by simpa) (fun i hi => by
        have hcomponent := ih i (by simpa using hi)
        simpa only [List.getElem_map] using hcomponent)
  | mutBorrow hv hτ hle hc _ ih =>
      subst_vars
      simp only [Value.substLifetimes, BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .mutBorrow rfl rfl
        (BC.LftLe.substLifetimesTight σ hle)
        (SharedSubtypeGhost.substT σ hc) ih
  | deadMutBorrow hv hτ hle hp hc =>
      subst_vars
      simp only [Value.substLifetimes, BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .deadMutBorrow rfl rfl
        (BC.LftLe.substLifetimesTight σ hle)
        (SharedSubtypeGhost.substT σ hp)
        (SharedSubtypeCore.substT σ hc)
  | shrBorrow hv hτ hle hshared =>
      subst_vars
      simp only [Value.substLifetimes, BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .shrBorrow rfl rfl
        (BC.LftLe.substLifetimesTight σ hle)
        (SharedSubtypeGhostPol.substT σ hshared)
  | deadShrBorrow hv hτ hle hshared =>
      subst_vars
      simp only [Value.substLifetimes, BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .deadShrBorrow rfl rfl
        (BC.LftLe.substLifetimesTight σ hle)
        (SharedSubtypeGhostPol.substT σ hshared)
  | mutLoan hv hle hmem hshared =>
      subst_vars
      have hshared' :=
        SharedSubtypeGhostPol.substT σ hshared
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename] at hshared'
      simp only [Value.substLifetimes]
      exact .mutLoan rfl
        (BC.LftLe.substLifetimesTight σ hle)
        (List.mem_map.mpr ⟨_, hmem, rfl⟩)
        hshared'
  | virtualMutLoan hv hle hmem hshared =>
      subst_vars
      have hshared' :=
        SharedSubtypeGhostPol.substT σ hshared
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename] at hshared'
      simp only [Value.substLifetimes]
      exact .virtualMutLoan rfl
        (BC.LftLe.substLifetimesTight σ hle)
        (List.mem_map.mpr ⟨_, hmem, rfl⟩)
        hshared'
  | cyclicMutLoan hv hmem hshared =>
      subst_vars
      have hshared' :=
        SharedSubtypeGhostPol.substT σ hshared
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename] at hshared'
      simp only [Value.substLifetimes]
      exact .cyclicMutLoan rfl
        (List.mem_map.mpr ⟨_, hmem, rfl⟩)
        hshared'
  | cyclicMutBorrow hv hτ hge hp hc =>
      subst_vars
      simp only [Value.substLifetimes, BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .cyclicMutBorrow rfl rfl
        (BC.LftLe.substLifetimesTight σ hge)
        (SharedSubtypeGhost.substT σ hp)
        (SharedSubtypeCore.substT σ hc)
  | fakeMutLoan hv hτ hle _ ih =>
      subst_vars
      simp only [Value.substLifetimes, BC.Value.substLifetimes, ← bindFree_map_rename]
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
      simp only [Value.substLifetimes, BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .shrLoan rfl rfl ih
  | box hv hτ _ ih =>
      subst_vars
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .box rfl rfl ih
  | botBot hv hτ hc =>
      subst_vars
      rename_i v_inner τ₀ τ_b
      cases v_inner with
      | none =>
          simp only [Value.substLifetimes, BC.Value.substLifetimes]
          exact .botBot rfl rfl (BC.Compat.substLifetimes σ hc)
      | some w =>
          simp only [Value.substLifetimes, BC.Value.substLifetimes]
          exact .botBot rfl rfl (BC.Compat.substLifetimes σ hc)
  | botEnter hv _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .botEnter rfl ih
  | bot hτ hc =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .bot rfl (CompatType.substLifetimes σ hc)
  | shrLoanLeft hv _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .shrLoanLeft rfl ih
  | mutLoanRight hτ _ ih =>
      subst_vars
      have ih := ih (hcompat := inferInstance)
      rw [LftCtx.substLifetimesTight_kill_eq] at ih
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .mutLoanRight rfl ih
  | shrLoanRight hτ _ ih =>
      subst_vars
      simp only [BC.Value.substLifetimes, ← bindFree_map_rename]
      exact .shrLoanRight rfl ih
  | adt hv hτ hd hα hlenτ hargs hm hfield hlen _ ih =>
      subst hv
      subst hτ
      subst hfield
      simp only [Value.substLifetimes, BC.Value.substLifetimes, map_rename_map_ofOpt]
      /- `SharedSubtype-Adt`'s header premise is a context-free `BC.Compat`,
         and substituting the lifetimes of the target arguments substitutes them
         in the declared field types (`fieldTypes_substLifetimes`). -/
      refine .adt rfl rfl hd (by simpa using hα) (by simpa using hlenτ)
        (fun j hj => ?_) hm
        (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) rfl)
        (by simpa using hlen) (fun k hk hk' => ?_)
      · simpa only [List.getElem_map] using
          BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hf := ih k (by simpa using hk) (by simpa using hk')
        simpa only [List.getElem_map] using hf
  | cons hv hτ hlenτ hargs hlen _ ih =>
      subst_vars
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_) (by simpa) (fun k hk => ?_)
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
  | .deadMutBorrow _ _ _ _ _ => none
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
  | .adt _ _ _ _ _ υs => match p with | .field f => υs[f]? | _ => none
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
  | shrLoan | box | adt | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
  | ifThenElse =>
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
  | cyclicResBorrow | fnPtr => simp [Value.substLifetimes] at h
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
  | cyclicResBorrow | fnPtr => simp [Value.substLifetimes] at h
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
  | cyclicResBorrow | fnPtr => simp [Value.substLifetimes] at h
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
  | cyclicResBorrow | fnPtr => simp [Value.substLifetimes] at h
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
  | cyclicResBorrow | fnPtr => simp [Value.substLifetimes] at h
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
        | adt T n? cns αs τs vs =>
            simp only [Value.substLifetimes]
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
                simpa only [Option.map_none, Value.AllValidLifetimes] using
                  hvals vs h (by simp at hsize ⊢; omega)
            | some lfts =>
                simp only [Option.map_some, Value.AllValidLifetimes] at h ⊢
                refine ⟨hlft lfts h.1, ?_,
                  hvals vs h.2.2 (by simp at hsize ⊢; omega)⟩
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

/-- `relatedMutb.substLifetimes` in the typing context of an LLBCα context. -/
private theorem relatedMutb.substLifetimesG {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : LLBCA.LftCtx} {α_l₀ α_b₀ : Lifetime}
    [hcompat : LftSubstCompat σ Γ.toLftCtx]
    {τ_f τ_p : BC.Value}
    (h : relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p) :
    relatedMutb D Δ (LLBCA.LftCtx.substLifetimesTight σ Γ)
      (σ α_l₀) (σ α_b₀)
      (τ_f.substLifetimes σ) (τ_p.substLifetimes σ) :=
  ⟨congrArg σ h.1,
    SubtypeGhostPol.substT_pm σ h.2⟩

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
  | box | adt | ifThenElse | fnPtr => simp only [Value.substLifetimes, reduceCtorEq] at h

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
  | box | adt | fnPtr => simp only [Value.substLifetimes, reduceCtorEq] at h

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
  | ifThenElse | fnPtr =>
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
  | deadMutBorrow | deadShrBorrow => simp only [Value.substLifetimes, reduceCtorEq] at h
  | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrBorrow | resLoan | resBorrow | activatedResLoan
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box | adt | ifThenElse | fnPtr =>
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
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box | adt | ifThenElse | fnPtr =>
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
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box | adt | ifThenElse | fnPtr =>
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
  | activatedResLoan | cyclicResLoan | cyclicResBorrow | box | adt | ifThenElse | fnPtr =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_activatedResLoan {σ : Lifetime → Lifetime}
    {v : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value} {w : Value}
    (h : v.substLifetimes σ = .activatedResLoan α τ_p τ_c β τ_f w) :
    ∃ α' τ_p' τ_c' β' τ_f' w₀, v = .activatedResLoan α' τ_p' τ_c' β' τ_f' w₀ ∧
      w₀.substLifetimes σ = w := by
  cases v with
  | activatedResLoan α' τ_p' τ_c' β' τ_f' w₀ =>
      simp only [Value.substLifetimes, Value.activatedResLoan.injEq] at h
      exact ⟨α', τ_p', τ_c', β', τ_f', w₀, rfl, h.2.2.2.2.2⟩
  | deadMutBorrow | deadShrBorrow => simp only [Value.substLifetimes, reduceCtorEq] at h
  | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resLoan | resBorrow
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box | adt | ifThenElse | fnPtr =>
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
  | activatedResLoan | activatedResBorrow | cyclicResLoan | box | adt | ifThenElse | fnPtr =>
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
  | activatedResLoan | activatedResBorrow | cyclicResBorrow | box | adt | ifThenElse | fnPtr =>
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
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box | adt | ifThenElse | fnPtr =>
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
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box | adt | ifThenElse | fnPtr =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

private theorem Value.substLifetimes_eq_adt {σ : Lifetime → Lifetime}
    {v : Value} {T : String} {n : Nat} {cons : Bool}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {ws : List Value}
    (h : v.substLifetimes σ = .adt T n cons αs? τs ws) :
    ∃ αs?' τs' ws₀, v = .adt T n cons αs?' τs' ws₀ ∧
      ws₀.map (Value.substLifetimes σ) = ws := by
  cases v with
  | adt T' n' cons' αs?' τs' ws₀ =>
      simp only [Value.substLifetimes, Value.adt.injEq] at h
      obtain ⟨rfl, rfl, rfl, -, -, hw⟩ := h
      exact ⟨αs?', τs', ws₀, rfl, hw⟩
  | deadMutBorrow | deadShrBorrow => simp only [Value.substLifetimes, reduceCtorEq] at h
  | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resLoan | resBorrow
  | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box
  | ifThenElse | fnPtr =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

/-- Reflecting a capability-`deref` place evaluation of a substituted
    environment back to the original environment, for the preimage of the
    starting value. The cyclic jumps use the WF pairing of cyclic halves and
    the uniqueness of loans/borrows to recover the original stored sets. -/
private theorem PlaceEval.substLifetimes_inv
    (σ : Lifetime → Lifetime) {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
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

private theorem Env.WellFormedAndLive.substLifetimes {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime)
    (hcompat : LftSubstCompat σ Γ)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (h : Env.WellFormedAndLive D Δ Γ Ω) :
    Env.WellFormedAndLive D Δ (LftCtx.substLifetimesTight σ Γ)
      (Ω.substLifetimes σ) := by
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
            · simpa only [Finset.image_empty] using SubtypeGhostPol.substT_pm σ hp
            · simpa only [Finset.image_empty] using SubtypeGhostPol.substT_pm σ hf
        | deadMutBorrow | deadShrBorrow => simp [Value.substLifetimes] at hv
        | bot opt _ =>
            cases opt with
            | none => simp [Value.substLifetimes] at hv
            | some => simp [Value.substLifetimes] at hv
        | lit | var | tuple | box | adt | mutLoan | mutBorrow | shrLoan | shrBorrow
        | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | resBorrow
        | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | ifThenElse | fnPtr =>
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
            · simpa only [Finset.image_empty] using SubtypeGhostPol.substT_pm σ hp
            · simpa only [Finset.image_empty] using SubtypeGhostPol.substT_pm σ hf
        | deadMutBorrow | deadShrBorrow => simp [Value.substLifetimes] at hv
        | bot opt _ =>
            cases opt with
            | none => simp [Value.substLifetimes] at hv
            | some => simp [Value.substLifetimes] at hv
        | lit | var | tuple | box | adt | mutLoan | mutBorrow | shrLoan | shrBorrow
        | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | resLoan
        | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | ifThenElse | fnPtr =>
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
            · simpa only [Finset.image_empty] using HasTypeGhostPol.substT_pm σ ht
            · simpa only [Finset.image_empty] using SubtypeGhostPol.substT_pm σ hf
        | deadMutBorrow | deadShrBorrow => simp [Value.substLifetimes] at hv
        | bot opt _ =>
            cases opt with
            | none => simp [Value.substLifetimes] at hv
            | some => simp [Value.substLifetimes] at hv
        | lit | var | tuple | box | adt | mutLoan | mutBorrow | shrLoan | shrBorrow
        | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | resLoan
        | activatedResLoan | activatedResBorrow | resBorrow | cyclicResBorrow | ifThenElse | fnPtr =>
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
            · simpa only [Finset.image_empty] using HasTypeGhostPol.substT_pm σ ht
            · simpa only [Finset.image_empty] using SubtypeGhostPol.substT_pm σ hf
        | deadMutBorrow | deadShrBorrow => simp [Value.substLifetimes] at hv
        | bot opt _ =>
            cases opt with
            | none => simp [Value.substLifetimes] at hv
            | some => simp [Value.substLifetimes] at hv
        | lit | var | tuple | box | adt | mutLoan | mutBorrow | shrLoan | shrBorrow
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
      relatedMutb.substLifetimesG σ hrel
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
      relatedMutb.substLifetimesG σ hrel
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
      HasTypeGhostPol.substT_pm σ htype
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
    simpa only [hv_c, Finset.image_empty] using
      HasTypeGhostPol.substT_pm σ htype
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
        SharedSubtypeVTP.substLifetimes h.declsWf σ hsub
  · intro p hp
    rw [Env.bindings_substLifetimes] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨b, v⟩ := q
    exact Value.AllValidLifetimes.substLifetimes hcompat
      (h.allLive (b, v) hq)

private theorem Env.AnonDroppable.substLifetimes {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime)
    [hcompat : LftSubstCompat σ Γ]
    (h : Env.AnonDroppable D Δ Γ Ω) :
    Env.AnonDroppable D Δ (LftCtx.substLifetimesTight σ Γ)
      (Ω.substLifetimes σ) := by
  intro b v hmem hb
  rw [Env.bindings_substLifetimes] at hmem
  obtain ⟨q, hq, heq⟩ := List.mem_map.mp hmem
  obtain ⟨b₀, v₀⟩ := q
  simp only [Prod.mk.injEq] at heq
  obtain ⟨hbinder, hv⟩ := heq
  subst b
  subst v
  simpa using (ForgettablePol.substLifetimes_pm σ
    (inside := false) (h hq hbinder))

private theorem Env.WellFormedAndLive.mono {Δ : TyVarCtx} {Γ Γ' : LLBCA.LftCtx} {Ω : Env}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts)
    (hO1 : TransSub Γ.toLftCtx Γ'.toLftCtx Γ.ghosts Γ'.ghosts) (hgh : Γ.ghosts ⊆ Γ'.ghosts)
    (hfrozen : Γ.frozen ⊆ Γ'.frozen)
    (hDeadBack : ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α)
    (htyVarsFrozen : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ → τ.AllFrozen Γ')
    (htyVarsForget : ∀ {name : String},
      TyVarForget Δ name →
      ∃ τ, Δ.types name = some τ ∧
        BC.Forgettable D BC.TyVarCtx.empty Γ'.frozenOnly ∅ false τ)
    (h : Env.WellFormedAndLive D Δ Γ Ω)
    (hA : AnchorT Γ Γ' := by anchorT_tac) :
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
        exact ⟨ρ, res_b, a, b, p', f₀', f', ts', hb, hp.transport_pm_le hΓΓ' (AlphaRetargetIn.refl _ _) hO1, hf.transport_pm_le hΓΓ' (AlphaRetargetIn.refl _ _) hO1⟩
      rbToRl := by
        intro π res_b ℓ a₀ a b₀ b p f_0 f ts hr
        obtain ⟨ρ, res, vis, α, β, p', f', ts', c, hl, hp, hf⟩ := h.rbToRl hr
        exact ⟨ρ, res, vis, α, β, p', f', ts', c, hl, hp.transport_pm_le hΓΓ' (AlphaRetargetIn.refl _ _) hO1, hf.transport_pm_le hΓΓ' (AlphaRetargetIn.refl _ _) hO1⟩
      crlToCrb := by
        intro π vis ℓ A b₀ b f ts c hr
        obtain ⟨ρ, β, f₀', f', p, ts', hb, ht, hf⟩ := h.crlToCrb hr
        exact ⟨ρ, β, f₀', f', p, ts', hb, ht.transport_pm_le hΓΓ' (AlphaRetargetIn.refl _ _) hO1, hf.transport_pm_le hΓΓ' (AlphaRetargetIn.refl _ _) hO1⟩
      crbToCrl := by
        intro π ℓ A b₀ β f_0 f p ts hr
        obtain ⟨ρ, vis, b, f', ts', c, hl, ht, hf⟩ := h.crbToCrl hr
        exact ⟨ρ, vis, b, f', ts', c, hl, ht.transport_pm_le hΓΓ' (AlphaRetargetIn.refl _ _) hO1, hf.transport_pm_le hΓΓ' (AlphaRetargetIn.refl _ _) hO1⟩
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
    exact (h.bindingsWf p hp).mono h.declsWf hΓΓ' hg hO1 hgh hfrozen (fun _ => hDeadBack')
  · intro π_l vis ℓ α_l₀ α_l τ_f τs hread
    obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur,
      hborrow, hrel⟩ := h.mlToMb hread
    exact ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur,
      hborrow, hrel.1, hrel.2.transport_pm_le hΓΓ' (AlphaRetargetIn.refl _ _) hO1⟩
  · intro π_b ℓ α_b₀ α_b τ_p_0 τ_p v_cur hread
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrel⟩ := h.mbToMl hread
    exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrel.1, hrel.2.transport_pm_le hΓΓ' (AlphaRetargetIn.refl _ _) hO1⟩
  · intro π_l vis ℓ A α τ_f τs hread
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, htype⟩ := h.cmlToCmb hread
    exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, htype.transport_pm_le hΓΓ' (AlphaRetargetIn.refl _ _) hO1⟩
  · intro π_b ℓ A β τ_p_0 τ_p τ_c_0 τ_c v_c hread
    obtain ⟨π_l, vis, α, τ_f, τs, hloan, htype⟩ := h.cmbToCml hread
    exact ⟨π_l, vis, α, τ_f, τs, hloan, htype.transport_pm_le hΓΓ' (AlphaRetargetIn.refl _ _) hO1⟩
  · intro π_b ℓ α₀ τ₀ α τ hread
    obtain ⟨π_l, vis, β, v_l, hloan, hle, hsub⟩ := h.sbToSl hread
    exact ⟨π_l, vis, β, v_l, hloan, hΓΓ'.lftLe hle, SharedSubtypeVT.mono h.declsWf hΓΓ' hg hO1 hgh hsub⟩
  · intro p hp
    exact Value.AllValidLifetimes.monoLive hlive
      (h.allLive p hp)

private theorem allFrozen_freeze {Γ : BC.LftCtx} {τ : BC.Value}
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
theorem Env.WellFormedAndLive.freeze {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env}
    (h : Env.WellFormedAndLive D Δ Γ Ω) :
    Env.WellFormedAndLive D Δ Γ.freeze Ω := by
  have hΓ : BC.Ctx.Le Γ Γ.freeze :=
    ⟨fun _ hc => .assum hc, fun _ hn => .mem hn⟩
  have hfr : Γ.frozen ⊆ Γ.freeze.frozen :=
    fun _ ha => Finset.mem_union_right _ ha
  have hle : Γ.toLftCtx.Le Γ.freeze := ⟨fun _ ha => ha, hfr, fun _ _ ha => hΓ.lftLe ha⟩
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
  exact h.mono hΓ (hΓ.killSet Γ.ghosts)
    (TransSub.of_constraints subset_rfl (fun _ hc => .assum hc) (fun _ hr _ => hfr hr)
      (fun _ hr => Γ.freeze.toLftCtx.frozenLive (hfr hr))) (fun _ hg => hg) hfr
    (fun _ hd => hdead _ hd) (fun _ ha => ha)
    (fun ht => allFrozen_freeze (h.tyVarsWf.frozen ht)) hforget

theorem Env.SimInvariant.mono {Δ : TyVarCtx} {Γ Γ' : LLBCA.LftCtx} {Ω : Env}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts)
    (hO1 : TransSub Γ.toLftCtx Γ'.toLftCtx Γ.ghosts Γ'.ghosts) (hgh : Γ.ghosts ⊆ Γ'.ghosts)
    (hfrozen : Γ.frozen ⊆ Γ'.frozen)
    (hDeadBack : ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α)
    (htyVarsFrozen : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ → τ.AllFrozen Γ')
    (htyVarsForget : ∀ {name : String},
      TyVarForget Δ name →
      ∃ τ, Δ.types name = some τ ∧
        BC.Forgettable D BC.TyVarCtx.empty Γ'.frozenOnly ∅ false τ)
    (hgf : Γ'.GhostsFrozen)
    (h : Env.SimInvariant D Δ Γ [] Ω)
    (hA : AnchorT Γ Γ' := by anchorT_tac) :
    Env.SimInvariant D Δ Γ' [] Ω := by
  exact ⟨⟨h.core.wellFormedAndLive.mono hΓΓ' hg hO1 hgh hfrozen hDeadBack hlive
      htyVarsFrozen htyVarsForget,
    Env.AnonDroppable.mono hΓΓ' hO1 h.core.anonDroppable hA,
    Env.OuterFramesFrozen.mono hfrozen h.core.outerFrozen⟩, h.closedCycles,
    h.borrowDepAcyclic, hgf⟩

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
    | activatedResLoan | activatedResBorrow | resBorrow | cyclicResLoan | ifThenElse | fnPtr =>
        simp [Value.substLifetimes] at hv

/-- A renaming that fixes the frozen lifetimes preserves `ghosts_frozen(Γ)`: the ghosts of the
    renamed context are the images of those of `Γ`, which are frozen, hence fixed. -/
private theorem LftCtx.GhostsFrozen.substLifetimesTight {Γ : LLBCA.LftCtx}
    {σ : Lifetime → Lifetime} (hcompat : LftSubstCompat σ Γ.toLftCtx)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α) (h : Γ.GhostsFrozen) :
    (LftCtx.substLifetimesTight σ Γ (hc := hcompat)).GhostsFrozen := by
  intro g' hg'
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hg'
  rw [hfixes g (h hg)]
  exact hcompat.mem_frozen hfixes Γ.frozenLive (h hg)

/-- The simulation invariant is preserved by a lifetime substitution. Both
    `Reorg-SubstLifetimes` and `Reorg-CollapseLifetimes` go through this: the
    only thing they need of `σ` is `LftSubstCompat`, and the tight image of `Γ`
    agrees with `LftCtx.substLifetimes σ Γ` under exactly that hypothesis. -/
theorem Env.SimInvariant.substLifetimes {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime)
    (hcompat : LftSubstCompat σ Γ)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ (LftCtx.substLifetimes σ Γ) []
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
  rw [← LftCtx.substLifetimesTight_eq hcompat hfrozenLive]
  have hbound : (Ω.substLifetimes σ).BorrowBound (fun a b => BorrowDep Ω a b 0) :=
    Env.BorrowBound.substLifetimes Ω.borrowBound_self σ
  exact ⟨⟨Env.WellFormedAndLive.substLifetimes
      σ hcompat hfixes hinv.core.wellFormedAndLive,
    Env.AnonDroppable.substLifetimes σ hinv.core.anonDroppable,
    hfrozen⟩,
    Env.ClosedCycles.substLifetimes σ hinv.closedCycles,
    hbound.acyclic_of_origin hinv.borrowDepAcyclic,
    hinv.ghostsFrozen.substLifetimesTight hcompat hfixes⟩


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
    {v : Value} (σ : Lifetime → Lifetime) (h : v.WeakWellFormed D Δ) :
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
      have hwsig := BC.FunDecl.sig_wellFormed hD hf βs κs
        (by simpa only [List.length_map] using hlτ) hwτs'
      refine BC.Compat.ofShape hwsig (BC.Value.WellFormed.renameLifetimes σ hwfn) ?_
      rw [f_d.sig_shape βs βs κs κs hshape, BC.Compat.toShape hsig,
        BC.Value.substLifetimes_eq_mapOpt, BC.Value.shape_mapOptLifetimes]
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
        | activatedResLoan | cyclicResLoan | box | adt | ifThenElse | fnPtr =>
            simp only [Value.substLifetimes, reduceCtorEq] at hvb
    | deadMutBorrow | deadShrBorrow => simp only [Value.substLifetimes, reduceCtorEq] at hvl
    | bot ov tp =>
        cases ov with
        | none => simp only [Value.substLifetimes, reduceCtorEq] at hvl
        | some v => simp only [Value.substLifetimes, reduceCtorEq] at hvl
    | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan
    | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
    | resBorrow | activatedResBorrow | cyclicResBorrow
    | activatedResLoan | cyclicResLoan | box | adt | ifThenElse | fnPtr =>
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
        | activatedResLoan | cyclicResLoan | box | adt | ifThenElse | fnPtr =>
            simp only [Value.substLifetimes, reduceCtorEq] at hvb
    | deadMutBorrow | deadShrBorrow => simp only [Value.substLifetimes, reduceCtorEq] at hvl
    | bot ov tp =>
        cases ov with
        | none => simp only [Value.substLifetimes, reduceCtorEq] at hvl
        | some v => simp only [Value.substLifetimes, reduceCtorEq] at hvl
    | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan
    | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
    | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan
    | activatedResLoan | box | adt | ifThenElse | fnPtr =>
        simp only [Value.substLifetimes, reduceCtorEq] at hvl

theorem Env.ClosedCycles.renameLifetimes (σ : Lifetime → Lifetime)
    {Ω : Env} (h : Ω.ClosedCycles) : (Ω.substLifetimes σ).ClosedCycles :=
  Env.ClosedCycles.substLifetimes σ h

end BorrowCheck.LLBCA

end
