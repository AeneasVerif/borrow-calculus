module

public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstCompat
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstExtend
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Fresh
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.ReorgBorrowGraph
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Core.Monotonicity
public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.BC.Proofs.Path
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FrozenForgetTransport
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.LLBCA.Proofs.EraseHidden
public import BorrowCheck.LLBCA.Proofs.EraseCyclicSets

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
                      BC.LftVar.ofOpt_map_rename, Value.toBC, BC.Value.substLifetimes,
                    latestFuture_substLifetimes]
          | true =>
              have hc := ih (sizeOf c) (by simp at hsize; omega) rfl
              simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                  BC.LftVar.ofOpt_map_rename, Value.toBC, BC.Value.substLifetimes,
                latestFuture_substLifetimes, hc]
      | resBorrow res =>
          cases res with
          | false =>
              simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                  BC.LftVar.ofOpt_map_rename, Value.toBC, BC.Value.substLifetimes,
                latestFuture_substLifetimes]
          | true =>
              simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                  BC.LftVar.ofOpt_map_rename, BC.LftVar.rename, Value.toBC, BC.Value.substLifetimes,
                latestFuture_substLifetimes, Option.map_some]
      | activatedResLoan | activatedResBorrow =>
          simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.ofOpt_map_rename, Value.toBC, BC.Value.substLifetimes]
      | cyclicResLoan vis =>
          cases vis with
          | false | true =>
              simp only [Value.substLifetimes,
                  BC.LftVar.rename, Value.toBC, BC.Value.substLifetimes,
                latestFuture_substLifetimes, Option.map_some]
      | cyclicResBorrow =>
          simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.ofOpt_map_rename, Value.toBC, BC.Value.substLifetimes, latestFuture_substLifetimes]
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
                  BC.LftVar.ofOpt_map_rename, Value.toBC, BC.Value.substLifetimes,
                Option.map_some, latestFuture_substLifetimes]
      | mutBorrow ℓ α₀ α τ_p_0 τ_p inner =>
          have hi := ih (sizeOf inner) (by
            simp only [Value.mutBorrow.sizeOf_spec] at hsize
            omega) rfl
          simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.ofOpt_map_rename, Value.toBC, BC.Value.substLifetimes, hi]
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.ofOpt_map_rename, Value.toBC, BC.Value.substLifetimes]
      | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
          cases vis with
          | false =>
              simp only [Value.substLifetimes,
                  Value.toBC, latestFuture_substLifetimes]
          | true =>
              simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                  BC.LftVar.ofOpt_map_rename, Value.toBC, BC.Value.substLifetimes,
                latestFuture_substLifetimes]
      | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c inner =>
          simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.ofOpt_map_rename, Value.toBC, BC.Value.substLifetimes]
      | virtualMutLoan α₀ α inner τ_f τs =>
          simp only [Value.substLifetimes,
              BC.LftVar.rename, Value.toBC, BC.Value.substLifetimes,
            Option.map_some, latestFuture_substLifetimes]
      | fakeMutLoan α inner =>
          have hi := ih (sizeOf inner) (by
            simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
            omega) rfl
          simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.ofOpt_map_rename, Value.toBC, BC.Value.substLifetimes, hi]
      | shrLoan vis ℓ α inner =>
          have hi := ih (sizeOf inner) (by
            simp only [Value.shrLoan.sizeOf_spec] at hsize
            omega) rfl
          cases vis with
          | false => simp only [Value.substLifetimes,
                  Value.toBC, hi]
          | true => simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                  BC.LftVar.ofOpt_map_rename, Value.toBC, BC.Value.substLifetimes, hi]
      | shrBorrow ℓ α₀ τ₀ α τ =>
          simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.ofOpt_map_rename, Value.toBC, BC.Value.substLifetimes]
      | deadShrBorrow α τ₀ τ => simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.ofOpt_map_rename, Value.toBC, BC.Value.substLifetimes]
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
    {α : Option BC.LftVar}
    (h : BC.LftDead (BC.LftCtx.substLifetimesTight σ Γ) (α.map (BC.LftVar.rename σ))) :
    BC.LftDead Γ α := by
  rcases α with _ | (α | k)
  · exact .empty
  · exact .mem (fun hlive => h.not_live
      (BC.LftLive.substLifetimesTight hcompat hlive))
  · cases h

private theorem BC.Compat.substLifetimes
    (σ : Lifetime → Lifetime) {τ τ' : BC.Value}
    (h : BC.Compat D τ τ') :
    BC.Compat D (τ.substLifetimes σ) (τ'.substLifetimes σ) := by
  induction h with
  | literalValue hs ht =>
      subst hs; subst ht
      simpa [BC.Value.substLifetimes, BC.Literal.Val.toType] using
        (BC.Compat.literalValue (D := D) rfl rfl)
  | symbolic hv hc ih =>
      subst hv
      simp only [BC.Value.substLifetimes] at ih ⊢
      exact .symbolic rfl ih
  | ifThenElse hv h₀ h₁ ih₀ ih₁ =>
      subst hv
      simpa only [BC.Value.substLifetimes] using BC.Compat.ifThenElse rfl ih₀ ih₁
  | resLoan hv hpc hcf hc ihpc ihcf ih =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .resLoan rfl ihpc ihcf ih
  | resBorrow hv hc ih =>
      subst_vars
      simp only [BC.Value.substLifetimes] at ih ⊢
      exact .resBorrow rfl ih
  | refl h => subst h; exact .refl rfl
  | symm _ ih => exact .symm ih
  | trans _ _ ih₀ ih₁ => exact .trans ih₀ ih₁
  | tuple h₀ h₁ hlen hcomponents ih =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .tuple rfl rfl (by simpa) (fun i hi => by
        have hcomponent := ih i (by simpa using hi)
        simpa only [List.getElem_map] using hcomponent)
  | fnPtr h₀ h₁ hlen hcomps hτ ihs ih =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .fnPtr rfl rfl (by simpa) (fun i hi => by
        have hcomponent := ihs i (by simpa using hi)
        simpa only [List.getElem_map] using hcomponent) ih
  | mutBorrow h₀ h₁ _ _ ih₀ ih₁ =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .mutBorrow rfl rfl ih₀ ih₁
  | shrBorrow h₀ h₁ _ ih =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .shrBorrow rfl rfl ih
  | box h₀ h₁ _ ih =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .box rfl rfl ih
  | mutLoan h₀ _ ih =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .mutLoan rfl ih
  | shrLoan h₀ _ ih =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .shrLoan rfl ih
  | bot h₀ _ ih =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .bot rfl ih
  | adt h₀ h₁ hlenα hlen hargs ih =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .adt rfl rfl (by simpa) (by simpa) (fun j hj => by
        have harg := ih j (by simpa using hj)
        simpa only [List.getElem_map] using harg)
  | consAdt h₀ h₁ hd hα hlenτ hargs hn hτf hlenυ hfields ihargs ihfields =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      refine .consAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ)
        (fun j hj => ?_) hn
        (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) rfl)
        (by simpa) (fun k hk => ?_)
      · simpa only [List.getElem_map] using ihargs j (by simpa using hj)
      · have hfield := ihfields k (by simpa using hk)
        simpa only [List.getElem_map] using hfield

/-- Renaming lifetimes preserves BC well-formedness: the predicate only
    constrains type variables, declared arities and the compatibility of the
    types a value stores, none of which a lifetime renaming can disturb. -/
theorem BC.Value.WellFormedRec.substLifetimes {Δ : BC.TyVarCtx}
    (σ : Lifetime → Lifetime) {τ : BC.Value}
    (h : BC.Value.WellFormedRec D Δ τ) :
    BC.Value.WellFormedRec D Δ (τ.substLifetimes σ) := by
  have key : ∀ n, ∀ {τ : BC.Value}, BC.Value.WellFormedRec D Δ τ →
      sizeOf τ < n → BC.Value.WellFormedRec D Δ (τ.substLifetimes σ) := by
    intro n
    induction n with
    | zero => intro τ _ hsize; omega
    | succ n ih =>
        intro τ h hsize
        have listKey : ∀ (τs : List BC.Value),
            (∀ υ ∈ τs, BC.Value.WellFormedRec D Δ υ) →
            sizeOf τs < n + 1 →
            ∀ υ ∈ τs.map (BC.Value.substLifetimes σ),
              BC.Value.WellFormedRec D Δ υ := by
          intro τs hall hsz υ hυ
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ
          have hmem := List.sizeOf_lt_of_mem hw
          exact ih (hall w hw) (by omega)
        cases τ with
        | symbolic => simpa only [BC.Value.substLifetimes] using h
        | ifThenElse s τ₀ τ₁ =>
            simp only [BC.Value.substLifetimes, BC.Value.WellFormedRec] at h ⊢
            exact ⟨BC.Compat.substLifetimes σ h.1,
              ih h.2.1 (by simp at hsize; omega), ih h.2.2 (by simp at hsize; omega)⟩
        | resLoan α p c β f =>
            simp only [BC.Value.substLifetimes, BC.Value.WellFormedRec] at h ⊢
            exact ⟨BC.Compat.substLifetimes σ h.1, BC.Compat.substLifetimes σ h.2.1,
              ih h.2.2.1 (by simp at hsize; omega),
              ih h.2.2.2.1 (by simp at hsize; omega), ih h.2.2.2.2 (by simp at hsize; omega)⟩
        | resBorrow α p β f =>
            simp only [BC.Value.substLifetimes, BC.Value.WellFormedRec] at h ⊢
            exact ⟨BC.Compat.substLifetimes σ h.1,
              ih h.2.1 (by simp at hsize; omega), ih h.2.2 (by simp at hsize; omega)⟩
        | lit l => simp only [BC.Value.substLifetimes, BC.Value.WellFormedRec.lit_iff]
        | fnPtr m C τs τ =>
            simp only [BC.Value.substLifetimes, BC.Value.WellFormedRec] at h ⊢
            exact ⟨listKey τs h.1 (by simp only [BC.Value.fnPtr.sizeOf_spec] at hsize; omega),
              ih h.2 (by simp only [BC.Value.fnPtr.sizeOf_spec] at hsize; omega)⟩
        | var name =>
            simpa only [BC.Value.substLifetimes,
              BC.Value.WellFormedRec.var_iff] using h
        | tuple τs =>
            simp only [BC.Value.substLifetimes,
              BC.Value.WellFormedRec.tuple_iff] at h ⊢
            exact listKey τs h (by
              simp only [BC.Value.tuple.sizeOf_spec] at hsize; omega)
        | mutBorrow α τ_p τ_c =>
            simp only [BC.Value.substLifetimes,
              BC.Value.WellFormedRec] at h ⊢
            exact ⟨BC.Compat.substLifetimes σ h.1,
              ih h.2.1 (by
                simp only [BC.Value.mutBorrow.sizeOf_spec] at hsize; omega),
              ih h.2.2 (by
                simp only [BC.Value.mutBorrow.sizeOf_spec] at hsize; omega)⟩
        | shrBorrow α τ_b =>
            simp only [BC.Value.substLifetimes,
              BC.Value.WellFormedRec] at h ⊢
            exact ih h (by
              simp only [BC.Value.shrBorrow.sizeOf_spec] at hsize; omega)
        | mutLoan α τ_i =>
            simp only [BC.Value.substLifetimes,
              BC.Value.WellFormedRec] at h ⊢
            exact ih h (by
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize; omega)
        | shrLoan α τ_i =>
            simp only [BC.Value.substLifetimes,
              BC.Value.WellFormedRec] at h ⊢
            exact ih h (by
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize; omega)
        | box τ_i =>
            simp only [BC.Value.substLifetimes,
              BC.Value.WellFormedRec.box_iff] at h ⊢
            exact ih h (by
              simp only [BC.Value.box.sizeOf_spec] at hsize; omega)
        | bot τ_i =>
            simp only [BC.Value.substLifetimes,
              BC.Value.WellFormedRec.bot_iff] at h ⊢
            exact ih h (by
              simp only [BC.Value.bot.sizeOf_spec] at hsize; omega)
        | adt T αs τs =>
            obtain ⟨⟨T_d, hd, hlenα, hlenτ⟩, hargs⟩ :=
              BC.Value.WellFormedRec.adt_iff.mp h
            simp only [BC.Value.substLifetimes]
            refine BC.Value.WellFormedRec.adt_iff.mpr
              ⟨⟨T_d, hd, by simpa using hlenα, by simpa using hlenτ⟩, ?_⟩
            exact listKey τs hargs (by
              simp only [BC.Value.adt.sizeOf_spec] at hsize; omega)
        | cons T m τs υs =>
            obtain ⟨hargs, ⟨T_d, hd, hlenτ, hm, hlenf, hcompat⟩, hυs⟩ :=
              BC.Value.WellFormedRec.cons_iff.mp h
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
            refine BC.Value.WellFormedRec.cons_iff.mpr
              ⟨listKey τs hargs (by
                  simp only [BC.Value.cons.sizeOf_spec] at hsize; omega),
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
                simp only [BC.Value.cons.sizeOf_spec] at hsize; omega)
  exact key (sizeOf τ + 1) h (Nat.lt_succ_self _)

/-- Renaming lifetimes preserves BC well-formedness. -/
private theorem BC.Value.WellFormed.substLifetimes {Δ : BC.TyVarCtx}
    (σ : Lifetime → Lifetime) {τ : BC.Value}
    (h : BC.Value.WellFormed D Δ τ) :
    BC.Value.WellFormed D Δ (τ.substLifetimes σ) :=
  ⟨by
    rw [BC.Value.substLifetimes_eq_mapOpt]
    exact BC.Value.LC_mapOptLifetimes _ τ h.1,
    BC.Value.WellFormedRec.substLifetimes σ h.2⟩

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
    {Γ : BC.LftCtx} {T : String} {αs : List (Option BC.LftVar)}
    [hcompat : LftSubstCompat σ Γ]
    (h : BC.AdtLftForgettable D Γ T αs) :
    BC.AdtLftForgettable D (BC.LftCtx.substLifetimesTight σ Γ) T
      (αs.map (fun α => α.map (BC.LftVar.rename σ))) := by
  obtain ⟨T_d, hd, αs', hlen, hcomp, hcons⟩ := h
  refine ⟨T_d, hd, αs'.map (fun α => α.map (BC.LftVar.rename σ)), by simpa only [List.length_map],
    fun i hi => ?_, fun c hc => ?_⟩
  · simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      BC.LftComp.substLifetimesTight σ (hcomp i hi)
  · simpa only [← BC.TypeDecl.lftArg_map
      (f := fun α => α.map (BC.LftVar.rename σ)) rfl] using
      BC.LftLe.substLifetimesTight σ (hcons c hc)

private theorem BC.LftSet.filterLe_image_subst (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} [hc : LftSubstCompat σ Γ] {μ : Option BC.LftVar} {Α : BC.LftSet} :
    ∀ β ∈ (BC.LftSet.filterLe Γ μ Α).image (Option.map (BC.LftVar.rename σ)),
      β ∈ BC.LftSet.filterLe (BC.LftCtx.substLifetimesTight σ Γ)
        (μ.map (BC.LftVar.rename σ)) (Α.image (Option.map (BC.LftVar.rename σ))) ∨
      BC.LftDead (BC.LftCtx.substLifetimesTight σ Γ) β := by
  intro β hβ
  obtain ⟨β₀, hβ₀, rfl⟩ := Finset.mem_image.mp hβ
  obtain ⟨hv, hle, γ, hγ, hβγ⟩ := BC.LftSet.mem_filterLe.mp hβ₀
  have hv' : BC.LftLiveNonempty (BC.LftCtx.substLifetimesTight σ Γ)
      (β₀.map (BC.LftVar.rename σ)) := by
    rcases β₀ with _ | (b | k)
    · exact hv.elim
    · exact BC.LftLive.substLifetimesTight hc hv
    · exact hv.elim
  exact Or.inl (BC.LftSet.mem_filterLe.mpr ⟨hv', BC.LftLe.substLifetimesTight σ hle,
    γ.map (BC.LftVar.rename σ), Finset.mem_image_of_mem _ hγ,
    BC.LftLe.substLifetimesTight σ hβγ⟩)

private theorem BC.LftSet.filterLe_image_subst_retarget (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} [hc : LftSubstCompat σ Γ] {μ : Option BC.LftVar} {Α : BC.LftSet} :
    ∀ β ∈ (BC.LftSet.filterLe Γ μ Α).image (Option.map (BC.LftVar.rename σ)),
      BC.LftDead (BC.LftCtx.substLifetimesTight σ Γ) β ∨
      ∃ γ ∈ BC.LftSet.filterLe (BC.LftCtx.substLifetimesTight σ Γ) (μ.map (BC.LftVar.rename σ))
        (Α.image (Option.map (BC.LftVar.rename σ))),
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
        (Α.image (Option.map (BC.LftVar.rename σ)))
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
        (Α.image (Option.map (BC.LftVar.rename σ)))
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ p τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hcompat : LftSubstCompat σ Γ],
      BC.SubtypeV D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ) p
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ Α inside τ _ =>
      ∀ {σ : Lifetime → Lifetime} [hcompat : LftSubstCompat σ Γ],
      BC.Forgettable D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
        (Α.image (Option.map (BC.LftVar.rename σ))) inside (τ.substLifetimes σ))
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
        (Α.image (Option.map (BC.LftVar.rename σ)))
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ p τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hcompat : LftSubstCompat σ Γ],
      BC.SubtypeV D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ) p
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ Α inside τ _ =>
      ∀ {σ : Lifetime → Lifetime} [hcompat : LftSubstCompat σ Γ],
      BC.Forgettable D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
        (Α.image (Option.map (BC.LftVar.rename σ))) inside (τ.substLifetimes σ))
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
      simp only [BC.Value.substLifetimes]
      exact .resLoan rfl rfl (BC.LftLe.substLifetimesTight σ ha) (BC.LftLe.substLifetimesTight σ hb)
        (BC.Compat.substLifetimes σ hp) ihc ihf
  case sResBorrow =>
      intros
      rename_i hv hw ha hb _ _ ihp ihf σ _
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .resBorrow rfl rfl (BC.LftLe.substLifetimesTight σ ha) (BC.LftLe.substLifetimesTight σ hb)
        ihp ihf
  case sResLoanActivate =>
      intros
      rename_i hv hw hd hpc hcf σ _
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .resLoanActivate rfl rfl (BC.LftDead.substLifetimesTight σ hd)
        (BC.Compat.substLifetimes σ hpc) (BC.Compat.substLifetimes σ hcf)
  case sResBorrowActivate =>
      intros
      rename_i hv hw hd σ _
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .resBorrowActivate rfl rfl (BC.LftDead.substLifetimesTight σ hd)
  case sResLoanDeadRight =>
      intros
      rename_i hv hw hd hpc hcf σ _
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .resLoanDeadRight rfl rfl (BC.LftDead.substLifetimesTight σ hd)
        (BC.Compat.substLifetimes σ hpc) (BC.Compat.substLifetimes σ hcf)
  case sResBorrowRight =>
      intros
      rename_i hv hw σ _
      subst_vars
      simp only [BC.Value.substLifetimes]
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
      simp only [BC.Value.substLifetimes]
      exact .mutBorrow rfl rfl
        (BC.LftLe.substLifetimesTight σ hle) ihp ih
  case sShrBorrow =>
      intros
      rename_i h₀ h₁ hle _ ih σ _
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .shrBorrow rfl rfl
        (BC.LftLe.substLifetimesTight σ hle) ih
  case sMutLoan =>
      intros
      rename_i h₀ h₁ hle _ ih σ _
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .mutLoan rfl rfl
        (BC.LftLe.substLifetimesTight σ hle) ih
  case sShrLoan =>
      intros
      rename_i h₀ h₁ _ ih σ _
      subst_vars
      simp only [BC.Value.substLifetimes]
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
      simp only [BC.Value.substLifetimes]
      exact .mutLoanDeadLeft rfl rfl
        (BC.LftDead.substLifetimesTight σ hdead) ih
  case sShrLoanLeft =>
      intros
      rename_i h₀ h₁ _ ih σ _
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .shrLoanLeft rfl rfl ih
  case sMutLoanRight =>
      intros
      rename_i h₀ h₁ _ ih σ _
      subst_vars
      have ih := ih (σ := σ) (hcompat := inferInstance)
      rw [BC.LftCtx.substLifetimesTight_kill σ] at ih
      simp only [BC.Value.substLifetimes]
      exact .mutLoanRight rfl rfl ih
  case sShrLoanRight =>
      intros
      rename_i h₀ h₁ _ ih σ _
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .shrLoanRight rfl rfl ih
  case sAdt =>
      intros
      rename_i h₀ h₁ hd hlenα hlfts hlenτ _ ih σ _
      subst_vars
      simp only [BC.Value.substLifetimes]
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
      simp only [BC.Value.substLifetimes]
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
      simp only [BC.Value.substLifetimes]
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
          (Γ := BC.LftCtx.substLifetimesTight σ Γ) (Α := Α.image (Option.map (BC.LftVar.rename σ))) rfl rfl)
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
      simp only [BC.Value.substLifetimes]
      exact .resLoan rfl rfl (BC.LftLe.substLifetimesTight σ ha) (BC.LftLe.substLifetimesTight σ hb)
        (by simpa using ihp)
        ((ihc (hcompat := hcompat)).change_alpha (BC.LftSet.filterLe_image_subst σ)) ihf
  case resBorrow =>
      intro Γ Α v₀ v₁ α α' β β' p p' f f' hv hw ha hb hp hf ihp ihf σ hcompat
      subst hv; subst hw
      simp only [BC.Value.substLifetimes]
      exact .resBorrow rfl rfl (BC.LftLe.substLifetimesTight σ ha) (BC.LftLe.substLifetimesTight σ hb)
        ((ihp (hcompat := hcompat)).change_alpha (BC.LftSet.filterLe_image_subst σ))
        (by simpa using ihf)
  case resLoanActivate =>
      intro Γ Α v₀ v₁ α β p c f hv hw hd hcf hfg ihfg σ hcompat
      subst hv; subst hw
      simp only [BC.Value.substLifetimes]
      exact .resLoanActivate rfl rfl (BC.LftDead.substLifetimesTight σ hd)
        (BC.Compat.substLifetimes σ hcf)
        (by simpa only [BC.Value.substLifetimes, Finset.image_empty] using ihfg)
  case resBorrowActivate =>
      intro Γ Α v₀ v₁ α β p f hv hw hd σ hcompat
      subst hv; subst hw
      simp only [BC.Value.substLifetimes]
      exact .resBorrowActivate rfl rfl (BC.LftDead.substLifetimesTight σ hd)
  case resLoanDeadRight =>
      intro Γ Α v₀ v₁ α β p c f hv hw hd hpc hcf σ hcompat
      subst hv; subst hw
      simp only [BC.Value.substLifetimes]
      exact .resLoanDeadRight rfl rfl (BC.LftDead.substLifetimesTight σ hd)
        (BC.Compat.substLifetimes σ hpc) (BC.Compat.substLifetimes σ hcf)
  case resBorrowRight =>
      intro Γ Α v₀ v₁ α β p f hv hw σ hcompat
      subst hv; subst hw
      simp only [BC.Value.substLifetimes]
      exact .resBorrowRight rfl rfl
  case fresLoan =>
      intro Γ Α inside v α β p c f hv hc hf ihc ihf σ hcompat
      subst hv
      have hfuture := ihf (σ := σ) (hcompat := inferInstance)
      simp only [BC.Value.substLifetimes] at hfuture ihc ⊢
      exact .resLoan rfl ihc hfuture
  case fresBorrow =>
      intro Γ Α inside v α β p f hv hf ih σ hcompat
      subst hv
      simp only [BC.Value.substLifetimes] at ih ⊢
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
      simp only [BC.Value.substLifetimes]
      exact .mutBorrow rfl rfl
        (BC.LftLe.substLifetimesTight σ hle) ihp
        ((ihc (hcompat := hcompat)).change_alpha (BC.LftSet.filterLe_image_subst σ))
  case shrBorrow =>
      intros
      rename_i h₀ h₁ hle hshared ihs σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes]
      exact .shrBorrow rfl rfl
        (BC.LftLe.substLifetimesTight σ hle)
        (ihs (hcompat := hcompat))
  case mutLoan =>
      intros
      rename_i h₀ h₁ hle _ ih σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes]
      exact .mutLoan rfl rfl
        (BC.LftLe.substLifetimesTight σ hle) ih
  case shrLoan =>
      intros
      rename_i h₀ h₁ hle _ ih σ hcompat
      subst h₀
      subst h₁
      simp only [Finset.image_insert] at ih
      simp only [BC.Value.substLifetimes]
      exact .shrLoan rfl rfl
        (BC.LftLe.substLifetimesTight σ hle) ih
  case shrLoanSubsumed =>
      /- Subtype-SharedLoan-Subsumed: the witness `β ∈ Α` travels into the
         renamed index by `Finset.mem_image_of_mem`. -/
      intros
      rename_i h₀ h₁ hmem hle _ ih σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes]
      exact .shrLoanSubsumed rfl rfl
        (Finset.mem_image_of_mem (Option.map (BC.LftVar.rename σ)) hmem)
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
      simp only [BC.Value.substLifetimes]
      exact .mutLoanDeadLeft rfl rfl
        (BC.LftDead.substLifetimesTight σ hdead) ih
  case shrLoanDeadLeft =>
      intros
      rename_i h₀ h₁ hdead _ ih σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes]
      exact .shrLoanDeadLeft rfl rfl
        (BC.LftDead.substLifetimesTight σ hdead) ih
  case mutLoanRight =>
      intros
      rename_i h₀ h₁ _ _ ihinner ihforget σ hcompat
      subst h₀
      subst h₁
      have ihinner := ihinner (σ := σ) (hcompat := inferInstance)
      rw [BC.LftCtx.substLifetimesTight_kill σ] at ihinner
      simp only [BC.Value.substLifetimes]
      exact .mutLoanRight rfl rfl ihinner ihforget
  case mutLoanSame =>
      intros
      rename_i h₀ h₁ _ ih σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes]
      exact .mutLoanSame rfl rfl ih
  case shrLoanRight =>
      intros
      rename_i h₀ h₁ _ ih σ hcompat
      subst h₀
      subst h₁
      simp only [Finset.image_insert] at ih
      simp only [BC.Value.substLifetimes]
      exact .shrLoanRight rfl rfl ih
  case adt =>
      intros
      rename_i h₀ h₁ hd hlenα hlfts hlenτ _ ih σ hcompat
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes]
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
      simp only [BC.Value.substLifetimes]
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
      simp only [BC.Value.substLifetimes]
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
      simp only [BC.Value.substLifetimes]
      exact .mutBorrow rfl ihsub ihinner
  case fshrBorrow =>
      intros
      rename_i hτ σ hcompat
      subst hτ
      simp only [BC.Value.substLifetimes]
      exact .shrBorrow rfl
  case fmutLoan =>
      intros
      rename_i hτ _ hallow ih σ hcompat
      subst hτ
      simp only [BC.Value.substLifetimes]
      exact .mutLoan rfl ih
        (hallow.imp_right (BC.LftDead.substLifetimesTight σ))
  case fshrLoan =>
      /- Forgettable-SharedLoan's third disjunct travels with the index: the
         subsuming lifetime `γ ∈ Α` becomes `γ.map σ ∈ Α.image (Option.map (BC.LftVar.rename σ))`. -/
      intros
      rename_i hτ _ hallow ih σ hcompat
      subst hτ
      simp only [BC.Value.substLifetimes]
      refine .shrLoan rfl ih ?_
      rcases hallow with hin | hdead | ⟨γ, hγ, hle⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl (BC.LftDead.substLifetimesTight σ hdead))
      · exact Or.inr (Or.inr
          ⟨γ.map (BC.LftVar.rename σ),
            Finset.mem_image_of_mem (Option.map (BC.LftVar.rename σ)) hγ,
            BC.LftLe.substLifetimesTight σ hle⟩)
  case fadt =>
      intros
      rename_i hτ hd hlenα hlenτ hlft _ ih σ hcompat
      subst hτ
      simp only [BC.Value.substLifetimes]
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
      simp only [BC.Value.substLifetimes]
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
      /- The opened premises are renamed along an extension `ρ` of `σ` sending
         fresh source lifetimes to the target ones (`ExtendRenaming.fnPtr`). -/
      intro Γ v₀ v₁ n C C' τs τs' τ τ' hv₀ hv₁ hlen L hsat _ _ ihargs ihret σ hcompat
      subst hv₀ hv₁
      simp only [BC.Value.substLifetimes]
      obtain ⟨L', hL'⟩ := ExtendRenaming.fnPtr σ Γ n C C' τs τs' τ τ' L
      refine .fnPtr rfl rfl (by simpa only [List.length_map] using hlen) L' ?_ ?_ ?_
      · intro βs' hl hnd hfr c hc
        obtain ⟨βs, ρ, hlβ, hndβ, hfrβ, hext, hC, -⟩ := hL' βs' hl hnd hfr
        rw [← hC C (Or.inl rfl)] at hc
        rw [← hC C' (Or.inr rfl)]
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        exact hext.ctxLe.lftLe (BC.LftLe.substLifetimesTight ρ (hc := hext.compat _)
          (hsat βs hlβ hndβ hfrβ c₀ hc₀))
      · intro βs' hl hnd hfr k hk
        obtain ⟨βs, ρ, hlβ, hndβ, hfrβ, hext, hC, hτ⟩ := hL' βs' hl hnd hfr
        have hk' : k < τs.length := by simpa only [List.length_map] using hk
        have ih := ihargs βs hlβ hndβ hfrβ k hk' (σ := ρ) (hcompat := hext.compat _)
        rw [hτ _ (Or.inr (Or.inl (List.getElem_mem _))),
          hτ _ (Or.inl (List.getElem_mem _))] at ih
        rw [← hC C' (Or.inr rfl)]
        simpa only [List.getElem_map] using ih.mono hext.ctxLe
      · intro βs' hl hnd hfr
        obtain ⟨βs, ρ, hlβ, hndβ, hfrβ, hext, hC, hτ⟩ := hL' βs' hl hnd hfr
        have ih := ihret βs hlβ hndβ hfrβ (σ := ρ) (hcompat := hext.compat _)
        rw [hτ _ (Or.inr (Or.inr (Or.inl rfl))), hτ _ (Or.inr (Or.inr (Or.inr rfl)))] at ih
        rw [← hC C' (Or.inr rfl)]
        exact ih.mono hext.ctxLe
  case fnPtr =>
      /- As `sFnPtr`, at the index `∅`. -/
      intro Γ Α v₀ v₁ n C C' τs τs' τ τ' hv₀ hv₁ hlen L hsat _ _ ihargs ihret σ hcompat
      subst hv₀ hv₁
      simp only [BC.Value.substLifetimes]
      obtain ⟨L', hL'⟩ := ExtendRenaming.fnPtr σ Γ n C C' τs τs' τ τ' L
      refine .fnPtr rfl rfl (by simpa only [List.length_map] using hlen) L' ?_ ?_ ?_
      · intro βs' hl hnd hfr c hc
        obtain ⟨βs, ρ, hlβ, hndβ, hfrβ, hext, hC, -⟩ := hL' βs' hl hnd hfr
        rw [← hC C (Or.inl rfl)] at hc
        rw [← hC C' (Or.inr rfl)]
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        exact hext.ctxLe.lftLe (BC.LftLe.substLifetimesTight ρ (hc := hext.compat _)
          (hsat βs hlβ hndβ hfrβ c₀ hc₀))
      · intro βs' hl hnd hfr k hk
        obtain ⟨βs, ρ, hlβ, hndβ, hfrβ, hext, hC, hτ⟩ := hL' βs' hl hnd hfr
        have hk' : k < τs.length := by simpa only [List.length_map] using hk
        have ih := ihargs βs hlβ hndβ hfrβ k hk' (σ := ρ) (hcompat := hext.compat _)
        rw [hτ _ (Or.inr (Or.inl (List.getElem_mem _))),
          hτ _ (Or.inl (List.getElem_mem _)), Finset.image_empty] at ih
        rw [← hC C' (Or.inr rfl)]
        simpa only [List.getElem_map] using ih.mono hext.ctxLe
      · intro βs' hl hnd hfr
        obtain ⟨βs, ρ, hlβ, hndβ, hfrβ, hext, hC, hτ⟩ := hL' βs' hl hnd hfr
        have ih := ihret βs hlβ hndβ hfrβ (σ := ρ) (hcompat := hext.compat _)
        rw [hτ _ (Or.inr (Or.inr (Or.inl rfl))), hτ _ (Or.inr (Or.inr (Or.inr rfl))),
          Finset.image_empty] at ih
        rw [← hC C' (Or.inr rfl)]
        exact ih.mono hext.ctxLe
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

private theorem BC.substLifetimesBoth {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {τ τ' : BC.Value}
    [hcompat : LftSubstCompat σ Γ]
    (h : BC.Subtype D Δ.toBC Γ Α τ τ') :
    BC.Subtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
      (Α.image (Option.map (BC.LftVar.rename σ)))
      (τ.substLifetimes σ) (τ'.substLifetimes σ) :=
  (BC.substLifetimesBlock (Δ := Δ)).2 h (σ := σ)

private theorem BC.Subtype.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {τ τ' : BC.Value}
    [hcompat : LftSubstCompat σ Γ]
    (h : BC.Subtype D Δ.toBC Γ Α τ τ') :
    BC.Subtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
      (Α.image (Option.map (BC.LftVar.rename σ)))
      (τ.substLifetimes σ) (τ'.substLifetimes σ) :=
  BC.substLifetimesBoth σ h

private theorem BC.Forgettable.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    [hcompat : LftSubstCompat σ Γ]
    {τ : BC.Value} (h : BC.Forgettable D Δ.toBC Γ Α inside τ) :
    BC.Forgettable D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
      (Α.image (Option.map (BC.LftVar.rename σ))) inside (τ.substLifetimes σ) := by
  refine BC.Forgettable.recSub
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun Γ Α inside τ _ =>
      ∀ [hcompat : LftSubstCompat σ Γ],
      BC.Forgettable D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
        (Α.image (Option.map (BC.LftVar.rename σ))) inside (τ.substLifetimes σ))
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
      simp only [BC.Value.substLifetimes] at hfuture ihc ⊢
      exact .resLoan rfl ihc hfuture
  case fresBorrow =>
      intro Γ Α inside v α β p f hv hf ih hcompat
      subst hv
      simp only [BC.Value.substLifetimes] at ih ⊢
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
      simp only [BC.Value.substLifetimes]
      exact .mutBorrow rfl hsub' ihinner
  case fshrBorrow =>
      intros
      rename_i hτ hcompat
      subst hτ
      simp only [BC.Value.substLifetimes]
      exact .shrBorrow rfl
  case fmutLoan =>
      intros
      rename_i hτ _ hallow ih hcompat
      subst hτ
      simp only [BC.Value.substLifetimes]
      exact .mutLoan rfl ih
        (hallow.imp_right (BC.LftDead.substLifetimesTight σ))
  case fshrLoan =>
      /- Forgettable-SharedLoan's third disjunct travels with the index: the
         subsuming lifetime `γ ∈ Α` becomes `γ.map σ ∈ Α.image (Option.map (BC.LftVar.rename σ))`. -/
      intros
      rename_i hτ _ hallow ih hcompat
      subst hτ
      simp only [BC.Value.substLifetimes]
      refine .shrLoan rfl ih ?_
      rcases hallow with hin | hdead | ⟨γ, hγ, hle⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl (BC.LftDead.substLifetimesTight σ hdead))
      · exact Or.inr (Or.inr
          ⟨γ.map (BC.LftVar.rename σ),
            Finset.mem_image_of_mem (Option.map (BC.LftVar.rename σ)) hγ,
            BC.LftLe.substLifetimesTight σ hle⟩)
  case fadt =>
      intros
      rename_i hτ hd hlenα hlenτ hlft _ ih hcompat
      subst hτ
      simp only [BC.Value.substLifetimes]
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
      simp only [BC.Value.substLifetimes]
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


private theorem subtypeSequence.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {τ_f : BC.Value} {τs : List BC.Value}
    [hcompat : LftSubstCompat σ Γ]
    (h : subtypeSequence D Δ Γ Α τ_f τs) :
    subtypeSequence D Δ (BC.LftCtx.substLifetimesTight σ Γ)
      (Α.image (Option.map (BC.LftVar.rename σ)))
      (τ_f.substLifetimes σ)
      (τs.map (BC.Value.substLifetimes σ)) := by
  induction τs generalizing τ_f with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨BC.Subtype.substLifetimes σ h.1,
        ih h.2⟩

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
    HasType D Δ (BC.LftCtx.substLifetimesTight σ Γ) (Α.image (Option.map (BC.LftVar.rename σ)))
      (v.substLifetimes σ) (τ.substLifetimes σ) := by
  have he := ToBC.substLifetimes σ (v := v) rfl
  simpa only [HasType, he] using BC.Subtype.substLifetimes σ h

private theorem Forgettable.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    [hcompat : LftSubstCompat σ Γ]
    {v : Value} (h : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ (BC.LftCtx.substLifetimesTight σ Γ) (Α.image (Option.map (BC.LftVar.rename σ)))
      inside (v.substLifetimes σ) := by
  apply Forgettable.rec (t := h)
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun Α inside v _ =>
      Forgettable D Δ (BC.LftCtx.substLifetimesTight σ Γ) (Α.image (Option.map (BC.LftVar.rename σ)))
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
  | activatedResLoanLeft | activatedResBorrowLeft | activatedResLoanRight | activatedResBorrowRight =>
    intros; trivial
  case resLoan =>
    intro Α inside v c res vis ℓ a₀ b₀ α β p f ts hv ht hc hf ih
    subst hv
    have hf' := BC.Forgettable.substLifetimes σ hf
    have ht' := BC.Subtype.substLifetimes σ ht
    rw [BC.LftCtx.substLifetimesTight_kill σ, ← ToBC.substLifetimes σ (v := c) rfl] at ht'
    simp only [Value.substLifetimes]
    exact .resLoan rfl
      (by simpa only [Finset.image_empty, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_map_rename] using ht')
      (by simpa only [Finset.image_empty] using ih)
      (by simpa only [BC.Value.substLifetimes, latestFuture_substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftVar.ofOpt_map_rename] using hf')
  case resBorrow =>
    intro Α inside res_b v ℓ a₀ α b₀ β p f₀ f ts hv hf
    subst hv
    simp only [Value.substLifetimes]
    exact .resBorrow rfl (by
      simpa only [BC.Value.substLifetimes, latestFuture_substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftVar.ofOpt_map_rename] using
        BC.Forgettable.substLifetimes σ hf)
  case cyclicResLoan =>
    intro Α inside v c vis ℓ A b₀ β f ts hv hf
    subst hv
    simp only [Value.substLifetimes]
    exact .cyclicResLoan rfl (by
      simpa only [BC.Value.substLifetimes, latestFuture_substLifetimes, Option.map_some,
        BC.LftVar.rename] using
        BC.Forgettable.substLifetimes σ hf)
  case cyclicResBorrow =>
    intro Α inside v ℓ A b₀ β f₀ f p ts hv hf
    subst hv
    simp only [Value.substLifetimes]
    exact .cyclicResBorrow rfl (by
      simpa only [BC.Value.substLifetimes, latestFuture_substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftVar.ofOpt_map_rename] using
        BC.Forgettable.substLifetimes σ hf)
  case activatedResLoan =>
    intro Α inside v c α β p t f hv hf hc ih
    subst hv
    simp only [Value.substLifetimes]
    exact .activatedResLoan rfl
      (by simpa only [BC.Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_map_rename] using
        BC.Forgettable.substLifetimes σ hf) ih
  case activatedResBorrow =>
    intro Α inside v c α β p f hv hf hc ih
    subst hv
    simp only [Value.substLifetimes]
    exact .activatedResBorrow rfl
      (by simpa only [BC.Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_map_rename] using
        BC.Forgettable.substLifetimes σ hf) ih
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
    simp only [Finset.image_empty] at ih
    simp only [Value.substLifetimes]
    exact .mutBorrow rfl (by simpa only [Finset.image_empty, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_map_rename] using hsub') ih
  case deadMutBorrow =>
    intro Α inside v β τ_p_0 τ_p τ_c_0 τ_c hv hforget
    subst hv
    have hforget' := BC.Forgettable.substLifetimes σ hforget
    simp only [Value.substLifetimes]
    exact .deadMutBorrow rfl (by simpa only [BC.Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_map_rename] using hforget')
  case mutLoan =>
    intro Α inside v vis ℓ β₀ β τ_f τs hv hforget
    subst hv
    simp only [Value.substLifetimes]
    exact .mutLoan rfl (by
      simpa [BC.Value.substLifetimes, BC.LftVar.rename,
        latestFuture_substLifetimes] using
        BC.Forgettable.substLifetimes σ hforget)
  case cyclicMutLoan =>
    intro Α inside v vis ℓ A β τ_f τs hv hforget
    subst hv
    simp only [Value.substLifetimes]
    exact .cyclicMutLoan rfl (by
      simpa [BC.Value.substLifetimes, BC.LftVar.rename,
        latestFuture_substLifetimes] using
        BC.Forgettable.substLifetimes σ hforget)
  case cyclicMutBorrow =>
    intro Α inside v v_c ℓ A β τ_p_0 τ_p τ_c_0 τ_c hv hsub hforgetC
    subst hv
    have hsub' := BC.Subtype.substLifetimes σ hsub
    simp only [Finset.image_empty] at hsub'
    simp only [Value.substLifetimes]
    exact .cyclicMutBorrow rfl hsub'
      (BC.Forgettable.substLifetimes σ hforgetC)
  case virtualMutLoan =>
    intro Α inside v v_inner β₀ β τ_f τs hv hforget _ ih
    subst hv
    simp only [Value.substLifetimes]
    exact .virtualMutLoan rfl (by
      simpa [BC.Value.substLifetimes, BC.LftVar.rename,
        latestFuture_substLifetimes] using
        BC.Forgettable.substLifetimes σ hforget) ih
  case fakeMutLoan =>
    intro Α inside v v_inner β hv hallow _ ih
    subst hv
    simp only [Value.substLifetimes]
    exact .fakeMutLoan rfl
      (hallow.imp_right (fun hd => by
        simpa only [BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_map_rename] using BC.LftDead.substLifetimesTight σ hd)) ih
  case shrLoan =>
    /- Forgettable-SharedLoan: the subsumption disjunct travels with the index,
       as in the BC-side case. -/
    intro Α inside v v_inner vis ℓ β hv hallow _ ih
    subst hv
    simp only [Value.substLifetimes]
    refine .shrLoan rfl (fun hvis => ?_) ih
    rcases hallow hvis with hin | hdead | ⟨γ, hγ, hle⟩
    · exact Or.inl hin
    · exact Or.inr (Or.inl (by
        simpa only [BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_map_rename] using BC.LftDead.substLifetimesTight σ hdead))
    · exact Or.inr (Or.inr
        ⟨γ.map (BC.LftVar.rename σ), Finset.mem_image_of_mem (Option.map (BC.LftVar.rename σ)) hγ,
          by simpa only [BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.ofOpt_map_rename] using BC.LftLe.substLifetimesTight σ hle⟩)
  case shrBorrow =>
    intro Α inside v ℓ β₀ τ₀ β τ hv
    subst hv
    simp only [Value.substLifetimes]
    exact .shrBorrow rfl
  case deadShrBorrow =>
    intro Α inside v β τ₀ τ hv
    subst hv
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
      by simpa [BC.Value.substLifetimes, listOfOpt_map_rename] using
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
    {Γ : BC.LftCtx} {σ : Lifetime → Lifetime} {τ : BC.Value}
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hfrozen : BCValueAllFrozenDeep Γ τ) :
    BCValueAllFrozenDeep Γ (τ.substLifetimes σ) := by
  have hopt : ∀ {α : Option BC.LftVar},
        LftFrozenOrBound Γ α → LftFrozenOrBound Γ (α.map (BC.LftVar.rename σ)) := by
    intro α hα
    rcases α with _ | (α | k)
    · exact hα
    · have hα' : α ∈ Γ.frozen := hα
      change σ α ∈ Γ.frozen
      rw [hfixes α hα']
      exact hα'
    · exact hα
  induction τ using BC.Value.induct with
  | symbolic => simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep]
      exact ⟨ih₀ hfrozen.1, ih₁ hfrozen.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep]
      exact ⟨hopt hfrozen.1, hopt hfrozen.2.1, ihp hfrozen.2.2.1, ihc hfrozen.2.2.2.1, ihf hfrozen.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep]
      exact ⟨hopt hfrozen.1, hopt hfrozen.2.1, ihp hfrozen.2.2.1, ihf hfrozen.2.2.2⟩
  | lit => simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep]
  | fnPtr m C τs τ ihs ih =>
      simp only [BCValueAllFrozenDeep] at hfrozen
      simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep]
      refine ⟨fun α hα => ?_, fun ρ hmem => ?_, ih hfrozen.2.2⟩
      · have key : ∀ x : Option BC.LftVar,
            α ∈ BC.LftVar.freeLifetimes (x.map (BC.LftVar.rename σ)) →
            (∀ a ∈ BC.LftVar.freeLifetimes x, a ∈ Γ.frozen) → α ∈ Γ.frozen := by
          intro x hx hall
          rcases x with _ | (a | k)
          · simp at hx
          · have ha := hall a (by simp)
            obtain rfl : σ a = α := by
              simpa [BC.LftVar.rename, eq_comm] using hx
            rw [hfixes a ha]
            exact ha
          · simp [BC.LftVar.rename] at hx
        obtain ⟨c, hc, hcα⟩ := BC.LftVarConstraint.mem_lifetimes_iff.mp hα
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        rcases hcα with h | h
        · exact key _ h (fun a ha => hfrozen.1 a
            (BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inl ha⟩))
        · exact key _ h (fun a ha => hfrozen.1 a
            (BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inr ha⟩))
      · obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hmem
        exact ihs τ hτ (hfrozen.2.1 τ hτ)
  | var => simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep]
  | tuple τs ihs =>
        simp only [BCValueAllFrozenDeep] at hfrozen
        simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep]
        intro ρ hmem
        obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hmem
        exact ihs τ hτ (hfrozen τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
        simp only [BCValueAllFrozenDeep] at hfrozen
        simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep]
        exact ⟨hopt hfrozen.1, ihp hfrozen.2.1, ihc hfrozen.2.2⟩
  | shrBorrow α τ ih
  | mutLoan α τ ih
  | shrLoan α τ ih =>
        simp only [BCValueAllFrozenDeep] at hfrozen
        simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep]
        exact ⟨hopt hfrozen.1, ih hfrozen.2⟩
  | box τ ih =>
        simp only [BCValueAllFrozenDeep] at hfrozen
        simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep]
        exact ih hfrozen
  | bot τ ih =>
        simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep]
  | adt T αs τs ihs =>
        simp only [BCValueAllFrozenDeep] at hfrozen
        simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep]
        refine ⟨?_, ?_⟩
        · intro α hmem
          obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hmem
          exact hopt (hfrozen.1 β hβ)
        · intro ρ hmem
          obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hmem
          exact ihs τ hτ (hfrozen.2 τ hτ)
  | cons T n τs υs ihτ ihυ =>
        simp only [BCValueAllFrozenDeep] at hfrozen
        simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep]
        intro ρ hmem
        obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hmem
        exact ihυ υ hυ (hfrozen υ hυ)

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
        BC.LftFrozenOpt Γ (α >>= fun a => pure (BC.LftVar.free a)) →
          BC.LftFrozenOpt Γ ((α.map σ) >>= fun a => pure (BC.LftVar.free a)) := by
    intro α hα
    simp only [BC.LftVar.monadLift_eq_ofOpt] at hα ⊢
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
        (∀ γ ∈ γs, BC.LftFrozenOpt Γ (γ >>= fun a => pure (BC.LftVar.free a))) →
        ∀ δ ∈ γs.map (Option.map σ),
          BC.LftFrozenOpt Γ (δ >>= fun a => pure (BC.LftVar.free a)) := by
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

/-- A renaming fixing the frozen lifetimes only changes, in a value whose
    inspected lifetimes are all frozen, the uninspected layout annotations
    (`⊥` contents and constructor type arguments). Bound lifetimes are never
    renamed, so this holds under binders too. -/
private theorem BC.Value.AllFrozen.layoutEquiv_subst {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {σ : Lifetime → Lifetime}
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α) :
    ∀ τ : BC.Value, τ.AllFrozen Γ → τ.WellFormedRec D Δ →
      BC.Value.LayoutEquivalent D (τ.substLifetimes σ) τ := by
  have hopt : ∀ {α : Option BC.LftVar},
      BC.LftFrozenOptOrBound Γ α → α.map (BC.LftVar.rename σ) = α := by
    intro α hfrozen
    rcases α with _ | (α | k)
    · exact (hfrozen : False).elim
    · have hα : α ∈ Γ.frozen := hfrozen
      simp [BC.LftVar.rename, hfixes α hα]
    · rfl
  have hcompat : ∀ υ : BC.Value, υ.WellFormedRec D Δ →
      BC.Compat D (υ.substLifetimes σ) υ := fun υ hυ =>
    (BC.Compat.iff_shape (BC.Value.WellFormedRec.substLifetimes σ hυ) hυ).mpr
      (BC.Value.shape_substLifetimes σ υ)
  intro τ
  induction τ using BC.Value.induct with
  | lit =>
      intro _ _
      simp only [BC.Value.substLifetimes]
      exact .refl rfl
  | var =>
      intro _ _
      simp only [BC.Value.substLifetimes]
      exact .refl rfl
  | symbolic =>
      intro _ _
      simp only [BC.Value.substLifetimes]
      exact .refl rfl
  | tuple τs ihs =>
      intro hfrozen hwf
      simp only [BC.Value.AllFrozen] at hfrozen
      rw [BC.Value.WellFormedRec.tuple_iff] at hwf
      simp only [BC.Value.substLifetimes]
      refine .tuple rfl rfl (by simp) (fun i hi => ?_)
      have hi' : i < τs.length := by simpa using hi
      simpa only [List.getElem_map] using
        ihs τs[i] (List.getElem_mem hi') (hfrozen _ (List.getElem_mem hi'))
          (hwf _ (List.getElem_mem hi'))
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro hfrozen hwf
      simp only [BC.Value.AllFrozen] at hfrozen
      rw [BC.Value.WellFormedRec.mutBorrow_iff] at hwf
      simp only [BC.Value.substLifetimes, hopt hfrozen.1]
      exact .mutBorrow rfl rfl (ihp hfrozen.2.1 hwf.2.1) (ihc hfrozen.2.2 hwf.2.2)
  | shrBorrow α τ ih =>
      intro hfrozen hwf
      simp only [BC.Value.AllFrozen] at hfrozen
      rw [BC.Value.WellFormedRec.shrBorrow_iff] at hwf
      simp only [BC.Value.substLifetimes, hopt hfrozen.1]
      exact .shrBorrow rfl rfl (ih hfrozen.2 hwf)
  | mutLoan α τ ih =>
      intro hfrozen hwf
      simp only [BC.Value.AllFrozen] at hfrozen
      rw [BC.Value.WellFormedRec.mutLoan_iff] at hwf
      simp only [BC.Value.substLifetimes, hopt hfrozen.1]
      exact .mutLoan rfl rfl (ih hfrozen.2 hwf)
  | shrLoan α τ ih =>
      intro hfrozen hwf
      simp only [BC.Value.AllFrozen] at hfrozen
      rw [BC.Value.WellFormedRec.shrLoan_iff] at hwf
      simp only [BC.Value.substLifetimes, hopt hfrozen.1]
      exact .shrLoan rfl rfl (ih hfrozen.2 hwf)
  | resBorrow α p β f ihp ihf =>
      intro hfrozen hwf
      simp only [BC.Value.AllFrozen] at hfrozen
      rw [BC.Value.WellFormedRec.resBorrow_iff] at hwf
      simp only [BC.Value.substLifetimes, hopt hfrozen.1, hopt hfrozen.2.1]
      exact .resBorrow rfl rfl (ihp hfrozen.2.2.1 hwf.2.1) (ihf hfrozen.2.2.2 hwf.2.2)
  | resLoan α p c β f ihp ihc ihf =>
      intro hfrozen hwf
      simp only [BC.Value.AllFrozen] at hfrozen
      rw [BC.Value.WellFormedRec.resLoan_iff] at hwf
      simp only [BC.Value.substLifetimes, hopt hfrozen.1, hopt hfrozen.2.1]
      exact .resLoan rfl rfl (ihp hfrozen.2.2.1 hwf.2.2.1) (ihc hfrozen.2.2.2.1 hwf.2.2.2.1)
        (ihf hfrozen.2.2.2.2 hwf.2.2.2.2)
  | box τ ih =>
      intro hfrozen hwf
      simp only [BC.Value.AllFrozen] at hfrozen
      rw [BC.Value.WellFormedRec.box_iff] at hwf
      simp only [BC.Value.substLifetimes]
      exact .box rfl rfl (ih hfrozen hwf)
  | bot τ _ =>
      intro _ hwf
      rw [BC.Value.WellFormedRec.bot_iff] at hwf
      simp only [BC.Value.substLifetimes]
      exact .bot rfl rfl (hcompat τ hwf)
  | adt T αs τs ihs =>
      intro hfrozen hwf
      simp only [BC.Value.AllFrozen] at hfrozen
      rw [BC.Value.WellFormedRec.adt_iff] at hwf
      obtain ⟨⟨T_d, hd, -, -⟩, hwfs⟩ := hwf
      have hαs : αs.map (fun α => α.map (BC.LftVar.rename σ)) = αs := by
        apply List.ext_getElem
        · simp
        · intro i _ hi
          simp only [List.getElem_map]
          exact hopt (hfrozen.1 αs[i] (List.getElem_mem hi))
      simp only [BC.Value.substLifetimes, hαs]
      refine .adt rfl rfl hd (by simp) (fun i hi => ?_)
      have hi' : i < τs.length := by simpa using hi
      simpa only [List.getElem_map] using
        ihs τs[i] (List.getElem_mem hi') (hfrozen.2 _ (List.getElem_mem hi'))
          (hwfs _ (List.getElem_mem hi'))
  | cons T n τs υs _ ihυ =>
      intro hfrozen hwf
      simp only [BC.Value.AllFrozen] at hfrozen
      rw [BC.Value.WellFormedRec.cons_iff] at hwf
      obtain ⟨hwfτ, -, hwfυ⟩ := hwf
      simp only [BC.Value.substLifetimes]
      refine .cons rfl rfl (by simp) (fun i hi => ?_) (by simp) (fun i hi => ?_)
      · have hi' : i < τs.length := by simpa using hi
        simpa only [List.getElem_map] using
          hcompat τs[i] (hwfτ _ (List.getElem_mem hi'))
      · have hi' : i < υs.length := by simpa using hi
        simpa only [List.getElem_map] using
          ihυ υs[i] (List.getElem_mem hi') (hfrozen _ (List.getElem_mem hi'))
            (hwfυ _ (List.getElem_mem hi'))
  | fnPtr m C τs τ ihs ih =>
      intro hfrozen hwf
      simp only [BC.Value.AllFrozen] at hfrozen
      rw [BC.Value.WellFormedRec.fnPtr_iff] at hwf
      have hfixv : ∀ c ∈ C, ∀ v : Option BC.LftVar,
          (v = c.shorter ∨ v = c.longer) → v.map (BC.LftVar.rename σ) = v := by
        intro c hc v hv
        rcases v with _ | (α | k)
        · rfl
        · have hα : α ∈ BC.LftVarConstraint.lifetimes C :=
            BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, by
              rcases hv with hv | hv
              · exact Or.inl (by rw [← hv]; simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
              · exact Or.inr (by rw [← hv]; simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?])⟩
          simp [BC.LftVar.rename, hfixes α (hfrozen.1 α hα)]
        · rfl
      have hC : C.map (fun c : BC.LftVarConstraint =>
          (⟨c.shorter.map (BC.LftVar.rename σ), c.longer.map (BC.LftVar.rename σ)⟩ :
            BC.LftVarConstraint)) = C := by
        conv_rhs => rw [← List.map_id C]
        apply List.map_congr_left
        intro c hc
        rw [hfixv c hc _ (Or.inl rfl), hfixv c hc _ (Or.inr rfl)]
        rfl
      simp only [BC.Value.substLifetimes, hC]
      refine .fnPtr rfl rfl (by simp) (fun i hi => ?_) (ih hfrozen.2.2 hwf.2)
      have hi' : i < τs.length := by simpa using hi
      simpa only [List.getElem_map] using
        ihs τs[i] (List.getElem_mem hi') (hfrozen.2.1 _ (List.getElem_mem hi'))
          (hwf.1 _ (List.getElem_mem hi'))
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hfrozen hwf
      simp only [BC.Value.AllFrozen] at hfrozen
      rw [BC.Value.WellFormedRec.ifThenElse_iff] at hwf
      simp only [BC.Value.substLifetimes]
      exact .ifThenElse rfl rfl (ih₀ hfrozen.1 hwf.2.1) (ih₁ hfrozen.2 hwf.2.2)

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
  have hopt : ∀ {α : Option BC.LftVar},
      BC.LftFrozenOptOrBound Γ α → α.map (BC.LftVar.rename σ) = α := by
    intro α hfrozen
    rcases α with _ | (α | k)
    · exact (hfrozen : False).elim
    · have hα : α ∈ Γ.frozen := hfrozen
      simp [BC.LftVar.rename, hfixes α hα]
    · rfl
  induction τ using BC.Value.induct with
  | symbolic =>
      simp only [BC.Value.substLifetimes]
      exact ⟨.refl rfl, .refl rfl, .refl rfl, .refl rfl⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Value.AllFrozen] at hfrozen
      obtain ⟨hc, hw₀, hw₁⟩ := BC.Value.WellFormed.ifThenElse_iff.mp hwf
      have h₀ := ih₀ hfrozen.1 hw₀
      have h₁ := ih₁ hfrozen.2 hw₁
      simp only [BC.Value.substLifetimes]
      exact ⟨.ifThenElse rfl rfl h₀.1 h₁.1,
        .ifThenElse rfl rfl h₀.2.1 h₁.2.1,
        .ifThenElse rfl rfl h₀.2.2.1 h₁.2.2.1,
        .ifThenElse rfl rfl h₀.2.2.2 h₁.2.2.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Value.AllFrozen] at hfrozen
      replace hwf := BC.Value.WellFormed.resLoan_iff.mp hwf
      simp only [BC.Value.substLifetimes, hopt hfrozen.1, hopt hfrozen.2.1]
      have hp := ihp hfrozen.2.2.1 hwf.2.2.1
      have hc := ihc hfrozen.2.2.2.1 hwf.2.2.2.1
      have hf := ihf hfrozen.2.2.2.2 hwf.2.2.2.2.1
      exact ⟨.resLoan rfl rfl (.refl rfl) (.refl rfl) hp.2.1 (by simpa using hc.1) hf.1,
        .resLoan rfl rfl (.refl rfl) (.refl rfl) hp.1 (by simpa using hc.2.1) hf.2.1,
        .resLoan rfl rfl (.refl rfl) (.refl rfl)
          (hp.1.toCompat hD (BC.Value.WellFormed.substLifetimes σ hwf.2.2.1)) hc.2.2.1 hf.2.2.1,
        .resLoan rfl rfl (.refl rfl) (.refl rfl)
          (hp.2.1.toCompat hD hwf.2.2.1) hc.2.2.2 hf.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Value.AllFrozen] at hfrozen
      replace hwf := BC.Value.WellFormed.resBorrow_iff.mp hwf
      simp only [BC.Value.substLifetimes, hopt hfrozen.1, hopt hfrozen.2.1]
      have hp := ihp hfrozen.2.2.1 hwf.2.1
      have hf := ihf hfrozen.2.2.2 hwf.2.2.1
      exact ⟨.resBorrow rfl rfl (.refl rfl) (.refl rfl) (BC.Subtype.of_empty_alpha hp.1) hf.2.1,
        .resBorrow rfl rfl (.refl rfl) (.refl rfl) (BC.Subtype.of_empty_alpha hp.2.1) hf.1,
        .resBorrow rfl rfl (.refl rfl) (.refl rfl) hp.2.2.1 hf.2.2.2,
        .resBorrow rfl rfl (.refl rfl) (.refl rfl) hp.2.2.2 hf.2.2.1⟩
  | lit =>
      simp only [BC.Value.substLifetimes]
      exact ⟨.refl rfl, .refl rfl, .refl rfl, .refl rfl⟩
  | fnPtr m C τs τ ihs ih =>
      -- The bodies are open, so instead of the induction hypotheses use that
      -- the renaming only changes uninspected layout annotations.
      have hle := BC.Value.AllFrozen.layoutEquiv_subst hfixes _ hfrozen hwf.2
      have hwf' := BC.Value.WellFormed.substLifetimes σ hwf
      have hsub := hle.subtypeRec hD Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ) ∅
        hwf'.1 hwf'.2 hwf.2
      exact ⟨hsub.1, hsub.2, BC.Subtype.toSharedRec hD hsub.1 hwf'.2,
        BC.Subtype.toSharedRec hD hsub.2 hwf.2⟩
  | var =>
      simp only [BC.Value.substLifetimes]
      exact ⟨.refl rfl, .refl rfl, .refl rfl, .refl rfl⟩
  | tuple τs ihs =>
      simp only [BC.Value.AllFrozen] at hfrozen
      simp only [BC.Value.substLifetimes]
      have hlen : (τs.map (BC.Value.substLifetimes σ)).length =
          τs.length := by simp
      refine ⟨.tuple rfl rfl hlen (fun i hi => ?_),
        .tuple rfl rfl hlen.symm (fun i hi => ?_),
        .tuple rfl rfl hlen (fun i hi => ?_),
        .tuple rfl rfl hlen.symm (fun i hi => ?_)⟩
      · simpa only [List.getElem_map] using
          (ihs τs[i] (List.getElem_mem (by simpa using hi))
            (hfrozen τs[i]
              (List.getElem_mem (by simpa using hi)))
            (BC.Value.WellFormed.tuple_iff.mp hwf τs[i]
              (List.getElem_mem (by simpa using hi)))).1
      · simpa only [List.getElem_map] using
          (ihs τs[i] (List.getElem_mem hi)
            (hfrozen τs[i] (List.getElem_mem hi))
            (BC.Value.WellFormed.tuple_iff.mp hwf τs[i]
              (List.getElem_mem hi))).2.1
      · simpa only [List.getElem_map] using
          (ihs τs[i] (List.getElem_mem (by simpa using hi))
            (hfrozen τs[i]
              (List.getElem_mem (by simpa using hi)))
            (BC.Value.WellFormed.tuple_iff.mp hwf τs[i]
              (List.getElem_mem (by simpa using hi)))).2.2.1
      · simpa only [List.getElem_map] using
          (ihs τs[i] (List.getElem_mem hi)
            (hfrozen τs[i] (List.getElem_mem hi))
            (BC.Value.WellFormed.tuple_iff.mp hwf τs[i]
              (List.getElem_mem hi))).2.2.2
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BC.Value.AllFrozen] at hfrozen
      simp only [BC.Value.substLifetimes]
      rw [hopt hfrozen.1]
      have hwfP := (BC.Value.WellFormed.mutBorrow_iff.mp hwf).2.1
      have hwfC := (BC.Value.WellFormed.mutBorrow_iff.mp hwf).2.2.1
      have hp := ihp hfrozen.2.1 hwfP
      have hc := ihc hfrozen.2.2 hwfC
      exact ⟨.mutBorrow rfl rfl (.refl rfl) hp.2.1 (by simpa using hc.1),
        .mutBorrow rfl rfl (.refl rfl) hp.1 (by simpa using hc.2.1),
        .mutBorrow rfl rfl (.refl rfl) hp.2.2.2 hc.2.2.1,
        .mutBorrow rfl rfl (.refl rfl) hp.2.2.1 hc.2.2.2⟩
  | shrBorrow α τ ih =>
      simp only [BC.Value.AllFrozen] at hfrozen
      simp only [BC.Value.substLifetimes]
      rw [hopt hfrozen.1]
      have hi := ih hfrozen.2 (BC.Value.WellFormed.shrBorrow_iff.mp hwf).1
      exact ⟨.shrBorrow rfl rfl (.refl rfl) hi.2.2.1,
        .shrBorrow rfl rfl (.refl rfl) hi.2.2.2,
        .shrBorrow rfl rfl (.refl rfl) hi.2.2.1,
        .shrBorrow rfl rfl (.refl rfl) hi.2.2.2⟩
  | mutLoan α τ ih =>
      simp only [BC.Value.AllFrozen] at hfrozen
      simp only [BC.Value.substLifetimes]
      rw [hopt hfrozen.1]
      have hi := ih hfrozen.2 (BC.Value.WellFormed.mutLoan_iff.mp hwf).1
      exact ⟨.mutLoan rfl rfl (.refl rfl) hi.1,
        .mutLoan rfl rfl (.refl rfl) hi.2.1,
        .mutLoan rfl rfl (.refl rfl) hi.2.2.1,
        .mutLoan rfl rfl (.refl rfl) hi.2.2.2⟩
  | shrLoan α τ ih =>
      simp only [BC.Value.AllFrozen] at hfrozen
      simp only [BC.Value.substLifetimes]
      rw [hopt hfrozen.1]
      have hi := ih hfrozen.2 (BC.Value.WellFormed.shrLoan_iff.mp hwf).1
      exact ⟨.shrLoan rfl rfl (.refl rfl) hi.1.of_empty_alpha,
        .shrLoan rfl rfl (.refl rfl) hi.2.1.of_empty_alpha,
        .shrLoan rfl rfl hi.2.2.1,
        .shrLoan rfl rfl hi.2.2.2⟩
  | box τ ih =>
      simp only [BC.Value.AllFrozen] at hfrozen
      simp only [BC.Value.substLifetimes]
      have hi := ih hfrozen (BC.Value.WellFormed.box_iff.mp hwf)
      exact ⟨.box rfl rfl hi.1, .box rfl rfl hi.2.1,
        .box rfl rfl hi.2.2.1, .box rfl rfl hi.2.2.2⟩
  | bot τ =>
      simp only [BC.Value.substLifetimes]
      have hwfInner := BC.Value.WellFormed.bot_iff.mp hwf
      have hc :
          BC.Compat D (τ.substLifetimes σ) τ :=
        BC.Compat.ofShape
          (BC.Value.WellFormed.substLifetimes σ hwfInner) hwfInner
          (BC.Value.shape_substLifetimes σ τ)
      exact ⟨.bot rfl rfl (.bot rfl)
          (BC.Compat.symm (.bot rfl hc)),
        .bot rfl rfl (.bot rfl)
          (BC.Compat.symm (.bot rfl hc.symm)),
        .bot rfl rfl (.bot rfl hc),
        .bot rfl rfl (.bot rfl hc.symm)⟩
  | adt T αs τs ihs =>
      -- `Subtype-Adt` does not carry the declared arities, so beyond the
      -- declaration lookup — which the value's own well-formedness supplies —
      -- the frozen lifetime arguments (which `σ` fixes) and the induction
      -- hypotheses on the type arguments are enough.
      simp only [BC.Value.AllFrozen] at hfrozen
      simp only [BC.Value.substLifetimes]
      obtain ⟨T_d, hd, -, -⟩ := (BC.Value.WellFormed.adt_iff.mp hwf).1
      have hαs : αs.map (fun α => α.map (BC.LftVar.rename σ)) = αs := by
        apply List.ext_getElem
        · simp
        · intro i _ hi
          simp only [List.getElem_map]
          exact hopt (hfrozen.1 αs[i] (List.getElem_mem hi))
      rw [hαs]
      have hlen : (τs.map (BC.Value.substLifetimes σ)).length = τs.length := by
        simp
      have harg : ∀ j (hj : j < τs.length),
          BC.Subtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ) ∅
              (τs[j].substLifetimes σ) τs[j] ∧
            BC.Subtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ) ∅
              τs[j] (τs[j].substLifetimes σ) ∧
            BC.SharedSubtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
              (τs[j].substLifetimes σ) τs[j] ∧
            BC.SharedSubtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
              τs[j] (τs[j].substLifetimes σ) :=
        fun j hj =>
          ihs τs[j] (List.getElem_mem hj)
            (hfrozen.2 τs[j] (List.getElem_mem hj))
            ((BC.Value.WellFormed.adt_iff.mp hwf).2.1 τs[j]
              (List.getElem_mem hj))
      refine ⟨.adt rfl rfl hd rfl (fun i _ => BC.LftComp.refl_self)
          hlen (fun j hj => ?_),
        .adt rfl rfl hd rfl (fun i _ => BC.LftComp.refl_self)
          hlen.symm (fun j hj => ?_),
        .adt rfl rfl hd rfl (fun i _ => BC.LftComp.refl_self)
          hlen (fun j hj => ?_),
        .adt rfl rfl hd rfl (fun i _ => BC.LftComp.refl_self)
          hlen.symm (fun j hj => ?_)⟩
      · have hj' : j < τs.length := by simpa using hj
        simpa only [List.getElem_map] using
          BC.SubtypeV.of_both (harg j hj').1 (harg j hj').2.1
      · simpa only [List.getElem_map] using
          BC.SubtypeV.of_both (harg j hj).2.1 (harg j hj).1
      · have hj' : j < τs.length := by simpa using hj
        simpa only [List.getElem_map] using
          BC.SharedSubtypeV.of_both (harg j hj').2.2.1 (harg j hj').2.2.2
      · simpa only [List.getElem_map] using
          BC.SharedSubtypeV.of_both (harg j hj).2.2.2 (harg j hj).2.2.1
  | cons T n τs υs ihτ ihυ =>
      simp only [BC.Value.AllFrozen] at hfrozen
      simp only [BC.Value.substLifetimes]
      have hargsWf := (BC.Value.WellFormed.cons_iff.mp hwf).1
      have hlenτ : (τs.map (BC.Value.substLifetimes σ)).length = τs.length := by simp
      have hlenυ : (υs.map (BC.Value.substLifetimes σ)).length = υs.length := by simp
      have hargs : ∀ j (hj : j < τs.length),
          BC.Compat D (τs[j].substLifetimes σ) τs[j] := by
        intro j hj
        have hw := hargsWf _ (List.getElem_mem hj)
        exact BC.Compat.ofShape (BC.Value.WellFormed.substLifetimes σ hw) hw
          (BC.Value.shape_substLifetimes σ τs[j])
      have hforward : ∀ j (hj : j < (τs.map (BC.Value.substLifetimes σ)).length),
          BC.Compat D (τs.map (BC.Value.substLifetimes σ))[j] τs[j] := by
        intro j hj
        simpa only [List.getElem_map] using hargs j (by simpa using hj)
      have hbackward : ∀ j (hj : j < τs.length),
          BC.Compat D τs[j] (τs.map (BC.Value.substLifetimes σ))[j] := by
        intro j hj
        simpa only [List.getElem_map] using (hargs j hj).symm
      have hargυ := fun k (hk : k < υs.length) =>
        ihυ υs[k] (List.getElem_mem hk) (hfrozen υs[k] (List.getElem_mem hk))
          ((BC.Value.WellFormed.cons_iff.mp hwf).2.2 υs[k] (List.getElem_mem hk))
      refine ⟨.cons rfl rfl hlenτ hforward hlenυ (fun k hk => ?_),
        .cons rfl rfl hlenτ.symm hbackward hlenυ.symm (fun k hk => ?_),
        .cons rfl rfl hlenτ hforward hlenυ (fun k hk => ?_),
        .cons rfl rfl hlenτ.symm hbackward hlenυ.symm (fun k hk => ?_)⟩
      · simpa only [List.getElem_map] using (hargυ k (by simpa using hk)).1
      · simpa only [List.getElem_map] using (hargυ k hk).2.1
      · simpa only [List.getElem_map] using (hargυ k (by simpa using hk)).2.2.1
      · simpa only [List.getElem_map] using (hargυ k hk).2.2.2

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
    CyclicCover (BC.LftCtx.substLifetimesTight σ Γ) (Α.image (Option.map (BC.LftVar.rename σ)))
      (Α_c.image (Option.map (BC.LftVar.rename σ))) allowDead := by
  intro g' hg'
  obtain ⟨γ, hγ, heq⟩ := Finset.mem_image.mp hg'
  cases γ with
  | none => cases heq
  | some g =>
      rw [← heq]
      rcases h g hγ with ⟨had, hdead⟩ | ⟨x, hx, hle, hnd⟩
      · exact Or.inl ⟨had, BC.LftDead.substLifetimesTight σ hdead⟩
      · exact Or.inr ⟨x.map (BC.LftVar.rename σ), Finset.mem_image_of_mem (Option.map (BC.LftVar.rename σ)) hx,
          BC.LftLe.substLifetimesTight σ hle,
          fun hd => hnd (BC.LftDead.substLifetimesTight_inv hc hd)⟩

/-- Lifetime renaming preserves endability: deadness in the renamed context is
    reflected back (`BC.LftDead.substLifetimesTight_inv`), and the subtyping and
    forgettability premises are renamed. -/
private theorem BC.Value.Endable.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime) {Γ : BC.LftCtx} (hcompat : LftSubstCompat σ Γ) :
    ∀ τ : BC.Value, τ.Endable D Δ.toBC Γ →
      (τ.substLifetimes σ).Endable D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ) := by
  have hsub : ∀ {τ τ' : BC.Value}, BC.Subtype D Δ.toBC Γ ∅ τ τ' →
      BC.Subtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ) ∅
        (τ.substLifetimes σ) (τ'.substLifetimes σ) := by
    intro τ τ' h
    simpa only [Finset.image_empty] using BC.Subtype.substLifetimes (Δ := Δ) σ h
  have hall : ∀ τs : List BC.Value, (∀ τ ∈ τs, τ.Endable D Δ.toBC Γ →
        (τ.substLifetimes σ).Endable D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)) →
      BC.Values.EndableAll D Δ.toBC Γ τs →
      BC.Values.EndableAll D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
        (τs.map (BC.Value.substLifetimes σ)) := by
    intro τs ih h
    induction τs with
    | nil => trivial
    | cons τ τs ihτs =>
        exact ⟨ih τ (by simp) h.1, ihτs (fun υ hυ => ih υ (by simp [hυ])) h.2⟩
  have hsel : ∀ (τs : List BC.Value) (bs : List Bool), (∀ τ ∈ τs, τ.Endable D Δ.toBC Γ →
        (τ.substLifetimes σ).Endable D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)) →
      BC.Values.EndableSel D Δ.toBC Γ τs bs →
      BC.Values.EndableSel D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
        (τs.map (BC.Value.substLifetimes σ)) bs := by
    intro τs
    induction τs with
    | nil => intro _ _ _; trivial
    | cons τ τs ihτs =>
        intro bs ih h
        cases bs with
        | nil => trivial
        | cons b bs =>
            exact ⟨fun hb => ih τ (by simp) (h.1 hb),
              ihτs bs (fun υ hυ => ih υ (by simp [hυ])) h.2⟩
  intro τ
  induction τ using BC.Value.induct with
  | lit => intro _; simp only [BC.Value.substLifetimes, BC.Value.Endable]
  | var => intro _; simp only [BC.Value.substLifetimes, BC.Value.Endable]
  | tuple τs ih =>
      intro h
      simp only [BC.Value.substLifetimes, BC.Value.Endable] at h ⊢
      exact hall τs ih h
  | mutBorrow α p c ihp ihc =>
      intro h
      simp only [BC.Value.substLifetimes, BC.Value.Endable] at h ⊢
      exact ⟨fun hd => hsub (h.1 (BC.LftDead.substLifetimesTight_inv hcompat hd)), ihc h.2⟩
  | shrBorrow => intro _; simp only [BC.Value.substLifetimes, BC.Value.Endable]
  | mutLoan α τ ih =>
      intro h
      simp only [BC.Value.substLifetimes, BC.Value.Endable] at h ⊢
      exact ih h
  | shrLoan α τ ih =>
      intro h
      simp only [BC.Value.substLifetimes, BC.Value.Endable] at h ⊢
      exact ih h
  | resLoan α p c β f ihp ihc ihf =>
      intro h
      simp only [BC.Value.substLifetimes, BC.Value.Endable] at h ⊢
      refine ⟨ihc h.1, ihf h.2.1, fun hd => ?_⟩
      have hs := hsub (h.2.2 (BC.LftDead.substLifetimesTight_inv hcompat hd))
      simpa only [BC.Value.substLifetimes] using hs
  | resBorrow α p β f ihp ihf =>
      intro h
      simp only [BC.Value.substLifetimes, BC.Value.Endable] at h ⊢
      exact ⟨ihp h.1, fun hd => hsub (h.2 (BC.LftDead.substLifetimesTight_inv hcompat hd))⟩
  | box τ ih =>
      intro h
      simp only [BC.Value.substLifetimes, BC.Value.Endable] at h ⊢
      exact ih h
  | adt T αs τs ih =>
      intro h
      simp only [BC.Value.substLifetimes, BC.Value.Endable] at h ⊢
      obtain ⟨T_d, hT, h⟩ := h
      refine ⟨T_d, hT, ?_⟩
      by_cases hp : BC.AdtLftPending Γ αs
      · have hp' : BC.AdtLftPending (BC.LftCtx.substLifetimesTight σ Γ)
            (αs.map (fun α => α.map (BC.LftVar.rename σ))) := by
          obtain ⟨i, hi, hd⟩ := hp
          refine ⟨i, by simpa using hi, ?_⟩
          simpa only [List.getElem_map] using BC.LftDead.substLifetimesTight σ (hc := hcompat) hd
        rw [if_pos hp] at h
        rw [if_pos hp']
        have hf := BC.Forgettable.substLifetimes (Δ := Δ) σ (hcompat := hcompat) h
        simpa only [Finset.image_empty, BC.Value.substLifetimes] using hf
      · have hp' : ¬ BC.AdtLftPending (BC.LftCtx.substLifetimesTight σ Γ)
            (αs.map (fun α => α.map (BC.LftVar.rename σ))) := by
          rintro ⟨i, hi, hd⟩
          have hi' : i < αs.length := by simpa using hi
          refine hp ⟨i, hi', BC.LftDead.substLifetimesTight_inv hcompat ?_⟩
          simpa only [List.getElem_map] using hd
        rw [if_neg hp] at h
        rw [if_neg hp']
        exact hsel τs T_d.forget ih h
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [BC.Value.substLifetimes, BC.Value.Endable] at h ⊢
      exact hall υs ihυ h
  | bot => intro _; simp only [BC.Value.substLifetimes, BC.Value.Endable]
  | fnPtr => intro _; simp only [BC.Value.substLifetimes, BC.Value.Endable]
  | symbolic => intro _; simp only [BC.Value.substLifetimes, BC.Value.Endable]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [BC.Value.substLifetimes, BC.Value.Endable] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- The free constraints of an instantiated signature survive a lifetime
    renaming of the context and of the lifetime arguments (the type arguments do
    not occur in the constraints). -/
private theorem satisfies_sig_substLifetimes (σ : Lifetime → Lifetime) {Γ : BC.LftCtx}
    (hcompat : LftSubstCompat σ Γ) {f_d : BC.FunDecl} {n n' : Nat}
    {κs : List (Option BC.LftVar)} {τs τs' : List BC.Value}
    (h : Γ.Satisfies (f_d.sig n κs τs).constraints) :
    (BC.LftCtx.substLifetimesTight σ Γ).Satisfies
      (f_d.sig n' (κs.map (Option.map (BC.LftVar.rename σ))) τs').constraints := by
  rw [BC.FunDecl.satisfies_sig_iff] at h ⊢
  have hb : ∀ x : Option BC.LftVar,
      BC.LftVar.isBound (x.map (BC.LftVar.rename σ)) = BC.LftVar.isBound x := by
    rintro (_ | (a | b))
    · rfl
    · rfl
    · rfl
  intro c hc hbound
  rw [← BC.TypeDecl.lftArg_map (f := Option.map (BC.LftVar.rename σ)) rfl,
    ← BC.TypeDecl.lftArg_map (f := Option.map (BC.LftVar.rename σ)) rfl, hb, hb] at hbound
  rw [← BC.TypeDecl.lftArg_map (f := Option.map (BC.LftVar.rename σ)) rfl,
    ← BC.TypeDecl.lftArg_map (f := Option.map (BC.LftVar.rename σ)) rfl]
  exact BC.LftLe.substLifetimesTight σ (hc := hcompat) (h c hc hbound)

/-- Lifetime renaming preserves the well-formedness of a function pointer: the
    renaming commutes with the instantiation of the signature, and every
    component is renamed (callability via `BC.Value.CallableAt.mapOpt`). -/
private theorem Value.WellFormed.fnPtr_substLifetimes {Δ : TyVarCtx} (hD : D.WellFormed)
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx}
    (hcompat : LftSubstCompat σ Γ)
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    ((Value.fnPtr f τs τ_fn τ_fn_0).substLifetimes σ).WellFormed D Δ
      (BC.LftCtx.substLifetimesTight σ Γ) (Α.image (Option.map (BC.LftVar.rename σ)))
      allowDead := by
  obtain ⟨f_d, hf, -⟩ := id h
  have hstar := Value.WellFormed.fnPtr_star hf h
  obtain ⟨f_d', hf', hlτ, hsig₀, hwτ, hwfs, hsym, -, hmove, hforget, -, -, hpin, hw₀,
    hshape⟩ := h
  have he : f_d' = f_d := Option.some.inj (hf'.symm.trans hf)
  subst he
  let Γ' := BC.LftCtx.substLifetimesTight σ Γ
  have hsig : ∀ (n : Nat) (κs₀ : List (Option BC.LftVar)) (τs₀ : List BC.Value),
      (f_d'.sig n κs₀ τs₀).type.substLifetimes σ =
        (f_d'.sig n (κs₀.map (Option.map (BC.LftVar.rename σ)))
          (τs₀.map (BC.Value.substLifetimes σ))).type := by
    intro n κs₀ τs₀
    have he := BC.DeclCtx.fnSig_substLifetimes (D := D) (f := f) (n := n)
      (αs := κs₀) (τs := τs₀) σ
    rwa [hf.fnSig_eq, hf.fnSig_eq] at he
  have hliveOpt : ∀ α : Option Lifetime, BC.LftLiveOpt Γ (BC.LftVar.ofOpt α) →
      BC.LftLiveOpt Γ' (BC.LftVar.ofOpt (Option.map σ α)) := by
    intro α hα
    cases α with
    | none => trivial
    | some a => exact BC.LftLive.substLifetimesTight hcompat hα
  have hvalidOB : ∀ α A, BC.LftValidOrBound Γ α A →
      BC.LftValidOrBound Γ' (BC.LftVar.mapFree (Option.map σ) α) A := by
    intro α A hα
    rcases α with _ | (a | k)
    · trivial
    · exact BC.LftLive.substLifetimesTight hcompat hα
    · exact hα
  have hcallMap : ∀ τ : BC.Value,
      τ.CallableAt D Δ.toBC (BC.LftValidOrBound Γ · ·) →
      (τ.substLifetimes σ).CallableAt D Δ.toBC (BC.LftValidOrBound Γ' · ·) := by
    intro τ hτ
    rw [BC.Value.substLifetimes_eq_mapOpt]
    exact BC.Value.CallableAt.mapOpt hvalidOB τ hτ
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
  have hstarMap : ∀ τs₀ : List BC.Value,
      FnPtrStar D Δ Γ f_d' τs₀ →
      FnPtrStar D Δ Γ' f_d' (τs₀.map (BC.Value.substLifetimes σ)) := by
    intro τs₀ hs
    obtain ⟨hvalid, hcallc, hfr⟩ := hs
    refine ⟨?_, ?_, FnPtrFresh.substLifetimes hD σ
      (fun _ ha => BC.LftLive.substLifetimesTight hcompat ha)
      (fun c hc => by
        simpa [BC.LftVar.rename] using
          BC.LftLe.substLifetimesTight σ (hc := hcompat) (.assum hc))
      hvalid hfr⟩
    · intro τ hτ
      obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
      rw [BC.Value.substLifetimes_eq_mapOpt]
      exact BC.Value.AllValidLifetimes.mapOpt hliveOpt τ₀ (hvalid τ₀ hτ₀)
    · intro j τ hj hc
      obtain ⟨τ₀, hτ₀, rfl⟩ := hmapGet τs₀ j τ hj
      exact hcallMap τ₀ (hcallc j τ₀ hτ₀ hc)
  have hcommute : ∀ α : Option Lifetime,
      (if BC.LftDead Γ' (Option.map σ α >>= fun a => pure (BC.LftVar.free a)) then none
        else Option.map σ α) =
        Option.map σ
          (if BC.LftDead Γ (α >>= fun a => pure (BC.LftVar.free a)) then none else α) := by
    intro α
    simp only [BC.LftVar.monadLift_eq_ofOpt]
    by_cases hd : BC.LftDead Γ (BC.LftVar.ofOpt α)
    · have hd' := BC.LftDead.substLifetimesTight σ (hc := hcompat) hd
      rw [BC.LftVar.ofOpt_map_rename] at hd'
      rw [if_pos hd', if_pos hd]
      rfl
    · have hnd : ¬ BC.LftDead Γ' (BC.LftVar.ofOpt (Option.map σ α)) := by
        intro hd'
        rw [← BC.LftVar.ofOpt_map_rename] at hd'
        exact hd (BC.LftDead.substLifetimesTight_inv hcompat hd')
      rw [if_neg hd, if_neg hnd]
  have hτend : (τs.map (BC.Value.substLifetimes σ)).map (BC.Value.endDeadLifetimes Γ') =
      (τs.map (BC.Value.endDeadLifetimes Γ)).map (BC.Value.substLifetimes σ) := by
    simp only [List.map_map]
    refine List.map_congr_left (fun τ _ => ?_)
    simp only [Function.comp_apply, BC.Value.endDeadLifetimes,
      BC.Value.substLifetimes_eq_mapOpt]
    exact BC.Value.mapOptLifetimesNoLayout_mapOpt hcommute τ
  have hκend : ∀ κs₀ : List (Option BC.LftVar),
      BC.endLftArgs Γ' (κs₀.map (Option.map (BC.LftVar.rename σ))) =
        (BC.endLftArgs Γ κs₀).map (Option.map (BC.LftVar.rename σ)) := by
    intro κs₀
    simp only [BC.endLftArgs, List.map_map]
    refine List.map_congr_left (fun κ _ => ?_)
    rcases κ with _ | (a | b)
    · simp [BC.LftDead.empty]
    · have hiff : BC.LftDead Γ' (some (.free (σ a))) ↔ BC.LftDead Γ (some (.free a)) :=
        ⟨fun hd' => BC.LftDead.substLifetimesTight_inv (α := some (.free a)) hcompat hd',
          fun hd => BC.LftDead.substLifetimesTight σ (hc := hcompat) (α := some (.free a)) hd⟩
      by_cases hd : BC.LftDead Γ (some (.free a))
      · simp only [Function.comp_apply, Option.map_some, BC.LftVar.rename, if_pos hd,
          Option.map_none]
        exact if_pos (hiff.mpr hd)
      · simp only [Function.comp_apply, Option.map_some, BC.LftVar.rename, if_neg hd]
        exact if_neg (mt hiff.mp hd)
    · have hnd : ∀ Ξ : BC.LftCtx, ¬ BC.LftDead Ξ (some (.bound b)) := by
        intro Ξ hd
        cases hd
      simp only [Function.comp_apply, Option.map_some, BC.LftVar.rename, if_neg (hnd Γ)]
      exact if_neg (hnd Γ')
  have hsigT : FnPtrSig D Δ Γ' allowDead f_d' (τs.map (BC.Value.substLifetimes σ))
      (τ_fn_0.substLifetimes σ) := by
    obtain ⟨n, C, τs_fn, τ', hτ, κs, hκ, hs, hc, hsat⟩ := hsig₀
    subst hτ
    refine ⟨n, _, _, _, by simp only [BC.Value.substLifetimes]; exact rfl,
      κs.map (Option.map (BC.LftVar.rename σ)), ?_, ?_, ?_, ?_⟩
    · intro κ hκ'
      obtain ⟨κ₀, hκ₀, rfl⟩ := List.mem_map.mp hκ'
      rcases hκ κ₀ hκ₀ with rfl | ⟨α, rfl⟩ | ⟨m, hm, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨σ α, rfl⟩)
      · exact Or.inr (Or.inr ⟨m, hm, rfl⟩)
    · have hs' := BC.SharedSubtype.substLifetimes (Δ := Δ) σ (hcompat := hcompat) hs
      rwa [hsig] at hs'
    · cases allowDead with
      | false =>
          simp only [Bool.false_eq_true, if_false] at hc ⊢
          rw [← hsig]
          exact hcallMap _ hc
      | true =>
          simp only [if_true] at hc ⊢
          rw [hκend, hτend, ← hsig]
          exact hcallMap _ hc
    · cases allowDead with
      | false =>
          simp only [Bool.false_eq_true, if_false] at hsat ⊢
          exact satisfies_sig_substLifetimes σ hcompat hsat
      | true =>
          simp only [if_true] at hsat ⊢
          rw [hκend]
          exact satisfies_sig_substLifetimes σ hcompat hsat
  have htarget : FnPtrStar D Δ Γ' f_d'
      (if allowDead then (τs.map (BC.Value.substLifetimes σ)).map (BC.Value.endDeadLifetimes Γ')
        else τs.map (BC.Value.substLifetimes σ)) := by
    have hm := hstarMap _ hstar
    cases allowDead with
    | false => simpa only [Bool.false_eq_true, if_false] using hm
    | true =>
        simp only [if_true] at hm ⊢
        rw [hτend]
        exact hm
  obtain ⟨hvalid', hcallc', hfresh'⟩ := htarget
  simp only [Value.substLifetimes]
  refine ⟨f_d', hf', by simpa using hlτ, hsigT, BC.Value.WellFormedRec.substLifetimes σ hwτ,
    ?_, ?_, hvalid', ?_, ?_, hcallc', hfresh',
    BC.SharedSubtype.substLifetimes (Δ := Δ) σ (hcompat := hcompat) hpin,
    BC.Value.WellFormedRec.substLifetimes σ hw₀, ?_⟩
  · intro τ hτ
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact BC.Value.WellFormed.substLifetimes σ (hwfs τ₀ hτ₀)
  · intro τ hτ
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    rw [BC.Value.substLifetimes_eq_mapOpt, BC.Value.symbols_mapOptLifetimes]
    exact hsym τ₀ hτ₀
  · intro j τ_j hj hm
    obtain ⟨τ₀, hτ₀, rfl⟩ := hmapGet τs j τ_j hj
    rw [BC.Value.substLifetimes_eq_mapOpt]
    exact BC.Value.isMoveable.mapOpt rfl τ₀ (hmove j τ₀ hτ₀ hm)
  · intro j τ_j hj hm
    obtain ⟨τ₀, hτ₀, rfl⟩ := hmapGet τs j τ_j hj
    simpa only [Finset.image_empty] using
      BC.Forgettable.substLifetimes (Δ := Δ) σ (hcompat := hcompat) (hforget j τ₀ hτ₀ hm)
  · obtain ⟨n, C, τs', τ', rfl⟩ := hshape
    exact ⟨_, _, _, _, by simp only [BC.Value.substLifetimes]; rfl⟩

private theorem Value.WellFormed.substLifetimes (hD : D.WellFormed) {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx}
    (hcompat : LftSubstCompat σ Γ)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hfrozenLive : Γ.frozen ⊆ Γ.live)
    (htyFrozen : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ → τ.AllFrozen Γ)
    {Α : BC.LftSet} {allowDead : Bool}
    {v : Value} (h : v.WellFormed D Δ Γ Α allowDead) :
    (v.substLifetimes σ).WellFormed D Δ
      (BC.LftCtx.substLifetimesTight σ Γ) (Α.image (Option.map (BC.LftVar.rename σ))) allowDead := by
  have key : ∀ n (v : Value) (Α : BC.LftSet) (allowDead : Bool), sizeOf v < n →
      Value.WellFormed D Δ Γ Α v allowDead →
      Value.WellFormed D Δ (BC.LftCtx.substLifetimesTight σ Γ)
        (Α.image (Option.map (BC.LftVar.rename σ))) (v.substLifetimes σ) allowDead
        := by
    intro n
    induction n with
    | zero =>
        intro v Α allowDead hsize
        omega
    | succ n ih =>
        intro v Α allowDead hsize h
        cases v with
        | ifThenElse s b inner τ_i_0 τ =>
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            exact ⟨ih inner Α allowDead (by simp at hsize; omega) h.1,
              BC.Value.WellFormedRec.substLifetimes σ h.2.1,
              CompatType.substLifetimes σ h.2.2.1,
              BC.SharedSubtype.substLifetimes σ h.2.2.2.1,
              BC.Value.WellFormedRec.substLifetimes σ h.2.2.2.2⟩
        | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
            simp only [Value.substLifetimes, Value.WellFormed, BC.LftVar.monadLift_eq_ofOpt,
              ← BC.LftVar.ofOpt_map_rename] at h ⊢
            refine ⟨BC.LftLe.substLifetimesTight σ h.1,
              BC.LftLe.substLifetimesTight σ h.2.1,
              BC.LftLe.substLifetimesTight σ h.2.2.1, ?_,
              CompatType.substLifetimes σ h.2.2.2.2.1,
              BC.Compat.substLifetimes σ h.2.2.2.2.2.1,
              subtypeSequence.substLifetimes σ h.2.2.2.2.2.2.1, ?_,
              (fun hv => BC.LftDead.substLifetimesTight σ (h.2.2.2.2.2.2.2.2.1 hv)),
              BC.Value.WellFormedRec.substLifetimes σ h.2.2.2.2.2.2.2.2.2.1,
              BC.Value.WellFormedRec.substLifetimes σ h.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
            · exact (ih c _ allowDead (by simp at hsize; omega) h.2.2.2.1).change_alpha
                (BC.LftSet.filterLe_image_subst_retarget σ)
            · intro he
              obtain ⟨hd, ht, hf⟩ := h.2.2.2.2.2.2.2.1 he
              refine ⟨BC.LftDead.substLifetimesTight σ hd, ?_, ?_⟩
              · simpa only [Finset.image_empty] using HasType.substLifetimes σ ht
              · simpa only [Finset.image_empty] using Forgettable.substLifetimes σ hf
            · intro t ht
              obtain ⟨t, hmem, rfl⟩ := List.mem_map.mp ht
              exact BC.Value.WellFormedRec.substLifetimes σ (h.2.2.2.2.2.2.2.2.2.2.2 t hmem)
        | resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f =>
            simp only [Value.substLifetimes, Value.WellFormed, BC.LftVar.monadLift_eq_ofOpt,
              ← BC.LftVar.ofOpt_map_rename] at h ⊢
            refine ⟨BC.LftLe.substLifetimesTight σ h.1,
              BC.LftLe.substLifetimesTight σ h.2.1,
              BC.LftLe.substLifetimesTight σ h.2.2.1,
              fun hr => BC.LftDead.substLifetimesTight σ (h.2.2.2.1 hr), ?_, ?_, ?_,
              BC.Value.WellFormedRec.substLifetimes σ h.2.2.2.2.2.2.2.1,
              BC.Value.WellFormedRec.substLifetimes σ h.2.2.2.2.2.2.2.2.1, ?_⟩
            · exact (subtypeSequence.substLifetimes σ h.2.2.2.2.1).retarget_alpha
                (BC.LftSet.filterLe_image_subst_retarget σ)
            · simpa only [latestFuture_substLifetimes] using
                BC.Compat.substLifetimes σ h.2.2.2.2.2.1
            · simpa only [Finset.image_empty] using
                BC.Subtype.substLifetimes σ h.2.2.2.2.2.2.1
            · intro t ht
              obtain ⟨t, hmem, rfl⟩ := List.mem_map.mp ht
              exact BC.Value.WellFormedRec.substLifetimes σ (h.2.2.2.2.2.2.2.2.2 t hmem)
        | activatedResLoan α p c β f l =>
            simp only [Value.substLifetimes, Value.WellFormed, BC.LftVar.monadLift_eq_ofOpt,
              ← BC.LftVar.ofOpt_map_rename] at h ⊢
            refine ⟨BC.LftDead.substLifetimesTight σ h.1, ?_,
              ih l Α allowDead (by simp at hsize; omega) h.2.2.1,
              ?_⟩
            · simpa only [BC.Value.substLifetimes] using
                BC.Value.WellFormedRec.substLifetimes σ h.2.1
            · simpa only [BC.Value.substLifetimes] using
                HasType.substLifetimes σ h.2.2.2
        | activatedResBorrow α p β f b =>
            simp only [Value.substLifetimes, Value.WellFormed, BC.LftVar.monadLift_eq_ofOpt,
              ← BC.LftVar.ofOpt_map_rename] at h ⊢
            refine ⟨?_, ih b Α allowDead (by simp at hsize; omega) h.2.1,
              ?_⟩
            · simpa only [BC.Value.substLifetimes] using
                BC.Value.WellFormedRec.substLifetimes σ h.1
            · simpa only [BC.Value.substLifetimes] using
                HasType.substLifetimes σ h.2.2
        | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            refine ⟨BC.LftLe.substLifetimesTight σ h.1,
              fun he => BC.LftDead.substLifetimesTight σ (h.2.1 he),
              subtypeSequence.substLifetimes σ h.2.2.1, ?_, ?_,
              BC.Value.WellFormedRec.substLifetimes σ h.2.2.2.2.2.1, ?_⟩
            · exact ih c Α_c true (by simp at hsize; omega) h.2.2.2.1
            · simpa only [Finset.image_empty] using
                Forgettable.substLifetimes σ h.2.2.2.2.1
            · intro t ht
              obtain ⟨t, hmem, rfl⟩ := List.mem_map.mp ht
              exact BC.Value.WellFormedRec.substLifetimes σ (h.2.2.2.2.2.2 t hmem)
        | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
            simp only [Value.substLifetimes, Value.WellFormed, BC.LftVar.monadLift_eq_ofOpt,
              ← BC.LftVar.ofOpt_map_rename] at h ⊢
            refine ⟨BC.LftLe.substLifetimesTight σ h.1,
              (CyclicCover.substLifetimes σ h.2.1).retarget
                (BC.LftSet.filterLe_image_subst_retarget σ), ?_, ?_, ?_,
              BC.Value.WellFormedRec.substLifetimes σ h.2.2.2.2.2.1,
              BC.Value.WellFormedRec.substLifetimes σ h.2.2.2.2.2.2.1, ?_⟩
            · simpa only [latestFuture_substLifetimes] using
                BC.Compat.substLifetimes σ h.2.2.1
            · simpa only [Finset.image_empty] using
                BC.Subtype.substLifetimes σ h.2.2.2.1
            · exact (subtypeSequence.substLifetimes σ h.2.2.2.2.1).retarget_alpha
                (BC.LftSet.filterLe_image_subst_retarget σ)
            · intro t ht
              obtain ⟨t, hmem, rfl⟩ := List.mem_map.mp ht
              exact BC.Value.WellFormedRec.substLifetimes σ (h.2.2.2.2.2.2.2 t hmem)
        | lit =>
            simp only [Value.substLifetimes, Value.WellFormed]
        | fnPtr f τs τ_fn τ_fn_0 =>
            exact Value.WellFormed.fnPtr_substLifetimes hD σ hcompat h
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
                omega) hwfInner
            have htypeSub :=
              HasType.substLifetimes σ htype
            have htype' :
                HasType D Δ (BC.LftCtx.substLifetimesTight σ Γ)
                  (Α.image (Option.map (BC.LftVar.rename σ))) (inner.substLifetimes σ) τ :=
              BC.Subtype.trans htypeSub
                (BC.Value.AllFrozen.substEquiv hD hfixes
                  (htyFrozen hlookup) hwfτ).1.of_empty_alpha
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
            have listKey : ∀ vs : List Value,
                Values.WellFormed D Δ Γ Α vs allowDead →
                sizeOf (Value.tuple vs) < n + 1 →
                Values.WellFormed D Δ (BC.LftCtx.substLifetimesTight σ Γ)
                  (Α.image (Option.map (BC.LftVar.rename σ)))
                  (vs.map (Value.substLifetimes σ)) allowDead := by
              intro vs
              induction vs with
              | nil =>
                  intro hwf hsize
                  trivial
              | cons v vs ihTail =>
                  intro hwf hsize
                  exact ⟨ih v Α _ (by simp at hsize; omega) hwf.1,
                    ihTail hwf.2 (by simp at hsize ⊢; omega)⟩
            exact listKey vs h hsize
        | mutLoan vis ℓ α₀ α τ_f τs =>
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            refine ⟨BC.LftLe.substLifetimesTight σ h.1,
              fun hhidden =>
                BC.LftDead.substLifetimesTight σ (h.2.1 hhidden),
              subtypeSequence.substLifetimes σ h.2.2.1,
              BC.Value.WellFormedRec.substLifetimes σ h.2.2.2.1, ?_⟩
            intro υ hυ
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ
            exact BC.Value.WellFormedRec.substLifetimes σ (h.2.2.2.2 w hw)
        | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
            simp only [Value.substLifetimes, Value.WellFormed, BC.LftVar.monadLift_eq_ofOpt,
              ← BC.LftVar.ofOpt_map_rename] at h ⊢
            have hinner := (ih v _ _ (by simp_all; omega) h.2.2.2.1).change_alpha
              (BC.LftSet.filterLe_image_subst_retarget σ)
            exact ⟨BC.LftLe.substLifetimesTight σ h.1,
              CompatType.substLifetimes σ h.2.1,
              by simpa only [Finset.image_empty] using
                BC.Subtype.substLifetimes σ h.2.2.1,
              hinner,
              BC.Value.WellFormedRec.substLifetimes σ h.2.2.2.2⟩
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
            simp only [Value.substLifetimes, Value.WellFormed, BC.LftVar.monadLift_eq_ofOpt,
              ← BC.LftVar.ofOpt_map_rename] at h ⊢
            exact ⟨BC.Compat.substLifetimes σ h.1,
              BC.LftDead.substLifetimesTight σ h.2.1,
              BC.Value.WellFormedRec.substLifetimes σ h.2.2.1,
              BC.Value.WellFormedRec.substLifetimes σ h.2.2.2.1,
              by simpa only [Finset.image_empty] using
                BC.Subtype.substLifetimes σ h.2.2.2.2.1,
              BC.SharedSubtype.substLifetimes σ h.2.2.2.2.2.1,
              BC.Value.WellFormedRec.substLifetimes σ h.2.2.2.2.2.2⟩
        | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
            simp only [Value.substLifetimes, Value.WellFormed, BC.LftVar.monadLift_eq_ofOpt,
              ← BC.LftVar.ofOpt_map_rename] at h ⊢
            refine ⟨fun hhidden =>
                BC.LftDead.substLifetimesTight σ (h.1 hhidden),
              CyclicCover.substLifetimes σ h.2.1,
              subtypeSequence.substLifetimes σ h.2.2.1,
              BC.Value.WellFormedRec.substLifetimes σ h.2.2.2.1, ?_⟩
            intro υ hυ
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ
            exact BC.Value.WellFormedRec.substLifetimes σ (h.2.2.2.2 w hw)
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
            simp only [Value.substLifetimes, Value.WellFormed, BC.LftVar.monadLift_eq_ofOpt,
              ← BC.LftVar.ofOpt_map_rename] at h ⊢
            have hty := HasType.substLifetimes σ h.2.2.1
            have hinner := ih v Α_c _ (by simp_all; omega) h.2.2.2.1
            simp only [Finset.image_empty] at hty
            exact ⟨BC.Compat.substLifetimes σ h.1,
              BC.LftDead.substLifetimesTight σ h.2.1,
              hty,
              hinner,
              BC.Value.WellFormedRec.substLifetimes σ h.2.2.2.2.1,
              BC.Value.WellFormedRec.substLifetimes σ h.2.2.2.2.2.1,
              by simpa only [Finset.image_empty] using
                BC.Subtype.substLifetimes σ h.2.2.2.2.2.2.1,
              BC.SharedSubtype.substLifetimes σ h.2.2.2.2.2.2.2.1,
              BC.Value.WellFormedRec.substLifetimes σ h.2.2.2.2.2.2.2.2⟩
        | virtualMutLoan α₀ α v τ_f τs =>
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            have hty :=
              HasType.substLifetimes σ h.2.2.1
            rw [BC.LftCtx.substLifetimesTight_kill σ] at hty
            have hforgetInner :=
              Forgettable.substLifetimes σ h.2.2.2.2.1
            simp only [Finset.image_empty] at hforgetInner
            refine ⟨ih v Α _ (by simp_all; omega) h.1,
              BC.LftLe.substLifetimesTight σ h.2.1,
              hty,
              subtypeSequence.substLifetimes σ
                h.2.2.2.1,
              hforgetInner,
              BC.Value.WellFormedRec.substLifetimes σ h.2.2.2.2.2.1, ?_⟩
            intro υ hυ
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ
            exact BC.Value.WellFormedRec.substLifetimes σ
              (h.2.2.2.2.2.2 w hw)
        | fakeMutLoan α v =>
            simp only [Value.substLifetimes]
            exact ih v Α _ (by simp_all; omega) h
        | shrLoan vis ℓ α v =>
            /- The hidden-loan justification travels with the index; the payload
               index grows by the loan's lifetime exactly when it is visible. -/
            simp only [Value.substLifetimes, Value.WellFormed, BC.LftVar.monadLift_eq_ofOpt,
              ← BC.LftVar.ofOpt_map_rename] at h ⊢
            have hinner := ih v (if vis then insert (BC.LftVar.ofOpt α) Α else Α) allowDead
              (by simp_all; omega) h.2
            refine ⟨fun hhidden => ?_, ?_⟩
            · rcases h.1 hhidden with ⟨had, hdead⟩ | ⟨γ, hγ, hle, hnd⟩
              · exact Or.inl ⟨had, BC.LftDead.substLifetimesTight σ hdead⟩
              · exact Or.inr ⟨γ.map (BC.LftVar.rename σ),
                  Finset.mem_image_of_mem (Option.map (BC.LftVar.rename σ)) hγ,
                  BC.LftLe.substLifetimesTight σ hle,
                  fun hd =>
                    hnd (BC.LftDead.substLifetimesTight_inv hcompat hd)⟩
            · cases vis with
              | false => simpa using hinner
              | true => simpa [Finset.image_insert] using hinner
        | shrBorrow ℓ α₀ τ₀ α τ =>
            simp only [Value.substLifetimes, Value.WellFormed, BC.LftVar.monadLift_eq_ofOpt,
              ← BC.LftVar.ofOpt_map_rename] at h ⊢
            exact ⟨BC.LftLe.substLifetimesTight σ h.1,
              BC.SharedSubtype.substLifetimes σ h.2.1,
              BC.Value.WellFormedRec.substLifetimes σ h.2.2.1,
              BC.Value.WellFormedRec.substLifetimes σ h.2.2.2⟩
        | deadShrBorrow α τ₀ τ =>
            simp only [Value.substLifetimes, Value.WellFormed, BC.LftVar.monadLift_eq_ofOpt,
              ← BC.LftVar.ofOpt_map_rename] at h ⊢
            exact ⟨BC.LftDead.substLifetimesTight σ h.1,
              BC.Value.WellFormedRec.substLifetimes σ h.2.1,
              BC.SharedSubtype.substLifetimes σ h.2.2.1,
              BC.Value.WellFormedRec.substLifetimes σ h.2.2.2⟩
        | box v =>
            simp only [Value.substLifetimes]
            exact ih v Α _ (by simp_all; omega) h
        | bot inner τ =>
            cases inner with
            | none =>
                simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
                exact BC.Value.WellFormedRec.substLifetimes σ h
            | some v =>
                simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
                exact ⟨Forgettable.substLifetimes σ h.1,
                  CompatType.substLifetimes σ h.2.1,
                  ih v Α _ (by simp_all; omega) h.2.2.1,
                  BC.Value.WellFormedRec.substLifetimes σ h.2.2.2⟩
        | adt T nn cns αs τs vs =>
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            obtain ⟨⟨T_d, hd, hshape, hlenα, hlenτ, hnlt, hf⟩,
              hvals⟩ := h
            have hvalues : ∀ vs : List Value,
                Values.WellFormed D Δ Γ Α vs allowDead → sizeOf vs < n →
                Values.WellFormed D Δ (BC.LftCtx.substLifetimesTight σ Γ)
                  (Α.image (Option.map (BC.LftVar.rename σ)))
                  (vs.map (Value.substLifetimes σ)) allowDead := by
              intro vs
              induction vs with
              | nil => intro _ _; trivial
              | cons w ws ihTail =>
                  intro hall hsizeList
                  exact ⟨ih w Α _ (by simp at hsizeList; omega) hall.1,
                    ihTail hall.2 (by simp at hsizeList ⊢; omega)⟩
            have hlfts :
                (αs.map (List.map (Option.map σ))).getD (List.replicate T_d.lifetimes.length none) =
                (αs.getD (List.replicate T_d.lifetimes.length none)).map (Option.map σ) := by
              cases αs with
              | none => simp
              | some lfts => rfl
            refine ⟨⟨T_d, hd, by simpa only [Option.map_eq_none_iff] using hshape,
              ?_, by simpa using hlenτ, hnlt, ?_⟩,
              hvalues vs hvals.1 (by simp at hsize ⊢; omega),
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
              rw [hlfts, listBindOfOpt_map_rename, hcomm]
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
              obtain ⟨sourceTy, hsourceTy, rfl⟩ := List.mem_map.mp hτ
              exact BC.Value.WellFormedRec.substLifetimes σ (hvals.2 sourceTy hsourceTy)
  exact key (sizeOf v + 1) v Α allowDead (Nat.lt_succ_self _) h

private theorem SharedSubtypeVT.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {v : Value} {τ : BC.Value}
    [hcompat : LftSubstCompat σ Γ]
    (h : SharedSubtypeVT D Δ Γ v τ) :
    SharedSubtypeVT D Δ (BC.LftCtx.substLifetimesTight σ Γ)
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
      exact .ifThenElseTrue rfl rfl ih (BC.SharedSubtype.substLifetimes σ hi)
  | ifThenElseFalse hv ht hi hc ih =>
      subst hv; subst ht
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .ifThenElseFalse rfl rfl (BC.SharedSubtype.substLifetimes σ hi) ih
  | resLoan hv ha hb hp hc hm hs ih =>
      subst hv
      simp only [Value.substLifetimes]
      have hs' := BC.SharedSubtype.substLifetimes σ hs
      simp only [BC.Value.substLifetimes] at hs'
      exact .resLoan rfl (BC.LftLe.substLifetimesTight σ ha)
        (BC.LftLe.substLifetimesTight σ hb) (BC.Compat.substLifetimes σ hp)
        ih (List.mem_map.mpr ⟨_, hm, rfl⟩) hs'
  | resBorrow hv ha hb hm hf hs =>
      subst hv
      simp only [Value.substLifetimes]
      have hs' := BC.SharedSubtype.substLifetimes σ hs
      simp only [BC.Value.substLifetimes] at hs'
      exact .resBorrow rfl (BC.LftLe.substLifetimesTight σ ha)
        (BC.LftLe.substLifetimesTight σ hb) (List.mem_map.mpr ⟨_, hm, rfl⟩)
        (BC.SharedSubtype.substLifetimes σ hf) hs'
  | cyclicResLoan hv hb hm hs =>
      subst hv
      simp only [Value.substLifetimes]
      have hs' := BC.SharedSubtype.substLifetimes σ hs
      simp only [BC.Value.substLifetimes] at hs'
      exact .cyclicResLoan rfl (BC.LftLe.substLifetimesTight σ hb)
        (List.mem_map.mpr ⟨_, hm, rfl⟩) hs'
  | cyclicResBorrow hv ht hb hm hf hc =>
      subst hv; subst ht
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .cyclicResBorrow rfl rfl (BC.LftLe.substLifetimesTight σ hb)
        (List.mem_map.mpr ⟨_, hm, rfl⟩) (BC.SharedSubtype.substLifetimes σ hf)
        (BC.SharedSubtype.substLifetimes σ hc)
  | activatedResLoan hv ht hd hp hc hi ih =>
      subst hv; subst ht
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      simp only [BC.Value.substLifetimes] at ih
      exact .activatedResLoan rfl rfl (BC.LftDead.substLifetimesTight σ hd)
        (BC.Compat.substLifetimes σ hp) (BC.SharedSubtype.substLifetimes σ hc) ih
  | activatedResBorrow hv ht hi ih =>
      subst hv; subst ht
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      simp only [BC.Value.substLifetimes] at ih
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
      simp only [BC.Value.substLifetimes]
      simp only [BC.Value.substLifetimes] at ih
      exact .resLoanDeadRight rfl (BC.LftDead.substLifetimesTight σ hd)
        (BC.Compat.substLifetimes σ hp) (BC.Compat.substLifetimes σ hf) ih
  | resBorrowRight ht hi ih =>
      subst ht
      simp only [BC.Value.substLifetimes]
      simp only [BC.Value.substLifetimes] at ih
      exact .resBorrowRight rfl ih
  | lit hv hτ hs =>
      subst_vars
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .lit rfl rfl (by simpa only [BC.Value.substLifetimes] using
        BC.SharedSubtype.substLifetimes σ hs)
  | fnPtr hv hτ hs =>
      subst_vars
      simp only [Value.substLifetimes]
      have hs' := BC.SharedSubtype.substLifetimes (Δ := Δ) σ hs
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
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .mutBorrow rfl rfl
        (BC.LftLe.substLifetimesTight σ hle)
        (BC.SharedSubtype.substLifetimes σ hc) ih
  | deadMutBorrow hv hτ hle hp hc =>
      subst_vars
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .deadMutBorrow rfl rfl
        (by rw [bindFree_map_rename]; exact BC.LftLe.substLifetimesTight σ hle)
        (BC.SharedSubtype.substLifetimes σ hp)
        (BC.SharedSubtype.substLifetimes σ hc)
  | shrBorrow hv hτ hle hshared =>
      subst_vars
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .shrBorrow rfl rfl
        (BC.LftLe.substLifetimesTight σ hle)
        (BC.SharedSubtype.substLifetimes σ hshared)
  | deadShrBorrow hv hτ hle hshared =>
      subst_vars
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .deadShrBorrow rfl rfl
        (by rw [bindFree_map_rename]; exact BC.LftLe.substLifetimesTight σ hle)
        (BC.SharedSubtype.substLifetimes σ hshared)
  | mutLoan hv hle hmem hshared =>
      subst_vars
      have hshared' :=
        BC.SharedSubtype.substLifetimes σ hshared
      simp only [BC.Value.substLifetimes] at hshared'
      simp only [Value.substLifetimes]
      exact .mutLoan rfl
        (BC.LftLe.substLifetimesTight σ hle)
        (List.mem_map.mpr ⟨_, hmem, rfl⟩)
        hshared'
  | virtualMutLoan hv hle hmem hshared =>
      subst_vars
      have hshared' :=
        BC.SharedSubtype.substLifetimes σ hshared
      simp only [BC.Value.substLifetimes] at hshared'
      simp only [Value.substLifetimes]
      exact .virtualMutLoan rfl
        (BC.LftLe.substLifetimesTight σ hle)
        (List.mem_map.mpr ⟨_, hmem, rfl⟩)
        hshared'
  | cyclicMutLoan hv hmem hshared =>
      subst_vars
      have hshared' :=
        BC.SharedSubtype.substLifetimes σ hshared
      simp only [BC.Value.substLifetimes] at hshared'
      simp only [Value.substLifetimes]
      exact .cyclicMutLoan rfl
        (List.mem_map.mpr ⟨_, hmem, rfl⟩)
        hshared'
  | cyclicMutBorrow hv hτ hge hp hc =>
      subst_vars
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .cyclicMutBorrow rfl rfl
        (by rw [bindFree_map_rename]; exact BC.LftLe.substLifetimesTight σ hge)
        (BC.SharedSubtype.substLifetimes σ hp)
        (BC.SharedSubtype.substLifetimes σ hc)
  | fakeMutLoan hv hτ hle _ ih =>
      subst_vars
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .fakeMutLoan rfl rfl
        (by rw [bindFree_map_rename]; exact BC.LftLe.substLifetimesTight σ hle) ih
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
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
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
      rw [BC.LftCtx.substLifetimesTight_kill σ] at ih
      simp only [BC.Value.substLifetimes]
      exact .mutLoanRight rfl ih
  | shrLoanRight hτ _ ih =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .shrLoanRight rfl ih
  | adt hv hτ hd hα hlenτ hargs hm hfield hlen _ ih =>
      subst hv
      subst hτ
      subst hfield
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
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
      Α_c'.image (Option.map (BC.LftVar.rename σ)) = Α_c ∧ α'.map σ = α ∧ τ_f'.substLifetimes σ = τ_f ∧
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
      Α_c'.image (Option.map (BC.LftVar.rename σ)) = Α_c ∧ β'.map σ = β ∧ τ_p'_0.substLifetimes σ = τ_p_0 ∧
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
    {α : Option BC.LftVar} (h : BC.LftLiveOpt Γ α) :
    BC.LftLiveOpt Γ' (α.map (BC.LftVar.rename σ)) := by
  rcases α with _ | (α | k)
  · trivial
  · exact hlive α h
  · exact (h : False).elim

/-- `BC.LftLiveOpt.substLive`, for an embedded LLBCα lifetime. -/
private theorem BC.LftLiveOpt.substLiveLft
    {σ : Lifetime → Lifetime} {Γ Γ' : BC.LftCtx}
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' (σ α))
    {α : Option Lifetime} (h : BC.LftLiveOpt Γ (α >>= fun a => pure (BC.LftVar.free a))) :
    BC.LftLiveOpt Γ' (α.map σ >>= fun a => pure (BC.LftVar.free a)) := by
  rw [bindFree_map_rename]
  exact BC.LftLiveOpt.substLive hlive h

private theorem BC.LftSet.liveOpt_substLive
    {σ : Lifetime → Lifetime} {Γ Γ' : BC.LftCtx}
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' (σ α))
    {Α : BC.LftSet} (h : ∀ γ ∈ Α, BC.LftLiveOpt Γ γ) :
    ∀ γ ∈ Α.image (Option.map (BC.LftVar.rename σ)), BC.LftLiveOpt Γ' γ := by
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
            refine ⟨hlive _ h.1, BC.LftLiveOpt.substLiveLft hlive h.2.1,
              hlive _ h.2.2.1, BC.LftLiveOpt.substLiveLft hlive h.2.2.2.1,
              ih c (by simp at hsize; omega) h.2.2.2.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.2.2.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.2.2.2.2.1, ?_⟩
            intro t ht
            obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
            exact BC.Value.AllValidLifetimes.substLive hlive (h.2.2.2.2.2.2.2 t hm)
        | resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            refine ⟨hlive _ h.1, hlive _ h.2.1, hlive _ h.2.2.1,
              BC.LftLiveOpt.substLiveLft hlive h.2.2.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.2.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.2.2.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.2.2.2.2.1, ?_⟩
            intro t ht
            obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
            exact BC.Value.AllValidLifetimes.substLive hlive (h.2.2.2.2.2.2.2 t hm)
        | activatedResLoan α p c β f l =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            exact ⟨BC.LftLiveOpt.substLiveLft hlive h.1, BC.LftLiveOpt.substLiveLft hlive h.2.1,
              ih l (by simp at hsize; omega) h.2.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.2.2.1,
              BC.Value.AllValidLifetimes.substLive hlive h.2.2.2.2.2⟩
        | activatedResBorrow α p β f b =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            exact ⟨BC.LftLiveOpt.substLiveLft hlive h.1, BC.LftLiveOpt.substLiveLft hlive h.2.1,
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
            refine ⟨hlive _ h.1, BC.LftLiveOpt.substLiveLft hlive h.2.1,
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
                (∀ α ∈ γs, BC.LftLiveOpt Γ (α >>= fun a => pure (BC.LftVar.free a))) →
                ∀ α ∈ γs.map (Option.map σ),
                  BC.LftLiveOpt (Γ') (α >>= fun a => pure (BC.LftVar.free a)) := by
              intro γs hall α hα
              obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
              exact BC.LftLiveOpt.substLiveLft hlive (hall β hβ)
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

private theorem relatedMutb.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {α_l₀ α_b₀ : Lifetime}
    [hcompat : LftSubstCompat σ Γ]
    {τ_f τ_p : BC.Value}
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
      Α_c'.image (Option.map (BC.LftVar.rename σ)) = Α_c ∧ σ β₀' = β₀ := by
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
      Α_c'.image (Option.map (BC.LftVar.rename σ)) = Α_c ∧ σ β₀' = β₀ ∧ w₀.substLifetimes σ = w := by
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
            · simpa only [Finset.image_empty] using BC.Subtype.substLifetimes σ hp
            · simpa only [Finset.image_empty] using BC.Subtype.substLifetimes σ hf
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
            · simpa only [Finset.image_empty] using BC.Subtype.substLifetimes σ hp
            · simpa only [Finset.image_empty] using BC.Subtype.substLifetimes σ hf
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
            · simpa only [Finset.image_empty] using HasType.substLifetimes σ ht
            · simpa only [Finset.image_empty] using BC.Subtype.substLifetimes σ hf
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
            · simpa only [Finset.image_empty] using HasType.substLifetimes σ ht
            · simpa only [Finset.image_empty] using BC.Subtype.substLifetimes σ hf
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
      (h.bindingsWf (b, v) hq)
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
      τs.map (BC.Value.substLifetimes σ),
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
      τs.map (BC.Value.substLifetimes σ),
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
    · rw [bindFree_map_rename]
      simpa only [Option.map_some, BC.LftVar.rename, hα₀] using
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
    (htyVarsFrozen : ∀ {name : String} {τ : BC.Value},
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
  · have hDeadBack' : ∀ α : Option BC.LftVar, BC.LftDead Γ' α → BC.LftDead Γ α := by
      intro α hd
      cases hd with
      | mem hn => exact hDeadBack (some _) (.mem hn)
      | empty => exact .empty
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
theorem Env.WellFormedAndLive.freeze {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.WellFormedAndLive D Δ Γ Ω) :
    Env.WellFormedAndLive D Δ Γ.freeze Ω := by
  have hΓ : BC.Ctx.Le Γ Γ.freeze :=
    ⟨fun _ hc => .assum hc, fun _ hn => .mem hn⟩
  have hfr : Γ.frozen ⊆ Γ.freeze.frozen :=
    fun _ ha => Finset.mem_union_right _ ha
  have hle : Γ.Le Γ.freeze := ⟨fun _ ha => ha, hfr, fun _ _ ha => hΓ.lftLe ha⟩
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
  exact h.mono hΓ hfr (fun _ hd => hdead _ hd) (fun _ ha => ha)
    (fun ht => allFrozen_freeze (h.tyVarsWf.frozen ht)) hforget

theorem Env.SimInvariant.mono {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Ω : Env}
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hfrozen : Γ.frozen ⊆ Γ'.frozen)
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
  exact BC.Compat.ofShapeRec (BC.Value.WellFormedRec.substLifetimes σ h.toBC)
    h.toBC (BC.Value.shape_substLifetimes σ v.toBC)

mutual

theorem Value.WeakWellFormed.renameLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) (σ : Lifetime → Lifetime) {v : Value}
    (hw : v.WeakWellFormed D Δ) : (v.substLifetimes σ).WeakWellFormed D Δ := by
  cases v with
  | ifThenElse s b inner τ_i_0 τ =>
      simp only [Value.substLifetimes, Value.WeakWellFormed] at hw ⊢
      exact ⟨Value.WeakWellFormed.renameLifetimes hD σ hw.1,
        BC.Value.WellFormedRec.substLifetimes σ hw.2.1, CompatType.substLifetimes σ hw.2.2.1,
        BC.Compat.substLifetimes σ hw.2.2.2.1, BC.Value.WellFormedRec.substLifetimes σ hw.2.2.2.2⟩
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      refine ⟨Value.WeakWellFormed.renameLifetimes hD σ hw.1,
        CompatType.substLifetimes σ hw.2.1, BC.Compat.substLifetimes σ hw.2.2.1,
        BC.Value.WellFormedRec.substLifetimes σ hw.2.2.2.1,
        BC.Value.WellFormedRec.substLifetimes σ hw.2.2.2.2.1, ?_⟩
      intro t ht
      obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
      exact ⟨BC.Value.WellFormedRec.substLifetimes σ (hw.2.2.2.2.2 t hm).1,
        BC.Compat.substLifetimes σ (hw.2.2.2.2.2 t hm).2⟩
  | resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      refine ⟨BC.Compat.substLifetimes σ hw.1,
        BC.Value.WellFormedRec.substLifetimes σ hw.2.1,
        BC.Value.WellFormedRec.substLifetimes σ hw.2.2.1,
        BC.Compat.substLifetimes σ hw.2.2.2.1,
        BC.Value.WellFormedRec.substLifetimes σ hw.2.2.2.2.1, ?_⟩
      intro t ht
      obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
      exact ⟨BC.Value.WellFormedRec.substLifetimes σ (hw.2.2.2.2.2 t hm).1,
        BC.Compat.substLifetimes σ (hw.2.2.2.2.2 t hm).2⟩
  | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      refine ⟨BC.Compat.substLifetimes σ hw.1,
        BC.Value.WellFormedRec.substLifetimes σ hw.2.1,
        BC.Compat.substLifetimes σ hw.2.2.1,
        BC.Value.WellFormedRec.substLifetimes σ hw.2.2.2.1,
        BC.Value.WellFormedRec.substLifetimes σ hw.2.2.2.2.1, ?_⟩
      intro t ht
      obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
      exact ⟨BC.Value.WellFormedRec.substLifetimes σ (hw.2.2.2.2.2 t hm).1,
        BC.Compat.substLifetimes σ (hw.2.2.2.2.2 t hm).2⟩
  | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      refine ⟨Value.WeakWellFormed.renameLifetimes hD σ hw.1,
        BC.Value.WellFormedRec.substLifetimes σ hw.2.1, ?_⟩
      intro t ht
      obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
      exact ⟨BC.Value.WellFormedRec.substLifetimes σ (hw.2.2 t hm).1,
        BC.Compat.substLifetimes σ (hw.2.2 t hm).2⟩
  | activatedResLoan α p c β f l | activatedResBorrow α p β f l =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      refine ⟨?_, Value.WeakWellFormed.renameLifetimes hD σ hw.2.1, ?_⟩
      · simpa only [BC.Value.substLifetimes, bindFree_map_rename] using
          BC.Value.WellFormedRec.substLifetimes σ hw.1
      · simpa only [BC.Value.substLifetimes, bindFree_map_rename] using
          CompatType.substLifetimes σ hw.2.2
  | lit lv => simp [Value.substLifetimes, Value.WeakWellFormed]
  | fnPtr f τs τ_fn τ_fn_0 =>
      simp only [Value.substLifetimes, Value.WeakWellFormed] at hw ⊢
      obtain ⟨hτs, hτ, f_d, hf, ⟨n, κs, hc⟩, hlτ, hc₀, hw₀⟩ := hw
      have hc' := BC.Compat.substLifetimes σ hc
      rw [← hf.fnSig_eq, BC.DeclCtx.fnSig_substLifetimes, hf.fnSig_eq] at hc'
      refine ⟨fun t ht => ?_, BC.Value.WellFormedRec.substLifetimes σ hτ, f_d, hf, ⟨n, _, hc'⟩,
        by simpa only [List.length_map] using hlτ, BC.Compat.substLifetimes σ hc₀,
        BC.Value.WellFormedRec.substLifetimes σ hw₀⟩
      obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
      exact BC.Value.WellFormed.substLifetimes σ (hτs t hm)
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
      refine ⟨BC.Value.WellFormedRec.substLifetimes σ hw.1, ?_⟩
      intro t ht
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
      exact ⟨BC.Value.WellFormedRec.substLifetimes σ (hw.2 t₀ ht₀).1,
        BC.Compat.substLifetimes σ (hw.2 t₀ ht₀).2⟩
  | mutBorrow ℓ α₀ α τ_0 τ v =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      exact ⟨CompatType.substLifetimes σ hw.1,
        Value.WeakWellFormed.renameLifetimes hD σ hw.2.1,
        BC.Value.WellFormedRec.substLifetimes σ hw.2.2.1,
        BC.Compat.substLifetimes σ hw.2.2.2.1,
        BC.Value.WellFormedRec.substLifetimes σ hw.2.2.2.2⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 tp τ_c_0 tc v =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      refine ⟨BC.Compat.substLifetimes σ hw.1, ?_,
        Value.WeakWellFormed.renameLifetimes hD σ hw.2.2.1,
        BC.Value.WellFormedRec.substLifetimes σ hw.2.2.2.1,
        BC.Value.WellFormedRec.substLifetimes σ hw.2.2.2.2.1,
        BC.Compat.substLifetimes σ hw.2.2.2.2.2.1,
        BC.Value.WellFormedRec.substLifetimes σ hw.2.2.2.2.2.2.1,
        BC.Compat.substLifetimes σ hw.2.2.2.2.2.2.2.1,
        BC.Value.WellFormedRec.substLifetimes σ hw.2.2.2.2.2.2.2.2⟩
      simpa only [BC.Value.substLifetimes] using CompatType.substLifetimes σ hw.2.1
  | virtualMutLoan α₀ α v τ ts =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      refine ⟨Value.WeakWellFormed.renameLifetimes hD σ hw.1,
        CompatType.substLifetimes σ hw.2.1,
        BC.Value.WellFormedRec.substLifetimes σ hw.2.2.1, ?_⟩
      intro t ht
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
      exact ⟨BC.Value.WellFormedRec.substLifetimes σ (hw.2.2.2 t₀ ht₀).1,
        BC.Compat.substLifetimes σ (hw.2.2.2 t₀ ht₀).2⟩
  | deadMutBorrow α τ_p_0 tp τ_c_0 tc =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      exact ⟨BC.Compat.substLifetimes σ hw.1,
        BC.Value.WellFormedRec.substLifetimes σ hw.2.1,
        BC.Value.WellFormedRec.substLifetimes σ hw.2.2.1,
        BC.Compat.substLifetimes σ hw.2.2.2.1,
        BC.Value.WellFormedRec.substLifetimes σ hw.2.2.2.2.1,
        BC.Compat.substLifetimes σ hw.2.2.2.2.2.1,
        BC.Value.WellFormedRec.substLifetimes σ hw.2.2.2.2.2.2⟩
  | deadShrBorrow α τ₀ τ =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      exact ⟨BC.Value.WellFormedRec.substLifetimes σ hw.1,
        BC.Compat.substLifetimes σ hw.2.1, BC.Value.WellFormedRec.substLifetimes σ hw.2.2⟩
  | bot ov τ =>
      cases ov with
      | none =>
          simp only [Value.substLifetimes, Value.WeakWellFormed]
          exact BC.Value.WellFormedRec.substLifetimes σ hw
      | some v =>
          simp only [Value.substLifetimes, Value.WeakWellFormed]
          exact ⟨CompatType.substLifetimes σ hw.1,
            Value.WeakWellFormed.renameLifetimes hD σ hw.2.1,
            BC.Value.WellFormedRec.substLifetimes σ hw.2.2⟩
  | shrBorrow ℓ α₀ τ₀ α τ =>
      simp only [Value.substLifetimes, Value.WeakWellFormed]
      exact ⟨BC.Compat.substLifetimes σ hw.1,
        BC.Value.WellFormedRec.substLifetimes σ hw.2.1,
        BC.Value.WellFormedRec.substLifetimes σ hw.2.2⟩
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
        rw [hlfts, listBindOfOpt_map_rename, hcomm]
        obtain ⟨hlen, hfields⟩ :=
          hf (Td.fieldTypes n (αs.getD (List.replicate Td.lifetimes.length none)) ts) rfl
        refine ⟨by simpa using hlen, ?_⟩
        intro i hi hif
        have hc := CompatType.substLifetimes σ
          (hfields i (by simpa using hi) (by simpa using hif))
        simpa only [List.getElem_map] using hc
      · intro τ hτ
        obtain ⟨sourceTy, hsourceTy, rfl⟩ := List.mem_map.mp hτ
        exact BC.Value.WellFormedRec.substLifetimes σ (hargs sourceTy hsourceTy)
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
