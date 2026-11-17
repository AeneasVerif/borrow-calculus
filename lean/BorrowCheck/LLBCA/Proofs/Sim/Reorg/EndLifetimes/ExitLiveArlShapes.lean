module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLiveArlCases
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActWrapLive

/-!
# Shapes of the exit walk below a visible activated reserved loan (`reports/bc3-w3-r3.md`)

Helpers for the residues `Env.exitLiveWalk_arlNormFull` and `Env.exitLiveWalk_arlNonStruct`
(`ExitLive.lean`):
* the BC form of "the structural path `R` of the given-back value crosses no mutable borrow"
  (`Value.StructAlong.noMutBC_arlShapes`);
* BC forgettability across a structural replacement that crosses no mutable borrow
  (`BC.Forgettable.replaceAt_noMut_arlShapes`), used for the new re-check of
  Subtype-MutableLoan-RightForget after a NORM (`&α mut` replaced by `&∅ mut`,
  `BC.Forgettable.mutBorrow_none_arlShapes`).

Proof-only. No rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **A structural BC read at a strict prefix of a structural path's BC image comes from an
    LLBCα read** at a prefix `R₁` of the path, leaving a non-empty structural rest. -/
theorem Value.StructAlong.structAt_toBC_prefix_arlShapes :
    ∀ {R : PathElems} {v : Value} {Q₁ Q₂ : BC.PathElems} {e : BC.PathElem} {X : BC.Ty},
      v.StructAlong R → PathElems.toBCS R = Q₁ ++ e :: Q₂ → BC.Ty.StructAt v.toBC Q₁ X →
      ∃ R₁ S y, R = R₁ ++ S ∧ S ≠ [] ∧ Read v R₁ y ∧ y.toBC = X ∧ y.StructAlong S := by
  intro R
  induction R with
  | nil =>
      intro v Q₁ Q₂ e X _ hP _
      simp [PathElems.toBCS] at hP
  | cons r R ih =>
      intro v Q₁ Q₂ e X hs hP hX
      cases Q₁ with
      | nil =>
          generalize hvt : v.toBC = t at hX
          cases hX
          exact ⟨[], r :: R, v, rfl, List.cons_ne_nil _ _, .base rfl rfl, hvt, hs⟩
      | cons q Q₁ =>
          cases v with
          | tuple vs =>
              cases r with
              | field i =>
                  obtain ⟨c, hc, hs'⟩ := hs
                  simp only [PathElems.toBCS, List.cons_append, List.cons.injEq] at hP
                  obtain ⟨rfl, hP⟩ := hP
                  simp only [Value.toBC] at hX
                  cases hX with
                  | tuple hget hX =>
                      rw [List.getElem?_map, hc] at hget
                      cases hget
                      obtain ⟨R₁, S, y, rfl, hS, hr, hy, hyS⟩ := ih hs' hP hX
                      exact ⟨.field i :: R₁, S, y, rfl, hS,
                        Read.cons_iff.mpr ⟨c, by simp [Value.childAt, hc], hr⟩, hy, hyS⟩
              | _ => exact (show False from hs).elim
          | box d =>
              cases r with
              | deref =>
                  simp only [PathElems.toBCS, List.cons_append, List.cons.injEq] at hP
                  obtain ⟨rfl, hP⟩ := hP
                  simp only [Value.toBC] at hX
                  cases hX with
                  | box hX =>
                      obtain ⟨R₁, S, y, rfl, hS, hr, hy, hyS⟩ := ih hs hP hX
                      exact ⟨.deref :: R₁, S, y, rfl, hS,
                        Read.cons_iff.mpr ⟨d, rfl, hr⟩, hy, hyS⟩
              | _ => exact (show False from hs).elim
          | mutBorrow ℓ α₀ α τ_p_0 τ_p d =>
              cases r with
              | deref =>
                  simp only [PathElems.toBCS, List.cons_append, List.cons.injEq] at hP
                  obtain ⟨rfl, hP⟩ := hP
                  simp only [Value.toBC] at hX
                  cases hX with
                  | mutBorrow hX =>
                      obtain ⟨R₁, S, y, rfl, hS, hr, hy, hyS⟩ := ih hs hP hX
                      exact ⟨.deref :: R₁, S, y, rfl, hS,
                        Read.cons_iff.mpr ⟨d, rfl, hr⟩, hy, hyS⟩
              | _ => exact (show False from hs).elim
          | adt T n cons αs τs vs ηs ζ φ =>
              cases cons with
              | true =>
                  cases r with
                  | field i =>
                      obtain ⟨c, hc, hs'⟩ := hs
                      simp only [PathElems.toBCS, List.cons_append, List.cons.injEq] at hP
                      obtain ⟨rfl, hP⟩ := hP
                      simp only [Value.toBC] at hX
                      cases hX with
                      | cons hget hX =>
                          rw [List.getElem?_map, hc] at hget
                          cases hget
                          obtain ⟨R₁, S, y, rfl, hS, hr, hy, hyS⟩ := ih hs' hP hX
                          exact ⟨.field i :: R₁, S, y, rfl, hS,
                            Read.cons_iff.mpr ⟨c, by simp [Value.childAt, hc], hr⟩, hy, hyS⟩
                  | _ => exact (show False from hs).elim
              | false => simp [Value.StructAlong] at hs
          | _ => simp [Value.StructAlong] at hs

/-- **The BC form of "`R` crosses no mutable borrow of `v`"**: no prefix of `toBCS R` followed by
    a `deref` reads a mutable-borrow type of `toBC v`. -/
theorem Value.StructAlong.noMutBC_arlShapes {v : Value} {R : PathElems} (hR : v.StructAlong R)
    (hnc : ∀ R₁ S, R = R₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)) :
    ∀ Q₁ Q₂ (β : Option BC.LftVar) p c, PathElems.toBCS R = Q₁ ++ .deref :: Q₂ →
      BC.Ty.StructAt v.toBC Q₁ (.mutBorrow β p c) → False := by
  intro Q₁ Q₂ β p c hP hX
  obtain ⟨R₁, S, y, rfl, hS, hr, hy, hyS⟩ := hR.structAt_toBC_prefix_arlShapes hP hX
  cases S with
  | nil => exact hS rfl
  | cons s S =>
      cases y with
      | mutBorrow ℓ' β₀ β' σ_0 σ u => exact hnc R₁ (s :: S) rfl hS ℓ' β₀ β' σ_0 σ u hr
      | tuple vs => simp [Value.toBC] at hy
      | box d => simp [Value.toBC] at hy
      | adt T n cons αs τs vs ηs ζ φ =>
          cases cons with
          | true => simp [Value.toBC] at hy
          | false => simp [Value.StructAlong] at hyS
      | _ => simp [Value.StructAlong] at hyS

/-- **BC forgettability across a structural replacement crossing no mutable borrow**, given the
    transfer at the replaced node (every index, every `inside`). -/
theorem BC.Forgettable.replaceAt_noMut_arlShapes {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    (hD : D.WellFormed) {Γ : BC.LftCtx} :
    ∀ {σ : BC.Ty} {P : BC.PathElems} {u w σ' : BC.Ty}, BC.Ty.ReplaceAt σ P u w σ' →
      (∀ Α inside, BC.Forgettable D Δ Γ Α inside u → BC.Forgettable D Δ Γ Α inside w) →
      (∀ Q₁ Q₂ (β : Option BC.LftVar) p c, P = Q₁ ++ .deref :: Q₂ →
        BC.Ty.StructAt σ Q₁ (.mutBorrow β p c) → False) →
      σ.WellFormed D Δ →
      ∀ {Α : BC.LftSet} {inside : Bool}, BC.Forgettable D Δ Γ Α inside σ →
        BC.Forgettable D Δ Γ Α inside σ' := by
  intro σ P u w σ' hrep
  induction hrep with
  | nil =>
      intro hleaf _ _ Α inside hf
      exact hleaf Α inside hf
  | box _ ih =>
      intro hleaf hnm hwf Α inside hf
      have hh := hf.forgetHead hD hwf
      simp only [BC.ForgetHead] at hh
      exact .box rfl (ih hleaf (fun Q₁ Q₂ β p c hP hs => hnm (.deref :: Q₁) Q₂ β p c
        (by rw [hP]; rfl) (.box hs)) (BC.Ty.WellFormed.box_iff.mp hwf) hh)
  | @tuple τs i τ τ' u w P hget _ ih =>
      intro hleaf hnm hwf Α inside hf
      have hh := hf.forgetHead hD hwf
      simp only [BC.ForgetHead] at hh
      have hτ := List.mem_of_getElem? hget
      have hf' := ih hleaf (fun Q₁ Q₂ β p c hP hs => hnm (.field i :: Q₁) Q₂ β p c
          (by rw [hP]; rfl) (.tuple hget hs))
        (BC.Ty.WellFormed.tuple_iff.mp hwf _ hτ) (hh _ hτ)
      refine .tuple rfl fun j hj => ?_
      by_cases hji : j = i
      · subst hji
        simp only [List.getElem_set_self]
        exact hf'
      · simp only [List.getElem_set_ne (Ne.symm hji)]
        exact hh _ (List.getElem_mem (by simpa using hj))
  | @cons T n τs υs k υ υ' u w P hget _ ih =>
      intro hleaf hnm hwf Α inside hf
      have hh := hf.forgetHead hD hwf
      simp only [BC.ForgetHead] at hh
      obtain ⟨-, ⟨T_d, hT, hτ, hn, hlenυ, -⟩, hwfυs⟩ := BC.Ty.WellFormed.cons_iff.mp hwf
      have hlenυ' : υs.length = (T_d.ctor n).fields.length := by
        simpa [BC.TypeDecl.fieldTypes_eq_substDecl, BC.TypeDecl.fieldTypesExists_eq_substDecl, BC.Constructor.types] using hlenυ.symm
      have hυ := List.mem_of_getElem? hget
      have h₁ := ih hleaf (fun Q₁ Q₂ β p c hP hs => hnm (.field k :: Q₁) Q₂ β p c
          (by rw [hP]; rfl) (.cons hget hs)) (hwfυs υ hυ) (hh υ hυ)
      refine .cons rfl hT hτ hn (by simpa using hlenυ') fun j hj => ?_
      have hj' : j < υs.length := by simpa using hj
      by_cases hjk : j = k
      · subst hjk
        simp only [List.getElem_set_self]
        exact h₁
      · simp only [List.getElem_set_ne (Ne.symm hjk)]
        exact hh _ (List.getElem_mem hj')
  | mutBorrow _ _ =>
      intro _ hnm _ _ _ _
      exact (hnm [] _ _ _ _ rfl .nil).elim

/-- **Forgettable-MutableBorrow at the empty region** (the NORMed node): from the forgettability of
    `&α mut (p | c)` and `Γ ⊢ c ≤ p`. -/
theorem BC.Forgettable.mutBorrow_none_arlShapes {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    (hD : D.WellFormed) {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool} {α : Option Lifetime}
    {p c : BC.Ty} (hw : (BC.Ty.mutBorrow α p c).WellFormed D Δ)
    (hsub : BC.Subtype D Δ Γ ∅ c p) (h : BC.Forgettable D Δ Γ Α inside (.mutBorrow α p c)) :
    BC.Forgettable D Δ Γ Α inside (.mutBorrow (none : Option Lifetime) p c) := by
  obtain ⟨-, hfc⟩ := h.mutBorrow_inv hD hw
  exact .mutBorrow rfl hsub hfc.change_alpha_inside

/-- **`⊥`-promises along a path crossing no mutable borrow** hold vacuously
    (`BC.Ty.BotPromisesAlong` only constrains crossed mutable borrows). -/
theorem BC.Ty.botPromisesAlong_noMut_arlShapes {D : BC.DeclCtx} {τ_b : BC.Ty} :
    ∀ {σ : BC.Ty} {P : BC.PathElems} {u : BC.Ty}, BC.Ty.StructAt σ P u →
      (∀ Q₁ Q₂ (β : Option BC.LftVar) p c, P = Q₁ ++ .deref :: Q₂ →
        BC.Ty.StructAt σ Q₁ (.mutBorrow β p c) → False) →
      BC.Ty.BotPromisesAlong D τ_b σ P := by
  intro σ P u hs
  induction hs with
  | nil => intro _; exact .nil
  | box _ ih =>
      intro hnm
      exact .box (ih fun Q₁ Q₂ β p c hP hs => hnm (.deref :: Q₁) Q₂ β p c
        (by rw [hP]; rfl) (.box hs))
  | tuple hget _ ih =>
      intro hnm
      exact .tuple hget (ih fun Q₁ Q₂ β p c hP hs => hnm (.field _ :: Q₁) Q₂ β p c
        (by rw [hP]; rfl) (.tuple hget hs))
  | cons hget _ ih =>
      intro hnm
      exact .cons hget (ih fun Q₁ Q₂ β p c hP hs => hnm (.field _ :: Q₁) Q₂ β p c
        (by rw [hP]; rfl) (.cons hget hs))
  | mutBorrow _ _ =>
      intro hnm
      exact (hnm [] _ _ _ _ rfl .nil).elim

/-- **No crossing, no crossing fact needed** (fix F-H of `reports/bc3-inv-exitouter.md`): a WRAP
    below a fake loan along `loan :: R` crossing no mutable borrow strictly has the hidden-chain
    crossing fact `Call.Env.WrapCrossHAt` vacuously. -/
theorem Call.Env.WrapCrossHAt.fml_of_noCross {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env}
    {γ : Option Lifetime} {v c : Value} {R : PathElems} {τ_b : BC.Ty}
    (hnc : ∀ R₁ S, R = R₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)) :
    Call.Env.WrapCrossHAt D Δ Ω (.fakeMutLoan γ v) (.loan :: R) c τ_b := by
  intro P₁ P₂ ℓ α₀ τ_p_0 τ_p w w' hP hr _ _ G _
  cases P₁ with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e P₁ =>
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hR⟩ := hP
      obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc₁
      subst hc₁
      exact absurd hr₁ (hnc P₁ (.deref :: P₂) hR (by simp) ℓ α₀ none τ_p_0 τ_p w)

/-- `Env.WrapCrossHAtIn` with no mutable borrow crossed (round 53: the widened guard). -/
theorem Env.WrapCrossHAtIn.fml_of_noCross {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env}
    {γ : Option Lifetime} {v c : Value} {R : PathElems} {τ_b : BC.Ty} {G : BC.LftCtx}
    {F : Finset Lifetime}
    (hnc : ∀ R₁ S, R = R₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)) :
    Env.WrapCrossHAtIn D Δ Ω (.fakeMutLoan γ v) (.loan :: R) c τ_b G F := by
  intro P₁ P₂ ℓ α₀ τ_p_0 τ_p w w' hP hr _ _ _
  cases P₁ with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e P₁ =>
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hR⟩ := hP
      obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc₁
      subst hc₁
      exact absurd hr₁ (hnc P₁ (.deref :: P₂) hR (by simp) ℓ α₀ none τ_p_0 τ_p w)

/-- The crossing clause `Env.ActCrossKeepG_m131A` with no mutable borrow crossed below a fake
    loan (round m133A). -/
theorem Env.ActCrossKeepG_m131A.fml_of_noCross_m133A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ξ : BC.LftCtx} {G : PathElems → PathElems → BC.Ty → Value → Value → Prop}
    {γ : Option Lifetime} {v v' : Value} {R : PathElems}
    (hnc : ∀ R₁ S, R = R₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)) :
    Env.ActCrossKeepG_m131A D Δ Ξ G (.fakeMutLoan γ v) (.fakeMutLoan γ v') (.loan :: R) :=
  .of_noCross fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hP hr => by
    cases P₁ with
    | nil => cases Read.det hr (.base rfl rfl)
    | cons e P₁ =>
        simp only [List.cons_append, List.cons.injEq] at hP
        obtain ⟨rfl, hR⟩ := hP
        obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hr
        simp only [Value.childAt, Option.some.injEq] at hc₁
        subst hc₁
        exact hnc P₁ (.deref :: P₂) hR (by simp) ℓ α₀ α τ_p_0 τ_p w hr₁

/-- **The terminal WRAP of `M` from its re-check** (`Env.arlWrapM_pack`, restated as an
    `Env.ExitWrapStep`): P37 is vacuous along the structural path
    (`Value.fakeMutLoan_struct_hardInit`), the borrow off the `⊥` is `M` itself, and `M`'s killed
    form is read back from its BC forgettability (`BC.Forgettable.mutBorrow_inv`). -/
theorem Env.ExitWrapStep.of_arlWrapM_arlShapes {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {a : Option Lifetime}
    {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {γ : Option Lifetime}
    {v : Value} {R : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    {τ_b : BC.Ty} {v' : Value} {Α₁ : BC.LftSet} {ins₁ : Bool}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hrM : Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hwv : Write v R (.bot (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) τ_b) v')
    (hfM : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α₁ ins₁ (.mutBorrow α τ_p w.toBC))
    (hcA : BC.Compat D τ_b (.mutBorrow α τ_p w.toBC)) (hwA : τ_b.WellFormed D Δ.toBC)
    (hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (Value.fakeMutLoan γ v').toBC (.mutLoan β τ_f))
    (hcrossH : Ω.curFrame.bindings.length ≤ i → Env.WrapCrossHAtIn D Δ Ω (.fakeMutLoan γ v)
      (.loan :: R) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) τ_b (Env.hctx Γ.thaw Ω) Γ.frozen)
    (himg : Ω.curFrame.bindings.length ≤ i →
      Env.ActWrapCrossImg_m80I D (.fakeMutLoan γ v) (.mutLoan β τ_f) (.loan :: R))
    (hvisX : Ω.curFrame.bindings.length ≤ i →
      Env.CrossVisible_m100A root Q (.fakeMutLoan γ v) (.loan :: R))
    (hhb : Ω.curFrame.bindings.length ≤ i →
      Env.ActHidBelow_m128C Ω (.fakeMutLoan γ v) (.loan :: R))
    (hkeep : Ω.curFrame.bindings.length ≤ i →
      Env.ActCrossKeepG_m131A D Δ (Env.hctx Γ Ω)
        (Env.WrapGap_m133A D Δ Γ Ω (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (.fakeMutLoan γ v)
        (.fakeMutLoan γ v') (.loan :: R)) :
    ∃ out, Write root (Q ++ .loan :: .loan :: R)
        (.bot (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) τ_b) out ∧
      Env.ExitWrapStep D Δ Γ Ω (Ω.update i out) ∧
      HasType D Δ ((Env.hctx Γ Ω).killOpt α) ∅ w τ_p ∧ BC.LftLe (Env.hctx Γ Ω) α (some α₀) := by
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨out, hwAll, hwK, hwfK, hnwf, hforg⟩ :=
    Env.arlWrapM_pack hwf hhw hget hQ hrK hR hrM hwv hfM
  have hwM : (BC.Ty.mutBorrow α τ_p w.toBC).WellFormed D Δ.toBC := by
    simpa only [Value.toBC] using (hnwf.weak hD).toBCWF
  exact ⟨out, hwAll, .inl ⟨i, x, root, out, Q, _, _, _, _, .loan :: R, _, τ_b, hget, hQ, hrK, hwK,
    rfl, rfl, hwfK, Value.StructAlong.loanSpine R hR, Read.cons_iff.mpr ⟨v, rfl, hrM⟩,
    .fakeMutLoan rfl rfl rfl hwv, hnwf, hforg,
    (by unfold CompatType; simpa only [Value.toBC] using hcA.symm), hwA, hre,
    fun P' S y hPS hy _ a ha => (Value.fakeMutLoan_struct_hardInit hR hrM P' S y hPS hy a ha).elim,
    ⟨[], ℓ, α₀, α, τ_p_0, τ_p, w, .base rfl rfl, by simp, Value.NoVmlAlong.nil⟩, hcrossH, himg,
    fun _ P' S y hPS _ hy => Finset.eq_empty_of_forall_notMem fun a ha =>
      Value.fakeMutLoan_struct_hardInit hR hrM P' S y hPS hy a ha,
    fun hi => ⟨hvisX hi, hhb hi, hkeep hi⟩, rfl⟩,
    (BC.Forgettable.mutBorrow_inv hD hwM hfM).1, hnwf.1⟩

/-- **The terminal WRAP in the ARL `⊥` situation, any `β`**: `Env.ActWrapStep.of_arlBot_liveP`'s
    re-check (`Env.arlBot_liveP_recheck`) packaged as an `Env.ExitWrapStep`
    (`Env.ExitWrapStep.of_arlWrapM_arlShapes`). -/
theorem Env.ExitWrapStep.of_arlBot_live_arlShapes {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {a : Option Lifetime}
    {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {γ : Option Lifetime}
    {v : Value} {R : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} {A : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hrM : Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hτR : BC.Ty.StructAt τ_f (PathElems.toBCS R) (.bot A))
    (hbp : BC.Ty.BotPromisesAlong D A v.toBC (PathElems.toBCS R))
    (hnc : ∀ R₁ S, R = R₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u))
    (hhb : Ω.curFrame.bindings.length ≤ i →
      Env.ActHidBelow_m128C Ω (.fakeMutLoan γ v) (.loan :: R)) :
    ∃ out, Write root (Q ++ .loan :: .loan :: R)
        (.bot (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) A) out ∧
      Env.ExitWrapStep D Δ Γ Ω (Ω.update i out) ∧
      HasType D Δ ((Env.hctx Γ Ω).killOpt α) ∅ w τ_p ∧ BC.LftLe (Env.hctx Γ Ω) α (some α₀) := by
  obtain ⟨v', hwv⟩ := read_write_exists hrM (.bot (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) A)
  obtain ⟨⟨Α₁, ins₁, hfM⟩, hcA, hwA, hre⟩ :=
    Env.arlBot_liveP_recheck hwf hget hQ hrK hR hrM hτR hbp hwv
      fun P₁ P₂ ℓ' α₀' α' σ_0 σ u hP hr =>
        hnc P₁ (.deref :: P₂) hP (List.cons_ne_nil _ _) ℓ' α₀' α' σ_0 σ u hr
  exact Env.ExitWrapStep.of_arlWrapM_arlShapes hwf hhw hget hQ hrK hR hrM hwv hfM hcA hwA hre
    (fun _ => Env.WrapCrossHAtIn.fml_of_noCross hnc)
    (fun _ => Env.ActWrapCrossImg_m80I.fml_of_noCross_m86I hnc) (fun _ => .of_noCross hnc) hhb
    (fun _ => .fml_of_noCross_m133A hnc)

/-- **The kill-step clauses of the walk at a mutable borrow, from `frozen_kill_steps`** (v2, no
    held binding): `Env.FksAt`'s two clauses are FKS v2's main and outer clauses at the borrow. -/
theorem Env.FksAt.of_fks2_arlShapes {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hfks : Env.FrozenKillSteps2W D Δ Γ 0 Ω) {q : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hx : EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) : Env.FksAt D Δ Γ Ω q α₀ α τ_p w := by
  obtain ⟨hM, hO⟩ := Env.frozenKillStepsHeld2_iff.mp hfks
  refine ⟨fun hnv hsub hnc => hM q ℓ α₀ α τ_p_0 τ_p w hx hnv hsub hnc,
    fun a ha hnv hout hnh hfr => ?_⟩
  subst ha
  exact hO q ℓ α₀ a τ_p_0 τ_p w ⟨hx, hnv, hout, hnh, hfr⟩

/-- **The kill-step clauses of the walk across a `⊥` inserted at `π`** (the position transport,
    ARL twin of `Call.wrapAt_back'`): `Ω'` is `Ω` with `⊥(some c, τ_b)` written over the node `c`
    at the invisible position `π`, keeping `Γ^Ω`, the hidden lifetimes and the anchors. A mutable
    borrow of `Ω'` below the new `⊥` is one of `Ω` one `⊥` shallower
    (`Call.EnvWrite.insertBot_back`), with the same binding (frame, subject premise), its folded
    ancestors hiding a lifetime kept, and no live premise below a `⊥`: its clauses at the old
    position give those at the new one. -/
theorem Env.FksAt.insertBot_arlShapes {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {c : Value} {τ_b : BC.Ty}
    (hr : EnvRead Ω π c) (hw : EnvWrite Ω π (.bot (some c) τ_b) Ω')
    (hK : Env.hctx Γ Ω' = Env.hctx Γ Ω) (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) (hnvπ : ¬ Ω.VisiblePath π)
    (hold : ∀ (q : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Env.FksAt D Δ Γ Ω q α₀ α τ_p w)
    {T' : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hx : EnvRead Ω' (π ++ (PathElem.bot :: T')) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    Env.FksAt D Δ Γ Ω' (π ++ (PathElem.bot :: T')) α₀ α τ_p w := by
  obtain ⟨hlen, hP', hch⟩ := Call.wrapAt_envFacts (Γ := Γ) hw hh ha
  rcases Call.EnvWrite.insertBot_back hr hw hx with ⟨T'', hq, hx₀, hIFH, hIFNH⟩ | ⟨hne, -⟩
  swap
  · exact (hne .bot T' rfl).elim
  have hT : T'' = T' := by
    have h₁ := congrArg Path.projs hq
    simp only [Path.append_projs] at h₁
    simpa using h₁.symm
  subst hT
  have hnv₀ : ¬ Ω.VisiblePath (π ++ T'') := by
    rintro ⟨x, v, hv, hvis⟩
    apply hnvπ
    refine ⟨x, v, hv, ?_⟩
    obtain ⟨hl, hrd⟩ := hr
    have hl' : Ω.lookup π.pos = some v := by
      change Ω.bindings[π.pos]? = _ at hv
      simp [Env.lookup, hv]
    obtain rfl := Option.some.inj (hl'.symm.trans hl)
    change v.VisibleAlong (π.projs ++ T'') at hvis
    exact ((Read.visibleAlong_append hrd _).mp hvis).1
  have hF := hold _ ℓ α₀ α τ_p_0 τ_p w hx₀
  refine ⟨fun hnv hsub hnc => ?_, fun a ha' hnv hout hnh hfr => ?_⟩
  · have hsub₀ := Env.wrapAt_subject (q' := π ++ T'') hh hP' hlen rfl hsub
    have hnc₀ : ¬ Ω.InsideFoldedHidingChain (π ++ T'') α₀ := fun hi =>
      hnc (Env.InsideFoldedHidingChain.transport (fun η hη => (hch α₀) ▸ hη) hIFH hi)
    obtain ⟨h₁, h₂⟩ := hF.1 hnv₀ hsub₀ hnc₀
    rw [hK]
    refine ⟨fun hlp => ?_, h₂⟩
    rcases hlp with hn | hi | hi | ⟨-, hr' | hr'⟩
    · exact h₁ (.inl hn)
    · exact (hIFNH α₀ hi).elim
    · exact (Env.not_insideFoldedNotHidingHeld_zero hi).elim
    · exact (Env.not_revealablePath_below_bot hw.read_written .bot T'' hr').elim
    · exact (Env.not_revealablePathHeld_zero hr').elim
  · rw [hK]
    refine hF.2 a ha' hnv₀ ?_ (by rw [← hh]; exact hnh) hfr
    unfold Env.OutsideCurFrame at hout ⊢
    rw [hlen] at hout
    exact hout

/-- **The terminal WRAP of `M` in the ARL situation with a `⊥` of `τ_f` at a strict prefix of
    `M`'s image path**, any `β`: `M` itself is wrapped as `⊥(some M) (toBC M)`; the new re-check is
    `BC.SubtypeTF.replaceBot_pre` (the target's `⊥` above the replaced node, `Value.BotPrefix`
    with a non-empty rest), Forgettable-MutableLoan's premise in the RightForget outcome is
    `BC.Forgettable.replaceAt_bot_pre`; `M`'s forgettability comes from the node at the `⊥`
    (Subtype-Bot, `BC.SubtypeTF.forgettable_at_bot_deep`, then `BC.Forgettable.descend`) in the
    congruence outcome, from that of `toBC v` in the RightForget one. -/
theorem Env.ExitWrapStep.of_arlBotPre_arlShapes {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {a : Option Lifetime}
    {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {γ : Option Lifetime}
    {v : Value} {R : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} {A : BC.Ty} {P₁ P₂ : BC.PathElems}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hrM : Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hP : PathElems.toBCS R = P₁ ++ P₂) (hP₂ : P₂ ≠ [])
    (hτP : BC.Ty.StructAt τ_f P₁ (.bot A))
    (hbp : BC.Ty.BotPromisesAlong D (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC v.toBC
      (PathElems.toBCS R))
    (hnc : ∀ R₁ S, R = R₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u))
    (hhb : Ω.curFrame.bindings.length ≤ i →
      Env.ActHidBelow_m128C Ω (.fakeMutLoan γ v) (.loan :: R)) :
    ∃ out, Write root (Q ++ .loan :: .loan :: R)
        (.bot (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC)
        out ∧
      Env.ExitWrapStep D Δ Γ Ω (Ω.update i out) ∧
      HasType D Δ ((Env.hctx Γ Ω).killOpt α) ∅ w τ_p ∧ BC.LftLe (Env.hctx Γ Ω) α (some α₀) := by
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨v', hwv⟩ := read_write_exists hrM
    (.bot (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC)
  obtain ⟨htf, hwfσc, hwfv, hτfwf, hσR, hrep, hwM⟩ :=
    Env.arlWrapM_recheckInputs hwf hget hQ hrK hR hrM hwv
  simp only [Value.toBC] at hrep hbp
  have hσ : v.toBC.StructHead := hσR.structHead trivial
  have hτ : (∃ A', τ_f = .bot A') ∨ τ_f.StructHead := by
    rcases structAt_bot_cases hτP with h | h
    · exact .inl ⟨A, h⟩
    · exact .inr h
  have hc : BC.Compat D (BC.Ty.mutBorrow α τ_p w.toBC) (BC.Ty.mutBorrow α τ_p w.toBC) :=
    .reflOld rfl
  have hpre : τ_f.BotPrefix D (PathElems.toBCS R) (BC.Ty.mutBorrow α τ_p w.toBC) :=
    ⟨P₁, P₂, A, hP, hτP, fun h => absurd h hP₂⟩
  /- `M`'s BC forgettability (some index) and the new re-check, per outcome -/
  obtain ⟨Α₁, ins₁, hfM, hre⟩ : ∃ Α₁ ins₁, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α₁ ins₁
        (.mutBorrow α τ_p w.toBC) ∧
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
        (Value.fakeMutLoan γ v').toBC (.mutLoan β τ_f) := by
    rw [hP] at hσR
    obtain ⟨N, hσN, hNM⟩ := BC.Ty.StructAt.split_arlShapes hσR
    rw [← hP] at hσR
    rcases BC.SubtypeTF.mutLoan_botAt_inv_live hD htf hwfσc hσ hτ with
      ⟨hle, hsub⟩ | ⟨hd, hsub, hfσ⟩
    · have hb := BC.SubtypeTF.at_bot_alpha_noCross hσN hwfv hsub hτP
        (Value.StructAlong.noCross_toBC hR hP fun P₁' P₂' ℓ' α₀' α' t₀ t w' hP' hr =>
          hnc P₁' (.deref :: P₂') hP' (List.cons_ne_nil _ _) ℓ' α₀' α' t₀ t w' hr)
      obtain ⟨u, Α'', hNu, huM, hfu⟩ := BC.SubtypeTF.forgettable_at_bot_deep hNM.forgetAt
        ⟨_, _, _, rfl⟩ hb
      have hwfu : u.WellFormed D Δ.toBC := hNu.wellFormed (hσN.wellFormed hwfv)
      obtain ⟨Α₁, ins₁, hf₁⟩ := BC.Forgettable.descend hD huM hwfu hfu
      have hnew := BC.SubtypeTF.replaceBot_pre hD hc hrep hwfv hbp hsub hτfwf hpre
      refine ⟨Α₁, ins₁, hf₁, ?_⟩
      simp only [Value.toBC]
      exact (BC.SubtypeTF.mutLoan rfl rfl hle hnew).toSubtype
    · obtain ⟨Α₁, ins₁, hf₁⟩ := BC.Forgettable.descend hD hσR.forgetAt hwfv hfσ
      have hnew := BC.SubtypeTF.replaceBot_pre hD hc hrep hwfv hbp hsub hτfwf hpre
      have hfv' := BC.Forgettable.replaceAt_bot_pre hD hc hrep hwfv hbp hfσ
      refine ⟨Α₁, ins₁, hf₁, ?_⟩
      simp only [Value.toBC]
      exact (BC.SubtypeTF.mutLoanRightForget rfl rfl (.mutLoanDeadLeft rfl rfl hd hnew)
        (.mutLoan rfl hfv' (.inl rfl))).toSubtype
  exact Env.ExitWrapStep.of_arlWrapM_arlShapes hwf hhw hget hQ hrK hR hrM hwv hfM
    (by simp only [Value.toBC]; exact .reflOld rfl)
    (by simpa only [Value.toBC] using hwM) hre
      (fun _ => Env.WrapCrossHAtIn.fml_of_noCross hnc)
      (fun _ => Env.ActWrapCrossImg_m80I.fml_of_noCross_m86I hnc) (fun _ => .of_noCross hnc) hhb
      (fun _ => .fml_of_noCross_m133A hnc)

end BorrowCheck.LLBCA

end
