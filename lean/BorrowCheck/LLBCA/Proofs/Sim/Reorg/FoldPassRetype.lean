module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassNormLoan
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WalkMeasure

/-!
# P-RETYPE: raising the shared loans above an invisible fold (#15 (b′-loan-rt))

`reports/bc3-hcs-design-v17.md` R27.33 §1, `reports/bc3-w2-r17.md` Part 4. Below a BC-visible
folded value `K₀`, the path `R` from `K₀`'s field to an invisible folded value `K` crosses visible
shared loans `SL(α, ·)` that BC's field typing meets by Subtype-SharedLoan against `SL(β, ·)`,
`α ≤ β`. BC then relates `K ≤ K'` at an index grown by the `β`s, while the LLBCα index at `K`
(`Value.alphaAt`) is grown by the `α`s; a header relation that holds only by the structure round
trip (crate I2) may then fail at the LLBCα index.

* **The raise** (`fold_pass_raise_step`): a leaf `Reorg-Subtype` `SL(α, x) ↦ SL(β, x)` (LLBCα
  Subtype-SharedLoan, `α ≤ β`), keeping the child; the field still types against `K₀`'s field
  type (`BC.LoanCongrFP.replacePrefix`: the decomposition is kept).
* **All of them** (`fold_pass_raise_along`): top-down along `R`; at the end the LLBCα index at `K`
  covers BC's reached index (`BC.AlphaRetarget`: the shared loans now carry the target's
  lifetimes, a borrow filters by its initial lifetime, above its view).
* **One level** (`fold_pass_retype_level`): the raises, then P-RELAX of `K`'s header at the raised
  index (`fold_pass_relax_level_of`), the structure round trip included.

Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- The empty replacement path replaces the value itself. -/
theorem Ty.LoanReplaceFP.nil_inv {σ u w σ' : Ty} (h : Ty.LoanReplaceFP σ [] u w σ') :
    σ = u ∧ σ' = w := by
  cases h
  exact ⟨rfl, rfl⟩

namespace LoanCongrFP

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- The empty decomposition relates the two values themselves. -/
theorem nil_inv' {Α Α' : LftSet} {σ τ u t : Ty} (h : LoanCongrFP D Δ Γ Α σ τ [] u t Α') :
    u = σ ∧ t = τ ∧ Α' = Α := by
  cases h
  exact ⟨rfl, rfl, rfl⟩

/-- **The decomposed subtyping itself.** -/
theorem whole {Α Α' : LftSet} {σ τ u t : Ty} {P : PathElems}
    (h : LoanCongrFP D Δ Γ Α σ τ P u t Α') : SubtypeTF D Δ Γ Α σ τ := by
  induction h with
  | nil h => exact h
  | box _ ih => exact .box rfl rfl ih
  | mutBorrow hge hp hwf _ ih => exact .mutBorrow rfl rfl hge hp ih hwf
  | variants _ hfull _ _ _ _ _ _ _ => exact hfull
  | @tuple Α Α' τs τs' i σ₀ τ₀ u t P hget hget' hlen hall _ ih =>
      refine .tuple rfl rfl hlen fun j hj => ?_
      by_cases hji : j = i
      · subst hji
        have e₀ : τs[j] = σ₀ := (List.getElem?_eq_some_iff.mp hget).2
        have e₁ : τs'[j]'(hlen ▸ hj) = τ₀ := (List.getElem?_eq_some_iff.mp hget').2
        rw [e₀, e₁]
        exact ih
      · exact hall j hj
  | @cons Α Α' T n τs τs' υs υs' k σ₀ τ₀ u t P hget hget' hlenτ hcomp hlen hall hwf _ ih =>
      refine .cons rfl rfl hlenτ hcomp hlen (fun j hj => ?_) hwf
      by_cases hjk : j = k
      · subst hjk
        have e₀ : υs[j] = σ₀ := (List.getElem?_eq_some_iff.mp hget).2
        have e₁ : υs'[j]'(hlen ▸ hj) = τ₀ := (List.getElem?_eq_some_iff.mp hget').2
        rw [e₀, e₁]
        exact ih
      · exact hall j hj
  | mutLoan hle _ ih => exact .mutLoan rfl rfl hle ih
  | shrLoan hle _ ih => exact .shrLoan rfl rfl hle ih
  | ite0 h₁ _ ih => exact .ifThenElse rfl rfl ih h₁
  | ite1 h₀ _ ih => exact .ifThenElse rfl rfl h₀ ih

/-- Two decompositions compose along the concatenated path. -/
theorem append {Α Α₁ Α' : LftSet} {σ τ σ₁ τ₁ u t : Ty} {P₁ P₂ : PathElems}
    (h₁ : LoanCongrFP D Δ Γ Α σ τ P₁ σ₁ τ₁ Α₁) (h₂ : LoanCongrFP D Δ Γ Α₁ σ₁ τ₁ P₂ u t Α') :
    LoanCongrFP D Δ Γ Α σ τ (P₁ ++ P₂) u t Α' := by
  induction h₁ with
  | nil _ => exact h₂
  | box _ ih => exact .box (ih h₂)
  | mutBorrow hge hp hwf _ ih => exact .mutBorrow hge hp hwf (ih h₂)
  | tuple hget hget' hlen hall _ ih => exact .tuple hget hget' hlen hall (ih h₂)
  | cons hget hget' hlenτ hcomp hlen hall hwf _ ih =>
      exact .cons hget hget' hlenτ hcomp hlen hall hwf (ih h₂)
  | mutLoan hle _ ih => exact .mutLoan hle (ih h₂)
  | shrLoan hle _ ih => exact .shrLoan hle (ih h₂)
  | ite0 h₁ _ ih => exact .ite0 h₁ (ih h₂)
  | ite1 h₀ _ ih => exact .ite1 h₀ (ih h₂)
  | variants hwf hsub hl hl' hk hk' hreb _ ih => exact .variants hwf hsub hl hl' hk hk' hreb (ih h₂)

/-- **Replacing the source's node at the end of a decomposition** by any well-formed subtype of
    the target's node at the reached index, compatible with the replaced node, keeps the
    decomposition (merge m639: well-formedness and compatibility are needed to rebuild a set of
    variants, `LoanCongrFP.variants`). -/
theorem replacePrefix {Α Α₁ : LftSet} {σ τ σ₁ τ₁ : Ty} {P : PathElems}
    (h : LoanCongrFP D Δ Γ Α σ τ P σ₁ τ₁ Α₁) :
    ∀ {σ₁' σ' : Ty}, Ty.LoanReplaceFP σ P σ₁ σ₁' σ' → SubtypeTF D Δ Γ Α₁ σ₁' τ₁ →
      σ₁'.WellFormed D Δ → Compat D σ₁ σ₁' →
      LoanCongrFP D Δ Γ Α σ' τ P σ₁' τ₁ Α₁ := by
  induction h with
  | nil _ =>
      intro σ₁' σ' hr hw _ _
      obtain ⟨-, rfl⟩ := hr.nil_inv
      exact .nil hw
  | box _ ih =>
      intro σ₁' σ' hr hw hwn hcn
      cases hr with
      | box hr' => exact .box (ih hr' hw hwn hcn)
  | mutBorrow hge hp hwf _ ih =>
      intro σ₁' σ' hr hw hwn hcn
      cases hr with
      | mutBorrow hr' => exact .mutBorrow hge hp hwf (ih hr' hw hwn hcn)
  | @tuple Α Α₁ τs τs' i σ₀ τ₀ u t P hget hget' hlen hall _ ih =>
      intro σ₁' σ' hr hw hwn hcn
      cases hr with
      | @tuple _ _ σ₂ σ₂' _ _ _ hg hr' =>
          rw [hget] at hg
          cases hg
          have hrec := ih hr' hw hwn hcn
          refine .tuple (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1)
            hget' (by simpa using hlen) (fun j hj => ?_) hrec
          have hj' : j < τs.length := by simpa using hj
          by_cases hji : j = i
          · subst hji
            have e₁ : τs'[j]'(hlen ▸ hj') = τ₀ := (List.getElem?_eq_some_iff.mp hget').2
            simp only [List.getElem_set_self, e₁]
            exact hrec.whole
          · simp only [List.getElem_set_ne (Ne.symm hji)]
            exact hall j hj'
  | @cons Α Α₁ T n τs τs' υs υs' k σ₀ τ₀ u t P hget hget' hlenτ hcomp hlen hall hwf _ ih =>
      intro σ₁' σ' hr hw hwn hcn
      cases hr with
      | @cons _ _ _ _ _ σ₂ σ₂' _ _ _ hg hr' =>
          rw [hget] at hg
          cases hg
          have hrec := ih hr' hw hwn hcn
          refine .cons (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1)
            hget' hlenτ hcomp (by simpa using hlen) (fun j hj => ?_) hwf hrec
          have hj' : j < υs.length := by simpa using hj
          by_cases hjk : j = k
          · subst hjk
            have e₁ : υs'[j]'(hlen ▸ hj') = τ₀ := (List.getElem?_eq_some_iff.mp hget').2
            simp only [List.getElem_set_self, e₁]
            exact hrec.whole
          · simp only [List.getElem_set_ne (Ne.symm hjk)]
            exact hall j hj'
  | mutLoan hle _ ih =>
      intro σ₁' σ' hr hw hwn hcn
      cases hr with
      | mutLoan hr' => exact .mutLoan hle (ih hr' hw hwn hcn)
  | shrLoan hle _ ih =>
      intro σ₁' σ' hr hw hwn hcn
      cases hr with
      | shrLoan hr' => exact .shrLoan hle (ih hr' hw hwn hcn)
  | ite0 h₁ _ ih =>
      intro σ₁' σ' hr hw hwn hcn
      cases hr with
      | ite0 hr' => exact .ite0 h₁ (ih hr' hw hwn hcn)
  | ite1 h₀ _ ih =>
      intro σ₁' σ' hr hw hwn hcn
      cases hr with
      | ite1 hr' => exact .ite1 h₀ (ih hr' hw hwn hcn)
  | variants hwf _ hl hl' hk hk' hreb _ ih =>
      intro σ₁' σ' hr hw hwn hcn
      have hwf' := (Ty.LoanReplaceFP.wf_m348A hr hwf hwn hcn).1
      cases hr with
      | variants hl₀ hk₀ hr' =>
          rw [hl] at hl₀
          cases hl₀
          rw [hk] at hk₀
          cases hk₀
          have hkl := (List.getElem?_eq_some_iff.mp hk).1
          have hrec := ih hr' hw hwn hcn
          refine .variants hwf' (hreb _ hrec.whole)
            (Variants.lookup_set_self (Variants.lt_length_of_lookup hl)) hl'
            (List.getElem?_set_self hkl) hk' (fun σ'' hs => ?_) hrec
          simpa only [List.set_set] using hreb σ'' hs

end LoanCongrFP

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- Paths through loans compose. -/
theorem Value.SLPathFP.append {F : Value} {pre : PathElems} {pre' : BC.PathElems}
    (h : F.SLPathFP pre pre') :
    ∀ {g : Value} {S : PathElems} {S' : BC.PathElems}, Read F pre g → g.SLPathFP S S' →
      F.SLPathFP (pre ++ S) (pre' ++ S') := by
  induction h with
  | nil =>
      intro g S S' hr hs
      cases Read.det hr (.base rfl rfl)
      exact hs
  | box _ ih =>
      intro g S S' hr hs
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .box (ih hcr hs)
  | mutBorrow _ ih =>
      intro g S S' hr hs
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .mutBorrow (ih hcr hs)
  | tuple hget _ ih =>
      intro g S S' hr hs
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      exact .tuple hget (ih hcr hs)
  | adt hget _ ih =>
      intro g S S' hr hs
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      exact .adt hget (ih hcr hs)
  | variants hn hget _ ih =>
      intro g S S' hr hs
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      exact .variants hn hget (ih hcr hs)
  | fakeMutLoan _ ih =>
      intro g S S' hr hs
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .fakeMutLoan (ih hcr hs)
  | shrLoanVis _ ih =>
      intro g S S' hr hs
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .shrLoanVis (ih hcr hs)
  | shrLoanHid _ ih =>
      intro g S S' hr hs
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .shrLoanHid (ih hcr hs)
  | iteT _ ih =>
      intro g S S' hr hs
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .iteT (ih hcr hs)
  | iteF _ ih =>
      intro g S S' hr hs
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .iteF (ih hcr hs)

/-- A write at the end of a path through loans keeps the path. -/
theorem Value.SLPathFP.write_keep {F : Value} {pre : PathElems} {pre' : BC.PathElems}
    (h : F.SLPathFP pre pre') : ∀ {w F' : Value}, Write F pre w F' → F'.SLPathFP pre pre' := by
  induction h with
  | nil => exact fun _ => .nil
  | box _ ih =>
      intro w F' hw
      cases hw with
      | derefBox hv hP hout hw' =>
          cases hv
          cases hP
          subst hout
          exact .box (ih hw')
      | _ => simp_all
  | mutBorrow _ ih =>
      intro w F' hw
      cases hw with
      | derefMutBorrow hv hP hout hw' =>
          cases hv
          cases hP
          subst hout
          exact .mutBorrow (ih hw')
      | _ => simp_all
  | tuple hget _ ih =>
      intro w F' hw
      cases hw with
      | fieldTuple hv hi hP hout hw' =>
          cases hv
          cases hP
          subst hout
          rw [hget] at hi
          cases hi
          exact .tuple (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1) (ih hw')
      | _ => simp_all
  | adt hget _ ih =>
      intro w F' hw
      cases hw with
      | fieldAdt hv hi hP hout hw' =>
          cases hv
          cases hP
          subst hout
          rw [hget] at hi
          cases hi
          exact .adt (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1) (ih hw')
      | _ => simp_all
  | variants hn hget _ ih =>
      intro w F' hw
      cases hw with
      | fieldVariants hv hi hP hout hw' =>
          cases hv
          cases hP
          subst hout
          rw [hget] at hi
          cases hi
          exact .variants hn (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1)
            (ih hw')
      | _ => simp_all
  | fakeMutLoan _ ih =>
      intro w F' hw
      cases hw with
      | fakeMutLoan hv hP hout hw' =>
          cases hv
          cases hP
          subst hout
          exact .fakeMutLoan (ih hw')
      | _ => simp_all
  | shrLoanVis _ ih =>
      intro w F' hw
      cases hw with
      | shrLoan hv hP hout hw' =>
          cases hv
          cases hP
          subst hout
          exact .shrLoanVis (ih hw')
      | _ => simp_all
  | shrLoanHid _ ih =>
      intro w F' hw
      cases hw with
      | shrLoan hv hP hout hw' =>
          cases hv
          cases hP
          subst hout
          exact .shrLoanHid (ih hw')
      | _ => simp_all
  | iteT _ ih =>
      intro w F' hw
      cases hw with
      | ifThenElse hv hP hout hw' =>
          cases hv
          cases hP
          subst hout
          exact .iteT (ih hw')
      | _ => simp_all
  | iteF _ ih =>
      intro w F' hw
      cases hw with
      | ifThenElse hv hP hout hw' =>
          cases hv
          cases hP
          subst hout
          exact .iteF (ih hw')
      | _ => simp_all

/-- **P-RELAX keeps the count** (it changes a header, not the fields). -/
theorem Env.RelaxStepAtDepthF.rlTrueCount_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env} (h : Env.RelaxStepAtDepthF D Δ Γ i Ω Ω') :
    Ω'.rlTrueCount = Ω.rlTrueCount := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
    τs'₁, vs₁, ηs₁, φ₁, T_d₁, f', hget, -, hrK, hwK, -, -, hrP, hwP, -, -, -, -, -, -, -,
    rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hf := Write.rlTrueCount_add hwP hrP
  simp only [Value.rlTrueCount] at hf
  have hroot := Write.rlTrueCount_add hwK hrK
  have hs := Values.rlTrueCount_set (x := f') (List.getElem?_eq_getElem hk)
  simp only [Value.rlTrueCount] at hroot
  have henv := EnvWrite.rlTrueCount_add (π := ⟨i, []⟩) (nv := out) (.base hl (.base rfl rfl))
    (.base hl (Write.base rfl rfl) rfl)
  change (Ω.update i out).rlTrueCount + root.rlTrueCount = Ω.rlTrueCount + out.rlTrueCount at henv
  omega

/-- The walk of a shared-loan raise: the node is crossed (same child), its child is kept. -/
theorem Value.walkTree_raiseShr (ℓ : LoanId) (α β : Option Lifetime) (x : Value) :
    Nonempty {t : Value.WalkTree (.shrLoan true ℓ α x) (.shrLoan true ℓ β x) // t.SpineGood []} := by
  have hch : ∀ e, (Value.shrLoan true ℓ β x).childAt e = (Value.shrLoan true ℓ α x).childAt e :=
    fun e => by cases e with | _ => rfl
  have hshape : (Value.shrLoan true ℓ α x).WalkShape (.shrLoan true ℓ β x) :=
    { child := fun e => by rw [hch e]
      source := fun e => by cases e with | _ => simp [Value.forgetSourceAt]
      keep := fun e _ hs => by cases e with | _ => simp [Value.forgetSourceAt] at hs
      hard := by simp [Value.hardInitLfts]
      ctor := rfl
      fold := rfl
      init := by simp [Value.ownInitLfts] }
  refine ⟨⟨.node hshape (fun e c c' _ hc hc' =>
      have hcc : c = c' := Option.some.inj (hc.symm.trans ((hch e).symm.trans hc'))
      hcc ▸ .same c), fun P' y hcr hy => ?_⟩⟩
  cases hcr with
  | node => exact .inr ⟨[], rfl⟩
  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hy
      have hdc : c₁ = d := Option.some.inj (hc₁.symm.trans hd)
      subst hdc
      have e3 : c₁ = c₁' := Option.some.inj (hc₁.symm.trans ((hch e₁).symm.trans hc₁'))
      subst e3
      exact .inl ((Value.WalkTree.wrapGood_same (P := P₁ ++ [.bot]) P₁ y hcr₁ hdx).resolve_right
        (by simp))

/-- **P-RETYPE's raise, one shared loan** (current frame): inside the field `k₀` of the folded
    value `K₀` read at `P`, the visible shared loan `SL(α, x)` at the loan spine `S₁` becomes
    `SL(β, x)`, `α ≤ β`, `β` live, the new field re-checking against `K₀`'s field type: a leaf
    step keeping the pass's borrow below it. -/
theorem fold_pass_raise_step {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) {π_b : Path} {x : String} {root : Value} {ℓb : LoanId}
    {α₀ ab : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓb α₀ (some ab) τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs) (hpin : Ω.PinnablePath α₀ π_b)
    {P S₁ S₂ : PathElems} {k₀ : Nat} {T₀ : String} {n₀ : Nat} {αs₀ : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs₀ : List BC.Ty} {vs₀ : List Value} {ηs₀ : List Lifetime} {φ₀ : Bool}
    {ℓ : LoanId} {α β : Option Lifetime} {xc f' : Value}
    (hP : π_b.projs = P ++ .field k₀ :: (S₁ ++ .loan :: S₂))
    (hK₀ : Read root P (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀))
    (hk₀ : k₀ < vs₀.length) (hsp : vs₀[k₀].LoanSpineAlong false S₁)
    (hrS : Read vs₀[k₀] S₁ (.shrLoan true ℓ α xc))
    (hwS : Write vs₀[k₀] S₁ (.shrLoan true ℓ β xc) f')
    (hle : BC.LftLe (Env.hctx Γ₀ Ω) α β) (hβ : BC.LftValid (Env.hctx Γ₀ Ω) β)
    (hre : ∀ T_d, D.HasTypeDecl T₀ T_d →
      ∀ (hk' : k₀ < (T_d.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ₀ Ω).killOpt none) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P)
          f'.toBC (T_d.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀]) :
    ∃ out, Env.LeafStepAtDepthF D Δ Γ₀ π_b.pos Ω (Ω.update π_b.pos out) ∧
      (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) ∧
      Read out π_b.projs (.mutBorrow ℓb α₀ (some ab) τ_p_0 τ_p w) ∧ out.PinAlong π_b.projs ∧
      (Ω.update π_b.pos out).PinnablePath α₀ π_b ∧
      Read out P (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f') ηs₀ none φ₀) ∧
      (Ω.update π_b.pos out).rlTrueCount = Ω.rlTrueCount ∧
      ∀ (Θ : BC.LftCtx) (Α : BC.LftSet), Value.alphaAt Θ Α out P = Value.alphaAt Θ Α root P := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hwfR := hwf.bindingsWf _ hmemΩ
  set Γh := Env.hctx Γ₀ Ω with hΓh
  have hP' : π_b.projs = (P ++ .field k₀ :: S₁) ++ (.loan :: S₂) := by simp [hP]
  have hrU : Read root (P ++ .field k₀ :: S₁) (.shrLoan true ℓ α xc) :=
    hK₀.append (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl hrS)
  have hpa' := hpa
  rw [hP'] at hpa'
  have hspU := Value.PinAlong.foldedSpine _ (Value.PinAlong.prefix_of_append _ hpa')
  have hspK₀ : root.FoldedSpineAlong P := by
    have hpa₀ := hpa
    rw [hP] at hpa₀
    exact Value.PinAlong.foldedSpine P (Value.PinAlong.prefix_of_append P hpa₀)
  have hwfK₀ := Value.WellFormed.read_at_spine hK₀ hwfR hspK₀
  have hwfU := Value.WellFormed.read_at_spine hrU hwfR hspU
  rw [Value.alphaAt_append hK₀] at hwfU
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk₀] at hwfU
  obtain ⟨-, hwfx⟩ := hwfU
  simp only [if_true] at hwfx
  have hrX : EnvRead Ω ⟨π_b.pos, (P ++ .field k₀ :: S₁) ++ [.loan]⟩ xc :=
    .base hl (hrU.append (Read.cons_iff.mpr ⟨xc, rfl, .base rfl rfl⟩))
  have hHLx : xc.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hrX.hidden_subset η hη))
  obtain ⟨out, hwK⟩ := read_write_exists hK₀
    (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f') ηs₀ none φ₀)
  have hwAll : Write root (P ++ .field k₀ :: S₁) (.shrLoan true ℓ β xc) out :=
    Write.append hK₀ (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl rfl hwS) hwK
  have hstep : Env.LeafStepAtDepthF D Δ Γ₀ π_b.pos Ω (Ω.update π_b.pos out) := by
    refine ⟨x, root, out, P, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, none, φ₀, k₀, hk₀, S₁,
      .shrLoan true ℓ α xc, .shrLoan true ℓ β xc, f', hget, hspK₀, hK₀, hwK, hwfK₀, hsp, hrS, hwS,
      fun Λ => .shrLoan rfl rfl hle (fun h => Bool.noConfusion h)
        (by simp only [if_true]; exact .refl rfl),
      ⟨fun h => Bool.noConfusion h, ?_⟩, fun hv => ⟨hβ, hv.2⟩,
      (fun e => by cases e with | _ => rfl), (fun _ _ _ _ _ _ he => by cases he),
      (fun _ _ _ _ _ he => by cases he), (fun _ _ he => by cases he),
      (by simp [Value.openMbCount]), ⟨id, id⟩,
      (fun y hy => by simpa [Value.resFalseLoans] using hy), fun _ => Value.walkTree_raiseShr ℓ α β xc,
      fun h => absurd h (Nat.not_le.mpr hcur), hre, (fun _ _ _ _ _ _ _ _ he => by cases he), rfl⟩
    simp only [if_true]
    exact hwfx.retarget (BC.AlphaRetarget.same.insert_le hle) hHLx
  have hget₁ : (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π_b.pos out hget]
    simp [(List.getElem?_eq_some_iff.mp hget).1]
  have hch : ∀ e, (Value.shrLoan true ℓ β xc).childAt e = (Value.shrLoan true ℓ α xc).childAt e :=
    fun e => by cases e with | _ => rfl
  have hrr₁ : Read out π_b.projs (.mutBorrow ℓb α₀ (some ab) τ_p_0 τ_p w) := by
    rw [hP'] at hrr ⊢
    exact Write.read_below_foldPass hrU hwAll hch (by simp) hrr
  obtain ⟨-, -, -, hhid₁, hanc₁⟩ := hstep.simInvariant_cur hinv hcur
  obtain ⟨-, hchain⟩ := Env.FoldPassCarry.hctx_chain_eq (Γ₀ := Γ₀) hhid₁ (fun q => by rw [hanc₁])
  have hpin₁ : (Ω.update π_b.pos out).PinnablePath α₀ π_b := by
    obtain ⟨x', root', hget', hpa₀⟩ := hpin
    rw [hget] at hget'
    cases hget'
    refine ⟨x, out, hget₁, ?_⟩
    have hpa₀' : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π_b.projs := hpa₀
    rw [hP'] at hpa₀' ⊢
    have h := Write.pinnableAlong_header_foldPass hrU hwAll hch id hpa₀'
    intro P₁ e P₂ y hs hy hb
    refine h P₁ e P₂ y hs hy ?_
    simpa only [hchain] using hb
  have hpa₁ : out.PinAlong π_b.projs := by
    obtain ⟨_, _, hg, hpp⟩ := hpin₁
    rw [hget₁] at hg
    cases hg
    exact Value.PinnableAlong.pinAlong hrr₁ hpp hpa.var_not_mem
  have hroot := Write.rlTrueCount_add hwAll hrU
  simp only [Value.rlTrueCount] at hroot
  have henv := EnvWrite.rlTrueCount_add (π := ⟨π_b.pos, []⟩) (nv := out)
    (.base hl (.base rfl rfl)) (.base hl (Write.base rfl rfl) rfl)
  change (Ω.update π_b.pos out).rlTrueCount + root.rlTrueCount = Ω.rlTrueCount + out.rlTrueCount
    at henv
  have hnp : ¬ (P ++ .field k₀ :: S₁) <+: P := fun h => by
    have := h.length_le
    simp only [List.length_append, List.length_cons] at this
    omega
  exact ⟨out, hstep, hget₁, hrr₁, hpa₁, hpin₁, hwK.readback, by omega,
    fun Θ Α => Value.alphaAt_write (Γ := Θ) hwAll hnp⟩

/-- Proof-only: **the state after raising the shared loans along `R`** (`fold_pass_raise_along`):
    a pass step keeping both counts and the hidden context, the pass's borrow, and `K₀` (its
    field `k₀` now `F'`, at the same index), with `F'` still following `R` and typing against
    `τ` by the same decomposition, and the LLBCα index at the end of `R` covering BC's. -/
def Env.RaiseAlongPost (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (A : Lifetime → Prop)
    (π_b : Path) (x : String) (α₀ : Lifetime) (mb : Value) (P : PathElems) (k₀ : Nat)
    (T₀ : String) (n₀ : Nat) (αs₀ : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs₀ : List BC.Ty) (ηs₀ : List Lifetime) (φ₀ : Bool) (τ u t : BC.Ty) (Α' : BC.LftSet)
    (Ω : Env) (root F : Value) (vs₀ : List Value) (R : PathElems) (R' : BC.PathElems) : Prop :=
  ∃ (Ω' : Env) (root' F' : Value), Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧
    Ω'.rlTrueCount = Ω.rlTrueCount ∧ Ω'.openMbCount = Ω.openMbCount ∧
    Env.hctx Γ₀ Ω' = Env.hctx Γ₀ Ω ∧ π_b.pos < Ω'.curFrame.bindings.length ∧
    Ω'.bindings[π_b.pos]? = some (.named x, root') ∧ Read root' π_b.projs mb ∧
    root'.PinAlong π_b.projs ∧ Ω'.PinnablePath α₀ π_b ∧
    Read root' P (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ F') ηs₀ none φ₀) ∧
    Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root' P = Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P ∧
    F'.SLPathFP R R' ∧
    BC.LoanCongrFP D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P) F'.toBC τ R'
      u t Α' ∧
    BC.AlphaRetarget (Env.hctx Γ₀ Ω) Α'
      (Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P) F' R) ∧
    ∀ r, Read F R r → Read F' R r

/-- **P-RETYPE's raises, all of them** (current frame): top-down along the rest `S` of a path
    `pre ++ S` through loans of `K₀`'s field, decomposed by congruences against `K₀`'s field type,
    every visible shared loan `SL(α, ·)` met by `SL(β, ·)` is raised to `β`
    (`fold_pass_raise_step`); the index along the prefix already covers BC's. -/
theorem fold_pass_raise_along {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {π_b : Path} {x : String} {ℓb : LoanId} {α₀ ab : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} {P : PathElems} {k₀ : Nat} {T₀ : String} {n₀ : Nat}
    {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty} {τs₀ : List BC.Ty} {ηs₀ : List Lifetime}
    {φ₀ : Bool} {τ u t : BC.Ty} {Α' : BC.LftSet}
    (hτ : ∀ T_d, D.HasTypeDecl T₀ T_d →
      ∀ (hk' : k₀ < (T_d.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length),
        (T_d.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀] = τ) :
    ∀ {g : Value} {S : PathElems} {S' : BC.PathElems}, g.SLPathFP S S' →
    ∀ {Ω : Env} {root F : Value} {vs₀ : List Value} {pre rest : PathElems}
      {pre' : BC.PathElems} {τg : BC.Ty} {Αg : BC.LftSet},
      Env.SimInvariant D Δ Γ₀ [] Ω → Env.DeadVisiblePinnedP A Ω →
      π_b.pos < Ω.curFrame.bindings.length → Ω.bindings[π_b.pos]? = some (.named x, root) →
      Read root π_b.projs (.mutBorrow ℓb α₀ (some ab) τ_p_0 τ_p w) →
      root.PinAlong π_b.projs → Ω.PinnablePath α₀ π_b →
      π_b.projs = P ++ .field k₀ :: (pre ++ S ++ rest) →
      Read root P (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀) →
      vs₀[k₀]? = some F → F.SLPathFP pre pre' → Read F pre g →
      BC.LoanCongrFP D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P) F.toBC τ
        pre' g.toBC τg Αg →
      BC.LoanCongrFP D Δ.toBC (Env.hctx Γ₀ Ω) Αg g.toBC τg S' u t Α' →
      BC.Ty.ValidLifetimes (Env.hctx Γ₀ Ω) τg →
      BC.AlphaRetarget (Env.hctx Γ₀ Ω) Αg
        (Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P) F pre) →
      Env.RaiseAlongPost D Δ Γ₀ A π_b x α₀ (.mutBorrow ℓb α₀ (some ab) τ_p_0 τ_p w) P k₀ T₀ n₀
        αs₀ θ₀ τs₀ ηs₀ φ₀ τ u t Α' Ω root F vs₀ (pre ++ S) (pre' ++ S') := by
  intro g S S' hS
  induction hS with
  | nil =>
      intro Ω root F vs₀ pre rest pre' τg Αg hinv hdvp hcur hget hrr hpa hpin hP hK₀ hF hpreP hrg
        hpre hsuf _ hA
      have hk₀ : k₀ < vs₀.length := (List.getElem?_eq_some_iff.mp hF).1
      have hvs : vs₀.set k₀ F = vs₀ := by
        rw [← (List.getElem?_eq_some_iff.mp hF).2]
        simp
      obtain ⟨rfl, rfl, rfl⟩ := hsuf.nil_inv'
      refine ⟨Ω, root, F, ⟨.refl, hinv, rfl, hdvp, rfl, fun _ => Iff.rfl, .refl _,
        fun _ _ _ _ _ _ _ => Env.FoldPassCarryX.refl Ω, .refl, .inl id⟩, rfl, rfl, rfl, hcur,
        hget, hrr, hpa, hpin,
        by rw [hvs]; exact hK₀, rfl, by simpa using hpreP, by simpa using hpre, by simpa using hA,
        fun r hr => hr⟩
  | @box v S₁ S₁' _ ih =>
      intro Ω root F vs₀ pre rest pre' τg Αg hinv hdvp hcur hget hrr hpa hpin hP hK₀ hF hpreP hrg
        hpre hsuf hτg hA
      simp only [Value.toBC] at hpre hsuf
      cases hsuf with
      | box hc =>
          have hR := ih (pre := pre ++ [.deref]) (pre' := pre' ++ [.deref]) (rest := rest) hinv
            hdvp hcur hget hrr hpa hpin (by simp [hP]) hK₀ hF (hpreP.append hrg (.box .nil))
            (hrg.append (Read.cons_iff.mpr ⟨v, rfl, .base rfl rfl⟩))
            (hpre.append (.box (.nil hc.whole))) hc (BC.Ty.ValidLifetimes_box.mp hτg)
            (by rw [Value.alphaAt_append hrg]; simpa only [Value.alphaAt] using hA)
          simpa using hR
  | @mutBorrow ℓ α₀' α τ_p_0' τ_p' v S₁ S₁' _ ih =>
      intro Ω root F vs₀ pre rest pre' τg Αg hinv hdvp hcur hget hrr hpa hpin hP hK₀ hF hpreP hrg
        hpre hsuf hτg hA
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
      have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
      have hle : BC.LftLe (Env.hctx Γ₀ Ω) α (some α₀') :=
        hwf.toWellFormed.view_le_init
          (.base (π := ⟨π_b.pos, P ++ .field k₀ :: pre⟩) hl (hK₀.append (.fieldAdt rfl hF rfl hrg)))
      generalize hσ : (Value.mutBorrow ℓ α₀' α τ_p_0' τ_p' v).toBC = σ at hpre hsuf
      simp only [Value.toBC] at hσ
      cases hsuf with
      | @mutBorrow _ _ α' β' τ_p'' τ'_p σ' τ' _ _ _ hge hp hwfp hc =>
          simp only [BC.Ty.mutBorrow.injEq] at hσ
          obtain ⟨e, rfl, rfl⟩ := hσ
          have e' := congrArg BC.LftVar.toFree? e
          simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e'
          subst e'
          have hR := ih (pre := pre ++ [.deref]) (pre' := pre' ++ [.deref]) (rest := rest) hinv
            hdvp hcur hget hrr hpa hpin (by simp [hP]) hK₀ hF (hpreP.append hrg (.mutBorrow .nil))
            (hrg.append (Read.cons_iff.mpr ⟨v, rfl, .base rfl rfl⟩))
            (hpre.append (.mutBorrow hge hp hwfp (.nil hc.whole)))
            hc (BC.Ty.ValidLifetimes_mutBorrow.mp hτg).2.2
            (by
              rw [Value.alphaAt_append hrg]
              simpa only [Value.alphaAt] using
                (hA.filterLe).trans (BC.AlphaRetarget.filterLe_le hle))
          simpa using hR
      | _ => cases hσ
  | @tuple vs i v S₁ S₁' hget _ ih =>
      intro Ω root F vs₀ pre rest pre' τg Αg hinv hdvp hcur hget' hrr hpa hpin hP hK₀ hF hpreP
        hrg hpre hsuf hτg hA
      simp only [Value.toBC] at hpre hsuf
      cases hsuf with
      | tuple hg hg' hlen hall hc =>
          have hg0 := hg
          rw [List.getElem?_map, hget] at hg
          cases hg
          have hR := ih (pre := pre ++ [.field i]) (pre' := pre' ++ [.field i]) (rest := rest)
            hinv hdvp hcur hget' hrr hpa hpin (by simp [hP]) hK₀ hF
            (hpreP.append hrg (.tuple hget .nil))
            (hrg.append (Read.cons_iff.mpr ⟨v, by simp [Value.childAt, hget], .base rfl rfl⟩))
            (hpre.append (.tuple hg0 hg' hlen hall (.nil hc.whole))) hc
            (BC.Ty.ValidLifetimes_tuple.mp hτg _ (List.mem_of_getElem? hg'))
            (by rw [Value.alphaAt_append hrg]; simpa only [Value.alphaAt, hget] using hA)
          simpa using hR
  | @adt T n hdr τs vs ηs ζ φ i v S₁ S₁' hget _ ih =>
      intro Ω root F vs₀ pre rest pre' τg Αg hinv hdvp hcur hget' hrr hpa hpin hP hK₀ hF hpreP
        hrg hpre hsuf hτg hA
      simp only [Value.toBC] at hpre hsuf
      cases hsuf with
      | cons hg hg' hlenτ hcomp hlen hall hwft hc =>
          have hg0 := hg
          rw [List.getElem?_map, hget] at hg
          cases hg
          have hR := ih (pre := pre ++ [.field i]) (pre' := pre' ++ [.field i]) (rest := rest)
            hinv hdvp hcur hget' hrr hpa hpin (by simp [hP]) hK₀ hF
            (hpreP.append hrg (.adt hget .nil))
            (hrg.append (Read.cons_iff.mpr ⟨v, by simp [Value.childAt, hget], .base rfl rfl⟩))
            (hpre.append (.cons hg0 hg' hlenτ hcomp hlen hall hwft (.nil hc.whole))) hc
            (BC.Ty.ValidLifetimes_cons.mp hτg _ (List.mem_of_getElem? hg'))
            (by rw [Value.alphaAt_append hrg]; simpa only [Value.alphaAt, hget] using hA)
          simpa using hR
  | @variants T n τs vs V i v S₁ S₁' hn hget _ ih =>
      intro Ω root F vs₀ pre rest pre' τg Αg hinv hdvp hcur hget' hrr hpa hpin hP hK₀ hF hpreP
        hrg hpre hsuf hτg hA
      simp only [Value.toBC] at hpre hsuf
      cases hsuf with
      | variants hwfv hsub hl hl' hk hk' hreb hc =>
          have hl0 := hl
          rw [BC.Variants.lookup_set_self hn] at hl
          cases hl
          have hk0 := hk
          rw [List.getElem?_map, hget] at hk
          cases hk
          have hR := ih (pre := pre ++ [.field i]) (pre' := pre' ++ [.field n, .field i])
            (rest := rest) hinv hdvp hcur hget' hrr hpa hpin (by simp [hP]) hK₀ hF
            (hpreP.append hrg (.variants hn hget .nil))
            (hrg.append (Read.cons_iff.mpr ⟨v, by simp [Value.childAt, hget], .base rfl rfl⟩))
            (hpre.append (.variants hwfv hsub hl0 hl' hk0 hk' hreb (.nil hc.whole))) hc
            (BC.Ty.ValidLifetimes_variants.mp hτg _ (BC.Variants.lookup_mem hl')
              _ (List.mem_of_getElem? hk'))
            (by rw [Value.alphaAt_append hrg]; simpa only [Value.alphaAt, hget] using hA)
          simpa using hR
  | @fakeMutLoan α v S₁ S₁' _ ih =>
      intro Ω root F vs₀ pre rest pre' τg Αg hinv hdvp hcur hget hrr hpa hpin hP hK₀ hF hpreP hrg
        hpre hsuf hτg hA
      generalize hσ : (Value.fakeMutLoan α v).toBC = σ at hpre hsuf
      simp only [Value.toBC] at hσ
      cases hsuf with
      | @mutLoan _ _ α' β' σ' τ' _ _ _ hle hc =>
          simp only [BC.Ty.mutLoan.injEq] at hσ
          obtain ⟨-, rfl⟩ := hσ
          have hR := ih (pre := pre ++ [.loan]) (pre' := pre' ++ [.loan]) (rest := rest) hinv
            hdvp hcur hget hrr hpa hpin (by simp [hP]) hK₀ hF (hpreP.append hrg (.fakeMutLoan .nil))
            (hrg.append (Read.cons_iff.mpr ⟨v, rfl, .base rfl rfl⟩))
            (hpre.append (.mutLoan hle (.nil hc.whole))) hc
            (BC.Ty.ValidLifetimes_mutLoan.mp hτg).2
            (by rw [Value.alphaAt_append hrg]; simpa only [Value.alphaAt] using hA)
          simpa using hR
      | _ => cases hσ
  | @shrLoanHid ℓ α v S₁ S₁' _ ih =>
      intro Ω root F vs₀ pre rest pre' τg Αg hinv hdvp hcur hget hrr hpa hpin hP hK₀ hF hpreP hrg
        hpre hsuf hτg hA
      simp only [Value.toBC] at hpre hsuf
      have hpreP' : F.SLPathFP (pre ++ [.loan]) pre' := by
        simpa using hpreP.append hrg (.shrLoanHid .nil)
      have hR := ih (pre := pre ++ [.loan]) (pre' := pre') (rest := rest) hinv hdvp hcur hget hrr
        hpa hpin (by simp [hP]) hK₀ hF hpreP'
        (hrg.append (Read.cons_iff.mpr ⟨v, rfl, .base rfl rfl⟩)) hpre hsuf hτg
        (by
          rw [Value.alphaAt_append hrg]
          simpa only [Value.alphaAt, Bool.false_eq_true, if_false] using hA)
      simpa using hR
  | @iteT s' v τ_i_0 τ_i S₁ S₁' _ ih =>
      intro Ω root F vs₀ pre rest pre' τg Αg hinv hdvp hcur hget hrr hpa hpin hP hK₀ hF hpreP hrg
        hpre hsuf hτg hA
      simp only [Value.toBC, if_true] at hpre hsuf
      cases hsuf with
      | ite0 h₁ hc =>
          have hR := ih (pre := pre ++ [.ifThenElse]) (pre' := pre' ++ [.field 0]) (rest := rest)
            hinv hdvp hcur hget hrr hpa hpin (by simp [hP]) hK₀ hF (hpreP.append hrg (.iteT .nil))
            (hrg.append (Read.cons_iff.mpr ⟨v, rfl, .base rfl rfl⟩))
            (hpre.append (.ite0 h₁ (.nil hc.whole))) hc
            (BC.Ty.ValidLifetimes_ifThenElse.mp hτg).1
            (by rw [Value.alphaAt_append hrg]; simpa only [Value.alphaAt] using hA)
          simpa using hR
  | @iteF s' v τ_i_0 τ_i S₁ S₁' _ ih =>
      intro Ω root F vs₀ pre rest pre' τg Αg hinv hdvp hcur hget hrr hpa hpin hP hK₀ hF hpreP hrg
        hpre hsuf hτg hA
      simp only [Value.toBC, Bool.false_eq_true, if_false] at hpre hsuf
      cases hsuf with
      | ite1 h₀ hc =>
          have hR := ih (pre := pre ++ [.ifThenElse]) (pre' := pre' ++ [.field 1]) (rest := rest)
            hinv hdvp hcur hget hrr hpa hpin (by simp [hP]) hK₀ hF (hpreP.append hrg (.iteF .nil))
            (hrg.append (Read.cons_iff.mpr ⟨v, rfl, .base rfl rfl⟩))
            (hpre.append (.ite1 h₀ (.nil hc.whole))) hc
            (BC.Ty.ValidLifetimes_ifThenElse.mp hτg).2
            (by rw [Value.alphaAt_append hrg]; simpa only [Value.alphaAt] using hA)
          simpa using hR
  | @shrLoanVis ℓ α v S₁ S₁' _ ih =>
      intro Ω root F vs₀ pre rest pre' τg Αg hinv hdvp hcur hget hrr hpa hpin hP hK₀ hF hpreP hrg
        hpre hsuf hτg hA
      obtain ⟨hk₀, rfl⟩ := List.getElem?_eq_some_iff.mp hF
      generalize hσ : (Value.shrLoan true ℓ α v).toBC = σ at hpre hsuf
      have hσ' := hσ
      simp only [Value.toBC] at hσ'
      cases hsuf with
      | @shrLoan _ _ α' β' σ' τ' _ _ _ hle hc =>
          simp only [BC.Ty.shrLoan.injEq] at hσ'
          obtain ⟨e, rfl⟩ := hσ'
          have e' := congrArg BC.LftVar.toFree? e
          simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e'
          subst e'
          set Γh := Env.hctx Γ₀ Ω with hΓh
          have hkill : Γh.killOpt none = Γh := BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
          obtain ⟨F₁, hwS⟩ := read_write_exists hrg (.shrLoan true ℓ β' v)
          have hrep := hpreP.write_toBC hrg hwS
          simp only [Value.toBC] at hrep
          have hsub : BC.SubtypeTF D Δ.toBC Γh Αg (.shrLoan β' v.toBC) (.shrLoan β' τ') :=
            .shrLoan rfl rfl (BC.LftLe.reflOld rfl) hc.whole
          have hwfΩ : Env.WellFormedAndLive D Δ Γ₀ Ω := by
            have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
            exact hcons ▸ hinv.core.wellFormedAndLive
          have hrd : Read root (P ++ .field k₀ :: pre) (.shrLoan true ℓ α v) :=
            hK₀.append (Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hk₀], hrg⟩)
          have hD : D.WellFormed := hwfΩ.declsWf
          have hgw := (hwfΩ.bindingsWf _ (List.mem_of_getElem? hget)).read_at hrd
          have hvw : v.toBC.WellFormed D Δ.toBC := by
            have h1 := hgw.toBC.toWF hgw.toBC_closed
            simp only [Value.toBC] at h1
            exact (BC.Ty.WellFormed.shrLoan_iff.mp h1).1
          have hβc : BC.LftVar.ClosedIn [] (do let a ← β'; pure (BC.LftVar.free a)) := by
            cases β' with
            | none => simp [BC.LftVar.ClosedIn]
            | some b => simp [BC.LftVar.ClosedIn]
          have hpre₁ := hpre.replacePrefix hrep hsub (BC.Ty.WellFormed.shrLoan_iff.mpr ⟨hvw, hβc⟩)
            (.shrLoan rfl (BC.Compat.symm (.shrLoan rfl .refl)))
          have hβ : BC.LftValid Γh β' := by
            have h := (BC.Ty.ValidLifetimes_shrLoan.mp hτg).1
            rw [BC.LftVar.monadLift_eq_ofOpt] at h
            exact BC.LftValidV_ofOpt.mp h
          obtain ⟨out, hleaf, hget₁, hrr₁, hpa₁, hpin₁, hK₁, hrl₁, hαK⟩ :=
            fold_pass_raise_step (S₂ := S₁ ++ rest) hinv hcur hget hrr hpa hpin
              (by simp [hP]) hK₀ hk₀ hpreP.loanSpine hrg hwS hle hβ
              fun T_d hT hk' => by
                rw [hτ T_d hT hk', hkill]
                exact hpre₁.whole.toSubtype
          obtain ⟨hstep₁, hmb₁⟩ := fold_pass_leaf (A := A) hinv hdvp hleaf hcur
          have hΘ₁ : Env.hctx Γ₀ (Ω.update π_b.pos out) = Γh :=
            (Env.FoldPassCarry.hctx_chain_eq hstep₁.2.2.2.2.1 hstep₁.2.2.2.2.2.1).1
          have hcur₁ : π_b.pos < (Ω.update π_b.pos out).curFrame.bindings.length := by
            rw [Env.curFrame_bindings_length_update]
            exact hcur
          have hpreP₁ : F₁.SLPathFP (pre ++ [.loan]) (pre' ++ [.loan]) :=
            (hpreP.write_keep hwS).append hwS.readback (.shrLoanVis .nil)
          have hrg₁ : Read F₁ (pre ++ [.loan]) v :=
            hwS.readback.append (Read.cons_iff.mpr ⟨v, rfl, .base rfl rfl⟩)
          have hidx : Value.alphaAt Γh (Value.alphaAt Γh ∅ out P) F₁ (pre ++ [.loan]) =
              insert β' (Value.alphaAt Γh (Value.alphaAt Γh ∅ root P) vs₀[k₀] pre) := by
            rw [Value.alphaAt_append hwS.readback, Value.alphaAt_write_self hwS, hαK]
            simp only [Value.alphaAt, if_true]
          have hR := ih (Ω := Ω.update π_b.pos out) (root := out) (F := F₁)
            (vs₀ := vs₀.set k₀ F₁) (pre := pre ++ [.loan]) (pre' := pre' ++ [.loan])
            (rest := rest) hstep₁.2.1 hstep₁.2.2.2.1 hcur₁ hget₁ hrr₁ hpa₁ hpin₁
            (by simp [hP]) hK₁ (List.getElem?_set_self hk₀) hpreP₁ hrg₁
            (by
              rw [hΘ₁, hαK]
              exact hpre₁.append (.shrLoan (BC.LftLe.reflOld rfl) (.nil hc.whole)))
            (by rw [hΘ₁]; exact hc)
            (by rw [hΘ₁]; exact (BC.Ty.ValidLifetimes_shrLoan.mp hτg).2)
            (by rw [hΘ₁, hidx]; exact hA.insert_le (BC.LftLe.reflOld rfl))
          obtain ⟨Ω₂, root₂, F₂, hst₂, hrl₂, hmb₂, hΘ₂, hcur₂, hget₂, hrr₂, hpa₂, hpin₂, hK₂,
            hαK₂, hSL₂, hcg₂, hAR₂, hrd₂⟩ := hR
          rw [hΘ₁] at hαK₂ hcg₂ hAR₂
          rw [hαK] at hαK₂ hcg₂ hAR₂
          have hch : ∀ e, (Value.shrLoan true ℓ β' v).childAt e =
              (Value.shrLoan true ℓ α v).childAt e := fun e => by cases e with | _ => rfl
          refine ⟨Ω₂, root₂, F₂, hstep₁.trans hst₂, by rw [hrl₂, hrl₁], by rw [hmb₂, hmb₁],
            by rw [hΘ₂, hΘ₁], hcur₂, hget₂, hrr₂, hpa₂, hpin₂, by simpa using hK₂,
            hαK₂, by simpa using hSL₂, by simpa using hcg₂, by simpa using hAR₂,
            fun r hr => ?_⟩
          have hr' : Read vs₀[k₀] ((pre ++ [.loan]) ++ S₁) r := by simpa using hr
          have h₁ : Read F₁ ((pre ++ [.loan]) ++ S₁) r := by
            rw [List.append_assoc] at hr' ⊢
            exact Write.read_below_foldPass hrg hwS hch (by simp) hr'
          simpa using hrd₂ r h₁
      | _ => cases hσ'

/-- **P-RETYPE, one level** (#15 (b′-loan-rt), crate I2): as `fold_pass_relax_level`, but with
    the round-trip shapes allowed. The visible shared loans along `R` are first raised to their
    targets' lifetimes (`fold_pass_raise_along`), so the LLBCα index at `K` covers BC's, then
    `K`'s header is relaxed at that index (`fold_pass_relax_level_of`, structure round trip
    included). Both counts and the hidden context are kept. -/
theorem fold_pass_retype_level {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Ω : Env}
    {A : Lifetime → Prop} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hpin : Ω.PinnablePath α₀ π_b) {P R Q : PathElems} {R' : BC.PathElems} {k₀ k : Nat}
    {T₀ : String} {n₀ : Nat} {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty} {τs₀ : List BC.Ty}
    {vs₀ : List Value} {ηs₀ : List Lifetime} {φ₀ : Bool} {T : String} {n : Nat}
    {αs αs' : List (Option Lifetime)} {θ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool}
    (hP : π_b.projs = P ++ .field k₀ :: (R ++ .field k :: Q))
    (hK₀ : Read root P (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀))
    (hk₀ : k₀ < vs₀.length) (hR : vs₀[k₀].SLPathFP R R')
    (hK : Read vs₀[k₀] R (.adt T n false (some (αs, θ)) τs vs ηs none φ))
    {T_d₀ : BC.TypeDecl} (hT₀ : D.HasTypeDecl T₀ T_d₀)
    (hk₀' : k₀ < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length)
    (hst' : BC.Ty.LoanAtFP (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀] R'
      (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).toBC)
    (hnos : ¬ BC.LoanOneSidedFP D Δ.toBC (Env.hctx Γ₀ Ω)
      (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P) vs₀[k₀].toBC
      (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀] R')
    (hτok : ∀ y ∈ (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀].lifetimes,
      ¬ BC.NormBad (Env.hctx Γ₀ Ω) a (some y))
    (hΑ : BC.NormIdxOK (Env.hctx Γ₀ Ω) a (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P)) :
    ∃ Ω₂ out, Env.FoldPassStep D Δ Γ₀ A Ω Ω₂ ∧ Ω₂.rlTrueCount = Ω.rlTrueCount ∧
      Ω₂.openMbCount = Ω.openMbCount ∧ Env.hctx Γ₀ Ω₂ = Env.hctx Γ₀ Ω ∧
      π_b.pos < Ω₂.curFrame.bindings.length ∧
      Ω₂.bindings[π_b.pos]? = some (.named x, out) ∧
      Read out π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧ out.PinAlong π_b.projs ∧
      Ω₂.PinnablePath α₀ π_b ∧
      Read out (P ++ .field k₀ :: R) (.adt T n false (some (αs', θ)) τs' vs ηs none φ) ∧
      BC.NormIdxOK (Env.hctx Γ₀ Ω) a (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ out (P ++ .field k₀ :: R)) := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ₀ Ω with hΓh
  have hspK₀ : root.FoldedSpineAlong P := by
    have hpa₀ := hpa
    rw [hP] at hpa₀
    exact Value.PinAlong.foldedSpine P (Value.PinAlong.prefix_of_append P hpa₀)
  have hwfK₀ := Value.WellFormed.read_at_spine hK₀ (hwf.bindingsWf _ hmemΩ) hspK₀
  have hkill : Γh.killOpt none = Γh := BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
  obtain ⟨hwff, hfield⟩ := hwfK₀.foldedField hk₀
  obtain ⟨-, hty⟩ := hfield T_d₀ hT₀ hk₀'
  have hwfσ : vs₀[k₀].toBC.WellFormed D Δ.toBC := (hwff.weak hD).toBCWF
  have htf := hty.toTransFree hD hwfσ
  rw [hkill] at htf
  obtain ⟨Α', hcg⟩ : ∃ Α', BC.LoanCongrFP D Δ.toBC Γh (Value.alphaAt Γh ∅ root P) vs₀[k₀].toBC
      (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀] R'
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).toBC
      (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).toBC Α' := by
    rcases BC.SubtypeTF.loanPath_inv_FP hD (hR.read_toBC hK) hwfσ htf hst' with h | h
    · exact h
    · exact absurd h hnos
  -- the field type is valid
  have hal₀ : Value.AllValidLifetimes Γh (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀) :=
    hwf.allLive_read_hctx (.base (π := ⟨π_b.pos, P⟩) hl hK₀)
  obtain ⟨hαs₀, hτs₀, -, -, -⟩ := hal₀
  have hηs₀ : ∀ γ ∈ ηs₀.map some, BC.LftLiveOpt Γh γ := by
    intro γ hγ
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
    exact (Env.hctx_live_mem_iff _ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨π_b.pos, P⟩) hl hK₀).hidden_subset η (by simp [Value.hidden, hη])))
  have hτf := BC.TypeDecl.fieldTypesExists_allLive hαs₀ hτs₀ n₀
    (fun γ hγ => (hηs₀ γ hγ).valid) (List.getElem_mem hk₀')
  -- the raises
  have hraise := fold_pass_raise_along (A := A) (P := P) (k₀ := k₀)
    (τ := (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀])
    (fun T_d hT hk' => by cases hT.unique hT₀; rfl) hR (pre := []) (pre' := [])
    (rest := .field k :: Q) hinv hdvp hcur hget hrr hpa hpin (by simp [hP]) hK₀
    (List.getElem?_eq_getElem hk₀) .nil (.base rfl rfl) (.nil hcg.whole) (by simpa using hcg)
    hτf (by simpa only [Value.alphaAt] using BC.AlphaRetarget.same)
  obtain ⟨Ω₁, root₁, F₁, hst₁, hrl₁, hmb₁, hΘ₁, hcur₁, hget₁, hrr₁, hpa₁, hpin₁, hK₁, hαK₁, hSL₁,
    hcg₁, hAR₁, hrd₁⟩ := hraise
  simp only [List.nil_append] at hSL₁ hcg₁ hAR₁ hrd₁
  have hk₁ : k₀ < (vs₀.set k₀ F₁).length := by simpa using hk₀
  have hF₁ : (vs₀.set k₀ F₁)[k₀] = F₁ := List.getElem_set_self hk₁
  rw [← hF₁] at hSL₁ hcg₁ hAR₁ hrd₁
  rw [← hαK₁] at hcg₁ hAR₁
  have hhid₁ := hst₁.2.2.2.2.1
  have hanc₁ := hst₁.2.2.2.2.2.1
  obtain ⟨out, hrelax, hget₂, hrr₂, hpa₂, hpin₂, hrK₂, hidx₂, hΑ₂, -⟩ :=
    fold_pass_relax_level_of hst₁.2.1 hcur₁ hget₁ hrr₁ hpa₁ hpin₁ hP hK₁ hk₁ hSL₁ (hrd₁ _ hK)
      hT₀ hk₀' (by rw [hΘ₁]; exact hcg₁) (.inr (by rw [hΘ₁]; exact hAR₁))
      (by rw [hΘ₁]; exact hτok) (by rw [hΘ₁, hαK₁]; exact hΑ)
  obtain ⟨hst₂, hmb₂⟩ := fold_pass_leaf (A := A) hst₁.2.1 hst₁.2.2.2.1 (hrelax.toLeaf hD) hcur₁
  have hΘ₂ : Env.hctx Γ₀ (Ω₁.update π_b.pos out) = Env.hctx Γ₀ Ω₁ :=
    (Env.FoldPassCarry.hctx_chain_eq hst₂.2.2.2.2.1 hst₂.2.2.2.2.2.1).1
  refine ⟨Ω₁.update π_b.pos out, out, hst₁.trans hst₂, by rw [hrelax.rlTrueCount_eq, hrl₁],
    by rw [hmb₂, hmb₁], by rw [hΘ₂, hΘ₁], by rw [Env.curFrame_bindings_length_update]; exact hcur₁,
    hget₂, hrr₂, hpa₂, hpin₂, hrK₂, ?_⟩
  rw [hΘ₁] at hΑ₂
  exact hΑ₂

end BorrowCheck.LLBCA

end
