module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldLoanSpineCore250
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.DeadGoodPath256

/-!
# The endable descent at a fold field (round m348A, item "ED at fold fields" of `reports/bc3-wI-m317.md`)

At a walk violator `M` of a root named in `E` (its BC view endable), in the field of a folded value
`K` read along the pin path, the field type of `K` is dead-good in `Γ^Ω` (m256A's
`Value.deadGood_pinAlong_m256A` down to `K`, then the ADT step into the field instance at `K`'s hidden,
live existentials). If the field with `M` normed (view `∅`) re-checks against that field type, the
dead-good fact goes down the re-check (`BC.Ty.DeadGood_m256A.down`) and, read at the normed `M` (a
mutable borrow with the dead region `∅`), gives `M`'s full form `Γ^Ω ⊢ toBC w ≤ τ_p`
(`Env.normFullForm_endable_m348A`). So a NORM-ready state at such a root is always one of the
states the NORM-ready bridge (`Env.exitLiveWalk_normReady_cur_m254A`) takes.

BC helpers: a path through loans is a transparent path (`BC.Ty.LoanAtFP.gpath_m348A`), the
replaced node is read at the path of the replacement (`BC.Ty.LoanReplaceFP.loanAt_m348A`), and a
replacement by a compatible well-formed node keeps well-formedness and is compatible
(`BC.Ty.LoanReplaceFP.wf_m348A`). Proof-side.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- **A path through loans is a transparent path** (round m348A): the loan contents and the
    conditional branches are transparent steps of `Ty.GPath_m256A` (no path element). -/
theorem Ty.LoanAtFP.gpath_m348A {D : DeclCtx} {ok : Option Lifetime → Prop} :
    ∀ {τ : Ty} {P : PathElems} {u : Ty}, Ty.LoanAtFP τ P u →
      ∃ P', Ty.GPath_m256A D ok τ P' u := by
  intro τ P u h
  induction h with
  | nil => exact ⟨[], .nil⟩
  | box _ ih =>
      obtain ⟨P', h'⟩ := ih
      exact ⟨_, .box h'⟩
  | tuple hg _ ih =>
      obtain ⟨P', h'⟩ := ih
      exact ⟨_, .tuple hg h'⟩
  | cons hg _ ih =>
      obtain ⟨P', h'⟩ := ih
      exact ⟨_, .cons hg h'⟩
  | mutBorrow _ ih =>
      obtain ⟨P', h'⟩ := ih
      exact ⟨_, .mutBorrow h'⟩
  | mutLoan _ ih =>
      obtain ⟨P', h'⟩ := ih
      exact ⟨_, .mutLoan h'⟩
  | shrLoan _ ih =>
      obtain ⟨P', h'⟩ := ih
      exact ⟨_, .shrLoan h'⟩
  | ite0 _ ih =>
      obtain ⟨P', h'⟩ := ih
      exact ⟨_, .ite0 h'⟩
  | ite1 _ ih =>
      obtain ⟨P', h'⟩ := ih
      exact ⟨_, .ite1 h'⟩
  | variants hl hk _ ih =>
      obtain ⟨P', h'⟩ := ih
      exact ⟨_, .variants hl hk h'⟩

/-- **The replacing node is read at the path of the replacement** (round m348A). -/
theorem Ty.LoanReplaceFP.loanAt_m348A : ∀ {σ : Ty} {P : PathElems} {u w σ' : Ty},
    Ty.LoanReplaceFP σ P u w σ' → Ty.LoanAtFP σ' P w := by
  intro σ P u w σ' h
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | tuple hg _ ih =>
      exact .tuple (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hg).1) ih
  | cons hg _ ih =>
      exact .cons (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hg).1) ih
  | mutBorrow _ ih => exact .mutBorrow ih
  | mutLoan _ ih => exact .mutLoan ih
  | shrLoan _ ih => exact .shrLoan ih
  | ite0 _ ih => exact .ite0 ih
  | ite1 _ ih => exact .ite1 ih
  | variants hl hg _ ih =>
      exact .variants (Variants.lookup_set_self (Variants.lt_length_of_lookup hl))
        (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hg).1) ih

/-- Compatibility of two mutable-borrow types with closed regions, component-wise. -/
theorem Compat.mutBorrowV_m348A {D : DeclCtx} {α β : Option LftVar} {τ₁ τ'₁ τ₂ τ'₂ : Ty}
    (hα : LftVar.ClosedIn [] α) (hβ : LftVar.ClosedIn [] β) (h₁ : Compat D τ₁ τ'₁)
    (h₂ : Compat D τ₂ τ'₂) : Compat D (.mutBorrow α τ₁ τ₂) (.mutBorrow β τ'₁ τ'₂) := by
  rw [LftVar.eq_ofOpt_m256A hα, LftVar.eq_ofOpt_m256A hβ]
  exact .mutBorrow (α := LftVar.toFree? α) (β := LftVar.toFree? β)
    (by rw [LftVar.monadLift_eq_ofOpt]) (by rw [LftVar.monadLift_eq_ofOpt]) h₁ h₂

/-- Compatibility of a mutable loan type with a mutable loan type of a compatible content. -/
theorem Compat.mutLoanV_m348A {D : DeclCtx} {α : Option LftVar} {τ τ' : Ty}
    (hα : LftVar.ClosedIn [] α) (h : Compat D τ τ') :
    Compat D (.mutLoan α τ) (.mutLoan α τ') := by
  rw [LftVar.eq_ofOpt_m256A hα]
  refine .mutLoan (α := LftVar.toFree? α) (by rw [LftVar.monadLift_eq_ofOpt]) (h.trans ?_)
  exact .symm (.mutLoan (α := LftVar.toFree? α) (by rw [LftVar.monadLift_eq_ofOpt]) .refl)

/-- Compatibility of a shared loan type with a shared loan type of a compatible content. -/
theorem Compat.shrLoanV_m348A {D : DeclCtx} {α : Option LftVar} {τ τ' : Ty}
    (hα : LftVar.ClosedIn [] α) (h : Compat D τ τ') :
    Compat D (.shrLoan α τ) (.shrLoan α τ') := by
  rw [LftVar.eq_ofOpt_m256A hα]
  refine .shrLoan (α := LftVar.toFree? α) (by rw [LftVar.monadLift_eq_ofOpt]) (h.trans ?_)
  exact .symm (.shrLoan (α := LftVar.toFree? α) (by rw [LftVar.monadLift_eq_ofOpt]) .refl)

/-- **A replacement by a compatible well-formed node keeps well-formedness, and the result is
    compatible with the source** (round m348A). -/
theorem Ty.LoanReplaceFP.wf_m348A {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {σ : Ty} {P : PathElems} {u w σ' : Ty}, Ty.LoanReplaceFP σ P u w σ' →
      σ.WellFormed D Δ → w.WellFormed D Δ → Compat D u w →
      σ'.WellFormed D Δ ∧ Compat D σ σ' := by
  intro σ P u w σ' h
  induction h with
  | nil => exact fun _ hw hc => ⟨hw, hc⟩
  | box _ ih =>
      intro hσ hw hc
      obtain ⟨h1, h2⟩ := ih (Ty.WellFormed.box_iff.mp hσ) hw hc
      exact ⟨Ty.WellFormed.box_iff.mpr h1, .box rfl rfl h2⟩
  | @tuple τs i τ τ' u w P hg _ ih =>
      intro hσ hw hc
      have hall := Ty.WellFormed.tuple_iff.mp hσ
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hg
      obtain ⟨h1, h2⟩ := ih (hall _ (List.getElem_mem hi)) hw hc
      refine ⟨Ty.WellFormed.tuple_iff.mpr fun x hx => ?_,
        .tuple rfl rfl (by simp) fun j hj => ?_⟩
      · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
        · exact hall x hx
        · exact h1
      · by_cases hji : i = j
        · subst hji
          simpa using h2
        · rw [List.getElem_set_ne hji]
          exact .refl
  | @cons T n τs υs k υ υ' u w P hg _ ih =>
      intro hσ hw hc
      obtain ⟨hτs, ⟨T_d, hT, harity, hn, hlenf, hlayout⟩, hυs⟩ := Ty.WellFormed.cons_iff.mp hσ
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hg
      obtain ⟨h1, h2⟩ := ih (hυs _ (List.getElem_mem hk)) hw hc
      have hlen' : (υs.set k υ').length = υs.length := List.length_set ..
      have hlay' : ∀ j (hj : j < (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs).length)
          (hj' : j < (υs.set k υ').length),
          Compat D (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs)[j]
            (υs.set k υ')[j] := by
        intro j hj hj'
        by_cases hkj : k = j
        · subst hkj
          simpa using (hlayout k hj hk).trans h2
        · rw [List.getElem_set_ne hkj]
          exact hlayout j hj (by simpa using hj')
      refine ⟨Ty.WellFormed.cons_iff.mpr ⟨hτs, ⟨T_d, hT, harity, hn, by rw [hlen']; exact hlenf,
        hlay'⟩, fun x hx => ?_⟩, ?_⟩
      · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
        · exact hυs x hx
        · exact h1
      · apply Compat.trans (τ'' := .adt T
          ((List.replicate T_d.lifetimes.length (none : Option Lifetime)).map LftVar.ofOpt) τs)
        · exact .consAdtOld rfl rfl hT (by simp) rfl (fun _ _ => .refl) hn rfl hlenf.symm
            (fun j hj => (hlayout j (by omega) hj).symm) harity.symm
        · apply Compat.symm
          exact .consAdtOld rfl rfl hT (by simp) rfl (fun _ _ => .refl) hn rfl
            (by rw [hlen']; exact hlenf.symm)
            (fun j hj => (hlay' j (by rw [hlen'] at hj; omega) hj).symm) harity.symm
  | mutBorrow _ ih =>
      intro hσ hw hc
      obtain ⟨hpc, hp, hcw, hcl⟩ := Ty.WellFormed.mutBorrow_iff.mp hσ
      obtain ⟨h1, h2⟩ := ih hcw hw hc
      exact ⟨Ty.WellFormed.mutBorrow_iff.mpr ⟨hpc.trans h2, hp, h1, hcl⟩,
        Compat.mutBorrowV_m348A hcl hcl .refl h2⟩
  | mutLoan _ ih =>
      intro hσ hw hc
      obtain ⟨hτ, hcl⟩ := Ty.WellFormed.mutLoan_iff.mp hσ
      obtain ⟨h1, h2⟩ := ih hτ hw hc
      exact ⟨Ty.WellFormed.mutLoan_iff.mpr ⟨h1, hcl⟩, Compat.mutLoanV_m348A hcl h2⟩
  | shrLoan _ ih =>
      intro hσ hw hc
      obtain ⟨hτ, hcl⟩ := Ty.WellFormed.shrLoan_iff.mp hσ
      obtain ⟨h1, h2⟩ := ih hτ hw hc
      exact ⟨Ty.WellFormed.shrLoan_iff.mpr ⟨h1, hcl⟩, Compat.shrLoanV_m348A hcl h2⟩
  | @ite0 s τ₀ τ₀' τ₁ _ _ _ _ ih =>
      intro hσ hw hc
      obtain ⟨h01, h0, hw1⟩ := Ty.WellFormed.ifThenElse_iff.mp hσ
      obtain ⟨h1, h2⟩ := ih h0 hw hc
      have hX : Compat D (.ifThenElse s τ₀' τ₁) τ₀ := .ifThenElse rfl h2.symm h01.symm
      exact ⟨Ty.WellFormed.ifThenElse_iff.mpr ⟨h2.symm.trans h01, h1, hw1⟩,
        .ifThenElse rfl hX.symm (h01.symm.trans hX.symm)⟩
  | @ite1 s τ₀ τ₁ τ₁' _ _ _ _ ih =>
      intro hσ hw hc
      obtain ⟨h01, hw0, h0⟩ := Ty.WellFormed.ifThenElse_iff.mp hσ
      obtain ⟨h1, h2⟩ := ih h0 hw hc
      have hX : Compat D (.ifThenElse s τ₀ τ₁') τ₁ := .ifThenElse rfl h01 h2.symm
      exact ⟨Ty.WellFormed.ifThenElse_iff.mpr ⟨h01.trans h2, hw0, h1⟩,
        .ifThenElse rfl (h01.trans hX.symm) hX.symm⟩
  | @variants T τs V n υs k υ υ' u w P hl hg _ ih =>
      intro hσ hw hc
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hg
      obtain ⟨hargs, hwfs⟩ := Ty.WellFormed.variants_inv hσ
      obtain ⟨h1, h2⟩ := ih (hwfs n υs hl k hk) hw hc
      obtain ⟨-, ⟨T_d, hd, hlenτ, hlenV, hlens, hcomp⟩, -⟩ :=
        Ty.WellFormedL.variants_iff.mp hσ.toL
      have hτs : ∀ j (hj : j < τs.length), Ty.WellFormed D Δ τs[j] :=
        fun j hj => hargs _ (List.getElem_mem hj)
      have hnV : n < V.length := Variants.lt_length_of_lookup hl
      have hlen' : (υs.set k υ').length = υs.length := List.length_set ..
      have hlk : ∀ m μs, Variants.lookup (V.set n (some (υs.set k υ'))) m = some μs →
          Variants.lookup V m = some μs ∨ (m = n ∧ μs = υs.set k υ') := by
        intro m μs hm
        by_cases hmn : m = n
        · subst hmn
          rw [Variants.lookup_set_self hnV] at hm
          exact .inr ⟨rfl, (Option.some.inj hm).symm⟩
        · rw [Variants.lookup_set_ne hmn] at hm
          exact .inl hm
      have hlens' : ∀ m μs, Variants.lookup (V.set n (some (υs.set k υ'))) m = some μs →
          (T_d.ctor m).fields.length = μs.length := by
        intro m μs hm
        rcases hlk m μs hm with hm | ⟨rfl, rfl⟩
        · exact hlens m μs hm
        · rw [hlen']
          exact hlens _ _ hl
      have hcomp' : ∀ m μs, Variants.lookup (V.set n (some (υs.set k υ'))) m = some μs →
          ∀ j (hj : j < μs.length) (hj' : j < (T_d.ctor m).fields.length),
            Compat D (Ty.subst (T_d.substParams T_d.emptyLftArgs τs) (T_d.ctor m).fields[j])
              μs[j] := by
        intro m μs hm j hj hj'
        rcases hlk m μs hm with hm | ⟨rfl, rfl⟩
        · exact hcomp m μs hm j hj hj'
        · by_cases hkj : k = j
          · subst hkj
            simpa using (hcomp _ _ hl k hk hj').trans h2
          · rw [List.getElem_set_ne hkj]
            exact hcomp _ _ hl j (by simpa using hj) hj'
      have hwfs' : ∀ m μs, Variants.lookup (V.set n (some (υs.set k υ'))) m = some μs →
          ∀ j (hj : j < μs.length), Ty.WellFormed D Δ μs[j] := by
        intro m μs hm j hj
        rcases hlk m μs hm with hm | ⟨rfl, rfl⟩
        · exact hwfs m μs hm j hj
        · by_cases hkj : k = j
          · subst hkj
            simpa using h1
          · rw [List.getElem_set_ne hkj]
            exact hwfs _ _ hl j (by simpa using hj)
      have hlenα : T_d.emptyLftArgs.length = T_d.lifetimes.length := by
        simp [TypeDecl.emptyLftArgs]
      refine ⟨.variants rfl hτs hd hlenτ (by rw [List.length_set]; exact hlenV) rfl hlens'
        hcomp' hwfs', ?_⟩
      apply Compat.trans (τ'' := .adt T (T_d.emptyLftArgs.map LftVar.ofOpt) τs)
      · exact .variantsAdt rfl rfl hd hlenα rfl hlenτ.symm (fun _ _ => .refl) hlenV.symm rfl
          (fun m μs hm => (hlens m μs hm).symm)
          (fun m μs hm j hj hj' => (hcomp m μs hm j hj hj').symm)
      · apply Compat.symm
        exact .variantsAdt rfl rfl hd hlenα rfl hlenτ.symm (fun _ _ => .refl)
          (by rw [List.length_set]; exact hlenV.symm) rfl
          (fun m μs hm => (hlens' m μs hm).symm)
          (fun m μs hm j hj hj' => (hcomp' m μs hm j hj hj').symm)

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- **ED at a fold field: a NORM of `M` that re-checks the field gives `M`'s full form at an
    endable root** (round m348A). The root's view is endable in `Γ`, names no hidden lifetime, so it
    is endable, hence dead-good, in `Γ^Ω`; the descent along the pin path keeps it down to the
    folded value `K` (`Value.deadGood_pinAlong_m256A`), and the field instance of `K` at its hidden
    (live) existentials is a transparent step of `K`'s view. The normed field (`M`'s view `∅`) is
    well formed (`BC.Ty.LoanReplaceFP.wf_m348A`) and re-checks against that field type, so it is
    dead-good (`BC.Ty.DeadGood_m256A.down`); at the normed `M`, a mutable borrow with the dead
    region `∅` read along a transparent path, the dead clause is `Γ^Ω ⊢ toBC w ≤ τ_p`. -/
theorem Env.normFullForm_endable_m348A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwfL : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {p : Nat}
    {x : String} {root : Value} (hget : Ω.bindings[p]? = some (.named x, root))
    (hendr : root.toBC.Endable D Δ.toBC Γ) {Q : PathElems} (hpQ : root.PinAlong Q)
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)) {k : Nat} {c : Value}
    (hk : vs[k]? = some c) {P' : PathElems} {Q' : BC.PathElems} (hsQ : c.SLPathFP P' Q')
    {ℓ : LoanId} {α₀ : Lifetime} {a : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w f' : Value}
    (hrM : Read c P' (.mutBorrow ℓ α₀ a τ_p_0 τ_p w))
    (hwM : Write c P' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) f') {T_d : BC.TypeDecl}
    (hT : D.HasTypeDecl T T_d) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    {Α : BC.LftSet}
    (hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α f'.toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ w.toBC τ_p := by
  have hD : D.WellFormed := hwfL.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfr := hwfL.bindingsWf _ hmem
  have hw := (hwfr.weak hD).toBCWF
  have hdisj := hhw.2.2.1 x root hmem
  have hX : ∀ y ∈ Ω.hidden, y ∉ root.toBC.lifetimes := by
    intro y hy hyl
    have hm : y ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hy, hyl⟩
    rw [hdisj] at hm
    simp at hm
  have hendH := BC.Ty.Endable.hctx_of_not_mem hD hendr hX hw.toL hw.closed
  have hl : Ω.lookup p = some root := by simp [Env.lookup, hget]
  have hg := Value.deadGood_pinAlong_m256A hD hpQ hrK hwfr (hhw.2.2.2 _ _ hmem)
    (Env.hiddenLive_of_lookup_hctx hl Γ) (BC.Ty.Endable.deadGood_m256A hD hendH hw)
  simp only [Value.toBC, coe_list_ofOpt_m256A] at hg
  -- the field instance of `K` is a transparent step of `K`'s view
  have hQs : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
  have hwfK := Value.WellFormed.read_at_spine hrK hwfr hQs
  have hwfK₀ := hwfK
  obtain ⟨T_d', hT', -, -, -, -, -, hex, -, -, -, hvs, -⟩ := hwfK₀
  cases hT.unique hT'
  obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hk
  have hηs : ∀ g ∈ ηs.map some, ¬ BC.LftDead (Env.hctx Γ Ω) g := by
    intro g hg' hd
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hg'
    have hlive : η ∈ (Env.hctx Γ Ω).live := (Env.hctx_live_mem_iff _ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨p, Q⟩) hl hrK).hidden_subset η (by simp [Value.hidden, hη])))
    cases hd with
    | emptyDead h => cases h
    | dead h hn =>
        cases h
        exact hn hlive
  have hτk : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω)
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] :=
    hg.along (.adt hT (by simpa using (hex rfl).1) hηs (List.getElem?_eq_getElem hk') .nil)
  -- the normed field is well formed and dead-good
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC :=
    ((Values.WellFormed.get hvs k hkv).weak hD).toBCWF
  have hrep := hsQ.write_toBC hrM hwM
  have hMw : (Value.mutBorrow ℓ α₀ a τ_p_0 τ_p w).toBC.WellFormed D Δ.toBC :=
    (hsQ.read_toBC hrM).wellFormed hfwf
  simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hrep hMw
  obtain ⟨hpc, hp, hcw, hcl⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hMw
  have hcl₀ : BC.LftVar.ClosedIn [] (BC.LftVar.ofOpt (none : Option Lifetime)) := by
    simp [BC.LftVar.ofOpt, BC.LftVar.ClosedIn]
  have hNw : (BC.Ty.mutBorrow (BC.LftVar.ofOpt none) τ_p w.toBC).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hpc, hp, hcw, hcl₀⟩
  obtain ⟨hf'w, -⟩ := hrep.wf_m348A hfwf hNw (BC.Compat.mutBorrowV_m348A hcl hcl₀ .refl .refl)
  have hdg := BC.Ty.DeadGood_m256A.down hD hre hf'w hτk
  obtain ⟨P'', hP''⟩ := hrep.loanAt_m348A.gpath_m348A (D := D)
    (ok := fun g => ¬ BC.LftDead (Env.hctx Γ Ω) g)
  exact hdg.apply hP'' (.emptyDead rfl)

end BorrowCheck.LLBCA

end
