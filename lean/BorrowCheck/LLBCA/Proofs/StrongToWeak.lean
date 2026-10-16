module

public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Typing.LatestFuture
public import BorrowCheck.BC.Proofs.HR.WellFormedV

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem strong_sequence_weak {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {τ : BC.Value} {ts : List BC.Value}
    (hD : D.WellFormed) (hs : subtypeSequence D Δ Γ Α τ ts)
    (hw : τ.WellFormed D Δ.toBC) (hts : ∀ t ∈ ts, t.WellFormed D Δ.toBC) :
    ∀ t ∈ ts, t.WellFormed D Δ.toBC ∧ BC.Compat D τ t := by
  induction ts generalizing τ with
  | nil => simp
  | cons t ts ih =>
      have ht := hts t List.mem_cons_self
      have hc := hs.1.toCompatRec hD hw.toL
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨ht, hc⟩
      · obtain ⟨hu, hcu⟩ := ih hs.2 ht (fun x hx => hts x (List.mem_cons_of_mem _ hx)) u hu
        exact ⟨hu, hc.trans hcu⟩

mutual

theorem Value.WellFormed.weak {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead) (hD : D.WellFormed) :
    v.WeakWellFormed D Δ := by
  cases v with
  | lit q lv => trivial
  | ifThenElse s b v τ_i_0 τ =>
      exact ⟨h.1.weak hD, h.2.1, h.2.2.1, h.2.2.2.1.toCompatRec hD h.2.2.2.2.toL, h.2.2.2.2⟩
  | var a v =>
      obtain ⟨τ, hl, hv, ht, hf, hw, hforget⟩ := h
      exact ⟨τ, hl, hw, BC.Subtype.toCompatRec hD ht hv.toBC, hv.weak hD⟩
  | tuple vs => exact Values.WellFormed.weak (vs := vs) h hD
  | mutLoan vis ℓ α₀ α tf ts =>
      exact ⟨h.2.2.2.1, strong_sequence_weak hD h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩
  | mutBorrow ℓ α₀ α tp₀ tp v =>
      /- Not provable from the current invariants: the strong invariant
         (`LLBCA/WellFormed.lean`) does not record that the pinned initial view
         is well formed (closed), while the weak one (`LLBCA/WeakWellFormed.lean`)
         requires `BC.Value.WellFormed` of it. Subtyping does not preserve
         closedness (`Lft-Dead-Le` relates a dead free lifetime to a dangling
         bound one), so the closedness of the pin cannot be recovered from
         `BC.Subtype … τ_cur τ_pin`. RULE-CHANGE REQUEST R-B1 (reports/par-B-journal.md): record the
         well-formedness of the pin in the strong invariant, or adopt R-B2. -/
      sorry
  | deadMutBorrow α τ_p_0 tp τ_c_0 tc =>
      /- Not provable from the current invariants: the strong invariant
         (`LLBCA/WellFormed.lean`) does not record that the pinned initial view
         is well formed (closed), while the weak one (`LLBCA/WeakWellFormed.lean`)
         requires `BC.Value.WellFormed` of it. Subtyping does not preserve
         closedness (`Lft-Dead-Le` relates a dead free lifetime to a dangling
         bound one), so the closedness of the pin cannot be recovered from
         `BC.Subtype … τ_cur τ_pin`. RULE-CHANGE REQUEST R-B1 (reports/par-B-journal.md): record the
         well-formedness of the pin in the strong invariant, or adopt R-B2. -/
      sorry
  | cyclicMutLoan vis ℓ Α_c α tf ts =>
      exact ⟨h.2.2.2.1, strong_sequence_weak hD h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 tp τ_c_0 tc v =>
      /- Not provable from the current invariants: the strong invariant
         (`LLBCA/WellFormed.lean`) does not record that the pinned initial view
         is well formed (closed), while the weak one (`LLBCA/WeakWellFormed.lean`)
         requires `BC.Value.WellFormed` of it. Subtyping does not preserve
         closedness (`Lft-Dead-Le` relates a dead free lifetime to a dangling
         bound one), so the closedness of the pin cannot be recovered from
         `BC.Subtype … τ_cur τ_pin`. RULE-CHANGE REQUEST R-B1 (reports/par-B-journal.md): record the
         well-formedness of the pin in the strong invariant, or adopt R-B2. -/
      sorry
  | virtualMutLoan α₀ α v tf ts =>
      exact ⟨h.1.weak hD, BC.Subtype.toCompatRec hD h.2.2.1 h.1.toBC,
        h.2.2.2.2.2.1, strong_sequence_weak hD h.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2⟩
  | fakeMutLoan α v => exact Value.WellFormed.weak (v := v) h hD
  | fnPtr f τs τ_fn τ_fn_0 =>
      obtain ⟨f_d, hf, hlτ, n, C₀, τs_fn, τ', -, ⟨βs, κs, -, hlκ, hsub, -⟩, hwfτ_fn, hwfτ,
        -, -, -, -, -, -, hpin, hw₀, -⟩ := h
      have hc₀ := hpin.toCompatRec hD hw₀.toL
      exact ⟨hwfτ, hwfτ_fn, f_d, hf,
        ⟨βs, κs, hlκ, (hsub.toCompatRec_target hD hw₀.toL).trans hc₀⟩,
        hlτ, hc₀, hw₀⟩
  | shrLoan vis ℓ α v => exact h.2.weak hD
  | shrBorrow ℓ α₀ τ₀ α τ =>
      exact ⟨h.2.1.toCompatRec hD h.2.2.1.toL, h.2.2.1, h.2.2.2⟩
  | deadShrBorrow α τ₀ τ => exact ⟨h.2.1, h.2.2.1.toCompatRec hD h.2.2.2.toL, h.2.2.2⟩
  | resLoan =>
      obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hh, hvis, hp, hf, hts⟩ := h
      exact ⟨hc.weak hD, hcp, hpf, hp, hf, strong_sequence_weak hD hs hf hts⟩
  | resBorrow =>
      /- Not provable from the current invariants: the strong invariant
         (`LLBCA/WellFormed.lean`) does not record that the pinned initial view
         is well formed (closed), while the weak one (`LLBCA/WeakWellFormed.lean`)
         requires `BC.Value.WellFormed` of it. Subtyping does not preserve
         closedness (`Lft-Dead-Le` relates a dead free lifetime to a dangling
         bound one), so the closedness of the pin cannot be recovered from
         `BC.Subtype … τ_cur τ_pin`. RULE-CHANGE REQUEST R-B1 (reports/par-B-journal.md): record the
         well-formedness of the pin in the strong invariant, or adopt R-B2. -/
      sorry
  | activatedResLoan =>
      exact ⟨h.2.1, h.2.2.1.weak hD, BC.Subtype.toCompatRec hD h.2.2.2 h.2.2.1.toBC⟩
  | activatedResBorrow =>
      exact ⟨h.1, h.2.1.weak hD, BC.Subtype.toCompatRec hD h.2.2 h.2.1.toBC⟩
  | cyclicResLoan =>
      exact ⟨h.2.2.2.1.weak hD, h.2.2.2.2.2.1,
        strong_sequence_weak hD h.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2⟩
  | cyclicResBorrow =>
      /- Not provable from the current invariants: the strong invariant
         (`LLBCA/WellFormed.lean`) does not record that the pinned initial view
         is well formed (closed), while the weak one (`LLBCA/WeakWellFormed.lean`)
         requires `BC.Value.WellFormed` of it. Subtyping does not preserve
         closedness (`Lft-Dead-Le` relates a dead free lifetime to a dangling
         bound one), so the closedness of the pin cannot be recovered from
         `BC.Subtype … τ_cur τ_pin`. RULE-CHANGE REQUEST R-B1 (reports/par-B-journal.md): record the
         well-formedness of the pin in the strong invariant, or adopt R-B2. -/
      sorry
  | box v => exact Value.WellFormed.weak (v := v) h hD
  | adt T n cons αs ts vs =>
      obtain ⟨⟨Td, hd, hshape, hα, ht, hn, hf⟩, hvs, hh⟩ := h
      refine ⟨⟨Td, hd, hshape, hα, ht, hn, ?_⟩, hvs.weak hD, hh⟩
      dsimp only
      intro fields he
      have hfields := hf fields he
      exact ⟨hfields.1, hfields.2.1⟩
  | bot ov τ =>
      cases ov with
      | none => exact h
      | some v => exact ⟨h.2.1, h.2.2.1.weak hD, h.2.2.2⟩
termination_by sizeOf v

theorem Values.WellFormed.weak {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : Values.WellFormed D Δ Γ Α vs allowDead) (hD : D.WellFormed) :
    Values.WeakWellFormed D Δ vs := by
  cases vs with
  | nil => trivial
  | cons v vs => exact ⟨h.1.weak hD, h.2.weak hD⟩
termination_by sizeOf vs

end

/-- Strong environment well-formedness supplies all weak cross-value links,
    including compatibility for each pair of actual reserved reads. -/
theorem Env.WellFormed.weak {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {allowDead : Bool} (h : Ω.WellFormed D Δ Γ allowDead) :
    Ω.WeakWellFormed D Δ Γ := by
  have hbindings : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ :=
    fun p hp => (h.bindingsWf p hp).weak h.declsWf
  refine ⟨h.declsWf, h.tyVarsWf, hbindings, h.loanUnique, h.borrowUnique,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intros; rename_i hl
    obtain ⟨π_b, β₀, β, p₀, p, c, hb, hrel⟩ := h.mlToMb hl
    exact ⟨π_b, β₀, β, p₀, p, c, hb,
      (hrel.2.toCompatRec h.declsWf ((hb.weak_value hbindings).2.2.1).toL).symm⟩
  · intros; rename_i hb
    obtain ⟨π_l, vis, α₀, α, f, ts, hl, hrel⟩ := h.mbToMl hb
    exact ⟨π_l, vis, α₀, α, f, ts, hl,
      (hrel.2.toCompatRec h.declsWf ((hb.weak_value hbindings).2.2.1).toL).symm⟩
  · intros; rename_i hl
    obtain ⟨π_b, β, p₀, p, c₀, c, vc, hb, ht⟩ := h.cmlToCmb hl
    exact ⟨π_b, β, p₀, p, c₀, c, vc, hb,
      BC.Subtype.toCompatRec h.declsWf ht (hb.weak_value hbindings).2.2.1.toBC⟩
  · intros; rename_i hb
    obtain ⟨π_l, vis, α, f, ts, hl, ht⟩ := h.cmbToCml hb
    exact ⟨π_l, vis, α, f, ts, hl,
      BC.Subtype.toCompatRec h.declsWf ht (hb.weak_value hbindings).2.2.1.toBC⟩
  · intros; rename_i hl hb
    obtain ⟨π_b, res_b, α, β, p, f₀, f, ts, hb₀, hp, hf⟩ := h.rlToRb hl
    have hpath := h.borrowUnique hb hb₀ rfl rfl
    rw [hpath] at hb₀
    have he := hb.det hb₀
    cases he
    exact (hf.toCompatRec h.declsWf ((hb.weak_value hbindings).2.2.1).toL).symm
  · intros; rename_i hl hb
    obtain ⟨π_b, β, f₀, f, p, ts, hb₀, ht, hf⟩ := h.crlToCrb hl
    have hpath := h.borrowUnique hb hb₀ rfl rfl
    rw [hpath] at hb₀
    have he := hb.det hb₀
    cases he
    exact (hf.toCompatRec h.declsWf ((hb.weak_value hbindings).2.1).toL).symm

/-- The BC image of a well-formed LLBCα value with valid lifetimes is well
    formed outside its layout annotations (`BC.Value.WellFormedV`). Full local
    closedness may fail: layout annotations are only constrained up to
    compatibility. -/
theorem Value.WellFormed.toBC_V {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {v : Value} (hD : D.WellFormed)
    (hw : v.WellFormed D Δ Γ Α allow) (hv : Value.AllValidLifetimes Γ' v) :
    BC.Value.WellFormedV D Δ.toBC v.toBC :=
  ⟨(toBC_allLive (hw.weak hD) hv rfl).toLCv, hw.toBC⟩

/-- The BC image of a well-formed value with valid lifetimes is closed outside
    its layout annotations. -/
theorem Value.toBC_LCv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {v : Value} (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead) (hal : v.AllValidLifetimes Γ') :
    v.toBC.LCv [] :=
  (toBC_allLive (hwf.weak hD) hal rfl).toLCv

/-- An LLBCα lifetime, coerced to a BC lifetime variable, is locally closed. -/
theorem lftVar_LC_coe (a : Option Lifetime) (A : List Nat) :
    BC.LftVar.ClosedIn A (a : Option BC.LftVar) := by
  cases a with
  | none => trivial
  | some _ => trivial

private theorem lcvOf {Γ : BC.LftCtx} {τ : BC.Value} (h : BC.Value.AllValidLifetimes Γ τ) :
    τ.LCv [] :=
  BC.Value.AllValidLifetimes.toLCv τ h

/-- The BC view of a value that is well formed for BC and has valid lifetimes is
    closed outside its layout annotations. -/
theorem Value.BCWellFormed.toBC_LCv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v : Value} (hwf : v.BCWellFormed D Δ) (hal : Value.AllValidLifetimes Γ v) :
    v.toBC.LCv [] := by
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      cases v with
      | lit q lv =>
          cases q with
          | none => simp only [Value.toBC]; lcv_close
          | some tag =>
              obtain ⟨s, vis⟩ := tag
              cases vis with
              | false => simp only [Value.toBC]; lcv_close
              | true => simp only [Value.toBC]; lcv_close
      | ifThenElse s b v τ_i_0 τ =>
          have hv := ih (sizeOf v) (by simp at hsize; omega) hwf.1 hal.1 rfl
          cases b with
          | false =>
              simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Value.LCv]
              exact ⟨lcvOf hal.2.2, hv⟩
          | true =>
              simp only [Value.toBC, ↓reduceIte, BC.Value.LCv]
              exact ⟨hv, lcvOf hal.2.2⟩
      | var name inner => simp only [Value.toBC]; lcv_close
      | fnPtr f τs τ_fn τ_fn_0 =>
          simp only [Value.toBC]
          exact lcvOf hal.2.1
      | tuple vs =>
          simp only [Value.toBC, BC.Value.LCv, BC.Values.LCv_iff, List.mem_map]
          rintro _ ⟨w, hw, rfl⟩
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
          exact ih (sizeOf vs[i]) (by
            have hlt := Value.getElem_size_lt vs i hi
            omega) (Values.BCWellFormed.get hwf i hi) (Values.AllValidLifetimes.get hal i hi) rfl
      | mutLoan vis ℓ α₀ α τ_f τs =>
          cases vis with
          | false => simp only [Value.toBC]; exact latestFuture_LCv hal.2.2.1 hal.2.2.2
          | true =>
              simp only [Value.toBC, BC.Value.LCv]
              exact ⟨BC.LftVar.LC_ofOpt [] (some α), latestFuture_LCv hal.2.2.1 hal.2.2.2⟩
      | mutBorrow ℓ α₀ α τ_p_0 τ_p inner =>
          have hv := ih (sizeOf inner) (by
            simp only [Value.mutBorrow.sizeOf_spec] at hsize
            omega) hwf.2.2 hal.2.2.2.2 rfl
          simp only [Value.toBC, BC.Value.LCv]
          exact ⟨lftVar_LC_coe _ [], lcvOf hal.2.2.2.1, hv⟩
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
          simp only [Value.toBC, BC.Value.LCv]
          exact ⟨lftVar_LC_coe _ [], lcvOf hal.2.2.1, lcvOf hal.2.2.2.2⟩
      | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
          cases vis with
          | false => simp only [Value.toBC]; exact latestFuture_LCv hal.2.2.1 hal.2.2.2
          | true =>
              simp only [Value.toBC, BC.Value.LCv]
              exact ⟨lftVar_LC_coe _ [], latestFuture_LCv hal.2.2.1 hal.2.2.2⟩
      | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c inner =>
          simp only [Value.toBC, BC.Value.LCv]
          exact ⟨lftVar_LC_coe _ [], lcvOf hal.2.2.2.1, lcvOf hal.2.2.2.2.2.1⟩
      | virtualMutLoan α₀ α inner τ_f τs =>
          simp only [Value.toBC, BC.Value.LCv]
          exact ⟨lftVar_LC_coe (some α) [], latestFuture_LCv hal.2.2.2.1 hal.2.2.2.2⟩
      | fakeMutLoan α inner =>
          have hv := ih (v := inner) (sizeOf inner) (by
            simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
            omega) hwf hal.2 rfl
          simp only [Value.toBC, BC.Value.LCv]
          exact ⟨lftVar_LC_coe _ [], hv⟩
      | shrLoan vis ℓ α inner =>
          have hv := ih (v := inner) (sizeOf inner) (by
            simp only [Value.shrLoan.sizeOf_spec] at hsize
            omega) hwf hal.2 rfl
          cases vis with
          | false => simp only [Value.toBC]; exact hv
          | true =>
              simp only [Value.toBC, BC.Value.LCv]
              exact ⟨lftVar_LC_coe _ [], hv⟩
      | shrBorrow ℓ α₀ τ₀ α τ =>
          simp only [Value.toBC, BC.Value.LCv]
          exact ⟨lftVar_LC_coe _ [], lcvOf hal.2.2.2⟩
      | resLoan res ℓ α₀ α τ_p inner vis β₀ β τ_f τs =>
          cases res with
          | false =>
              cases vis with
              | false => simp only [Value.toBC]; exact latestFuture_LCv hal.2.2.2.2.2.2.1 hal.2.2.2.2.2.2.2
              | true =>
                  simp only [Value.toBC, BC.Value.LCv]
                  exact ⟨lftVar_LC_coe _ [], latestFuture_LCv hal.2.2.2.2.2.2.1 hal.2.2.2.2.2.2.2⟩
          | true =>
              have hcurrent := ih (sizeOf inner) (by
                simp only [Value.resLoan.sizeOf_spec] at hsize
                omega) hwf.2.1 hal.2.2.2.2.1 rfl
              simp only [Value.toBC, BC.Value.LCv]
              exact ⟨lftVar_LC_coe _ [], lcvOf hal.2.2.2.2.2.1, hcurrent, lftVar_LC_coe _ [],
                latestFuture_LCv hal.2.2.2.2.2.2.1 hal.2.2.2.2.2.2.2⟩
      | resBorrow res_b ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
          cases res_b with
          | false =>
              simp only [Value.toBC, BC.Value.LCv]
              exact ⟨lftVar_LC_coe _ [], lcvOf hal.2.2.2.2.2.2.1,
                latestFuture_LCv hal.2.2.2.2.1 hal.2.2.2.2.2.2.2⟩
          | true =>
              simp only [Value.toBC, BC.Value.LCv]
              exact ⟨lftVar_LC_coe (some α) [], latestFuture_LCv hal.2.2.2.2.1 hal.2.2.2.2.2.2.2,
                lftVar_LC_coe _ [], lcvOf hal.2.2.2.2.2.2.1⟩
      | activatedResLoan α τ_p τ_c β τ_f v_l =>
          simp only [Value.toBC, BC.Value.LCv]
          exact ⟨lftVar_LC_coe _ [], lcvOf hal.2.2.2.1, lcvOf hal.2.2.2.2.1, lftVar_LC_coe _ [],
            lcvOf hal.2.2.2.2.2⟩
      | activatedResBorrow α τ_p β τ_f v_b =>
          simp only [Value.toBC, BC.Value.LCv]
          exact ⟨lftVar_LC_coe _ [], lcvOf hal.2.2.2.1, lftVar_LC_coe _ [], lcvOf hal.2.2.2.2⟩
      | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
          cases vis with
          | false => simp only [Value.toBC]; exact latestFuture_LCv hal.2.2.2.2.1 hal.2.2.2.2.2
          | true =>
              simp only [Value.toBC, BC.Value.LCv]
              exact ⟨lftVar_LC_coe (some β) [], latestFuture_LCv hal.2.2.2.2.1 hal.2.2.2.2.2⟩
      | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
          simp only [Value.toBC, BC.Value.LCv]
          exact ⟨lftVar_LC_coe _ [], lcvOf hal.2.2.2.2.1, latestFuture_LCv hal.2.2.2.2.2.1
            hal.2.2.2.2.2.2⟩
      | deadShrBorrow α τ₀ τ =>
          simp only [Value.toBC, BC.Value.LCv]
          exact ⟨lftVar_LC_coe _ [], lcvOf hal.2.2⟩
      | box inner =>
          have hv := ih (v := inner) (sizeOf inner) (by
            simp only [Value.box.sizeOf_spec] at hsize
            omega) hwf hal rfl
          simp only [Value.toBC]; lcv_close
      | adt T index cons αs τs vs =>
          cases cons with
          | false =>
              cases αs with
              | none =>
                  obtain ⟨T_d, hd, hshape, _⟩ := hwf.1
                  simp at hshape
              | some αs =>
                  simp only [Value.toBC, BC.Value.LCv, BC.Values.LCv_iff]
                  refine ⟨fun α hα => ?_, fun τ hτ => (hal.2.1 τ hτ).toLCv⟩
                  simp only [List.bind_eq_flatMap, List.mem_flatMap, List.pure_def,
                    List.mem_singleton] at hα
                  obtain ⟨a, -, rfl⟩ := hα
                  cases a with
                  | none => trivial
                  | some a => trivial
          | true =>
              have hvs : Values.AllValidLifetimes Γ vs := by
                cases αs with
                | none => exact hal
                | some αs => exact hal.2.2
              simp only [Value.toBC, BC.Value.LCv, BC.Values.LCv_iff, List.mem_map]
              rintro _ ⟨w, hw, rfl⟩
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
              exact ih (sizeOf vs[i]) (by
                have hlt := Values.getElem_sizeOf_lt vs i hi
                simp only [Value.adt.sizeOf_spec] at hsize
                omega) (Values.BCWellFormed.get hwf.2.2 i hi)
                (Values.AllValidLifetimes.get hvs i hi) rfl
      | bot inner τ => simp only [Value.toBC]; lcv_close

end BorrowCheck.LLBCA

end
