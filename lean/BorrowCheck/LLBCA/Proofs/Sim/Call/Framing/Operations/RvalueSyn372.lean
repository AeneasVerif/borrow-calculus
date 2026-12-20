module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.NfSynDepth372
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.RvalueR342

@[expose] public section

/-! # The per-depth syntactic clauses across an rvalue (round m372B)

Proof-only (`reports/bc3-wB-m372.md`, goal 3). An rvalue keeping the frames below the current one
keeps the folded values (`EvalRv.folds_mem`), hence the anchor pairs grow
(`Env.SynStep_m372B.of_outFramesAnc_m372B`); a shared reborrow enlarges the cyclic sets (a cyclic
node rewrite, `EnlargeCyclicSets.mbSynN_m372B` / `.nfSynN_m372B`) and wraps a reached value in a
hidden shared loan in any frame (the clauses shift along the inserted `.loan`, as rounds m354A /
m367B's `slInsPush`: `Env.MbSynN_m372B.envSlIns_m372B`, `Env.NfSynN_m372B.envSlIns_m372B`).
-/

namespace BorrowCheck.LLBCA

/-- **`outer_mb_syn` from an offset on across the insertion of a shared loan at any binding.** -/
theorem Env.MbSynN_m372B.envSlIns_m372B {n : Nat} {g : Lifetime → Prop} {E Ω Ω' : Env}
    {π : Path} {m : Value} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (h : Env.MbSynN_m372B n g E Ω) (hr : EnvRead Ω π m)
    (hw : EnvWrite Ω π (.shrLoan vis ℓ α m) Ω') : Env.MbSynN_m372B n g E Ω' := by
  obtain ⟨b, r₀, new, hget, hrr, hwr, rfl⟩ := EnvWrite.decompR_m360A hr hw
  have hbind := Env.bindings_update Ω π.pos new hget
  have hlt : π.pos < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro j x' r P ℓ' α₀ α' τ_p_0 τ_p w hle hb hrP
  by_cases hji : j = π.pos
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    obtain ⟨P₀, hP⟩ := Read.slExists_tuD hwr hrP
    have hPW : P ≠ π.projs := by
      rintro rfl
      have he := Read.det hrP hwr.readback
      cases he
    obtain ⟨y, hy, hyy⟩ := Read.slBack_tuD hrr hwr hrP hP hPW
    have hy' : ∃ w₀, Read r₀ P₀ (.mutBorrow ℓ' α₀ α' τ_p_0 τ_p w₀) := by
      rcases hyy with rfl | ⟨Z, hZ, hwZ⟩
      · exact ⟨w, hy⟩
      · obtain ⟨w₀, rfl⟩ := Write.mutBorrow_fwd_tuD hwZ hZ
        exact ⟨w₀, hy⟩
    obtain ⟨w₀, hy₀⟩ := hy'
    have h' := h π.pos x' r₀ P₀ ℓ' α₀ α' τ_p_0 τ_p w₀ hle hget hy₀
    refine ⟨fun hg => ?_, fun a ha hg => ?_⟩
    · rcases h'.1 hg with hns | hfc
      · exact .inl fun hs => hns (hs.slBack_tuD hrr hwr hP)
      · exact .inr (hfc.slFwd_tuD hrr hwr hP)
    · rcases h'.2 a ha hg with hns | hfc
      · exact .inl fun hs => hns (hs.slBack_tuD hrr hwr hP)
      · exact .inr (hfc.slFwd_tuD hrr hwr hP)
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact h j x' r P ℓ' α₀ α' τ_p_0 τ_p w hle hb hrP

/-- **`outer_nf_syn` from an offset on across the insertion of a shared loan at any binding.** -/
theorem Env.NfSynN_m372B.envSlIns_m372B {n : Nat} {gL gR : Lifetime → Prop} {E Ω Ω' : Env}
    {π : Path} {m : Value} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (h : Env.NfSynN_m372B n gL gR E Ω) (hr : EnvRead Ω π m)
    (hw : EnvWrite Ω π (.shrLoan vis ℓ α m) Ω') : Env.NfSynN_m372B n gL gR E Ω' := by
  obtain ⟨b, r₀, new, hget, hrr, hwr, rfl⟩ := EnvWrite.decompR_m360A hr hw
  have hbind := Env.bindings_update Ω π.pos new hget
  have hlt : π.pos < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro j x' r P α₀ hle hb hsP
  by_cases hji : j = π.pos
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rcases hsP with ⟨hl, hg⟩ | ⟨hrb, hg⟩
    · obtain ⟨P₀, hP, hl₀⟩ := Value.LandSubjectAt.slBack_tuD hrr hwr hl
      rcases h π.pos x' r₀ P₀ α₀ hle hget (.inl ⟨hl₀, hg⟩) with hns | hfc
      · exact .inl fun hs => hns (hs.slBack_tuD hrr hwr hP)
      · exact .inr (hfc.slFwd_tuD hrr hwr hP)
    · obtain ⟨n', hn', hs⟩ := hrb.split
      obtain ⟨res, ℓ', α', τ_p, τs, β₀, β, τ_f_0, τ_f, rfl, hne⟩ := hs.nil_cases
      have hne' : P ≠ π.projs := by
        rintro rfl
        cases Read.det hn' hwr.readback
      obtain ⟨P₀, hP⟩ := Read.slExists_tuD hwr hn'
      obtain ⟨nd, hn, hk⟩ := Read.slBack_tuD hrr hwr hn' hP hne'
      have hr₀ : Read r₀ P₀ (.resBorrow res ℓ' α₀ α' τ_p τs β₀ β τ_f_0 τ_f) := by
        rcases hk with rfl | ⟨Z, hZ, hwZ⟩
        · exact hn
        · obtain ⟨u, -, hu, -, -⟩ := Write.split (π₀ := Z) (π₁ := [])
            (by rw [List.append_nil]; exact hwZ)
          exact absurd (Value.resBorrow_read_nil_m402A hu) hZ
      rcases h π.pos x' r₀ P₀ α₀ hle hget
          (.inr ⟨⟨res, ℓ', α', τ_p, τs, β₀, β, τ_f_0, τ_f, hr₀, hne⟩, hg⟩) with hns | hfc
      · exact .inl fun hs => hns (hs.slBack_tuD hrr hwr hP)
      · exact .inr (hfc.slFwd_tuD hrr hwr hP)
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact h j x' r P α₀ hle hb hsP

/-- **The per-depth step across a hidden shared-loan insertion at any binding** (the hidden
    lifetimes, the anchor pairs and the frames kept). -/
theorem Env.SynStep_m372B.of_slIns_m372B {Ω Ω' : Env} {π : Path} {m : Value} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime} (hr : EnvRead Ω π m)
    (hw : EnvWrite Ω π (.shrLoan vis ℓ α m) Ω') : Env.SynStep_m372B Ω Ω' := by
  have hhid : Ω'.hidden = Ω.hidden := EnvWrite.hidden_eq hw hr (by simp only [Value.hidden])
  have hanc : Ω'.anchors.Perm Ω.anchors :=
    EnvWrite.anchors_perm_of_anchorList_eq hw hr (by simp only [Value.anchorList, Value.folds])
  have hH : ∀ x ∈ Ω.hidden, x ∈ Ω'.hidden := fun x hx => by rw [hhid]; exact hx
  have hA : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors := fun p hp => hanc.mem_iff.mpr hp
  have hoff : ∀ k, Call.Env.outOffset k Ω' = Call.Env.outOffset k Ω := fun k =>
    Call.EnvWrite.outOffset_eq hw k
  exact ⟨fun F k hK => Env.MbSynK_m372B.of_N_m372B (hK.envSlIns_m372B hr hw) (hoff _) hH hA,
    fun F k hK => Env.NfSynK_m372B.of_N_m372B (hK.envSlIns_m372B hr hw) (hoff _) hH hA⟩

/-- **The per-depth step across ReorgEnd/Rv-EnlargeCyclicSets** (cyclic nodes rewritten). -/
theorem Env.SynStep_m372B.of_enlarge_m372B {G : BC.LftCtx} {Ω Ω' : Env}
    (hen : EnlargeCyclicSets G Ω Ω') : Env.SynStep_m372B Ω Ω' := by
  have hcs := EnlargeCyclicSets.cyclicSetsEq hen
  have hH : ∀ x ∈ Ω.hidden, x ∈ Ω'.hidden := fun x hx => by rw [hcs.hidden]; exact hx
  have hA : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors :=
    Call.Env.anchors_mem_of_folds fun f hf => by rw [hcs.folds]; exact hf
  have hoff : ∀ k, Call.Env.outOffset k Ω' = Call.Env.outOffset k Ω := fun k =>
    Call.Env.outOffset_of_frames k (EnlargeCyclicSets.frames_eq_m167B hen)
  exact ⟨fun F k hK => Env.MbSynK_m372B.of_N_m372B (EnlargeCyclicSets.mbSynN_m372B hen hK)
      (hoff _) hH hA,
    fun F k hK => Env.NfSynK_m372B.of_N_m372B (EnlargeCyclicSets.nfSynN_m372B hen hK)
      (hoff _) hH hA⟩

namespace Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **The per-depth step of an rvalue keeping the frames below the current one.** -/
theorem EvalRv.synStep_of_outFrames_m372B {Γ : BC.LftCtx} {Ω Ω' : Env} {rv : BC.Rvalue}
    {v : Value} (hw : Env.WellFormed D Δ Γ Ω) (hc : Ω.ClosedCycles) (h : EvalRv D Δ Γ Ω rv v Ω')
    (hout : Ω'.outFrames = Ω.outFrames) : Env.SynStep_m372B Ω (Env.consAnon v Ω') :=
  Env.SynStep_m372B.of_outFramesAnc_m372B ((Env.outFrames_consAnonList [v] Ω').trans hout)
    (Env.anchors_mem_of_folds (EvalRv.folds_mem hw hc h))

/-- **The per-depth step of a shared borrow**: the fresh loan is written in the current frame; a
    reborrow enlarges the cyclic sets and wraps the reached value in a hidden shared loan, in any
    frame. -/
theorem EvalRv.synStep_shrBorrow_m372B {Γ : BC.LftCtx} {Ω Ω' : Env} {p : BC.Place} {v : Value}
    (hw : Env.WellFormed D Δ Γ Ω) (hc : Ω.ClosedCycles) (h : EvalRv D Δ Γ Ω (.shrBorrow p) v Ω') :
    Env.SynStep_m372B Ω (Env.consAnon v Ω') := by
  have hfin : ∀ {E : Env} {u : Value}, u.folds = [] → Env.SynStep_m372B E (Env.consAnon u E) := by
    intro E u hu
    exact Env.SynStep_m372B.of_outFramesAnc_m372B (Env.outFrames_consAnonList [u] E)
      (Env.anchors_mem_of_folds fun f hf => by
        simp only [Env.folds_consAnon, hu, List.nil_append]
        exact hf)
  cases h with
  | shrBorrowFresh he hp hl hge hsub hav hf hwrite hv =>
      exact EvalRv.synStep_of_outFrames_m372B hw hc
        (.shrBorrowFresh he hp hl hge hsub hav hf hwrite hv)
        (write_outFrames_current (noShrDeref_place_current hw hc hp) hwrite)
  | shrBorrowBorrow he hen hp hl hβ hge hpe hss hal hf hwrite hv =>
      subst hv
      have hra := hpe.read_at_output (envRead_enterSharedLoan hl)
      exact ((Env.SynStep_m372B.of_enlarge_m372B hen).trans
        (Env.SynStep_m372B.of_slIns_m372B hra hwrite)).trans (hfin rfl)
  | shrBorrowLoan he hen hp hβ hge hpe hss hal hf hwrite hv =>
      subst hv
      have hc₁ := (Env.ClosedCycles.enlargeCyclicSets hen ⟨hw.weak, hc⟩).2
      have hra := hpe.read_at_output (envRead_enterSharedLoan (place_noShrDeref_envRead hc₁ hp))
      exact ((Env.SynStep_m372B.of_enlarge_m372B hen).trans
        (Env.SynStep_m372B.of_slIns_m372B hra hwrite)).trans (hfin rfl)
  | op he | resBorrow he | mutBorrow he | boolNot he | binOpArith he | binOpCmp he
  | binOpBoolCmp he | intNot he | intNeg he | binOpBit he | binOpBoolBit he | binOpShift he
  | intCast he | boolCast he | new he | fnPtr he => cases he

end Call

end BorrowCheck.LLBCA

end
