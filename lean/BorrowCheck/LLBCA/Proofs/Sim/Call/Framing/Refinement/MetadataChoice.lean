module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.CleanupFraming

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- A visible BC type of a value whose BC view has live lifetimes may be kept by the ending. -/
private theorem bc_refl_of_sub {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ' Ξ : BC.LftCtx}
    {τ : BC.Value} {L : Finset Lifetime} (hD : D.WellFormed)
    (hlive : ∀ a ∈ L, BC.LftLive Ξ a) (hsub : τ.lifetimes ⊆ L)
    (hv : τ.AllValidLifetimes Γ') (hw : τ.WellFormed D Δ) : BC.Value.EndLifetimes D Ξ τ τ :=
  bc_ending_refl_of_valid τ (hv.mono_on (fun a ha _ => hlive a (hsub ha))) hw

/-- The futures of a loan may be ended keeping the latest one, which BC sees. -/
private theorem latestFuture_keep {D : BC.DeclCtx} {Ξ : BC.LftCtx} :
    ∀ (τs τs' : List BC.Value) (τ_f τ'_f : BC.Value),
      BC.Value.EndLifetimes D Ξ τ_f τ'_f → τs.length = τs'.length →
      (∀ i (hi : i < τs.length) (hi' : i < τs'.length),
        BC.Value.EndLifetimes D Ξ τs[i] τs'[i]) →
      BC.Value.EndLifetimes D Ξ (latestFuture τ_f τs) (latestFuture τ_f τs) →
      ∃ τ''_f τs'', BC.Value.EndLifetimes D Ξ τ_f τ''_f ∧
        ∃ hlen : τs.length = τs''.length,
          (∀ i (hi : i < τs.length), BC.Value.EndLifetimes D Ξ τs[i] (τs''[i]'(hlen ▸ hi))) ∧
          latestFuture τ''_f τs'' = latestFuture τ_f τs
  | [], τs', τ_f, _, _, hlen, _, hlast => by
      cases τs' with
      | nil => exact ⟨τ_f, [], hlast, rfl, fun i hi => absurd hi (by simp), rfl⟩
      | cons _ _ => simp at hlen
  | τ :: τs, τs', τ_f, τ'_f, hf, hlen, hs, hlast => by
      cases τs' with
      | nil => simp at hlen
      | cons τ' τs' =>
          have hlen' : τs.length = τs'.length := by simpa using hlen
          obtain ⟨τ'', τs'', h₀, hlen'', hs'', heq⟩ :=
            latestFuture_keep τs τs' τ τ' (hs 0 (by simp) (by simp)) hlen'
              (fun i hi hi' => by
                have h' := hs (i + 1) (by simpa using hi) (by simpa using hi')
                simpa only [List.getElem_cons_succ] using h')
              (by simpa [latestFuture] using hlast)
          refine ⟨τ'_f, τ'' :: τs'', hf, by simp [hlen''], ?_, by simpa [latestFuture] using heq⟩
          intro i hi
          cases i with
          | zero => simpa using h₀
          | succ i => simpa using hs'' i (by simpa using hi)

/-- Choose an ending result per element of a list. -/
private theorem choose_list {vs : List Value} {P : Value → Value → Prop}
    (h : ∀ i (hi : i < vs.length), ∃ w, P vs[i] w) :
    ∃ ws : List Value, ∃ hlen : vs.length = ws.length,
      ∀ i (hi : i < vs.length), P vs[i] (ws[i]'(hlen ▸ hi)) := by
  induction vs with
  | nil => exact ⟨[], rfl, fun i hi => absurd hi (by simp)⟩
  | cons v vs ih =>
      obtain ⟨w, hw⟩ := h 0 (by simp)
      obtain ⟨ws, hlen, hws⟩ := ih (fun i hi => by
        have h' := h (i + 1) (by simpa using hi)
        simpa only [List.getElem_cons_succ] using h')
      refine ⟨w :: ws, by simp [hlen], fun i hi => ?_⟩
      cases i with
      | zero => simpa using hw
      | succ i => simpa using hws i (by simpa using hi)

private theorem map_toBC_eq {vs ws : List Value} (hlen : vs.length = ws.length)
    (h : ∀ i (hi : i < vs.length), (ws[i]'(hlen ▸ hi)).toBC = vs[i].toBC) :
    ws.map Value.toBC = vs.map Value.toBC :=
  List.ext_getElem (by simp [hlen]) (fun i hi _ => by simpa using h i (by simpa [hlen] using hi))

private theorem mem_lifetimes_foldl {vs : List Value} {i : Nat} (hi : i < vs.length) :
    vs[i].toBC.lifetimes ⊆ (vs.map Value.toBC).foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ :=
  fun _ hx => BC.Values.mem_foldl_lifetimes_iff.mpr
    (Or.inr ⟨vs[i].toBC, List.mem_map.mpr ⟨vs[i], List.getElem_mem hi, rfl⟩, hx⟩)

private theorem mem_lifetimes_foldlτ {τs : List BC.Value} {τ : BC.Value} (hτ : τ ∈ τs) :
    τ.lifetimes ⊆ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ :=
  fun _ hx => BC.Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨τ, hτ, hx⟩)

/-- **A legal ending keeping the BC view** of a value whose BC view has live lifetimes: the
    BC types and lifetimes that BC sees are kept (identity ending, valid since their lifetimes
    are live), everything BC does not see is ended as in a given ending. -/
theorem runtime_ending_keep_view {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : LftCtx}
    {Γ' : BC.LftCtx} (hD : D.WellFormed) {v w : Value} (he : Value.EndLifetimes D Ξ v w) :
    v.AllValidLifetimes Γ' → v.WeakWellFormed D Δ →
      (∀ a ∈ v.toBC.lifetimes, BC.LftLive Ξ.toLftCtx a) →
      ∃ w', Value.EndLifetimes D Ξ v w' ∧ w'.toBC = v.toBC := by
  induction he with
  | lit hs ht => intro _ _ _; subst_vars; exact ⟨_, .lit rfl rfl, rfl⟩
  | var hs ht hc _ => intro _ _ _; subst_vars; exact ⟨_, .var rfl rfl hc, by simp [Value.toBC]⟩
  | @mutLoan _ _ vis ℓ α₀ α τ_f τ'_f τs τs' hs ht hf hlen hc =>
      intro h hw hlive
      subst_vars
      obtain ⟨τ''_f, τs'', hf'', hlen'', hc'', heq⟩ := latestFuture_keep τs τs' τ_f τ'_f hf hlen
        (fun i hi _ => hc i hi)
        (bc_refl_of_sub hD hlive (by cases vis with
            | true => intro a ha; simp [Value.toBC, BC.Value.lifetimes, ha]
            | false => intro a ha; simpa [Value.toBC] using ha)
          (BC.Value.AllValidLifetimes.latestFuture h.2.2.1 h.2.2.2)
          (BC.Value.WellFormed.latestFuture hw.1 (fun τ hτ => (hw.2 τ hτ).1)))
      refine ⟨_, .mutLoan rfl rfl hf'' hlen'' hc'', ?_⟩
      cases vis with
      | true => simp [Value.toBC, heq]
      | false => simp [Value.toBC, heq]
  | @cyclicMutLoan _ _ vis ℓ Α_c α τ_f τ'_f τs τs' hs ht hf hlen hc =>
      intro h hw hlive
      subst_vars
      obtain ⟨τ''_f, τs'', hf'', hlen'', hc'', heq⟩ := latestFuture_keep τs τs' τ_f τ'_f hf hlen
        (fun i hi _ => hc i hi)
        (bc_refl_of_sub hD hlive (by cases vis with
            | true => intro a ha; simp [Value.toBC, BC.Value.lifetimes, ha]
            | false => intro a ha; simpa [Value.toBC] using ha)
          (BC.Value.AllValidLifetimes.latestFuture h.2.2.1 h.2.2.2)
          (BC.Value.WellFormed.latestFuture hw.1 (fun τ hτ => (hw.2 τ hτ).1)))
      refine ⟨_, .cyclicMutLoan rfl rfl hf'' hlen'' hc'', ?_⟩
      cases vis with
      | true => simp [Value.toBC, heq]
      | false => simp [Value.toBC, heq]
  | fakeMutLoan hs ht _ ih =>
      intro h hw hlive
      subst_vars
      obtain ⟨w', hw', heq⟩ := ih h.2 hw (fun a ha => hlive a (by
        simp [Value.toBC, BC.Value.lifetimes, ha]))
      exact ⟨_, .fakeMutLoan rfl rfl hw', by simp [Value.toBC, heq]⟩
  | @shrLoan _ _ _ _ vis ℓ α hs ht _ ih =>
      intro h hw hlive
      subst_vars
      cases vis with
      | true =>
          obtain ⟨w', hw', heq⟩ := ih h.2 hw (fun a ha => hlive a (by
            simp [Value.toBC, BC.Value.lifetimes, ha]))
          exact ⟨_, .shrLoan rfl rfl hw', by simp [Value.toBC, heq]⟩
      | false =>
          obtain ⟨w', hw', heq⟩ := ih h.2 hw (fun a ha => hlive a (by simpa [Value.toBC] using ha))
          exact ⟨_, .shrLoan rfl rfl hw', by simp [Value.toBC, heq]⟩
  | @shrBorrow _ _ ℓ α₀ α τ₀ τ'₀ τ τ' hs ht h₀ hτ =>
      intro h hw hlive
      subst_vars
      exact ⟨_, .shrBorrow rfl rfl h₀ (bc_refl_of_sub hD hlive
        (by intro a ha; simp [Value.toBC, BC.Value.lifetimes, ha]) h.2.2.2 hw.2.2),
        by simp [Value.toBC]⟩
  | @deadShrBorrow _ _ α τ₀ τ'₀ τ τ' hs ht h₀ hτ =>
      intro h hw hlive
      subst_vars
      exact ⟨_, .deadShrBorrow rfl rfl h₀ (bc_refl_of_sub hD hlive
        (by intro a ha; simp [Value.toBC, BC.Value.lifetimes, ha]) h.2.2 hw.1),
        by simp [Value.toBC]⟩
  | @resBorrow _ _ res ℓ α₀ α β₀ β τ_p τ'_p τ_f_0 τ'_f_0 τ_f τ'_f τs τs' hs ht hp hlen hseq hf₀ hf =>
      intro h hw hlive
      subst_vars
      have hsubL : (latestFuture τ_p τs).lifetimes ⊆ (Value.resBorrow res ℓ α₀ α τ_p τs β₀ β
          τ_f_0 τ_f).toBC.lifetimes := by
        cases res with
        | true => intro a ha; simp [Value.toBC, BC.Value.lifetimes, ha]
        | false => intro a ha; simp [Value.toBC, BC.Value.lifetimes, ha]
      have hsubF : τ_f.lifetimes ⊆ (Value.resBorrow res ℓ α₀ α τ_p τs β₀ β
          τ_f_0 τ_f).toBC.lifetimes := by
        cases res with
        | true => intro a ha; simp [Value.toBC, BC.Value.lifetimes, ha]
        | false => intro a ha; simp [Value.toBC, BC.Value.lifetimes, ha]
      obtain ⟨τ''_p, τs'', hp'', hlen'', hc'', heq⟩ := latestFuture_keep τs τs' τ_p τ'_p hp hlen
        (fun i hi _ => hseq i hi)
        (bc_refl_of_sub hD hlive hsubL
          (BC.Value.AllValidLifetimes.latestFuture h.2.2.2.2.1 h.2.2.2.2.2.2.2)
          (BC.Value.WellFormed.latestFuture hw.2.1 (fun τ hτ => (hw.2.2.2.2.2 τ hτ).1)))
      refine ⟨_, .resBorrow rfl rfl hp'' hlen'' hc'' hf₀
        (bc_refl_of_sub hD hlive hsubF h.2.2.2.2.2.2.1 hw.2.2.1), ?_⟩
      cases res with
      | true => simp [Value.toBC, heq]
      | false => simp [Value.toBC, heq]
  | @activatedResBorrow _ _ _ _ α β τ_p τ'_p τ_f τ'_f hs ht hp hf hc _ =>
      intro h hw hlive
      subst_vars
      exact ⟨_, .activatedResBorrow rfl rfl
        (bc_refl_of_sub hD hlive (by intro a ha; simp [Value.toBC, BC.Value.lifetimes, ha])
          h.2.2.2.1 (BC.Value.WellFormed.resBorrow_iff.mp hw.1).2.1)
        (bc_refl_of_sub hD hlive (by intro a ha; simp [Value.toBC, BC.Value.lifetimes, ha])
          h.2.2.2.2 (BC.Value.WellFormed.resBorrow_iff.mp hw.1).2.2.1) hc,
        by simp [Value.toBC]⟩
  | @cyclicResBorrow _ _ ℓ Α_c β₀ β τ_f_0 τ'_f_0 τ_f τ'_f τ_p τ'_p τs τs' hs ht hp hlen hseq hf₀ hf =>
      intro h hw hlive
      subst_vars
      obtain ⟨τ''_p, τs'', hp'', hlen'', hc'', heq⟩ := latestFuture_keep τs τs' τ_p τ'_p hp hlen
        (fun i hi _ => hseq i hi)
        (bc_refl_of_sub hD hlive (by intro a ha; simp [Value.toBC, BC.Value.lifetimes, ha])
          (BC.Value.AllValidLifetimes.latestFuture h.2.2.2.2.2.1 h.2.2.2.2.2.2)
          (BC.Value.WellFormed.latestFuture hw.2.2.2.2.1 (fun τ hτ => (hw.2.2.2.2.2 τ hτ).1)))
      exact ⟨_, .cyclicResBorrow rfl rfl hp'' hlen'' hc'' hf₀
        (bc_refl_of_sub hD hlive (by intro a ha; simp [Value.toBC, BC.Value.lifetimes, ha])
          h.2.2.2.2.1 hw.2.1), by simp [Value.toBC, heq]⟩
  | @resLoan _ _ v_c v'_c res vis ℓ α₀ β₀ α β τ_p τ'_p τ_f τ'_f τs τs' hs ht hp hc hf hlen hseq ih =>
      intro h hw hlive
      subst_vars
      have hsubL : (latestFuture τ_f τs).lifetimes ⊆ (Value.resLoan res ℓ α₀ α τ_p v_c vis β₀ β
          τ_f τs).toBC.lifetimes := by
        cases res with
        | true => intro a ha; simp [Value.toBC, BC.Value.lifetimes, ha]
        | false =>
            cases vis with
            | true => intro a ha; simp [Value.toBC, BC.Value.lifetimes, ha]
            | false => intro a ha; simpa [Value.toBC] using ha
      obtain ⟨τ''_f, τs'', hf'', hlen'', hc'', heq⟩ := latestFuture_keep τs τs' τ_f τ'_f hf hlen
        (fun i hi _ => hseq i hi)
        (bc_refl_of_sub hD hlive hsubL
          (BC.Value.AllValidLifetimes.latestFuture h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2)
          (BC.Value.WellFormed.latestFuture hw.2.2.2.2.1 (fun τ hτ => (hw.2.2.2.2.2 τ hτ).1)))
      cases res with
      | true =>
          obtain ⟨w', hw', heqc⟩ := ih h.2.2.2.2.1 hw.1 (fun a ha => hlive a (by
            simp [Value.toBC, BC.Value.lifetimes, ha]))
          exact ⟨_, .resLoan rfl rfl (bc_refl_of_sub hD hlive (by
              intro a ha; simp [Value.toBC, BC.Value.lifetimes, ha]) h.2.2.2.2.2.1 hw.2.2.2.1)
            hw' hf'' hlen'' hc'', by simp [Value.toBC, heq, heqc]⟩
      | false =>
          refine ⟨_, .resLoan rfl rfl hp hc hf'' hlen'' hc'', ?_⟩
          cases vis with
          | true => simp [Value.toBC, heq]
          | false => simp [Value.toBC, heq]
  | @activatedResLoan _ _ _ _ α β τ_p τ'_p τ_c τ'_c τ_f τ'_f hs ht hp hc hf _ _ =>
      intro h hw hlive
      subst_vars
      exact ⟨_, .activatedResLoan rfl rfl
        (bc_refl_of_sub hD hlive (by intro a ha; simp [Value.toBC, BC.Value.lifetimes, ha])
          h.2.2.2.1 (BC.Value.WellFormed.resLoan_iff.mp hw.1).2.2.1)
        (bc_refl_of_sub hD hlive (by intro a ha; simp [Value.toBC, BC.Value.lifetimes, ha])
          h.2.2.2.2.1 (BC.Value.WellFormed.resLoan_iff.mp hw.1).2.2.2.1)
        (bc_refl_of_sub hD hlive (by intro a ha; simp [Value.toBC, BC.Value.lifetimes, ha])
          h.2.2.2.2.2 (BC.Value.WellFormed.resLoan_iff.mp hw.1).2.2.2.2.1) ‹_›,
        by simp [Value.toBC]⟩
  | @cyclicResLoan _ _ _ _ vis ℓ Α_c β₀ β τ_f τ'_f τs τs' hs ht hf hlen hseq hc _ =>
      intro h hw hlive
      subst_vars
      obtain ⟨τ''_f, τs'', hf'', hlen'', hc'', heq⟩ := latestFuture_keep τs τs' τ_f τ'_f hf hlen
        (fun i hi _ => hseq i hi)
        (bc_refl_of_sub hD hlive (by cases vis with
            | true => intro a ha; simp [Value.toBC, BC.Value.lifetimes, ha]
            | false => intro a ha; simpa [Value.toBC] using ha)
          (BC.Value.AllValidLifetimes.latestFuture h.2.2.2.2.1 h.2.2.2.2.2)
          (BC.Value.WellFormed.latestFuture hw.2.1 (fun τ hτ => (hw.2.2 τ hτ).1)))
      refine ⟨_, .cyclicResLoan rfl rfl hf'' hlen'' hc'' hc, ?_⟩
      cases vis with
      | true => simp [Value.toBC, heq]
      | false => simp [Value.toBC, heq]
  | box hs ht _ ih =>
      intro h hw hlive
      subst_vars
      obtain ⟨w', hw', heq⟩ := ih h hw (fun a ha => hlive a (by
        simpa [Value.toBC, BC.Value.lifetimes] using ha))
      exact ⟨_, .box rfl rfl hw', by simp [Value.toBC, heq]⟩
  | botNone hs ht _ =>
      intro _ _ _
      subst_vars
      exact ⟨_, .botNone rfl rfl (.refl rfl), rfl⟩
  | botSome hs ht hv _ _ =>
      intro _ _ _
      subst_vars
      exact ⟨_, .botSome rfl rfl hv (.refl rfl), by simp [Value.toBC]⟩
  | @tuple _ _ vs vs' hs ht hlen hc ih =>
      intro h hw hlive
      subst_vars
      obtain ⟨ws, hlenw, hws⟩ := choose_list (P := fun v w' =>
          Value.EndLifetimes D Ξ v w' ∧ w'.toBC = v.toBC)
        (fun i hi => ih i hi (Values.AllValidLifetimes.get h i hi)
          (hw.get (List.getElem?_eq_getElem hi))
          (fun a ha => hlive a (by
            simp only [Value.toBC, BC.Value.lifetimes]
            exact mem_lifetimes_foldl hi ha)))
      exact ⟨_, .tuple rfl rfl hlenw (fun i hi => (hws i hi).1),
        by simp only [Value.toBC, map_toBC_eq hlenw (fun i hi => (hws i hi).2)]⟩
  | @mutBorrow _ _ _ _ ℓ α₀ α τ_p_0 τ'_p_0 τ_p τ'_p hs ht hp₀ hp _ ih =>
      intro h hw hlive
      subst_vars
      obtain ⟨w', hw', heq⟩ := ih h.2.2.2.2 hw.2.1 (fun a ha => hlive a (by
        simp [Value.toBC, BC.Value.lifetimes, ha]))
      exact ⟨_, .mutBorrow rfl rfl hp₀ (bc_refl_of_sub hD hlive (by
          intro a ha; simp [Value.toBC, BC.Value.lifetimes, ha]) h.2.2.2.1 hw.2.2.1) hw',
        by simp [Value.toBC, heq]⟩
  | @deadMutBorrow _ _ α τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c hs ht hp₀ hp hc₀ hc =>
      intro h hw hlive
      subst_vars
      exact ⟨_, .deadMutBorrow rfl rfl hp₀
        (bc_refl_of_sub hD hlive (by intro a ha; simp [Value.toBC, BC.Value.lifetimes, ha])
          h.2.2.1 hw.2.1) hc₀
        (bc_refl_of_sub hD hlive (by intro a ha; simp [Value.toBC, BC.Value.lifetimes, ha])
          h.2.2.2.2 hw.2.2.1), by simp [Value.toBC]⟩
  | @cyclicMutBorrow _ _ _ _ ℓ Α_c α τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c hs ht hp₀ hp hc₀ hc hv _ =>
      intro h hw hlive
      subst_vars
      exact ⟨_, .cyclicMutBorrow rfl rfl hp₀
        (bc_refl_of_sub hD hlive (by intro a ha; simp [Value.toBC, BC.Value.lifetimes, ha])
          h.2.2.2.1 hw.2.2.2.1) hc₀
        (bc_refl_of_sub hD hlive (by intro a ha; simp [Value.toBC, BC.Value.lifetimes, ha])
          h.2.2.2.2.2.1 hw.2.2.2.2.1) hv, by simp [Value.toBC]⟩
  | @virtualMutLoan _ _ _ _ α₀ α τ_f τ'_f τs τs' hs ht hv hf hlen hc _ =>
      intro h hw hlive
      subst_vars
      obtain ⟨τ''_f, τs'', hf'', hlen'', hc'', heq⟩ := latestFuture_keep τs τs' τ_f τ'_f hf hlen
        (fun i hi _ => hc i hi)
        (bc_refl_of_sub hD hlive (by intro a ha; simp [Value.toBC, BC.Value.lifetimes, ha])
          (BC.Value.AllValidLifetimes.latestFuture h.2.2.2.1 h.2.2.2.2)
          (BC.Value.WellFormed.latestFuture hw.2.2.1 (fun τ hτ => (hw.2.2.2 τ hτ).1)))
      exact ⟨_, .virtualMutLoan rfl rfl hv hf'' hlen'' hc'', by simp [Value.toBC, heq]⟩
  | @adt _ _ T n αs αs' τs ρs υs υs' ηs τ_h_0? τ'_h_0? hs ht hlα hα hlτ hτ hlv hv hh _ =>
      intro h hw hlive
      subst_vars
      have hαs : ∀ i (hi : i < αs.length), αs[i] = (Ξ.toLftCtx).endLft αs[i] := by
        intro i hi
        rcases hγ : αs[i] with _ | a
        · simp [BC.LftCtx.endLft]
        · have ha : BC.LftLive Ξ.toLftCtx a := hlive a (by
            simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union, List.mem_toFinset,
              List.mem_flatMap]
            have hm : ∃ b ∈ αs, some (BC.LftVar.free a) = (b : Option BC.LftVar) :=
              ⟨αs[i], List.getElem_mem hi, by simp [hγ]⟩
            refine Or.inl ⟨(αs[i] : Option BC.LftVar), ?_, by simp [hγ, BC.LftVar.toFree?]⟩
            simpa [hγ, BC.LftVar.toFree?] using hm)
          unfold BC.LftCtx.endLft
          exact (if_neg (fun hd => hd.not_live ha)).symm
      exact ⟨_, .adt rfl rfl rfl hαs rfl
        (fun i hi => bc_refl_of_sub hD hlive (by
            intro a ha
            simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union]
            exact Or.inr (mem_lifetimes_foldlτ (List.getElem_mem hi) ha))
          (h.2.1 _ (List.getElem_mem hi)) (hw.2.2.1 _ (List.getElem_mem hi)))
        hlv hv hh, by simp [Value.toBC]⟩
  | @cons _ _ T n τs ρs υs υs' ηs τ_h_0? hs ht hlτ hτ hlv hv ih =>
      intro h hw hlive
      subst_vars
      obtain ⟨ws, hlenw, hws⟩ := choose_list (P := fun v w' =>
          Value.EndLifetimes D Ξ v w' ∧ w'.toBC = v.toBC)
        (fun i hi => ih i hi (Values.AllValidLifetimes.get h.1 i hi)
          (hw.2.1.get (List.getElem?_eq_getElem hi))
          (fun a ha => hlive a (by
            simp only [Value.toBC, BC.Value.lifetimes]
            exact mem_lifetimes_foldl hi ha)))
      exact ⟨_, .cons rfl rfl rfl (fun i hi => .refl rfl) hlenw (fun i hi => (hws i hi).1),
        by simp only [Value.toBC, map_toBC_eq hlenw (fun i hi => (hws i hi).2)]⟩
  | @fnPtr _ _ f τs τs' τ_fn τ'_fn τ_fn_0 τ'_fn_0 hs ht hlen hτs hτ hτ₀ =>
      intro h hw hlive
      subst_vars
      exact ⟨_, .fnPtr rfl rfl hlen hτs
        (bc_refl_of_sub hD hlive (by intro a ha; simpa [Value.toBC] using ha) h.2.1 hw.2.1) hτ₀,
        by simp [Value.toBC]⟩
  | @ifThenElse _ _ _ _ s b τ_i_0 τ'_i_0 τ τ' hs ht hc hi₀ hτ ih =>
      intro h hw hlive
      subst_vars
      cases b with
      | true =>
          obtain ⟨w', hw', heq⟩ := ih h.1 hw.1 (fun a ha => hlive a (by
            simp [Value.toBC, BC.Value.lifetimes, ha]))
          exact ⟨_, .ifThenElse rfl rfl hw' hi₀ (bc_refl_of_sub hD hlive (by
              intro a ha; simp [Value.toBC, BC.Value.lifetimes, ha]) h.2.2 hw.2.1),
            by simp [Value.toBC, heq]⟩
      | false =>
          obtain ⟨w', hw', heq⟩ := ih h.1 hw.1 (fun a ha => hlive a (by
            simp [Value.toBC, BC.Value.lifetimes, ha]))
          exact ⟨_, .ifThenElse rfl rfl hw' hi₀ (bc_refl_of_sub hD hlive (by
              intro a ha; simp [Value.toBC, BC.Value.lifetimes, ha]) h.2.2 hw.2.1),
            by simp [Value.toBC, heq]⟩

private theorem keptHeads_child {S : Set Lifetime} {v c : Value} {e : PathElem}
    (hk : v.KeptHeadsIn S) (hp : Value.KeptPath v [e] c) : c.KeptHeadsIn S :=
  fun P w hk' => hk (e :: P) w (by simpa using hp.append hk')

private theorem keptHeads_node {S : Set Lifetime} {v v' : Value} (hk : v.KeptHeadsIn S)
    (hhead : v'.headLifetimes = v.headLifetimes) (hedge : v'.unkeptEdge = v.unkeptEdge)
    (hch : ∀ e c', v'.childAt e = some c' →
      ∃ c, v.childAt e = some c ∧ (c.KeptHeadsIn S → c'.KeptHeadsIn S)) :
    v'.KeptHeadsIn S :=
  Value.KeptHeadsIn.of_children (fun x hx => hk [] v (.base rfl rfl) x (hhead ▸ hx)) hedge
    (fun e c' hc' _ =>
      let ⟨c, hc, hf⟩ := hch e c' hc'
      ⟨c, hc, fun hp => hf (keptHeads_child hk hp)⟩)

/-- **Ending lifetimes keeps every bound on the kept heads**: it changes neither the head
    lifetimes nor the shape of a value. -/
theorem _root_.BorrowCheck.LLBCA.Value.EndLifetimes.keptHeadsIn {D : BC.DeclCtx} {Ξ : LftCtx} {S : Set Lifetime}
    {v w : Value} (he : Value.EndLifetimes D Ξ v w) : v.KeptHeadsIn S → w.KeptHeadsIn S := by
  induction he with
  | lit hs ht | mutLoan hs ht | cyclicMutLoan hs ht | shrBorrow hs ht | deadShrBorrow hs ht
  | resBorrow hs ht | cyclicResBorrow hs ht | botNone hs ht | deadMutBorrow hs ht
  | fnPtr hs ht =>
      intro hk
      subst_vars
      refine keptHeads_node hk (by simp [Value.headLifetimes])
        (by funext e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun e c' hc' => ?_)
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc'
  | var hs ht _ ih | fakeMutLoan hs ht _ ih | shrLoan hs ht _ ih | box hs ht _ ih
  | activatedResBorrow hs ht _ _ _ ih | activatedResLoan hs ht _ _ _ _ ih
  | cyclicResLoan hs ht _ _ _ _ ih | mutBorrow hs ht _ _ _ ih
  | cyclicMutBorrow hs ht _ _ _ _ _ ih | virtualMutLoan hs ht _ _ _ _ ih
  | botSome hs ht _ _ ih | ifThenElse hs ht _ _ _ ih =>
      intro hk
      subst_vars
      refine keptHeads_node hk (by simp [Value.headLifetimes])
        (by funext e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun e c' hc' => ?_)
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at hc'
          try (subst hc'; exact ⟨_, rfl, ih⟩)
  | resLoan hs ht _ _ _ _ _ ih =>
      intro hk
      subst_vars
      refine keptHeads_node hk (by simp [Value.headLifetimes])
        (by funext e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun e c' hc' => ?_)
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at hc'
          try (subst hc'; exact ⟨_, rfl, ih⟩)
  | tuple hs ht hlen _ ih | adt hs ht _ _ _ _ hlen _ _ ih | cons hs ht _ _ hlen _ ih =>
      intro hk
      subst_vars
      refine keptHeads_node hk (by simp [Value.headLifetimes])
        (by funext e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun e c' hc' => ?_)
      cases e with
      | field i =>
          simp only [Value.childAt] at hc'
          obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hc'
          have hi : i < _ := hlen ▸ hi'
          exact ⟨_, by simp [Value.childAt, List.getElem?_eq_getElem hi], ih i hi⟩
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc'

/-- Per-binding ending choice transporting every binding: an outer named binding is ended
    keeping its BC view (`runtime_ending_keep_view`), any other binding as in a given ending. -/
private theorem env_ending_keep_named {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : LftCtx}
    {Γ' : BC.LftCtx} (hD : D.WellFormed) :
    ∀ (es es₁ : List EnvElem), Env.EndLifetimes D Ξ ⟨es⟩ ⟨es₁⟩ →
      (∀ p ∈ (Env.mk es).bindings,
        p.2.AllValidLifetimes Γ' ∧ p.2.WeakWellFormed D Δ ∧ p.2.noLifetimeFor Ξ) →
      (∀ (x : String) (v : Value), (.named x, v) ∈ (Env.mk es).bindings →
        ∀ a ∈ v.toBC.lifetimes, BC.LftLive Ξ.toLftCtx a) →
      ∃ es', Env.EndLifetimes D Ξ ⟨es⟩ ⟨es'⟩ ∧ FrameTransport ⟨es⟩ ⟨es'⟩ := by
  intro es
  induction es with
  | nil => intro es₁ h _ _; exact ⟨[], ⟨rfl, .nil⟩, FrameTransport.refl _⟩
  | cons e es ih =>
      intro es₁ h hall hnamed
      cases es₁ with
      | nil =>
          have hf := h.1
          cases e with
          | frame => simp [Env.frames] at hf
          | binding b v => simp [Env.frames] at hf
      | cons e₁ es₁ =>
          cases e with
          | frame =>
              cases e₁ with
              | binding b₁ v₁ =>
                  have hf := h.1
                  simp [Env.frames] at hf
              | frame =>
                  have h' : Env.EndLifetimes D Ξ ⟨es⟩ ⟨es₁⟩ :=
                    ⟨by simpa [Env.frames] using h.1, by simpa [Env.bindings] using h.2⟩
                  obtain ⟨es', hend, ht⟩ := ih es₁ h'
                    (fun p hp => hall p (by simpa [Env.bindings] using hp))
                    (fun x v hp => hnamed x v (by simpa [Env.bindings] using hp))
                  exact ⟨.frame :: es', ⟨by simpa [Env.frames] using hend.1,
                      by simpa [Env.bindings] using hend.2⟩,
                    ⟨by simpa [Env.frames] using ht.frames, by simpa [Env.bindings] using ht.bindings⟩⟩
          | binding b v =>
              cases e₁ with
              | frame =>
                  have hf := h.1
                  simp [Env.frames] at hf
              | binding b₁ v₁ =>
                  have h2 := h.2
                  simp only [Env.bindings, List.filterMap_cons] at h2
                  cases h2 with
                  | cons hhead htail =>
                      obtain ⟨hb, hv⟩ := hhead
                      simp only at hb hv
                      subst hb
                      have h' : Env.EndLifetimes D Ξ ⟨es⟩ ⟨es₁⟩ :=
                        ⟨by simpa [Env.frames] using h.1, htail⟩
                      have hmem : (b, v) ∈ (Env.mk (.binding b v :: es)).bindings := by
                        simp [Env.bindings]
                      obtain ⟨es', hend, ht⟩ := ih es₁ h'
                        (fun p hp => hall p (by simp [Env.bindings] at hp ⊢; exact Or.inr hp))
                        (fun x w hp => hnamed x w (by simp [Env.bindings] at hp ⊢; exact Or.inr hp))
                      obtain ⟨hvalid, hweak, hnone⟩ := hall _ hmem
                      have hchoice : ∃ w, Value.EndLifetimes D Ξ v w ∧
                          BindingTransport (b, v) (b, w) := by
                        cases b with
                        | anon => exact ⟨v₁, hv, rfl, fun _ hx => by cases hx⟩
                        | named x =>
                            obtain ⟨w, hw, hbc⟩ := runtime_ending_keep_view hD hv hvalid hweak
                              (hnamed x v hmem)
                            exact ⟨w, hw, rfl, fun _ _ => ⟨hbc,
                              ⟨fun _ _ => ⟨fun hi => Value.InitsFrozen.endLifetimes
                                  (subset_refl _) (fun _ hx _ => hx) hw hnone hi,
                                fun hi => Value.InitsKept.endLifetimes (subset_refl _) hw
                                  (fun _ hx _ => hx) hnone hi⟩,
                              fun _ hk => Value.EndLifetimes.keptHeadsIn hw hk⟩⟩⟩
                      obtain ⟨w, hw, hbt⟩ := hchoice
                      refine ⟨.binding b w :: es', ⟨by simpa [Env.frames] using hend.1, ?_⟩,
                        ⟨by simpa [Env.frames] using ht.frames, ?_⟩⟩
                      · simp only [Env.bindings, List.filterMap_cons]
                        exact .cons ⟨rfl, hw⟩ hend.2
                      · simp only [Env.bindings, List.filterMap_cons]
                        exact .cons hbt ht.bindings

/-- Keep an actual current-frame metadata result and choose, for the caller frames, a legal
    metadata ending that transports them (`FrameTransport`). Frame-free environments are
    included. -/
theorem select_metadata_outer {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : LftCtx}
    {Γ' : BC.LftCtx} {Ω Ω₁ : Env}
    (h : Env.EndLifetimes D Ξ Ω Ω₁) (hD : D.WellFormed)
    (hall : ∀ p ∈ Ω.outFrames.bindings,
      p.2.AllValidLifetimes Γ' ∧ p.2.WeakWellFormed D Δ ∧ p.2.noLifetimeFor Ξ)
    (hnamed : ∀ (x : String) (v : Value), (.named x, v) ∈ Ω.outFrames.bindings →
      ∀ a ∈ v.toBC.lifetimes, BC.LftLive Ξ.toLftCtx a) :
    ∃ Ω', Env.EndLifetimes D Ξ Ω Ω' ∧
      Ω'.curFrame.bindings = Ω₁.curFrame.bindings ∧
      FrameTransport Ω.outFrames Ω'.outFrames := by
  cases Ω with
  | mk es =>
      induction es generalizing Ω₁ with
      | nil =>
          cases Ω₁ with
          | mk es₁ =>
              cases es₁ with
              | nil => exact ⟨⟨[]⟩, h, rfl, FrameTransport.refl _⟩
              | cons e es =>
                  have hf := h.1
                  simp [Env.frames] at hf
      | cons e es ih =>
          cases e with
          | frame =>
              cases Ω₁ with
              | mk es₁ =>
                  cases es₁ with
                  | nil =>
                      have hf := h.1
                      simp [Env.frames] at hf
                  | cons e₁ es₁ =>
                      cases e₁ with
                      | frame =>
                          obtain ⟨es', hend, ht⟩ := env_ending_keep_named hD (.frame :: es)
                            (.frame :: es₁) h (fun p hp => hall p hp)
                            (fun x v hp => hnamed x v hp)
                          exact ⟨⟨es'⟩, hend, by
                            cases es' with
                            | nil =>
                                have hf := hend.1
                                simp [Env.frames] at hf
                            | cons e' es' =>
                                cases e' with
                                | frame => rfl
                                | binding b v =>
                                    have hf := hend.1
                                    simp [Env.frames] at hf, ht.outFrames⟩
                      | binding b₁ v₁ =>
                          have hf := h.1
                          simp [Env.frames] at hf
          | binding b v =>
              cases Ω₁ with
              | mk es₁ =>
                  cases es₁ with
                  | nil =>
                      have hf := h.1
                      simp [Env.frames] at hf
                  | cons e₁ es₁ =>
                      cases e₁ with
                      | frame =>
                          have hf := h.1
                          simp [Env.frames] at hf
                      | binding b₁ v₁ =>
                          have hf : (Env.mk es).frames = (Env.mk es₁).frames := by
                            simpa [Env.frames] using h.1
                          cases h.2 with
                          | cons hhead htail =>
                              obtain ⟨Ω', hend, hcur, hout⟩ :=
                                ih (Ω₁ := ⟨es₁⟩) ⟨hf, htail⟩ hall hnamed
                              refine ⟨Env.consBinding (b₁, v₁) Ω', ⟨?_, ?_⟩, ?_, ?_⟩
                              · simpa [Env.frames, Env.consBinding] using
                                  congrArg (List.cons false) hend.1
                              · exact List.Forall₂.cons hhead hend.2
                              · simpa [Env.consBinding, Env.curFrame, Env.bindings] using
                                  congrArg (List.cons (b₁, v₁)) hcur
                              · exact hout

private theorem dropDeadHidden_node (v : Value) (hv : ∀ ℓ w, v ≠ .shrLoan false ℓ none w) :
    v.dropDeadHidden.headLifetimes = v.headLifetimes ∧
      v.dropDeadHidden.unkeptEdge = v.unkeptEdge ∧
      ∀ e, v.dropDeadHidden.childAt e = (v.childAt e).map Value.dropDeadHidden ∨
        v.dropDeadHidden.childAt e = v.childAt e := by
  cases v with
  | shrLoan vis ℓ α w =>
      cases vis with
      | false =>
          cases α with
          | none => exact absurd rfl (hv ℓ w)
          | some a =>
              refine ⟨by simp [Value.dropDeadHidden, Value.headLifetimes], by funext e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.dropDeadHidden, Value.unkeptEdge], fun e => Or.inl ?_⟩
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.dropDeadHidden, Value.childAt]
      | true =>
          refine ⟨by simp [Value.dropDeadHidden, Value.headLifetimes], by funext e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.dropDeadHidden, Value.unkeptEdge], fun e => Or.inl ?_⟩
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.dropDeadHidden, Value.childAt]
  | bot w τ =>
      cases w with
      | none =>
          refine ⟨by simp [Value.dropDeadHidden, Value.headLifetimes], by funext e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.dropDeadHidden, Value.unkeptEdge], fun e => Or.inl ?_⟩
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.dropDeadHidden, Value.childAt]
      | some w =>
          refine ⟨by simp [Value.dropDeadHidden, Value.headLifetimes], by funext e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.dropDeadHidden, Value.unkeptEdge], fun e => Or.inl ?_⟩
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.dropDeadHidden, Value.childAt]
  | tuple vs =>
      refine ⟨by simp [Value.dropDeadHidden, Value.headLifetimes], by funext e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.dropDeadHidden, Value.unkeptEdge], fun e => Or.inl ?_⟩
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.dropDeadHidden, Value.childAt, Values.dropDeadHidden_eq_map]
  | adt T n cons αs τs vs ηs τ_h_0? =>
      refine ⟨by simp [Value.dropDeadHidden, Value.headLifetimes], by funext e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.dropDeadHidden, Value.unkeptEdge], fun e => Or.inl ?_⟩
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.dropDeadHidden, Value.childAt, Values.dropDeadHidden_eq_map]
  | var | cyclicMutBorrow | cyclicResLoan =>
      refine ⟨by simp [Value.dropDeadHidden, Value.headLifetimes], by funext e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.dropDeadHidden, Value.unkeptEdge], fun e => Or.inr ?_⟩
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.dropDeadHidden, Value.childAt]
  | lit | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
  | virtualMutLoan | fakeMutLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | box | fnPtr | ifThenElse =>
      refine ⟨by simp [Value.dropDeadHidden, Value.headLifetimes], by funext e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.dropDeadHidden, Value.unkeptEdge], fun e => Or.inl ?_⟩
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.dropDeadHidden, Value.childAt]

/-- Dropping the dead hidden shared loans keeps every bound on the kept heads: a dropped
    wrapper has no head lifetime, and its child is reached along a kept edge. -/
theorem _root_.BorrowCheck.LLBCA.Value.KeptHeadsIn.dropDeadHidden {S : Set Lifetime} :
    ∀ {v : Value}, v.KeptHeadsIn S → v.dropDeadHidden.KeptHeadsIn S := by
  intro v
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      intro hk
      by_cases hv : ∃ ℓ w, v = .shrLoan false ℓ none w
      · obtain ⟨ℓ, w, rfl⟩ := hv
        simp only [Value.dropDeadHidden]
        exact ih (sizeOf w) (by subst hsize; simp only [Value.shrLoan.sizeOf_spec]; omega) rfl
          (keptHeads_child hk (.shrLoan rfl rfl (.base rfl rfl)))
      · have hv' : ∀ ℓ w, v ≠ .shrLoan false ℓ none w := fun ℓ w he => hv ⟨ℓ, w, he⟩
        obtain ⟨hhead, hedge, hch⟩ := dropDeadHidden_node v hv'
        refine keptHeads_node hk hhead hedge (fun e c' hc' => ?_)
        rcases hch e with he | he
        · rw [he] at hc'
          obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hc'
          exact ⟨c, hc, ih (sizeOf c) (hsize ▸ Value.sizeOf_childAt hc) rfl⟩
        · rw [he] at hc'
          exact ⟨c', hc', id⟩

theorem FrameTransport.dropDeadHidden (Ω : Env) :
    FrameTransport Ω Ω.dropDeadHidden := by
  refine ⟨(Env.frames_dropDeadHidden Ω).symm, ?_⟩
  rw [Env.bindings_dropDeadHidden]
  rw [List.forall₂_map_right_iff]
  exact List.forall₂_same.mpr fun p _ => ⟨rfl, fun _ _ => ⟨Value.toBC_dropDeadHidden p.2,
    ⟨fun _ _ => ⟨fun h => h.dropDeadHidden, fun h => h.dropDeadHidden⟩,
      fun _ h => Value.KeptHeadsIn.dropDeadHidden h⟩⟩⟩

theorem dropDeadHidden_outFrames (Ω : Env) :
    Ω.dropDeadHidden.outFrames = Ω.outFrames.dropDeadHidden := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v => exact ih

/-- Actual lifetime-ending realization transporting the caller frames (`FrameTransport`):
runtime cleanup transports them (`cleanup_run_caller_framed`), the metadata ending of the caller
frames is chosen to keep their BC views (`select_metadata_outer`), and the dead-hidden cleanup
keeps them. -/
theorem reorganization_endLifetimes_caller_framed_of
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.hiddenFrozen.frozen ⊆ Γ.hiddenFrozen.frozen)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hdisj : Alpha ∩ Γ.hidden = ∅)
    (hendable : Env.EndableOrNoHard D Δ (Γ.killSet Alpha) Ω)
    (hend : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω.toBC Ω_r)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω', Reorg D Δ Γ Ω (Γ.killSet Alpha) Ω' ∧
      Env.SimInvariant D Δ (Γ.killSet Alpha) [] Ω' ∧ Ω'.toBC = Ω_r ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω'.outFrames := by
  have hi := hinv.toReorgInvariantOf hgroup hdisj hendable hend
  have hclosed : Ω.ClosedCycles := hinv.closedCycles
  obtain ⟨Ω_f, hsteps, hif, hnone, hclosedf, hvf, hframe⟩ :=
    cleanup_run_caller_framed hf hi hclosed hvars
  obtain ⟨Ω_m, hmetadata₀, hwm, hdm, hcm, htom⟩ := hif.finish hnone hclosedf
  have hmemOut : ∀ {p}, p ∈ Ω_f.outFrames.bindings → p ∈ Ω_f.bindings := fun hp => by
    rw [Env.bindings_eq_curFrame_append]
    exact List.mem_append_right _ (by rwa [← Env.outFrames_bindings])
  obtain ⟨Ω', hmetadata, hcur, hmetaFrame⟩ := select_metadata_outer hmetadata₀
    hif.wellFormed.declsWf
    (fun p hp => ⟨hif.allValid p (hmemOut hp),
      (hif.wellFormed.bindingsWf p (hmemOut hp)).weak hif.wellFormed.declsWf,
      hnone p (hmemOut hp)⟩)
    (fun x v hp a ha => hif.group.frozen_live ((hif.outerView x v hp).1 ha))
  have hto' : Ω'.toBC = Ω_r := by
    simpa only [Env.toBC, hcur] using htom
  obtain ⟨hw', hd', hc'⟩ := hif.finish_chosen hnone hclosedf hmetadata
  have hv' := envEnding_preserves_var_frozen
    (fun _ ha => LftCtx.hiddenFrozen_killSet_live hgroup hi.hiddenKillLive (hf ha)) hmetadata hvf
  have hhid0 : Env.HiddenWf Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.hiddenWf
  have hhidFin : Env.HiddenWf (Γ.killSet Alpha) Ω_f :=
    ReorgEnd.hiddenWf hsteps (Env.HiddenWf.killSet hhid0 hdisj) (hif.hiddenListsWf.killSet hdisj).1
  obtain ⟨hdrop, hout, hbc, hvout⟩ :=
    dropDeadHidden_framed hw' hd' hc'
      (hmetadata.borrowDepAcyclic hif.borrowDepAcyclic)
      (Env.OuterFramesViewFrozen.endLifetimes hif.outerView hif.group hnone hmetadata
        hw'.bindingsWf hw'.allLive)
      (Env.OuterFramesInitsKept.endLifetimes hif.outerKept hif.group hnone hmetadata)
      (hhidFin.endLifetimes hmetadata hnone hhidFin.1.1) hv'
  have hrun : Reorg D Δ Γ Ω (Γ.killSet Alpha) Ω' :=
    Reorg.single (.endLifetimes hgroup hdisj hi.endableDying rfl hsteps hnone hclosedf hmetadata)
  refine ⟨Ω'.dropDeadHidden, hrun.trans hdrop, hout, hbc.trans hto', hvout,
    (hframe.trans hmetaFrame).trans ?_⟩
  rw [dropDeadHidden_outFrames Ω']
  exact FrameTransport.dropDeadHidden Ω'.outFrames

end BorrowCheck.LLBCA.Call
