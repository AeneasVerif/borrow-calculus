module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassRCCore627
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassActChain481

/-!
# The retarget cascade (RC, rounds m606I / m608B)

Proof-only (`reports/bc3-wB-m608.md`, plan `reports/bc3-wI-m606.md`). At a container of the pass's
subject — an activated reserved node, or a field of an unanchored fold — whose stored component
(field type) names no lifetime `NormBad` for the subject's view, the content is re-realized EXACTLY
against that component by the complete realization (`RC608.realize`, the core transport followed by
the strict-view cleanup), as one same-view current-frame Reorg-Subtype (`fold_pass_rcStepA_m608`,
`fold_pass_rcStepF_m608`). The subject is then tracked forward (`RC608.Subtype.fwd`): it is no longer
counted (fewer open mutable borrows), lies below a reserved loan that lost its current (fewer
`RL(true)`, `RC608.rlTrueCount_le`), is BC-visible in the realized content (its view is then `none`:
the content's type is good), or lies below a FIRST opaque node of the realized content, which is BC
visible there, hence good, and is the next container. The cascade terminates on
`(Value.adtCount of the content, sizeOf of the component)`.

Round m627B (RC-SPLIT): everything but `goodBelow_none` and `rc_cascade` moved, names unchanged,
to `FoldPassRCCore627.lean` (below `ExitLive`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

namespace RC608

/-- (K2) **A view below the subject's, valid and not NormBad, is empty.** -/
theorem goodBelow_none {Θ : BC.LftCtx} {a : Lifetime} {r : Option Lifetime}
    (hle : BC.LftLe Θ r (some a)) (hv : BC.LftValid Θ r) (hgood : ¬ BC.NormBad Θ a r) :
    r = none := by
  rcases hv with h | h
  · exact h
  · cases r with
    | none => rfl
    | some x => exact absurd ⟨x, h, hle, .refl⟩ hgood

/-- **The retarget cascade** (round m608B): from a container of the current-frame subject `M`
    whose component is good for the subject's view bound `a`, a composite pass step with progress
    (`RC608.Prog`). By strong induction on the ADT nodes of the container's content, then on the size
    of its component. -/
theorem rc_cascade {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γs : List Lifetime}
    (hh : HideCtx Γ γs) {A : Lifetime → Prop} {Θ : BC.LftCtx} {ℓ : LoanId} {α₀ a t : Lifetime}
    {τ_p_0 : BC.Ty} :
    ∀ (N M : Nat) {Ω : Env} {i : Nat} {x : String} {root : Value} {Q : PathElems}
      {e : PathElem} {c : Value} {κ : BC.Ty} {P : PathElems} {μ : Option Lifetime}
      {τ_p : BC.Ty} {w : Value},
    c.adtCount = N → sizeOf κ = M →
    Env.SimInvariant D Δ (hideBase Γ γs) [] Ω →
    (∀ c ∈ Ω.upConstraints, c.longer ∉ γs) →
    Env.DeadVisiblePinnedP A Ω →
    Env.hctx (hideBase Γ γs) Ω = Θ →
    (t ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ t) →
    ¬ Ω.ProtAfterHide Γ γs t → BC.LftLe Θ (some a) (some t) →
    i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
    Cont D root Q e c κ → root.PinAlong (Q ++ e :: P) → Ω.PinnablePath t ⟨i, Q ++ e :: P⟩ →
    Read c P (.mutBorrow ℓ α₀ μ τ_p_0 τ_p w) → BC.LftLe Θ μ (some a) →
    (∀ y ∈ κ.lifetimes, ¬ BC.NormBad Θ a (some y)) →
    (∀ y ∈ κ.lifetimes, y ∈ Ω.hidden → root.InsideFoldedHidingAlong (Q ++ [e]) y) →
    ∃ Ω', Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω' ∧ Prog Ω Ω' ℓ α₀ t τ_p_0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ihM =>
  intro Ω i x root Q e c κ P μ τ_p w hN hM hinv hγ_up hdvp hΘ hAr hnp haα hcur hget hcont hpa hpin hrM
    hμ hgood hcont_hid
  have hrc : Read root (Q ++ [e]) c := hcont.read
  obtain ⟨c', out, X', hwAll, hrX', hnX', hcX', hstep, hget', hexact, hsc, hvl, hadt, hres, hu,
    hu', hrl, hmb⟩ := rc_step (A := A) hinv hdvp hcur hget (Value.PinAlong.prefix hpa) hcont hcont_hid
  set Ω₁ := Ω.update i out
  have hinv₁ : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω₁ := hstep.2.1
  have hdvp₁ : Env.DeadVisiblePinnedP A Ω₁ := hstep.2.2.2.1
  have hhid₁ : Ω₁.hidden = Ω.hidden := hstep.2.2.2.2.1
  have hanc₁ : ∀ q, q ∈ Ω₁.anchors ↔ q ∈ Ω.anchors := hstep.2.2.2.2.2.1
  have hΘ₁ : Env.hctx (hideBase Γ γs) Ω₁ = Θ := by
    rw [← hΘ]
    exact Env.hctx_congr (fun z => by rw [hhid₁]) hanc₁
  have hchain : Env.chain Ω₁ t = Env.chain Ω t :=
    Env.chain_congr_perm (fun z => by rw [hhid₁]) hanc₁ t
  have hcur₁ : i < Ω₁.curFrame.bindings.length := by
    rw [Env.curFrame_bindings_length_update]
    exact hcur
  /- the subject in the source content -/
  set H : Lifetime → Prop := fun η => η = t ∨ η ∈ Ω.chain t
  obtain ⟨x₀, root₀, hget₀, hpal⟩ := hpin
  rw [hget] at hget₀
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hget₀)
  have hpal' : root.PinnableAlong H ((Q ++ [e]) ++ P) := by
    rw [List.append_assoc, List.singleton_append]
    exact hpal
  have hpc : c.PinnableAlong H P := pinnable_suffix hpal' hrc
  have hvarAll : PathElem.var ∉ (Q ++ [e]) ++ P := by
    have := hpa.var_not_mem
    simpa using this
  have hvarP : PathElem.var ∉ P := fun h => hvarAll (List.mem_append_right _ h)
  have hvarQe : PathElem.var ∉ Q ++ [e] := fun h => hvarAll (List.mem_append_left _ h)
  obtain ⟨hmbc, hfwd⟩ := Subtype.fwd H hsc hvl
  have horig := (Subtype.origin hsc hvl).2
  obtain ⟨hrlc, hrlc'⟩ := rlTrueCount_le (fun r hr => horig r (.inl hr)) hres hu hu'
  have hrl₁ : Ω₁.rlTrueCount ≤ Ω.rlTrueCount := by omega
  have hmb₁ : Ω₁.openMbCount ≤ Ω.openMbCount := by omega
  rcases hfwd P ℓ α₀ μ τ_p_0 τ_p w hrM (pinW_of_pinnable hpc) hvarP with hlost |
    ⟨P', μ', τ_p', w', hr', hpw', hv', hle, hrlon⟩
  · /- the subject is no longer counted -/
    have hlt : Ω₁.openMbCount < Ω.openMbCount := by omega
    refine ⟨Ω₁, hstep, ?_⟩
    by_cases hrlt : Ω₁.rlTrueCount < Ω.rlTrueCount
    · exact .inl hrlt
    · exact .inr (.inl ⟨by omega, hlt⟩)
  by_cases hflip : ∃ P₁ e₁ P₂ u r, P' = P₁ ++ e₁ :: P₂ ∧ Read c' P₁ u ∧
      u.resLoanFlag = some (r, false)
  · /- the subject lies below a reserved loan that lost its current -/
    obtain ⟨P₁, e₁, P₂, u, r, rfl, hu₁, hfl⟩ := hflip
    have hrF : r ∈ c'.resFalseLoans := Read.mem_resFalseLoans hu₁ hfl
    obtain ⟨Q₁, e₂, R₂, u₀, hP₀, hu₀, hid₀⟩ :=
      hrlon r ⟨P₁, e₁, P₂, u, rfl, hu₁, by
        cases u with
        | resLoan => simp only [Value.resLoanFlag, Option.some.injEq, Prod.mk.injEq] at hfl
                     simp [Value.resLoanId, hfl.1]
        | _ => simp [Value.resLoanFlag] at hfl⟩
    have htrue := Value.resLoanFlag_of_not_pinBlocks hid₀ (hpc Q₁ e₂ R₂ u₀ hP₀ hu₀)
    have hrT : r ∈ rlT c := mem_rlT_of_read hu₀ htrue
    have hnT : r ∉ rlT c' := fun h => rlT_disjoint hu' h hrF
    have := hrlc' r hrT hnT
    exact ⟨Ω₁, hstep, .inl (by omega)⟩
  /- the subject at a pinnable path of the realized content -/
  have hpc' : c'.PinnableAlong H P' := pinnable_of_pinW hpw' fun P₁ e₁ P₂ u r hP hu₁ hfl =>
    hflip ⟨P₁, e₁, P₂, u, r, hP, hu₁, hfl⟩
  have hpa' : c'.PinAlong P' := Value.PinnableAlong.pinAlong hr' hpc' hv'
  have hrOut : Read out (Q ++ [e]) c' := hwAll.readback
  have hpinOut : out.PinnableAlong H ((Q ++ [e]) ++ P') :=
    pinnable_append (Write.pinnableAlong_leaf hwAll (pinnable_prefix hpal')) hrOut hpc'
  have hrM' : Read out ((Q ++ [e]) ++ P') (.mutBorrow ℓ α₀ μ' τ_p_0 τ_p' w') := hrOut.append hr'
  have hvarNew : PathElem.var ∉ (Q ++ [e]) ++ P' := fun h =>
    (List.mem_append.mp h).elim hvarQe hv'
  have hpaOut : out.PinAlong ((Q ++ [e]) ++ P') :=
    Value.PinnableAlong.pinAlong hrM' hpinOut hvarNew
  have hpin₁ : Ω₁.PinnablePath t ⟨i, Q ++ e :: P'⟩ :=
    ⟨x, out, hget', by
      rw [hchain]
      rw [List.append_assoc, List.singleton_append] at hpinOut
      exact hpinOut⟩
  have hinvis : ¬ Ω₁.VisiblePath ⟨i, Q ++ e :: P'⟩ := by
    rintro ⟨x', v', hv'', hvis⟩
    rw [hget'] at hv''
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv'')
    exact not_visible_of_opaque hrX' hnX' hvis
  have hl₁ : Ω₁.lookup i = some out := by simp [Env.lookup, hget']
  have hμ' : BC.LftLe Θ μ' (some a) := .trans (hΘ ▸ hle) hμ
  rcases frontier hr' hpa' with hvis | ⟨P₁, e₁, P₂, F, d, rfl, hv₁, hrF, hpF, hnF, hrd, hpd⟩
  · /- BC-visible in the realized content: the view is `none` -/
    have hcons₁ : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
    have hwf₁ : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω₁ :=
      hcons₁ ▸ hinv₁.core.wellFormedAndLive
    have hrE : EnvRead Ω₁ ⟨i, Q ++ e :: P'⟩ (.mutBorrow ℓ α₀ μ' τ_p_0 τ_p' w') :=
      .base hl₁ (by simpa using hrM')
    have hval := (hwf₁.allLive_read_hctx hrE).2.1
    rw [hΘ₁] at hval
    have hnone : μ' = none := by
      cases μ' with
      | none => rfl
      | some y =>
          refine goodBelow_none hμ' hval fun hbad => hgood y ?_ hbad
          rw [← hexact]
          refine Read.toBC_lifetimes_subset hr' hvis ?_
          simp [Value.toBC, BC.Ty.lifetimes]
    subst hnone
    exact ⟨Ω₁, hstep, .inr (.inr ⟨hrl₁, hmb₁, ⟨i, Q ++ e :: P'⟩, x, out, τ_p', w', hcur₁, hget',
      by simpa using hrM', by simpa using hpaOut, hinvis, hpin₁⟩)⟩
  /- below the first opaque node `F` of the realized content: the next container -/
  have hFsub : F.toBC.lifetimes ⊆ κ.lifetimes := hexact ▸ Read.toBC_lifetimes_subset hrF hv₁
  have hFsize : sizeOf F.toBC ≤ sizeOf κ := hexact ▸ sizeOf_toBC_le_of_visible hrF hv₁
  have hrF₂ : Read out (Q ++ e :: P₁) F := by simpa using hrOut.append hrF
  have hdc : d.adtCount ≤ c'.adtCount := adtCount_read_le
    (hrF.append (Read.cons_iff.mpr ⟨d, Value.pinChildAt_childAt hpF, .base rfl rfl⟩))
  have hpath : Q ++ e :: (P₁ ++ e₁ :: P₂) = (Q ++ e :: P₁) ++ e₁ :: P₂ := by simp
  have hpaN : out.PinAlong ((Q ++ e :: P₁) ++ e₁ :: P₂) := by
    rw [← hpath]
    simpa using hpaOut
  have hpinN : Ω₁.PinnablePath t ⟨i, (Q ++ e :: P₁) ++ e₁ :: P₂⟩ := by
    rw [← hpath]
    exact hpin₁
  have hAr₁ : t ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω₁.anchors ∧ (x ∈ Ω₁.hidden ∨ x ∈ γs)) γ t := by
    rcases hAr with h | ⟨γ, hγ, hT⟩
    · exact .inl h
    · refine .inr ⟨γ, hγ, Relation.TransGen.mono (fun _ _ h => ⟨(hanc₁ _).mpr h.1, ?_⟩) γ t hT⟩
      rw [hhid₁]
      exact h.2
  have hnp₁ : ¬ Ω₁.ProtAfterHide Γ γs t := fun h =>
    hnp ((Env.protAfterHide_congr hhid₁ hanc₁ t).mp h)
  have hwfG : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω₁ := by
    simpa only [Env.consAnonList_nil] using hinv₁.core.wellFormedAndLive
  rcases opaque_cases hpF hnF (fun T n τs vs V he => by
      subst he
      exact ((hwfG.bindingsWf _ (List.mem_of_getElem? hget')).read_at hrF₂
        hwfG.declsWf).variants_lt_length_ksb) with ⟨τ₂, hs₂, rfl, hc₂⟩ |
    ⟨T, n, hdr, τs, vs, ηs, ζ, φ, k, rfl, rfl, hkd⟩
  · /- an activated node -/
    have hcont₂ : Cont D out (Q ++ e :: P₁) .loan d τ₂ := .inl ⟨_, hrF₂, hs₂, rfl, hc₂⟩
    have hgood₂ : ∀ y ∈ τ₂.lifetimes, ¬ BC.NormBad Θ a (some y) := fun y hy =>
      hgood y (hFsub (Value.actStored_lifetimes_m473A hs₂ hy))
    have hcont_hid₂ : ∀ y ∈ τ₂.lifetimes, y ∈ Ω₁.hidden →
        out.InsideFoldedHidingAlong ((Q ++ e :: P₁) ++ [.loan]) y := fun y hy hyh => by
      have hyk : y ∈ κ.lifetimes := hFsub (Value.actStored_lifetimes_m473A hs₂ hy)
      simpa [List.append_assoc] using write_insideFoldedHidingAlong_above (R := P₁ ++ [.loan]) hwAll
        (hcont_hid y hyk (by rwa [hhid₁] at hyh))
    have hsz : sizeOf τ₂ < M := hM ▸ lt_of_lt_of_le (actStored_size hs₂) hFsize
    by_cases hlt : d.adtCount < N
    · obtain ⟨Ω₂, hst₂, hpr₂⟩ := ihN _ hlt (sizeOf τ₂) rfl rfl hinv₁
        (by simpa only [Ω₁, Env.upConstraints_update] using hγ_up) hdvp₁ hΘ₁ hAr₁ hnp₁ haα
        hcur₁ hget' hcont₂ hpaN hpinN hrd hμ' hgood₂ hcont_hid₂
      exact ⟨Ω₂, hstep.trans hst₂, hpr₂.of_le hrl₁ hmb₁⟩
    · have hdN : d.adtCount = N := by omega
      obtain ⟨Ω₂, hst₂, hpr₂⟩ := ihM _ hsz hdN rfl hinv₁
        (by simpa only [Ω₁, Env.upConstraints_update] using hγ_up) hdvp₁ hΘ₁ hAr₁ hnp₁ haα
        hcur₁ hget' hcont₂ hpaN hpinN hrd hμ' hgood₂ hcont_hid₂
      exact ⟨Ω₂, hstep.trans hst₂, hpr₂.of_le hrl₁ hmb₁⟩
  · /- a folded field: unanchored (`hidden_wf`) and headed (well-formedness) -/
    have hcons₁ : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
    have hwf₁ : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω₁ :=
      hcons₁ ▸ hinv₁.core.wellFormedAndLive
    have hhw₁ : Env.HiddenWf (hideBase Γ γs) Ω₁ := hcons₁ ▸ hinv₁.hiddenWf
    have hmem₁ : (BC.Binder.named x, out) ∈ Ω₁.bindings := List.mem_of_getElem? hget'
    have hpaF : out.PinAlong (Q ++ e :: P₁) := Value.PinAlong.prefix hpaN
    have hζ : ζ = none := Read.adt_anchor_none hhw₁ (p := (.named x, out)) hmem₁ hrF₂
      hpaF.bot_not_mem
    subst hζ
    have hwfF := Value.WellFormed.read_at_spine hrF₂ (hwf₁.bindingsWf _ hmem₁)
      (Value.PinAlong.foldedSpine _ hpaF)
    obtain ⟨T_d, hT, hcons, -, -, -, -, -, hlen, -, -, -, -⟩ := hwfF
    obtain ⟨αs, θ, rfl⟩ : ∃ αs θ, hdr = some (αs, θ) := by
      cases hdr with
      | none => exact absurd (hcons.mpr rfl) (by simp)
      | some h => exact ⟨h.1, h.2, rfl⟩
    simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
    obtain ⟨hkv, -⟩ := List.getElem?_eq_some_iff.mp hkd
    have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hkv
    have hcont₂ : Cont D out (Q ++ e :: P₁) (.field k) d
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k] :=
      .inr ⟨T, n, αs, θ, τs, vs, ηs, φ, k, T_d, hrF₂, rfl, hkd, hT, hk', rfl⟩
    have hl₁' : Ω₁.lookup i = some out := hl₁
    have hgood₂ : ∀ y ∈ (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes,
        ¬ BC.NormBad Θ a (some y) := by
      rw [← hΘ₁]
      exact Env.foldPass_fieldType_not_normBad hh hhw₁ (hcons₁ ▸ hinv₁.upWf)
        (by simpa only [Ω₁, Env.upConstraints_update] using hγ_up) hAr₁ hnp₁ (hΘ₁ ▸ haα)
        (EnvRead.mem_folds (π := ⟨i, Q ++ e :: P₁⟩) (.base hl₁' hrF₂))
        (fun y hy => by rw [hΘ₁]; exact hgood y (hFsub hy)) hk'
    have hcont_hid₂ : ∀ y ∈ (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes,
        y ∈ Ω₁.hidden → out.InsideFoldedHidingAlong ((Q ++ e :: P₁) ++ [.field k]) y :=
      fun y hy hyh => by
        rcases ABS.mem_fieldTypes_lifetimes (T := T) (List.getElem?_eq_getElem hk') hy with h | h
        · have hyk : y ∈ κ.lifetimes := hFsub (by simpa only [Value.toBC_folded_m192B] using h)
          simpa [List.append_assoc] using write_insideFoldedHidingAlong_above (R := P₁ ++ [.field k])
            hwAll (hcont_hid y hyk (by rwa [hhid₁] at hyh))
        · exact ⟨Q ++ e :: P₁, .field k, [], T, n, some (αs, θ), τs, vs, ηs, none, φ, rfl, hrF₂,
            by simpa using h⟩
    have hlt : d.adtCount < N := by
      have h1 := (adtCount_child_lt (Value.pinChildAt_childAt hpF)).2 _ _ _ _ _ _ _ _ _ rfl
      have h2 := adtCount_read_le hrF
      omega
    obtain ⟨Ω₂, hst₂, hpr₂⟩ := ihN _ hlt _ rfl rfl hinv₁
      (by simpa only [Ω₁, Env.upConstraints_update] using hγ_up) hdvp₁ hΘ₁ hAr₁ hnp₁ haα
      hcur₁ hget' hcont₂ hpaN hpinN hrd hμ' hgood₂ hcont_hid₂
    exact ⟨Ω₂, hstep.trans hst₂, hpr₂.of_le hrl₁ hmb₁⟩

end RC608

end BorrowCheck.LLBCA

end
