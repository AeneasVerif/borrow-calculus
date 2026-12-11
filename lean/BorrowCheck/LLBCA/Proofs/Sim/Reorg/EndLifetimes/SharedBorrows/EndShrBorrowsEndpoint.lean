module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrowsEnv
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Values.endHardShrBorrows_eq_map
    (Ξ : BC.LftCtx) (vs : List Value) :
    Values.endHardShrBorrows Ξ vs =
      vs.map (Value.endHardShrBorrows Ξ) := by
  induction vs with
  | nil => rfl
  | cons head tail ih =>
      simp only [Values.endHardShrBorrows, List.map_cons, ih]

private theorem BC.Ty.EndLifetimes.shrBorrow_none_left
    {Ξ : BC.LftCtx} {α : Option Lifetime}
    {τ target : BC.Ty}
    (hdead : BC.LftDead Ξ α)
    (h : BC.Ty.EndLifetimes D Ξ
      (.shrBorrow α τ) target) :
    BC.Ty.EndLifetimes D Ξ
      (.shrBorrow none τ) target := by
  cases h with
  | shrBorrowDead hsource htarget hmem' hinner =>
      injection hsource
      subst_vars
      exact .shrBorrowDead rfl rfl (.emptyDead rfl) hinner
  | shrBorrowLive hsource htarget hnot hinner =>
      injection hsource with hα hτ
      rw [BC.LftVar.monadLift_inj] at hα
      subst_vars
      exact (hnot.not_dead hdead).elim
  | _ => simp only [reduceCtorEq] at *

private theorem BC.Ty.EndLifetimes.conditional_inv
    {Ξ : BC.LftCtx} {s : SymbolicId} {left right target : BC.Ty}
    (h : BC.Ty.EndLifetimes D Ξ (.ifThenElse s left right) target) :
    ∃ left' right', target = .ifThenElse s left' right' ∧
      BC.Ty.EndLifetimes D Ξ left left' ∧
      BC.Ty.EndLifetimes D Ξ right right' := by
  cases h with
  | ifThenElse hs ht hl hr =>
      cases hs
      exact ⟨_, _, ht, hl, hr⟩
  | lit hs | var hs | tuple hs | adt hs | cons hs | mutBorrowLive hs | mutBorrowDead hs
  | shrBorrowLive hs | shrBorrowDead hs | mutLoanLive hs | mutLoanDead hs
  | shrLoanLive hs | shrLoanDead hs | resLoan hs | resBorrow hs | box hs | bot hs
  | symbolic hs | fnPtr hs | variants hs => cases hs

private theorem BC.Ty.EndLifetimes.endHardShrBorrows_left {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Α : BC.LftSet}
    {allowDead : Bool} {Ξ Γv W : BC.LftCtx}
    {v : Value} {target : BC.Ty}
    (hWΞ : ∀ α, ¬ BC.LftLive Ξ α → BC.LftDead W (some α))
    (hdW : ∀ a, BC.LftDead W a → BC.LftDead (Γ.kill Alpha) a)
    (hvalid : v.AllValidLifetimes Γv)
    (hwf : v.WellFormed D Δ W Α allowDead)
    (hend : v.toBC.EndLifetimes D (Γ.kill Alpha) target) :
    (v.endHardShrBorrows Ξ).toBC.EndLifetimes D (Γ.kill Alpha) target := by
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v target Α with
  | h n ih =>
    cases v with
    | ifThenElse s b child τ_i_0 τ =>
        have hsmall : sizeOf child < n := by simp at hsize ⊢; omega
        cases b with
        | false =>
            simp only [Value.toBC] at hend
            obtain ⟨left, right, ht, hl, hr⟩ := BC.Ty.EndLifetimes.conditional_inv hend
            have hi := ih (sizeOf child) hsmall hvalid.1 hwf.1 hr rfl
            simp only [Value.endHardShrBorrows, Value.toBC]
            exact .ifThenElse rfl ht hl hi
        | true =>
            simp only [Value.toBC] at hend
            obtain ⟨left, right, ht, hl, hr⟩ := BC.Ty.EndLifetimes.conditional_inv hend
            have hi := ih (sizeOf child) hsmall hvalid.1 hwf.1 hl rfl
            simp only [Value.endHardShrBorrows, Value.toBC]
            exact .ifThenElse rfl ht hi hr
    | resBorrow | cyclicResBorrow | activatedResLoan | activatedResBorrow | fnPtr =>
        simpa only [Value.endHardShrBorrows, Value.toBC] using hend
    | cyclicResLoan vis =>
        cases vis with
        | false | true => simpa only [Value.endHardShrBorrows, Value.toBC] using hend
    | resLoan res ℓ α₀ α p current vis β₀ β f ts =>
        cases res with
        | false =>
            cases vis with
            | false => simpa only [Value.endHardShrBorrows, Value.toBC] using hend
            | true => simpa only [Value.endHardShrBorrows, Value.toBC] using hend
        | true =>
            cases hend with
            | resLoan hs ht ha hb hp hc hf =>
                simp only [Value.toBC, BC.Ty.resLoan.injEq, BC.LftVar.monadLift_inj] at hs
                obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
                subst target
                have hc' := ih (sizeOf current) (by simp at hsize ⊢; omega)
                  hvalid.2.2.2.2.1 hwf.2.2.2.1 hc rfl
                exact .resLoan (by simp only [Value.endHardShrBorrows, Value.toBC])
                  rfl ha hb hp hc' hf
            | lit | var | tuple | adt | variants | cons | mutBorrowLive | mutBorrowDead
            | shrBorrowLive | shrBorrowDead | mutLoanLive | mutLoanDead
            | shrLoanLive | shrLoanDead | resBorrow | box | bot | symbolic | ifThenElse | fnPtr =>
                simp_all only [Value.toBC, reduceCtorEq]
    | lit =>
        exact hend
    | cyclicMutLoan =>
        exact hend
    | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current =>
        simpa only [Value.endHardShrBorrows, Value.toBC] using hend
    | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c current =>
        simpa only [Value.endHardShrBorrows, Value.toBC] using hend
    | var =>
        simpa [Value.endHardShrBorrows, Value.toBC] using hend
    | tuple vs =>
        cases hend with
        | tuple hsource htarget hlen hcomponents =>
            rename_i sourceTypes targetTypes
            simp only [Value.toBC] at hsource
            injection hsource with hsourceTypes
            subst sourceTypes
            subst target
            rw [Value.endHardShrBorrows,
              Values.endHardShrBorrows_eq_map]
            simp only [Value.toBC]
            exact BC.Ty.EndLifetimes.tuple rfl rfl
              (by simpa using hlen) (fun i hi => by
              have hiSource : i < vs.length := by
                simpa using hi
              have hiTarget : i < targetTypes.length := by
                have hiMapped :
                    i < (vs.map Value.toBC).length := by
                  simpa using hiSource
                omega
              have hcomponent :
                  BC.Ty.EndLifetimes D (Γ.kill Alpha)
                    vs[i].toBC
                    (targetTypes.get ⟨i, hiTarget⟩) := by
                convert hcomponents i (by simpa using hiSource) using 1
                · simp only [List.getElem_map]
                · simp only [List.get_eq_getElem]
              have hresult :=
                ih (sizeOf vs[i]) (by
                  have hlt := Value.getElem_size_lt vs i hiSource
                  omega)
                  (LLBCA.Values.AllValidLifetimes.get hvalid i hiSource)
                  (Values.WellFormed.get hwf i hiSource)
                  hcomponent rfl
              convert hresult using 1
              · simp only [List.getElem_map]
              · simp only [List.get_eq_getElem])
        | _ => simp_all [Value.toBC]
    | mutLoan =>
        exact hend
    | mutBorrow ℓ α₀ α τ_p_0 τ_p current =>
        have hend' :
            BC.Ty.EndLifetimes D (Γ.kill Alpha)
              (.mutBorrow α τ_p current.toBC) target := by
          simpa only [Value.toBC] using hend
        obtain ⟨targetPromise, targetCurrent, rfl,
          hendPromise, hendCurrent⟩ := hend'.mutBorrow_inv
        have hendCurrent' :=
          ih (sizeOf current) (by
            simp at hsize ⊢
            omega) hvalid.2.2.2.2 hwf.2.2.2.1 hendCurrent rfl
        by_cases hα : BC.LftDead (Γ.kill Alpha) α
        · simpa [Value.endHardShrBorrows, Value.toBC,
            BC.LftCtx.endLft, hα] using
            BC.Ty.EndLifetimes.mutBorrowDead
              rfl rfl hα hendPromise hendCurrent'
        · simpa [Value.endHardShrBorrows, Value.toBC,
            BC.LftCtx.endLft, hα] using
            BC.Ty.EndLifetimes.mutBorrowLive
              rfl rfl (BC.LftLiveOpt.of_not_dead (by simpa using hα)) hendPromise hendCurrent'
    | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
        cases ov with
        | none => exact hend
        | some _ => simpa only [Value.endHardShrBorrows, Value.toBC] using hend
    | virtualMutLoan =>
        simpa [Value.endHardShrBorrows, Value.toBC] using hend
    | fakeMutLoan α current =>
        have hend' :
            BC.Ty.EndLifetimes D (Γ.kill Alpha)
              (.mutLoan α current.toBC) target := by
          simpa only [Value.toBC] using hend
        obtain ⟨targetCurrent, rfl, hendCurrent⟩ :=
          hend'.mutLoan_inv
        have hendCurrent' :=
          ih (sizeOf current) (by
            simp at hsize ⊢
            omega) hvalid.2 hwf hendCurrent rfl
        by_cases hα : BC.LftDead (Γ.kill Alpha) α
        · simpa [Value.endHardShrBorrows, Value.toBC,
            BC.LftCtx.endLft, hα] using
            BC.Ty.EndLifetimes.mutLoanDead
              rfl rfl hα hendCurrent'
        · simpa [Value.endHardShrBorrows, Value.toBC,
            BC.LftCtx.endLft, hα] using
            BC.Ty.EndLifetimes.mutLoanLive
              rfl rfl (BC.LftLiveOpt.of_not_dead (by simpa using hα)) hendCurrent'
    | shrLoan vis ℓ α current =>
        cases vis with
        | false =>
            /- `toBC`'s hidden-SL case erases the wrapper on both sides, so the
               BC derivation is the payload's verbatim and the index is
               unchanged. -/
            have hend' :
                BC.Ty.EndLifetimes D (Γ.kill Alpha) current.toBC target := by
              simpa only [Value.toBC] using hend
            have hendCurrent' :=
              ih (sizeOf current) (by
                simp at hsize ⊢
                omega) hvalid.2 (by simpa using hwf.2) hend' rfl
            simpa only [Value.endHardShrBorrows, Value.toBC] using
              hendCurrent'
        | true =>
            have hend' :
                BC.Ty.EndLifetimes D (Γ.kill Alpha)
                  (.shrLoan α current.toBC) target := by
              simpa only [Value.toBC] using hend
            obtain ⟨targetCurrent, rfl, hendCurrent⟩ :=
              hend'.shrLoan_inv
            have hendCurrent' :=
              ih (sizeOf current) (by
                simp at hsize ⊢
                omega) hvalid.2 (by simpa using hwf.2) hendCurrent rfl
            by_cases hα : BC.LftDead (Γ.kill Alpha) α
            · simpa [Value.endHardShrBorrows, Value.toBC,
                BC.LftCtx.endLft, hα] using
                BC.Ty.EndLifetimes.shrLoanDead
                  rfl rfl hα hendCurrent'
            · simpa [Value.endHardShrBorrows, Value.toBC,
                BC.LftCtx.endLft, hα] using
                BC.Ty.EndLifetimes.shrLoanLive
                  rfl rfl (BC.LftLiveOpt.of_not_dead (by simpa using hα)) hendCurrent'
    | shrBorrow ℓ α₀ τ₀ α τ =>
        by_cases! hα₀ : ¬ BC.LftLive Ξ α₀
        · have hαDead : BC.LftDead (Γ.kill Alpha) α :=
            hdW _ ((hWΞ α₀ hα₀).leDead hwf.1)
          have hend' :
              BC.Ty.EndLifetimes D (Γ.kill Alpha)
                (.shrBorrow α τ) target := by
            simpa only [Value.toBC] using hend
          simpa [Value.endHardShrBorrows, hα₀, Value.toBC] using
            BC.Ty.EndLifetimes.shrBorrow_none_left hαDead hend'
        · simpa [Value.endHardShrBorrows, hα₀] using hend
    | deadShrBorrow α τ₀ τ ov =>
        cases ov with
        | none => exact hend
        | some _ => simpa only [Value.endHardShrBorrows, Value.toBC] using hend
    | box current =>
        have hlt : sizeOf current < n := by
          simp at hsize ⊢
          omega
        change current.AllValidLifetimes Γv at hvalid
        change current.WellFormed D Δ W Α allowDead at hwf
        cases hend with
        | box hsource htarget hendCurrent =>
            simp only [Value.toBC] at hsource
            injection hsource
            subst_vars
            simpa only [Value.endHardShrBorrows, Value.toBC] using
              BC.Ty.EndLifetimes.box rfl rfl
                (ih (sizeOf current) hlt
                  hvalid hwf hendCurrent rfl)
        | _ => simp_all [Value.toBC]
    | bot inner τ =>
        cases inner with
        | none => exact hend
        | some current =>
            simpa [Value.endHardShrBorrows, Value.toBC] using hend
    | adt T index cons αs τs vs =>
        have hsmaller : ∀ k (hk : k < vs.length), sizeOf vs[k] < n := by
          intro k hk
          have hlt := Values.getElem_sizeOf_lt vs k hk
          simp at hsize
          omega
        cases cons with
        | false =>
            /- A folded ADT's image ignores its fields. -/
            cases αs with
            | none => simpa [Value.endHardShrBorrows, Value.toBC] using hend
            | some hdr =>
                obtain ⟨lfts, θ₀⟩ := hdr
                simpa [Value.endHardShrBorrows, Value.toBC] using hend
        | true =>
            cases hend with
            | cons hsource htarget hlenτ hcomponentsτ hlenυ
                hcomponentsυ =>
                rename_i targetTypes targetFields
                simp only [Value.toBC] at hsource
                injection hsource with _ _ hτs' hvs
                subst_vars
                rw [Value.endHardShrBorrows,
                  Values.endHardShrBorrows_eq_map]
                simp only [Value.toBC]
                refine BC.Ty.EndLifetimes.cons rfl rfl hlenτ
                  hcomponentsτ (by simpa using hlenυ)
                  (fun k hk => ?_)
                have hkSource : k < vs.length := by simpa using hk
                have hcomponent :=
                  hcomponentsυ k (by simpa using hkSource)
                simp only [List.getElem_map] at hcomponent ⊢
                exact ih (sizeOf vs[k]) (hsmaller k hkSource)
                  (hvalid.read (.fieldAdt rfl (List.getElem?_eq_getElem hkSource)
                    rfl (.base rfl rfl)))
                  (Values.WellFormed.get hwf.adt_values k hkSource)
                  hcomponent rfl
            | _ => simp_all [Value.toBC]
    | variants T index τs vs V =>
        have hsmaller : ∀ k (hk : k < vs.length), sizeOf vs[k] < n := by
          intro k hk
          have hlt := Values.getElem_sizeOf_lt vs k hk
          simp at hsize
          omega
        have hlook : ∀ (a : List BC.Ty) m, BC.Variants.lookup (V.set index (some a)) m =
            if m = index ∧ index < V.length then some a else BC.Variants.lookup V m := by
          intro a m
          by_cases hm : m = index
          · subst hm
            by_cases hi : m < V.length
            · rw [BC.Variants.lookup_set_self (V := V) hi, if_pos ⟨rfl, hi⟩]
            · rw [List.set_eq_of_length_le (by omega), if_neg (fun h => hi h.2)]
          · rw [BC.Variants.lookup_set_ne hm, if_neg (fun h => hm h.1)]
        cases hend with
        | variants hsource htarget hlenτ hcompat hV hnone hlens hends =>
            rename_i τs' V'
            simp only [Value.toBC] at hsource
            injection hsource with _ hτs hV₀
            subst_vars
            rw [Value.endHardShrBorrows, Values.endHardShrBorrows_eq_map]
            simp only [Value.toBC]
            refine BC.Ty.EndLifetimes.variants rfl rfl hlenτ hcompat (by simpa using hV)
              (fun m => ?_) (fun m υs υs' hm => ?_) (fun m υs υs' hm k hk hk' => ?_)
            · have h := hnone m
              rw [hlook] at h ⊢
              by_cases hc : m = index ∧ index < V.length
              · rw [if_pos hc] at h ⊢
                simpa using h
              · rw [if_neg hc] at h ⊢
                exact h
            · obtain ⟨h₁, h₂⟩ := hm
              rw [hlook] at h₁
              by_cases hc : m = index ∧ index < V.length
              · rw [if_pos hc] at h₁
                cases h₁
                have hl := hlens m _ υs' ⟨by rw [hlook, if_pos hc], h₂⟩
                simpa using hl
              · rw [if_neg hc] at h₁
                exact hlens m υs υs' ⟨by rw [hlook, if_neg hc]; exact h₁, h₂⟩
            · obtain ⟨h₁, h₂⟩ := hm
              rw [hlook] at h₁
              by_cases hc : m = index ∧ index < V.length
              · rw [if_pos hc] at h₁
                cases h₁
                have hkSource : k < vs.length := by simpa using hk
                have hcomponent := hends m _ υs' ⟨by rw [hlook, if_pos hc], h₂⟩ k
                  (by simpa using hkSource) hk'
                simp only [List.getElem_map] at hcomponent ⊢
                exact ih (sizeOf vs[k]) (hsmaller k hkSource)
                  (hvalid.read (.fieldVariants rfl (List.getElem?_eq_getElem hkSource)
                    rfl (.base rfl rfl)))
                  (Values.WellFormed.get hwf.2.2 k hkSource)
                  hcomponent rfl
              · rw [if_neg hc] at h₁
                exact hends m υs υs' ⟨by rw [hlook, if_neg hc]; exact h₁, h₂⟩ k hk hk'
        | _ => simp_all [Value.toBC]

private theorem bindingsToBC_endHardShrBorrows_endLifetimes {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {allowDead : Bool} {Ξ Γv W : BC.LftCtx}
    (hWΞ : ∀ α, ¬ BC.LftLive Ξ α → BC.LftDead W (some α))
    (hdW : ∀ a, BC.LftDead W a → BC.LftDead (Γ.kill Alpha) a) :
    ∀ (bl : List (Binder × Value)),
      (∀ p ∈ bl, p.2.AllValidLifetimes Γv) →
      (∀ p ∈ bl, p.2.WellFormed D Δ W ∅ allowDead) →
      ∀ targets : List (String × BC.Ty),
        BC.Env.EndLifetimes D (Γ.kill Alpha) ⟨bindingsToBC bl⟩ ⟨targets⟩ →
        BC.Env.EndLifetimes D (Γ.kill Alpha)
          ⟨bindingsToBC
            (bl.map (fun p => (p.1, p.2.endHardShrBorrows Ξ)))⟩
          ⟨targets⟩ := by
  intro bl
  induction bl with
  | nil =>
      intro _ _ _ hend
      exact hend
  | cons p bl ih =>
      intro hvalid hbindingsWf targets hend
      obtain ⟨binder, value⟩ := p
      cases binder with
      | anon =>
          simp only [List.map_cons, bindingsToBC, List.filterMap_cons] at hend ⊢
          exact ih
            (fun p hp => hvalid p (by simp [hp]))
            (fun p hp => hbindingsWf p (by simp [hp]))
            targets hend
      | named x =>
          simp only [List.map_cons, bindingsToBC, List.filterMap_cons] at hend ⊢
          cases hend with
          | cons hhead htail =>
              exact .cons
                ⟨hhead.1,
                  BC.Ty.EndLifetimes.endHardShrBorrows_left hWΞ hdW
                    (hvalid (.named x, value) (by simp))
                    (hbindingsWf (.named x, value) (by simp))
                    hhead.2⟩
                (ih
                  (fun p hp => hvalid p (by simp [hp]))
                  (fun p hp => hbindingsWf p (by simp [hp]))
                  _ htail)

/-- BC only ever sees the current frame, so the batch drop of the hard shared
    borrows acts on `Ω.toBC` binding by binding through
    `Env.curFrame_bindings_endHardShrBorrows`. -/
theorem BC.Env.EndLifetimes.endHardShrBorrows_left {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {target : BC.Env}
    (_hdead : ∀ α, ¬ BC.LftLive (Γ.kill Alpha) α →
      BC.LftDead (Γ.kill Alpha) (some α))
    (hvalid : Ω.AllValidLifetimes Γ)
    (hwf : Ω.WellFormed D Δ (Γ.kill Alpha) true)
    (hend : BC.Env.EndLifetimes D (Γ.kill Alpha) Ω.toBC target) :
    BC.Env.EndLifetimes D (Γ.kill Alpha)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)).toBC target := by
  cases target with
  | mk targets =>
      unfold Env.toBC at hend ⊢
      rw [Env.curFrame_bindings_endHardShrBorrows]
      exact bindingsToBC_endHardShrBorrows_endLifetimes (allowDead := true)
        (fun _ h => .dead rfl h)
        (fun a h => by
          cases h with
          | dead hdeq hn => cases hdeq; exact .dead rfl fun hl => hn ((Env.hctx_live_mem_iff _ _ _).2 (.inl hl))
          | emptyDead hdeq => cases hdeq; exact .emptyDead rfl)
        Ω.curFrame.bindings
        (fun p hp => hvalid p (Env.mem_bindings_of_mem_curFrame hp))
        (fun p hp => hwf.bindingsWf p (Env.mem_bindings_of_mem_curFrame hp))
        targets hend

end BorrowCheck.LLBCA

end
