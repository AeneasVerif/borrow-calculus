module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.PinRun447
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndKitCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.OuterAnchExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.OuterRevealedExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.RunArrival
public import BorrowCheck.LLBCA.Proofs.Typing.HasTypeEndLifetimes
public import BorrowCheck.LLBCA.Proofs.StrongToWeak

/-!
# Stage (E) after the End run: the metadata End and the closing drop (round m451A)

`reports/bc3-wA-m451.md`. Round m447A proved the pinning invariant `Env.PinInv_m447A` (every
pinnable subject of a relevant root has a forgettable ancestor-or-self in the phase context `Ξ`
or an entry cover `EC`) at every state of the checked End run. The End's two closing sub-phases
keep it:

* the metadata End (`Env.PinInv_m447A.endLifetimes_m451A`): a subject after it was one before
  (same kinds, same initial lifetime, pin blockers kept, `Value.EndLifetimes.pinBlocks_m149A`); a
  cover node's image is below the End of its BC view (`Value.EndLifetimes.toBCSubtype`), which is
  forgettable (`BC.Forgettable.endLifetimesCtx_image`, in the same context: the End's context is
  `Ξ` itself);
* the closing drop of the hidden shared loans at `∅` (`Env.PinInv_m447A.dropDeadHidden_m451A`):
  a subject after it was one before along the corresponding path (`Read.dropDeadHidden_corr`; the
  erased loans block nothing, every other node keeps its pin-blocking,
  `DropCorr.prefix_back_m451A`); a cover node keeps its BC view at a prefix of the new path
  (`DropCorr.read_prefix_fwd`); the entry cover is read at the corresponding source path
  (`Env.ECDrop_m451A`).

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ### The metadata End -/

/-- **The pinning invariant across the metadata End** (round m451A): in the End's own context `Ξ`
    (`hΞ`), with the bindings well formed there. -/
theorem Env.PinInv_m447A.endLifetimes_m451A {Ξ : BC.LftCtx} {R : Nat → Prop}
    {EC : Path → Prop} {g : Lifetime → Prop} {H : Lifetime → Lifetime → Prop} {Γk : BC.LftCtx}
    {Ω Ω' : Env} (hD : D.WellFormed) (hJ : Env.PinInv_m447A D Δ Ξ R EC g H Ω)
    (hend : Env.EndLifetimes D Γk Ω Ω') (hΞ : Env.hctx Γk Ω = Ξ)
    (hwf : ∀ p ∈ Ω.bindings, ∃ (Α : BC.LftSet) (ad : Bool), p.2.WellFormed D Δ Ξ Α ad) :
    Env.PinInv_m447A D Δ Ξ R EC g H Ω' := by
  intro π hR hs
  have hs₀ : Env.PinSubj_m447A g H Ω π := by
    obtain ⟨ℓ, α₀, α, τ_p_0, τ_p, w, hr, hg, hvar, hpin⟩ := hs
    obtain ⟨v, hv, hve⟩ := hend.read_right hr
    obtain ⟨τ_p_0', τ_p', w₀, rfl⟩ := Value.EndLifetimes.inv_mb_m149A hve
    refine ⟨ℓ, α₀, α, τ_p_0', τ_p', w₀, hv, hg, hvar, fun P₁ e P₂ y hP hy hb => ?_⟩
    obtain ⟨y', hy', hye⟩ := hend.read_left hy
    exact hpin P₁ e P₂ y' hP hy' (hye.pinBlocks_m149A _ hb)
  rcases hJ π hR hs₀ with ⟨Q, R', c, Α, inside, hπ, hc, hf⟩ | hec
  · obtain ⟨c', hc', hce⟩ := hend.read_left hc
    rw [hΞ] at hce
    obtain ⟨b, r, hb, hrd⟩ := hc.binding_m47w3
    obtain ⟨Α₀, ad, hwr⟩ := hwf _ (List.mem_of_getElem? hb)
    obtain ⟨Α₁, hwc⟩ := hwr.read hrd hD
    have hcbw : c.toBC.WellFormed D Δ.toBC := (hwc.weak hD).toBCWF
    obtain ⟨τ_c, hendc⟩ := BC.Ty.exists_endLifetimes hD Ξ c.toBC hcbw
    have hsub : BC.Subtype D Δ.toBC Ξ ∅ c'.toBC τ_c :=
      Value.EndLifetimes.toBCSubtype hD hce hcbw.toL hcbw.closed hendc
    have hfi := BC.Forgettable.endLifetimesCtx_image hD (BC.EndCtx.refl Ξ) hf hcbw hendc
    exact .inl ⟨Q, R', c', _, inside, hπ, hc',
      BC.Forgettable.of_subtype (BC.Subtype.of_empty_alpha hsub) hfi⟩
  · exact .inr hec

/-! ### The closing drop -/

/-- An erased hidden shared loan blocks no pinning. -/
theorem Value.shrLoanNone_not_pinBlocks_m451A {ℓ : LoanId} {w : Value} {K : Lifetime → Prop}
    (h : (Value.shrLoan false ℓ none w).PinBlocks K) : False := by
  simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at h

/-- **The drop keeps the pin-blocking of a node it does not erase.** -/
theorem Value.dropDeadHidden_pinBlocks_m451A {v : Value}
    (hv : ∀ ℓ w, v ≠ .shrLoan false ℓ none w) (K : Lifetime → Prop) :
    v.dropDeadHidden.PinBlocks K ↔ v.PinBlocks K := by
  cases v with
  | shrLoan vis ℓ α w =>
      cases vis with
      | true =>
          cases α with
          | none => simp [Value.dropDeadHidden, Value.PinBlocks, Value.ownHidden, Value.foldInfo]
          | some a => simp [Value.dropDeadHidden, Value.PinBlocks, Value.ownHidden, Value.foldInfo]
      | false =>
          cases α with
          | none => exact absurd rfl (hv ℓ w)
          | some a => simp [Value.dropDeadHidden, Value.PinBlocks, Value.ownHidden, Value.foldInfo]
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v? =>
      cases v? with
      | none => exact Iff.rfl
      | some u => exact Iff.rfl
  | deadShrBorrow α τ₀ τ v? =>
      cases v? with
      | none => exact Iff.rfl
      | some u => exact Iff.rfl
  | bot v? τ =>
      cases v? with
      | none => exact Iff.rfl
      | some u => exact Iff.rfl
  | resLoan res =>
      cases res with
      | false => exact Iff.rfl
      | true => simp [Value.dropDeadHidden, Value.PinBlocks, Value.ownHidden, Value.foldInfo]
  | adt => simp [Value.dropDeadHidden, Value.PinBlocks, Value.ownHidden, Value.foldInfo]
  | lit | fnPtr | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | var | tuple | variants | mutLoan | mutBorrow | pinnedMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrBorrow | box | ifThenElse =>
      simp [Value.dropDeadHidden, Value.PinBlocks, Value.ownHidden, Value.foldInfo]

/-- A drop correspondence inserts only `loan` steps: no `var` step appears in the source path
    unless in the target one. -/
theorem DropCorr.var_m451A {v t : Value} {Q' Q : PathElems} (h : DropCorr v t Q' Q)
    (hQ : PathElem.var ∉ Q) : PathElem.var ∉ Q' := by
  induction h with
  | nil => simp
  | same => exact hQ
  | erase _ ih =>
      simpa using ih hQ
  | step _ _ _ _ ih =>
      simp only [List.mem_cons, not_or] at hQ ⊢
      exact ⟨hQ.1, ih hQ.2⟩

/-- **Back along a drop correspondence, a node strictly above the source path** is an erased
    hidden shared loan, or has an image strictly above the target path with the same
    pin-blocking. -/
theorem DropCorr.prefix_back_m451A {v t : Value} {Q' Q : PathElems} (h : DropCorr v t Q' Q) :
    ∀ {P₁ : PathElems} {e : PathElem} {P₂ : PathElems} {y : Value}, Q' = P₁ ++ e :: P₂ →
      Read v P₁ y → (∃ ℓ w, y = .shrLoan false ℓ none w) ∨
        ∃ (A : PathElems) (e' : PathElem) (B : PathElems) (y' : Value), Q = A ++ e' :: B ∧
          Read t A y' ∧ ∀ K, y'.PinBlocks K ↔ y.PinBlocks K := by
  induction h with
  | nil =>
      intro P₁ e P₂ y hQ _
      exact absurd hQ.symm (by simp)
  | same =>
      intro P₁ e P₂ y hQ hy
      exact .inr ⟨P₁, e, P₂, y, hQ, hy, fun _ => Iff.rfl⟩
  | @erase ℓ w Q' Q _ ih =>
      intro P₁ e P₂ y hQ hy
      cases P₁ with
      | nil =>
          obtain rfl := Read.det hy (.base rfl rfl)
          exact .inl ⟨ℓ, w, rfl⟩
      | cons e₀ P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hQ
          obtain ⟨rfl, hQ⟩ := hQ
          obtain ⟨c, hc, hcy⟩ := Read.cons_iff.mp hy
          cases hc
          exact ih hQ hcy
  | @step v c d e₀ Q' Q hv hc hd _ ih =>
      intro P₁ e P₂ y hQ hy
      cases P₁ with
      | nil =>
          have hyv : y = v := Read.det hy (.base rfl rfl)
          exact .inr ⟨[], e₀, Q, v.dropDeadHidden, rfl, .base rfl rfl, fun K => by
            rw [hyv]
            exact Value.dropDeadHidden_pinBlocks_m451A hv K⟩
      | cons e₁ P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hQ
          obtain ⟨rfl, hQ⟩ := hQ
          obtain ⟨c', hc', hcy⟩ := Read.cons_iff.mp hy
          rw [hc] at hc'
          cases hc'
          rcases ih hQ hcy with h | ⟨A, e', B, y', hQ', hA, hiff⟩
          · exact .inl h
          · exact .inr ⟨e₀ :: A, e', B, y', by rw [hQ']; rfl,
              Read.cons_iff.mpr ⟨d, hd, hA⟩, hiff⟩

/-- Proof-only (round m451A): **the entry cover after the closing drop**: read at the source path
    corresponding to the dropped one. -/
def Env.ECDrop_m451A (Ω : Env) (EC : Path → Prop) (π : Path) : Prop :=
  ∃ (b : BC.Binder) (r : Value) (P₀ : PathElems), Ω.bindings[π.pos]? = some (b, r) ∧
    DropCorr r r.dropDeadHidden P₀ π.projs ∧ EC ⟨π.pos, P₀⟩

/-- **The pinning invariant across the closing drop** (round m451A), with the entry cover read
    at the corresponding source path. -/
theorem Env.PinInv_m447A.dropDeadHidden_m451A {Ξ : BC.LftCtx} {R : Nat → Prop}
    {EC : Path → Prop} {g : Lifetime → Prop} {H : Lifetime → Lifetime → Prop} {Ω : Env}
    (hJ : Env.PinInv_m447A D Δ Ξ R EC g H Ω) :
    Env.PinInv_m447A D Δ Ξ R (Env.ECDrop_m451A Ω EC) g H Ω.dropDeadHidden := by
  rintro ⟨p, Q⟩ hR ⟨ℓ, α₀, α, τ_p_0, τ_p, w, hr, hg, hvar, hpin⟩
  obtain ⟨root', hl, hrd⟩ : ∃ r, Ω.dropDeadHidden.lookup p = some r ∧
      Read r Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    cases hr with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  have hget : ∃ b r, Ω.bindings[p]? = some (b, r) ∧ root' = r.dropDeadHidden := by
    simp only [Env.lookup, Env.bindings_dropDeadHidden, List.getElem?_map] at hl
    obtain ⟨⟨b, r⟩, hbr, hroot⟩ := Option.map_eq_some_iff.mp
      (Option.map_map _ _ _ ▸ hl)
    exact ⟨b, r, hbr, by simpa using hroot.symm⟩
  obtain ⟨b, r, hbr, rfl⟩ := hget
  have hlr : Ω.lookup p = some r := by simp [Env.lookup, hbr]
  obtain ⟨Q', u', hr', hcorr, hu⟩ := Read.dropDeadHidden_corr Q hrd
  obtain ⟨c', rfl⟩ : ∃ c', u' = .mutBorrow ℓ α₀ α τ_p_0 τ_p c' := by
    rcases hu with hu | ⟨hu, hx⟩
    · exact ⟨w, hu.symm⟩
    · cases u' with
      | mutBorrow =>
          simp only [Value.dropDeadHidden, Value.mutBorrow.injEq] at hu
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hu
          exact ⟨_, rfl⟩
      | shrLoan vis ℓ' a w' =>
          cases vis with
          | false =>
            cases a with
            | none => exact absurd rfl (hx ℓ' w')
            | some => simp [Value.dropDeadHidden] at hu
          | true => cases a with | none | some => simp [Value.dropDeadHidden] at hu
      | bot v =>
          cases v with | none | some => simp [Value.dropDeadHidden] at hu
      | _ => simp [Value.dropDeadHidden] at hu
  have hs₀ : Env.PinSubj_m447A g H Ω ⟨p, Q'⟩ := by
    refine ⟨ℓ, α₀, α, τ_p_0, τ_p, c', .base hlr hr', hg, hcorr.var_m451A hvar,
      fun P₁ e P₂ y hP hy hb => ?_⟩
    have hy' : Read r P₁ y := (EnvRead.root_iff_m380A hlr).mp hy
    rcases hcorr.prefix_back_m451A hP hy' with ⟨ℓ', w', rfl⟩ | ⟨A, e', B, y', hQ, hA, hiff⟩
    · exact Value.shrLoanNone_not_pinBlocks_m451A hb
    · exact hpin A e' B y' hQ ((EnvRead.root_iff_m380A hl).mpr hA) ((hiff _).mpr hb)
  rcases hJ ⟨p, Q'⟩ hR hs₀ with ⟨A, B, c, Α, ins, hAB, hc, hf⟩ | hec
  · have hc' : Read r A c := (EnvRead.root_iff_m380A hlr).mp hc
    obtain ⟨A', B', w', hQ, hw', hto⟩ := hcorr.read_prefix_fwd hAB hc'
    exact .inl ⟨A', B', w', Α, ins, hQ, (EnvRead.root_iff_m380A hl).mpr hw', by rw [hto]; exact hf⟩
  · exact .inr ⟨b, r, Q', hbr, hcorr, hec⟩

/-! ### The walk's start -/

/-- **Stage (E) at the start of the post-phase walk** (round m451A): the pinning invariant at the
    End run's exit `Ω_f`, carried across the metadata End and the closing drop, in the phase
    context `kill(Γ, Α)^Ω` (the context of the walk too: `Env.EndLifetimes.hctx_eq`,
    `Env.hctx_dropDeadHidden`), with the entry cover read at the source paths of the drop. -/
theorem ReorgEnd.pinStart_m451A {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω_b Ω_f Ω' : Env} {Ω'_r : BC.Env} {R : Nat → Prop} {EC : Path → Prop}
    {g : Lifetime → Prop} {H : Lifetime → Lifetime → Prop}
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω')
    (hJ : Env.PinInv_m447A D Δ (Env.hctx (Γ.kill Alpha) Ω) R EC g H Ω_f) :
    Env.PinInv_m447A D Δ (Env.hctx (Γ.kill Alpha) Ω) R (Env.ECDrop_m451A Ω' EC) g H
      Ω'.dropDeadHidden := by
  have hD : D.WellFormed := hinvf.wellFormed.declsWf
  have htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_f :=
    (ShrEnvEnd.reorgEnd hbatch).trans hsteps.toReorgEnd
  have hΞf : Env.hctx (Γ.kill Alpha) Ω_f = Env.hctx (Γ.kill Alpha) Ω :=
    id (ReorgEnd.hctx_eq htr)
  have hwf : ∀ p ∈ Ω_f.bindings, ∃ (Α : BC.LftSet) (ad : Bool),
      p.2.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) Α ad :=
    fun p hp => ⟨∅, true, hΞf ▸ hinvf.wellFormed.bindingsWf p hp⟩
  exact (hJ.endLifetimes_m451A hD hend hΞf hwf).dropDeadHidden_m451A

end BorrowCheck.LLBCA

end
