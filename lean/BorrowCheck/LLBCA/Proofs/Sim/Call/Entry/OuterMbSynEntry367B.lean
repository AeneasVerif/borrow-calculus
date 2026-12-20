module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterMbSynKit367B
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesRewriteLow

@[expose] public section

/-! # `outer_mb_syn` at the entry of a call body (round m367B, B2 entry)

Proof-only (`reports/bc3-wB-m367.md`; round B2 of `reports/bc3-wI-m353.md`, D1 of its cp. 3,
`Env.outerMbSyn_entryCur_m353I` of m353I's `Tests/M353IEntryScratch.lean`, ported). At a call
every caller-live lifetime becomes frozen in the callee (`Γ.freeze`), and every binding of the
caller (its current frame and the frames below it) becomes a binding of a frame below the callee's.
A caller mutable borrow on a folded spine, outside every fold hiding its initial lifetime's chain,
is at a PINNABLE position (`Value.pinnableAlong_of_spine_m367B`); by L7.2 (`hidden_pinned` 2,
stored) its initial lifetime, when hidden, is protected, i.e. reached from a caller-live lifetime,
i.e. frozen-reached in the callee; when not hidden it is caller-live (validity), i.e. frozen in the
callee. So the callee's class is empty at the entry, in every outer frame: no realization step is
needed (`Env.OuterMbSyn_m353I.entry_m367B`). -/

namespace BorrowCheck.LLBCA

/-- On a folded spine, with no strict prefix reading a value whose own hidden list meets `H`, the
    path is pinnable for `H` (`Value.FoldedSpineAlong.blocker_ownHidden_m112D`). -/
theorem Value.pinnableAlong_of_spine_m367B {H : Lifetime → Prop} {root : Value} {P : PathElems}
    (hsp : root.FoldedSpineAlong P)
    (hno : ∀ P₁ e P₂ w', P = P₁ ++ e :: P₂ → Read root P₁ w' → ¬ ∃ η ∈ w'.ownHidden, H η) :
    root.PinnableAlong H P := by
  intro P₁ e P₂ w' hP hr₁ hblk
  rw [hP] at hsp
  exact hno P₁ e P₂ w' hP hr₁ (Value.FoldedSpineAlong.blocker_ownHidden_m112D hsp hr₁ hblk)

/-- **`outer_mb_syn` at the entry of a call body** (D1 of m353I, all frames): the target's outer
    bindings are bindings of the caller's state `E` (`hs`); `Γ₁` freezes the caller's live and
    frozen lifetimes (`hlive`, `hfr`); the push keeps the anchor pairs and the hidden lifetimes
    (`hA`, `hH`). L7.2 at `E` (`hp2`), validity of the initial lifetimes (`hval`) and "no
    constructed value hides a lifetime" (`hcons`, well-formedness) give the clause. -/
theorem Env.OuterMbSyn_m353I.entry_m367B {Γ Γ₁ : BC.LftCtx} {E Ω₁ : Env}
    (hp2 : Env.HiddenPinned2 Γ E) (hp2V : Env.CurHiddenPinned2V Γ E)
    (homb : Env.OuterMbSyn_m353I Γ E)
    (hval : ∀ (k : Nat) (x : String) root P ℓ α₀ α τ_p_0 τ_p w,
      E.bindings[k]? = some (BC.Binder.named x, root) →
      Read root P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (α₀ ∈ Γ.live ∨ α₀ ∈ E.hidden) ∧ ∀ a, α = some a → a ∈ Γ.live ∨ a ∈ E.hidden)
    (hcons : ∀ (k : Nat) (x : String) root P T n αs τs vs ηs ζ φ,
      E.bindings[k]? = some (BC.Binder.named x, root) →
      Read root P (.adt T n true αs τs vs ηs ζ φ) → ηs = [])
    (hlive : Γ.live ⊆ Γ₁.frozen)
    (hA : ∀ p ∈ E.anchors, p ∈ Ω₁.anchors) (hH : ∀ x ∈ E.hidden, x ∈ Ω₁.hidden)
    (hs : ∀ j, Ω₁.curFrame.bindings.length ≤ j → ∃ k : Nat, Ω₁.bindings[j]? = E.bindings[k]?) :
    Env.OuterMbSyn_m353I Γ₁ Ω₁ := by
  intro j x root P ℓ α₀ α τ_p_0 τ_p w hj hb hr
  obtain ⟨k, hk⟩ := hs j hj
  rw [hk] at hb
  have hch : ∀ a, Env.chain E a ⊆ Env.chain Ω₁ a := Env.chain_sub_m354A hH hA
  have hfrsub : Γ.frozen ⊆ Γ₁.frozen := fun a ha => hlive (Γ.frozenLive ha)
  have hfrzsub : Env.frz Γ E ⊆ Env.frz Γ₁ Ω₁ := Env.frz_mono_of_anchors hfrsub hA
  constructor
  · intro hfr hfrz
    by_cases hfold : ∃ P₁ e P₂ w', P = P₁ ++ e :: P₂ ∧ Read root P₁ w' ∧
        ∃ η ∈ w'.ownHidden, (η = α₀ ∨ η ∈ E.chain α₀)
    · obtain ⟨P₁, e, P₂, w', hP, hr₁, η, hη, hηc⟩ := hfold
      obtain ⟨T, n, cons, αs, τs, vs, ηs, ζ, φ, rfl, hηs⟩ := Value.ownHidden_mem hη
      cases cons with
      | true =>
          have := hcons k x root P₁ T n αs τs vs ηs ζ φ hb hr₁
          subst this
          simp at hηs
      | false =>
          refine .inr ⟨P₁, e, P₂, T, n, αs, τs, vs, ηs, ζ, φ, hP, hr₁, ?_⟩
          rcases hηc with rfl | hc
          · exact .inl hηs
          · exact .inr ⟨η, hηs, hch α₀ hc⟩
    · by_cases hsp : root.FoldedSpineAlong P
      · exfalso
        rcases (hval k x root P ℓ α₀ α τ_p_0 τ_p w hb hr).1 with hl | hh
        · exact hfr (hlive hl)
        · have hpin : E.PinnablePath α₀ ⟨k, P⟩ :=
            ⟨x, root, hb, Value.pinnableAlong_of_spine_m367B hsp fun P₁ e P₂ w' hP hr₁ hex =>
              hfold ⟨P₁, e, P₂, w', hP, hr₁, hex⟩⟩
          have hprot : α₀ ∈ Env.prot Γ E :=
            hp2 ⟨k, P⟩ ℓ α₀ α τ_p_0 τ_p w (.base (by simp [Env.lookup, hb]) hr) hpin hh
          exact hfrz (Env.frz_mono_of_anchors (Γ := Γ₁) (Γ' := Γ₁) subset_rfl hA
            (Env.reach_mono hlive hprot))
      · exact .inl hsp
  · intro a rfl hfr hfrz
    by_cases hcur : k < E.curFrame.bindings.length
    · by_cases hfold : ∃ P₁ e P₂ w', P = P₁ ++ e :: P₂ ∧ Read root P₁ w' ∧
          ∃ η ∈ w'.ownHidden, (η = a ∨ η ∈ E.chain a)
      · obtain ⟨P₁, e, P₂, w', hP, hr₁, η, hη, hηc⟩ := hfold
        obtain ⟨T, n, cons, αs, τs, vs, ηs, ζ, φ, rfl, hηs⟩ := Value.ownHidden_mem hη
        cases cons with
        | true =>
            have := hcons k x root P₁ T n αs τs vs ηs ζ φ hb hr₁
            subst this
            simp at hηs
        | false =>
            refine .inr ⟨P₁, e, P₂, T, n, αs, τs, vs, ηs, ζ, φ, hP, hr₁, ?_⟩
            rcases hηc with rfl | hc
            · exact .inl hηs
            · exact .inr ⟨η, hηs, hch a hc⟩
      · by_cases hsp : root.FoldedSpineAlong P
        · exfalso
          rcases (hval k x root P ℓ α₀ (some a) τ_p_0 τ_p w hb hr).2 a rfl with hl | hh
          · exact hfr (hlive hl)
          · have hpin : E.PinnablePath a ⟨k, P⟩ :=
              ⟨x, root, hb, Value.pinnableAlong_of_spine_m367B hsp fun P₁ e P₂ w' hP hr₁ hex =>
                hfold ⟨P₁, e, P₂, w', hP, hr₁, hex⟩⟩
            have hprot : a ∈ Env.prot Γ E :=
              hp2V ⟨k, P⟩ ℓ α₀ a τ_p_0 τ_p w (.base (by simp [Env.lookup, hb]) hr)
                (Nat.not_le.mpr hcur) hpin hh
            exact hfrz (Env.frz_mono_of_anchors (Γ := Γ₁) (Γ' := Γ₁) subset_rfl hA
              (Env.reach_mono hlive hprot))
        · exact .inl hsp
    · exact Value.synMb_of_chain_m367B
        ((homb k x root P ℓ α₀ (some a) τ_p_0 τ_p w (Nat.le_of_not_lt hcur) hb hr).2 a rfl
          (fun hm => hfr (hfrsub hm)) (fun hm => hfrz (hfrzsub hm))) hch

/-- **V1's borrow clause at the entry of a call body, no realization step** (round m402A, N0 of
    `reports/bc3-wI-m399.md`; m399I's `Env.OuterMbSynA_m399I.entry`, kernel-checked there): the
    hypotheses of `Env.OuterMbSyn_m353I.entry_m367B`, whose proof never uses the activated
    disjunct. -/
theorem Env.OuterMbSynA_m399I.entry {Γ Γ₁ : BC.LftCtx} {E Ω₁ : Env}
    (hp2 : Env.HiddenPinned2 Γ E) (hp2V : Env.CurHiddenPinned2V Γ E)
    (homb : Env.OuterMbSyn_m353I Γ E)
    (hval : ∀ (k : Nat) (x : String) root P ℓ α₀ α τ_p_0 τ_p w,
      E.bindings[k]? = some (BC.Binder.named x, root) →
      Read root P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (α₀ ∈ Γ.live ∨ α₀ ∈ E.hidden) ∧ ∀ a, α = some a → a ∈ Γ.live ∨ a ∈ E.hidden)
    (hcons : ∀ (k : Nat) (x : String) root P T n αs τs vs ηs ζ φ,
      E.bindings[k]? = some (BC.Binder.named x, root) →
      Read root P (.adt T n true αs τs vs ηs ζ φ) → ηs = [])
    (hlive : Γ.live ⊆ Γ₁.frozen)
    (hA : ∀ p ∈ E.anchors, p ∈ Ω₁.anchors) (hH : ∀ x ∈ E.hidden, x ∈ Ω₁.hidden)
    (hs : ∀ j, Ω₁.curFrame.bindings.length ≤ j → ∃ k : Nat, Ω₁.bindings[j]? = E.bindings[k]?) :
    Env.OuterMbSynA_m399I Γ₁ Ω₁ :=
  Env.OuterMbSyn_m353I.entry_m367B hp2 hp2V homb hval hcons hlive hA hH hs

end BorrowCheck.LLBCA

end
