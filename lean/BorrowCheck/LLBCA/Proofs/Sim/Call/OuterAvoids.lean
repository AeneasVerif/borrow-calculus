module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.CallPtr
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Lift
public import BorrowCheck.LLBCA.Proofs.Typing.SupportedNormalization
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Rename

/-! # G-9: the CallPtr `γ` avoided by the frames below the caller

Design v17.10 R10.2 (`reports/bc3-hcs-design-v17.md`). The `End {γ}` of Eval-CallPtr-Body-Return
need not write the frames below the caller outside `⊥` contents, provided `γ` occurs at no
position that `Value.AllValidLifetimes` inspects there.

**R10.2′ (checked):** LLBCα `Value.AllValidLifetimes` *does* inspect the contents of `⊥ (some c)`
(`LLBCA/Subtyping.lean`, case `.bot (some v) _`), unlike BC's. Content given back under a `⊥`
position of a loan's promise is typed only by Forgettable and may hold a live shared borrow at
the callee's `γ`, kept in LLBCα as `⊥ (some c)`. Avoidance is therefore stated outside `⊥`
contents (`Value.AvoidsNB`), and the twin of the `End {γ}` keeps every outer binding *up to `⊥`
contents* (`Value.botStrip`), rewriting only inside `⊥ (some c)`. -/

@[expose] public section

namespace BorrowCheck.LLBCA

mutual
/-- `v` with the contents of every `⊥ (some c)` dropped: equality of `botStrip` is equality up
    to `⊥` contents (which `toBC` ignores). -/
def Value.botStrip : Value → Value
  | .lit q l => .lit q l
  | .var name v => .var name v.botStrip
  | .tuple vs => .tuple (Values.botStrip vs)
  | .mutLoan vis ℓ α₀ α τ_f τs => .mutLoan vis ℓ α₀ α τ_f τs
  | .mutBorrow ℓ α₀ α τ_p_0 τ_p v => .mutBorrow ℓ α₀ α τ_p_0 τ_p v.botStrip
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c _ => .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c none
  | .virtualMutLoan α₀ α v τ_f τs => .virtualMutLoan α₀ α v.botStrip τ_f τs
  | .cyclicMutLoan a b Α_c α τ_f τs => .cyclicMutLoan a b Α_c α τ_f τs
  | .cyclicMutBorrow a Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      .cyclicMutBorrow a Α_c β τ_p_0 τ_p τ_c_0 τ_c v.botStrip
  | .pinnedMutBorrow a α₀ β τ_p_0 τ_p τ_c v => .pinnedMutBorrow a α₀ β τ_p_0 τ_p τ_c v.botStrip
  | .fakeMutLoan α v => .fakeMutLoan α v.botStrip
  | .shrLoan a b α v => .shrLoan a b α v.botStrip
  | .shrBorrow a α₀ τ₀ α τ => .shrBorrow a α₀ τ₀ α τ
  | .deadShrBorrow α τ₀ τ _ => .deadShrBorrow α τ₀ τ none
  | .resBorrow a b α₀ α τ_p τs β₀ β τ_f_0 τ_f => .resBorrow a b α₀ α τ_p τs β₀ β τ_f_0 τ_f
  | .activatedResBorrow α τ_p β τ_f v => .activatedResBorrow α τ_p β τ_f v.botStrip
  | .cyclicResBorrow a Α_c β₀ β τ_f_0 τ_f τ_p τs => .cyclicResBorrow a Α_c β₀ β τ_f_0 τ_f τ_p τs
  | .resLoan a b α₀ α τ_p v c β₀ β τ_f τs => .resLoan a b α₀ α τ_p v.botStrip c β₀ β τ_f τs
  | .activatedResLoan α τ_p τ_c β τ_f v => .activatedResLoan α τ_p τ_c β τ_f v.botStrip
  | .cyclicResLoan a b Α_c β₀ β τ_f τs v => .cyclicResLoan a b Α_c β₀ β τ_f τs v.botStrip
  | .box v => .box v.botStrip
  | .adt T n cons αs τs vs ηs ζ φ =>
      .adt T n cons αs τs (Values.botStrip vs) ηs ζ φ
  | .bot _ τ => .bot none τ
  | .fnPtr f τs τ_fn τ_fn_0 => .fnPtr f τs τ_fn τ_fn_0
  | .ifThenElse s b v τ_i_0 τ => .ifThenElse s b v.botStrip τ_i_0 τ
  | .variants T n τs vs V => .variants T n τs (Values.botStrip vs) V

/-- `Value.botStrip` of every member of a list. -/
def Values.botStrip : List Value → List Value
  | [] => []
  | v :: vs => v.botStrip :: Values.botStrip vs
end

mutual
/-- `γ` occurs at no position inspected by `Value.AllValidLifetimes`, outside `⊥` contents.
    Same conjunct shape as `Value.AllValidLifetimes`, each `LftLive Γ α` read as `α ≠ γ`. -/
def Value.AvoidsNB (γ : Lifetime) : Value → Prop
  | .lit _ _ => True
  | .var _ v => v.AvoidsNB γ
  | .tuple vs => Values.AvoidsNB γ vs
  | .mutLoan _ _ α₀ α τ_f τs =>
      α₀ ≠ γ ∧ α ≠ γ ∧ γ ∉ τ_f.lifetimes ∧ ∀ τ ∈ τs, γ ∉ τ.lifetimes
  | .mutBorrow _ α₀ α τ_p_0 τ_p v_cur =>
      α₀ ≠ γ ∧ α ≠ some γ ∧ γ ∉ τ_p_0.lifetimes ∧ γ ∉ τ_p.lifetimes ∧ v_cur.AvoidsNB γ
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c _ =>
      α ≠ some γ ∧ γ ∉ τ_p_0.lifetimes ∧ γ ∉ τ_p.lifetimes ∧ γ ∉ τ_c_0.lifetimes ∧
        γ ∉ τ_c.lifetimes
  | .virtualMutLoan α₀ α v τ_f τs =>
      α₀ ≠ γ ∧ α ≠ γ ∧ v.AvoidsNB γ ∧ γ ∉ τ_f.lifetimes ∧ ∀ τ ∈ τs, γ ∉ τ.lifetimes
  | .cyclicMutLoan _ _ Α_c α τ_f τs =>
      α ≠ some γ ∧ (∀ a ∈ Α_c, a ≠ some γ) ∧ γ ∉ τ_f.lifetimes ∧ ∀ τ ∈ τs, γ ∉ τ.lifetimes
  | .cyclicMutBorrow _ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_cur =>
      β ≠ some γ ∧ (∀ a ∈ Α_c, a ≠ some γ) ∧ γ ∉ τ_p_0.lifetimes ∧ γ ∉ τ_p.lifetimes ∧
        γ ∉ τ_c_0.lifetimes ∧ γ ∉ τ_c.lifetimes ∧ v_cur.AvoidsNB γ
  | .pinnedMutBorrow _ α₀ β τ_p_0 τ_p τ_c v_cur =>
      α₀ ≠ γ ∧ β ≠ some γ ∧ γ ∉ τ_p_0.lifetimes ∧ γ ∉ τ_p.lifetimes ∧ γ ∉ τ_c.lifetimes ∧
        v_cur.AvoidsNB γ
  | .fakeMutLoan α v => α ≠ some γ ∧ v.AvoidsNB γ
  | .shrLoan _ _ α v => α ≠ some γ ∧ v.AvoidsNB γ
  | .shrBorrow _ α₀ τ₀ α τ =>
      α₀ ≠ γ ∧ γ ∉ τ₀.lifetimes ∧ α ≠ some γ ∧ γ ∉ τ.lifetimes
  | .deadShrBorrow α τ₀ τ _ => α ≠ some γ ∧ γ ∉ τ₀.lifetimes ∧ γ ∉ τ.lifetimes
  | .resBorrow _ _ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      α₀ ≠ γ ∧ α ≠ γ ∧ β₀ ≠ γ ∧ β ≠ some γ ∧ γ ∉ τ_p.lifetimes ∧ γ ∉ τ_f_0.lifetimes ∧
        γ ∉ τ_f.lifetimes ∧ ∀ τ ∈ τs, γ ∉ τ.lifetimes
  | .activatedResBorrow α τ_p β τ_f v_b =>
      α ≠ some γ ∧ β ≠ some γ ∧ v_b.AvoidsNB γ ∧ γ ∉ τ_p.lifetimes ∧ γ ∉ τ_f.lifetimes
  | .cyclicResBorrow _ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      β₀ ≠ γ ∧ β ≠ some γ ∧ (∀ a ∈ Α_c, a ≠ some γ) ∧ γ ∉ τ_f_0.lifetimes ∧
        γ ∉ τ_f.lifetimes ∧ γ ∉ τ_p.lifetimes ∧ ∀ τ ∈ τs, γ ∉ τ.lifetimes
  | .resLoan _ _ α₀ α τ_p v_c _ β₀ β τ_f τs =>
      α₀ ≠ γ ∧ α ≠ some γ ∧ β₀ ≠ γ ∧ β ≠ some γ ∧ v_c.AvoidsNB γ ∧ γ ∉ τ_p.lifetimes ∧
        γ ∉ τ_f.lifetimes ∧ ∀ τ ∈ τs, γ ∉ τ.lifetimes
  | .activatedResLoan α τ_p τ_c β τ_f v_l =>
      α ≠ some γ ∧ β ≠ some γ ∧ v_l.AvoidsNB γ ∧ γ ∉ τ_p.lifetimes ∧ γ ∉ τ_c.lifetimes ∧
        γ ∉ τ_f.lifetimes
  | .cyclicResLoan _ _ Α_c β₀ β τ_f τs v_c =>
      β₀ ≠ γ ∧ β ≠ γ ∧ (∀ a ∈ Α_c, a ≠ some γ) ∧ v_c.AvoidsNB γ ∧ γ ∉ τ_f.lifetimes ∧
        ∀ τ ∈ τs, γ ∉ τ.lifetimes
  | .box v => v.AvoidsNB γ
  | .adt _ _ _ none _ vs _ ζ _ => ζ ≠ some γ ∧ Values.AvoidsNB γ vs
  | .adt _ _ _ (some (αs, θ₀)) τs vs _ ζ _ =>
      (∀ α ∈ αs, α ≠ some γ) ∧ (∀ τ ∈ τs, γ ∉ τ.lifetimes) ∧ γ ∉ θ₀.lifetimes ∧
        ζ ≠ some γ ∧ Values.AvoidsNB γ vs
  | .bot _ _ => True
  | .fnPtr _ τs τ_fn τ_fn_0 =>
      (∀ τ ∈ τs, γ ∉ τ.lifetimes) ∧ γ ∉ τ_fn.lifetimes ∧ γ ∉ τ_fn_0.lifetimes
  | .ifThenElse _ _ v τ_i_0 τ => v.AvoidsNB γ ∧ γ ∉ τ_i_0.lifetimes ∧ γ ∉ τ.lifetimes
  | .variants T _ τs vs V => Values.AvoidsNB γ vs ∧ γ ∉ (BC.Ty.variants T τs V).lifetimes

/-- `Value.AvoidsNB` of every member of a list. -/
def Values.AvoidsNB (γ : Lifetime) : List Value → Prop
  | [] => True
  | v :: vs => v.AvoidsNB γ ∧ Values.AvoidsNB γ vs
end

section EndAvoids

variable {Ξ Ξ' : BC.LftCtx} {γ : Lifetime}

private theorem liveOpt_of (hmap : ∀ a, BC.LftLive Ξ a → a ≠ γ → BC.LftLive Ξ' a)
    {a : Option Lifetime} (h : BC.LftValid Ξ a) (hne : a ≠ some γ) : BC.LftValid Ξ' a := by
  rcases a with _ | a
  · exact BC.LftValid_none
  · exact BC.LftValid_some.mpr (hmap a (BC.LftValid_some.mp h) fun he => hne (congrArg some he))

private theorem bc_of (hmap : ∀ a, BC.LftLive Ξ a → a ≠ γ → BC.LftLive Ξ' a)
    {τ : BC.Ty} (h : BC.Ty.ValidLifetimes Ξ τ) (hne : γ ∉ τ.lifetimes) :
    BC.Ty.ValidLifetimes Ξ' τ := by
  rw [BC.Ty.allValidLifetimes_iff_lifetimes] at h ⊢
  exact fun a ha => hmap a (h a ha) fun he => hne (he ▸ ha)

private theorem bc_end_of {D : BC.DeclCtx} {Δb : BC.TyVarCtx} (hD : D.WellFormed)
    (hmap : ∀ a, BC.LftLive Ξ a → a ≠ γ → BC.LftLive Ξ' a)
    {τ : BC.Ty} (h : BC.Ty.ValidLifetimes Ξ τ) (hne : γ ∉ τ.lifetimes)
    (hw : τ.WellFormed D Δb) : τ.EndLifetimes D Ξ' τ :=
  BC.Ty.EndLifetimes.refl_of_noLifetime hD
    (BC.Ty.ValidLifetimes.noLifetimeFor_of_closed τ (bc_of hmap h hne) (hw.closed τ)) hw

private theorem bcs_end_of {D : BC.DeclCtx} {Δb : BC.TyVarCtx} (hD : D.WellFormed)
    (hmap : ∀ a, BC.LftLive Ξ a → a ≠ γ → BC.LftLive Ξ' a)
    {τs : List BC.Ty} (h : ∀ τ ∈ τs, BC.Ty.ValidLifetimes Ξ τ)
    (hne : ∀ τ ∈ τs, γ ∉ τ.lifetimes) (hw : ∀ τ ∈ τs, τ.WellFormed D Δb) :
    ∀ i (hi : i < τs.length), τs[i].EndLifetimes D Ξ' τs[i] := fun _ hi =>
  bc_end_of hD hmap (h _ (List.getElem_mem hi)) (hne _ (List.getElem_mem hi))
    (hw _ (List.getElem_mem hi))

mutual
/-- **The `End` of a value avoiding the ended lifetime outside `⊥` contents** (G-9, R10.2′): if
    every lifetime live in `Ξ` other than `γ` is live in `Ξ'`, a weakly well-formed value valid in
    `Ξ` whose inspected positions outside `⊥` contents avoid `γ` has an ending in `Ξ'` that
    changes it only inside `⊥ (some c)`. -/
theorem Value.EndLifetimes.exists_botStrip {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (hD : D.WellFormed) (hmap : ∀ a, BC.LftLive Ξ a → a ≠ γ → BC.LftLive Ξ' a)
    (hw : v.WeakWellFormed D Δ) (hl : v.AllValidLifetimes Ξ) (hav : v.AvoidsNB γ) :
    ∃ v', v.EndLifetimes D Ξ' v' ∧ v'.botStrip = v.botStrip := by
  have bE := fun {τ : BC.Ty} {Δb : BC.TyVarCtx} (h : BC.Ty.ValidLifetimes Ξ τ)
      (hne : γ ∉ τ.lifetimes) (hwτ : τ.WellFormed D Δb) => bc_end_of hD hmap h hne hwτ
  have vS : ∀ {Α : BC.LftSet}, (∀ a ∈ Α, BC.LftValid Ξ a) → (∀ a ∈ Α, a ≠ some γ) →
      BC.LftSet.validIn Ξ' Α = Α := fun h hne =>
    BC.LftSet.validIn_eq_self fun a ha => liveOpt_of hmap (h a ha) (hne a ha)
  cases v with
  | ifThenElse s b v τ_i_0 τ =>
      obtain ⟨v', he, hb⟩ := Value.EndLifetimes.exists_botStrip hD hmap hw.1 hl.1 hav.1
      exact ⟨_, .ifThenElse rfl rfl he (bE hl.2.1 hav.2.1 hw.2.2.2.2) (bE hl.2.2 hav.2.2 hw.2.1),
        by simp only [Value.botStrip, hb]⟩
  | lit => exact ⟨_, .lit rfl rfl, rfl⟩
  | fnPtr f τs τ_fn τ_fn_0 =>
      have hτs := fnPtrArgs_endDead_self (Γ := Ξ') fun τ hτ => bc_of hmap (hl.1 τ hτ) (hav.1 τ hτ)
      obtain ⟨_, _, _, _, _, hw₀⟩ := hw.2.2
      refine ⟨_, .fnPtr rfl rfl rfl (fun j hj => ?_) (bE hl.2.1 hav.2.1 hw.2.1)
        (bE hl.2.2 hav.2.2 hw₀), rfl⟩
      have h := congrArg (fun l => l[j]?) hτs
      simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
        Option.some.injEq] at h
      exact h.symm
  | var name v =>
      obtain ⟨τ, ht, hτ, hc, hv⟩ := hw
      obtain ⟨v', he, hb⟩ := Value.EndLifetimes.exists_botStrip hD hmap hv hl hav
      exact ⟨_, .var rfl rfl he, by simp only [Value.botStrip, hb]⟩
  | tuple vs =>
      obtain ⟨vs', hs, hb⟩ := Values.EndLifetimes.exists_botStrip hD hmap hw hl hav
      exact ⟨_, .tuple rfl rfl hs.length_eq (fun i hi => hs.get hi (hs.length_eq ▸ hi)),
        by simp only [Value.botStrip, hb]⟩
  | box v =>
      obtain ⟨v', he, hb⟩ := Value.EndLifetimes.exists_botStrip (v := v) hD hmap hw hl hav
      exact ⟨_, .box rfl rfl he, by simp only [Value.botStrip, hb]⟩
  | mutLoan =>
      exact ⟨_, .mutLoan rfl rfl (bE hl.2.2.1 hav.2.2.1 hw.1) rfl
        (bcs_end_of hD hmap hl.2.2.2 hav.2.2.2 fun τ hτ => (hw.2 τ hτ).1), rfl⟩
  | mutBorrow =>
      obtain ⟨v', he, hb⟩ :=
        Value.EndLifetimes.exists_botStrip hD hmap hw.2.1 hl.2.2.2.2 hav.2.2.2.2
      exact ⟨_, .mutBorrow rfl rfl (bE hl.2.2.1 hav.2.2.1 hw.2.2.2.2)
        (bE hl.2.2.2.1 hav.2.2.2.1 hw.2.2.1) he, by simp only [Value.botStrip, hb]⟩
  | deadMutBorrow α τ_p_0 p τ_c_0 c o =>
      cases o with
      | none =>
          exact ⟨_, .deadMutBorrowNone rfl rfl (bE hl.2.1 hav.2.1 hw.2.2.2.2.1)
            (bE hl.2.2.1 hav.2.2.1 hw.2.1)
            (bE hl.2.2.2.1 hav.2.2.2.1 hw.2.2.2.2.2.2) (bE hl.2.2.2.2 hav.2.2.2.2 hw.2.2.1), rfl⟩
      | some c₀ =>
          obtain ⟨c', hc⟩ := Value.EndLifetimes.exists hD Ξ' c₀ hw.2.2.2.2.2.2.2.2
          exact ⟨_, .deadMutBorrowSome rfl rfl (bE hl.2.1 hav.2.1 hw.2.2.2.2.1)
            (bE hl.2.2.1 hav.2.2.1 hw.2.1)
            (bE hl.2.2.2.1 hav.2.2.2.1 hw.2.2.2.2.2.2.1) (bE hl.2.2.2.2.1 hav.2.2.2.2 hw.2.2.1)
            hc, by simp only [Value.botStrip]⟩
  | cyclicMutLoan =>
      exact ⟨_, .cyclicMutLoan rfl (by rw [vS hl.2.1 hav.2.1])
        (bE hl.2.2.1 hav.2.2.1 hw.1) rfl
        (bcs_end_of hD hmap hl.2.2.2 hav.2.2.2 fun τ hτ => (hw.2 τ hτ).1), rfl⟩
  | cyclicMutBorrow =>
      obtain ⟨v', he, hb⟩ :=
        Value.EndLifetimes.exists_botStrip hD hmap hw.2.2.1 hl.2.2.2.2.2.2 hav.2.2.2.2.2.2
      exact ⟨_, .cyclicMutBorrow rfl (by rw [vS hl.2.1 hav.2.1])
        (bE hl.2.2.1 hav.2.2.1 hw.2.2.2.2.2.2.1) (bE hl.2.2.2.1 hav.2.2.2.1 hw.2.2.2.1)
        (bE hl.2.2.2.2.1 hav.2.2.2.2.1 hw.2.2.2.2.2.2.2.2)
        (bE hl.2.2.2.2.2.1 hav.2.2.2.2.2.1 hw.2.2.2.2.1) he,
        by simp only [Value.botStrip, hb]⟩
  | pinnedMutBorrow =>
      obtain ⟨v', he, hb⟩ :=
        Value.EndLifetimes.exists_botStrip hD hmap hw.2.2.1 hl.2.2.2.2.2 hav.2.2.2.2.2
      exact ⟨_, .pinnedMutBorrow rfl rfl
        (bE hl.2.2.1 hav.2.2.1 hw.2.2.2.2.2.2) (bE hl.2.2.2.1 hav.2.2.2.1 hw.2.2.2.1)
        (bE hl.2.2.2.2.1 hav.2.2.2.2.1 hw.2.2.2.2.1) he, by simp only [Value.botStrip, hb]⟩
  | virtualMutLoan =>
      obtain ⟨v', he, hb⟩ := Value.EndLifetimes.exists_botStrip hD hmap hw.1 hl.2.2.1 hav.2.2.1
      exact ⟨_, .virtualMutLoan rfl rfl he (bE hl.2.2.2.1 hav.2.2.2.1 hw.2.2.1) rfl
        (bcs_end_of hD hmap hl.2.2.2.2 hav.2.2.2.2 fun τ hτ => (hw.2.2.2 τ hτ).1),
        by simp only [Value.botStrip, hb]⟩
  | fakeMutLoan α v =>
      obtain ⟨v', he, hb⟩ := Value.EndLifetimes.exists_botStrip (v := v) hD hmap hw hl.2 hav.2
      exact ⟨_, .fakeMutLoan rfl rfl he, by simp only [Value.botStrip, hb]⟩
  | shrLoan a b α v =>
      obtain ⟨v', he, hb⟩ := Value.EndLifetimes.exists_botStrip (v := v) hD hmap hw hl.2 hav.2
      exact ⟨_, .shrLoan rfl rfl he, by simp only [Value.botStrip, hb]⟩
  | shrBorrow =>
      exact ⟨_, .shrBorrow rfl rfl (bE hl.2.1 hav.2.1 hw.2.1) (bE hl.2.2.2 hav.2.2.2 hw.2.2), rfl⟩
  | deadShrBorrow α τ₀ p o =>
      cases o with
      | none =>
          exact ⟨_, .deadShrBorrowNone rfl rfl (bE hl.2.1 hav.2.1 hw.2.2) (bE hl.2.2 hav.2.2 hw.1),
            rfl⟩
      | some c₀ =>
          obtain ⟨c', hc⟩ := Value.EndLifetimes.exists hD Ξ' c₀ hw.2.2.2.2
          exact ⟨_, .deadShrBorrowSome rfl rfl (bE hl.2.1 hav.2.1 hw.2.2.1)
            (bE hl.2.2.1 hav.2.2 hw.1) hc, by simp only [Value.botStrip]⟩
  | resLoan =>
      obtain ⟨v', he, hb⟩ :=
        Value.EndLifetimes.exists_botStrip hD hmap hw.1 hl.2.2.2.2.1 hav.2.2.2.2.1
      exact ⟨_, .resLoan rfl rfl (bE hl.2.2.2.2.2.1 hav.2.2.2.2.2.1 hw.2.2.2.1) he
        (bE hl.2.2.2.2.2.2.1 hav.2.2.2.2.2.2.1 hw.2.2.2.2.1) rfl
        (bcs_end_of hD hmap hl.2.2.2.2.2.2.2 hav.2.2.2.2.2.2.2 fun τ hτ =>
          (hw.2.2.2.2.2 τ hτ).1), by simp only [Value.botStrip, hb]⟩
  | resBorrow =>
      exact ⟨_, .resBorrow rfl rfl (bE hl.2.2.2.2.1 hav.2.2.2.2.1 hw.2.1) rfl
        (bcs_end_of hD hmap hl.2.2.2.2.2.2.2 hav.2.2.2.2.2.2.2 fun τ hτ =>
          (hw.2.2.2.2.2 τ hτ).1)
        (bE hl.2.2.2.2.2.1 hav.2.2.2.2.2.1 hw.2.2.2.2.1)
        (bE hl.2.2.2.2.2.2.1 hav.2.2.2.2.2.2.1 hw.2.2.1), rfl⟩
  | activatedResLoan =>
      have hr := BC.Ty.WellFormed.resLoan_iff.mp hw.1
      obtain ⟨v', he, hb⟩ := Value.EndLifetimes.exists_botStrip hD hmap hw.2.1 hl.2.2.1 hav.2.2.1
      exact ⟨_, .activatedResLoan rfl rfl (bE hl.2.2.2.1 hav.2.2.2.1 hr.2.2.1)
        (bE hl.2.2.2.2.1 hav.2.2.2.2.1 hr.2.2.2.1)
        (bE hl.2.2.2.2.2 hav.2.2.2.2.2 hr.2.2.2.2.1) he, by simp only [Value.botStrip, hb]⟩
  | activatedResBorrow =>
      have hr := BC.Ty.WellFormed.resBorrow_iff.mp hw.1
      obtain ⟨v', he, hb⟩ := Value.EndLifetimes.exists_botStrip hD hmap hw.2.1 hl.2.2.1 hav.2.2.1
      exact ⟨_, .activatedResBorrow rfl rfl (bE hl.2.2.2.1 hav.2.2.2.1 hr.2.1)
        (bE hl.2.2.2.2 hav.2.2.2.2 hr.2.2.1) he, by simp only [Value.botStrip, hb]⟩
  | cyclicResLoan =>
      obtain ⟨v', he, hb⟩ :=
        Value.EndLifetimes.exists_botStrip hD hmap hw.1 hl.2.2.2.1 hav.2.2.2.1
      exact ⟨_, .cyclicResLoan rfl (by rw [vS hl.2.2.1 hav.2.2.1])
        (bE hl.2.2.2.2.1 hav.2.2.2.2.1 hw.2.1) rfl
        (bcs_end_of hD hmap hl.2.2.2.2.2 hav.2.2.2.2.2 fun τ hτ => (hw.2.2 τ hτ).1) he,
        by simp only [Value.botStrip, hb]⟩
  | cyclicResBorrow =>
      exact ⟨_, .cyclicResBorrow rfl (by rw [vS hl.2.2.1 hav.2.2.1])
        (bE hl.2.2.2.2.2.1 hav.2.2.2.2.2.1 hw.2.2.2.2.1) rfl
        (bcs_end_of hD hmap hl.2.2.2.2.2.2 hav.2.2.2.2.2.2 fun τ hτ => (hw.2.2.2.2.2 τ hτ).1)
        (bE hl.2.2.2.1 hav.2.2.2.1 hw.2.2.2.1) (bE hl.2.2.2.2.1 hav.2.2.2.2.1 hw.2.1), rfl⟩
  | adt T n cons αs ts vs ηs ζ φ =>
      cases cons with
      | true =>
          have he := hw.1.choose_spec.2.1.mp rfl
          subst αs
          obtain ⟨rfl, rfl, rfl⟩ := hw.1.choose_spec.2.2.2.2.2.1 rfl
          obtain ⟨vs', hs, hb⟩ := Values.EndLifetimes.exists_botStrip hD hmap hw.2.1 hl.2 hav.2
          exact ⟨_, .cons rfl rfl rfl (fun _ _ => .reflOld rfl) hs.length_eq
            (fun i hi => hs.get hi (hs.length_eq ▸ hi)), by simp only [Value.botStrip, hb]⟩
      | false =>
          cases αs with
          | none =>
              have he := hw.1.choose_spec.2.1.mpr rfl
              cases he
          | some hdr =>
              obtain ⟨αs, θ₀⟩ := hdr
              have hargs : ∀ i (hi : i < αs.length), αs[i] = Ξ'.endLft αs[i] := fun i hi =>
                (BC.LftCtx.endLft_eq_self (liveOpt_of hmap (hl.1 αs[i] (List.getElem_mem hi))
                  (hav.1 αs[i] (List.getElem_mem hi)))).symm
              obtain ⟨vs', hs, hb⟩ :=
                Values.EndLifetimes.exists_botStrip hD hmap hw.2.1 hl.2.2.2.2 hav.2.2.2.2
              exact ⟨_, .adt rfl rfl rfl hargs rfl
                (bcs_end_of hD hmap hl.2.1 hav.2.1 fun τ hτ => hw.2.2 τ hτ)
                (bE hl.2.2.1 hav.2.2.1 (hw.1.choose_spec.2.2.1 αs θ₀ rfl).2.2.1) hs.length_eq
                (fun i hi => hs.get hi (hs.length_eq ▸ hi))
                (BC.LftCtx.endLft_eq_self (liveOpt_of hmap hl.2.2.2.1 hav.2.2.2.1)).symm,
                by simp only [Value.botStrip, hb]⟩
  | bot inner τ =>
      cases inner with
      | none => exact ⟨_, .botNone rfl rfl (.reflOld rfl), rfl⟩
      | some c =>
          obtain ⟨c', hc⟩ := Value.EndLifetimes.exists hD Ξ' c hw.2.1
          exact ⟨_, .botSome rfl rfl hc (.reflOld rfl), by simp only [Value.botStrip]⟩
  | variants T n τs vs V =>
      obtain ⟨hnone, ⟨T_d, -, -, hV, -⟩, hvs⟩ := hw
      obtain ⟨vs', hs, hb⟩ := Values.EndLifetimes.exists_botStrip hD hmap hvs hl.1 hav.1
      exact ⟨_, .variants rfl rfl hs.length_eq (fun i hi => hs.get hi (hs.length_eq ▸ hi))
        (bE hl.2 hav.2 (hV.variants_phantom hnone)), by simp only [Value.botStrip, hb]⟩
termination_by sizeOf v

theorem Values.EndLifetimes.exists_botStrip {D : BC.DeclCtx} {Δ : TyVarCtx} {vs : List Value}
    (hD : D.WellFormed) (hmap : ∀ a, BC.LftLive Ξ a → a ≠ γ → BC.LftLive Ξ' a)
    (hw : Values.WeakWellFormed D Δ vs) (hl : Values.AllValidLifetimes Ξ vs)
    (hav : Values.AvoidsNB γ vs) :
    ∃ vs', List.Forall₂ (Value.EndLifetimes D Ξ') vs vs' ∧
      Values.botStrip vs' = Values.botStrip vs := by
  cases vs with
  | nil => exact ⟨[], .nil, rfl⟩
  | cons v vs =>
      obtain ⟨v', hv, hb⟩ := Value.EndLifetimes.exists_botStrip hD hmap hw.1 hl.1 hav.1
      obtain ⟨vs', hvs, hbs⟩ := Values.EndLifetimes.exists_botStrip hD hmap hw.2 hl.2 hav.2
      exact ⟨v' :: vs', .cons hv hvs, by simp only [Values.botStrip, hb, hbs]⟩
termination_by sizeOf vs
end

end EndAvoids

section OfValid

variable {Ξ : BC.LftCtx} {γ : Lifetime}

private theorem nL (hγ : ¬ BC.LftLive Ξ γ) {a : Lifetime} (h : BC.LftLive Ξ a) : a ≠ γ :=
  fun he => hγ (he ▸ h)

private theorem nO (hγ : ¬ BC.LftLive Ξ γ) {a : Option Lifetime} (h : BC.LftValid Ξ a) :
    a ≠ some γ := fun he => hγ (by subst he; exact BC.LftValid_some.mp h)

private theorem nB (hγ : ¬ BC.LftLive Ξ γ) {τ : BC.Ty} (h : BC.Ty.ValidLifetimes Ξ τ) :
    γ ∉ τ.lifetimes := fun hm => hγ (BC.Ty.ValidLifetimes.live_of_mem τ h hm)

private theorem nBs (hγ : ¬ BC.LftLive Ξ γ) {τs : List BC.Ty}
    (h : ∀ τ ∈ τs, BC.Ty.ValidLifetimes Ξ τ) : ∀ τ ∈ τs, γ ∉ τ.lifetimes :=
  fun τ hτ => nB hγ (h τ hτ)

private theorem nA (hγ : ¬ BC.LftLive Ξ γ) {Α : BC.LftSet} (h : ∀ a ∈ Α, BC.LftValid Ξ a) :
    ∀ a ∈ Α, a ≠ some γ := fun a ha => nO hγ (h a ha)

mutual
/-- A value valid in a context where `γ` is not live avoids `γ`. -/
theorem Value.AllValidLifetimes.avoidsNB {v : Value} (hγ : ¬ BC.LftLive Ξ γ)
    (hl : v.AllValidLifetimes Ξ) : v.AvoidsNB γ := by
  cases v with
  | lit => trivial
  | var name v => exact Value.AllValidLifetimes.avoidsNB (v := v) hγ hl
  | tuple vs => exact Values.AllValidLifetimes.avoidsNB hγ hl
  | box v => exact Value.AllValidLifetimes.avoidsNB (v := v) hγ hl
  | ifThenElse s b v τ_i_0 τ =>
      exact ⟨Value.AllValidLifetimes.avoidsNB hγ hl.1, nB hγ hl.2.1, nB hγ hl.2.2⟩
  | fnPtr => exact ⟨nBs hγ hl.1, nB hγ hl.2.1, nB hγ hl.2.2⟩
  | mutLoan => exact ⟨nL hγ hl.1, nL hγ hl.2.1, nB hγ hl.2.2.1, nBs hγ hl.2.2.2⟩
  | mutBorrow =>
      exact ⟨nL hγ hl.1, nO hγ hl.2.1, nB hγ hl.2.2.1, nB hγ hl.2.2.2.1,
        Value.AllValidLifetimes.avoidsNB hγ hl.2.2.2.2⟩
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none =>
          exact ⟨nO hγ hl.1, nB hγ hl.2.1, nB hγ hl.2.2.1, nB hγ hl.2.2.2.1, nB hγ hl.2.2.2.2⟩
      | some =>
          exact ⟨nO hγ hl.1, nB hγ hl.2.1, nB hγ hl.2.2.1, nB hγ hl.2.2.2.1, nB hγ hl.2.2.2.2.1⟩
  | virtualMutLoan =>
      exact ⟨nL hγ hl.1, nL hγ hl.2.1, Value.AllValidLifetimes.avoidsNB hγ hl.2.2.1,
        nB hγ hl.2.2.2.1, nBs hγ hl.2.2.2.2⟩
  | cyclicMutLoan => exact ⟨nO hγ hl.1, nA hγ hl.2.1, nB hγ hl.2.2.1, nBs hγ hl.2.2.2⟩
  | cyclicMutBorrow =>
      exact ⟨nO hγ hl.1, nA hγ hl.2.1, nB hγ hl.2.2.1, nB hγ hl.2.2.2.1, nB hγ hl.2.2.2.2.1,
        nB hγ hl.2.2.2.2.2.1, Value.AllValidLifetimes.avoidsNB hγ hl.2.2.2.2.2.2⟩
  | pinnedMutBorrow =>
      exact ⟨nL hγ hl.1, nO hγ hl.2.1, nB hγ hl.2.2.1, nB hγ hl.2.2.2.1, nB hγ hl.2.2.2.2.1,
        Value.AllValidLifetimes.avoidsNB hγ hl.2.2.2.2.2⟩
  | fakeMutLoan α v => exact ⟨nO hγ hl.1, Value.AllValidLifetimes.avoidsNB (v := v) hγ hl.2⟩
  | shrLoan a b α v => exact ⟨nO hγ hl.1, Value.AllValidLifetimes.avoidsNB (v := v) hγ hl.2⟩
  | shrBorrow => exact ⟨nL hγ hl.1, nB hγ hl.2.1, nO hγ hl.2.2.1, nB hγ hl.2.2.2⟩
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => exact ⟨nO hγ hl.1, nB hγ hl.2.1, nB hγ hl.2.2⟩
      | some => exact ⟨nO hγ hl.1, nB hγ hl.2.1, nB hγ hl.2.2.1⟩
  | resBorrow =>
      exact ⟨nL hγ hl.1, nL hγ hl.2.1, nL hγ hl.2.2.1, nO hγ hl.2.2.2.1, nB hγ hl.2.2.2.2.1,
        nB hγ hl.2.2.2.2.2.1, nB hγ hl.2.2.2.2.2.2.1, nBs hγ hl.2.2.2.2.2.2.2⟩
  | activatedResBorrow =>
      exact ⟨nO hγ hl.1, nO hγ hl.2.1, Value.AllValidLifetimes.avoidsNB hγ hl.2.2.1,
        nB hγ hl.2.2.2.1, nB hγ hl.2.2.2.2⟩
  | cyclicResBorrow =>
      exact ⟨nL hγ hl.1, nO hγ hl.2.1, nA hγ hl.2.2.1, nB hγ hl.2.2.2.1, nB hγ hl.2.2.2.2.1,
        nB hγ hl.2.2.2.2.2.1, nBs hγ hl.2.2.2.2.2.2⟩
  | resLoan =>
      exact ⟨nL hγ hl.1, nO hγ hl.2.1, nL hγ hl.2.2.1, nO hγ hl.2.2.2.1,
        Value.AllValidLifetimes.avoidsNB hγ hl.2.2.2.2.1, nB hγ hl.2.2.2.2.2.1,
        nB hγ hl.2.2.2.2.2.2.1, nBs hγ hl.2.2.2.2.2.2.2⟩
  | activatedResLoan =>
      exact ⟨nO hγ hl.1, nO hγ hl.2.1, Value.AllValidLifetimes.avoidsNB hγ hl.2.2.1,
        nB hγ hl.2.2.2.1, nB hγ hl.2.2.2.2.1, nB hγ hl.2.2.2.2.2⟩
  | cyclicResLoan =>
      exact ⟨nL hγ hl.1, nL hγ hl.2.1, nA hγ hl.2.2.1,
        Value.AllValidLifetimes.avoidsNB hγ hl.2.2.2.1, nB hγ hl.2.2.2.2.1,
        nBs hγ hl.2.2.2.2.2⟩
  | adt T n cons αs ts vs ηs ζ φ =>
      cases αs with
      | none => exact ⟨nO hγ hl.1, Values.AllValidLifetimes.avoidsNB hγ hl.2⟩
      | some hdr =>
          obtain ⟨αs, θ₀⟩ := hdr
          exact ⟨fun α hα => nO hγ (hl.1 α hα), nBs hγ hl.2.1, nB hγ hl.2.2.1,
            nO hγ hl.2.2.2.1, Values.AllValidLifetimes.avoidsNB hγ hl.2.2.2.2⟩
  | bot => trivial
  | variants => exact ⟨Values.AllValidLifetimes.avoidsNB hγ hl.1, nB hγ hl.2⟩
termination_by sizeOf v

theorem Values.AllValidLifetimes.avoidsNB {vs : List Value} (hγ : ¬ BC.LftLive Ξ γ)
    (hl : Values.AllValidLifetimes Ξ vs) : Values.AvoidsNB γ vs := by
  cases vs with
  | nil => trivial
  | cons v vs =>
      exact ⟨Value.AllValidLifetimes.avoidsNB hγ hl.1, Values.AllValidLifetimes.avoidsNB hγ hl.2⟩
termination_by sizeOf vs
end

end OfValid

section Rename

variable {ρ : Lifetime → Lifetime} {γ : Lifetime}

private theorem rL (hρ : ∀ a, ρ a = γ → a = γ) {a : Lifetime} (h : a ≠ γ) : ρ a ≠ γ :=
  fun he => h (hρ a he)

private theorem rO (hρ : ∀ a, ρ a = γ → a = γ) {a : Option Lifetime} (h : a ≠ some γ) :
    a.map ρ ≠ some γ := by
  rcases a with _ | a
  · simp
  · exact fun he => h (congrArg some (hρ a (Option.some.inj he)))

private theorem rB (hρ : ∀ a, ρ a = γ → a = γ) {τ : BC.Ty} (h : γ ∉ τ.lifetimes) :
    γ ∉ (renameBC ρ τ).lifetimes := by
  rw [renameBC_lifetimes]
  intro hm
  obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hm
  exact h (hρ b he ▸ hb)

private theorem rBs (hρ : ∀ a, ρ a = γ → a = γ) {τs : List BC.Ty}
    (h : ∀ τ ∈ τs, γ ∉ τ.lifetimes) : ∀ τ ∈ τs.map (renameBC ρ), γ ∉ τ.lifetimes := by
  intro τ hτ
  obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
  exact rB hρ (h τ₀ h₀)

private theorem rA (hρ : ∀ a, ρ a = γ → a = γ) {Α : BC.LftSet} (h : ∀ a ∈ Α, a ≠ some γ) :
    ∀ a ∈ Α.image (Option.map ρ), a ≠ some γ := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
  exact rO hρ (h b hb)

mutual
/-- **Avoidance survives a renaming that maps nothing else onto `γ`** (G-9, Reorg-Unfold's global
    rename `ηs ↦ γs` with `γ ∉ γs`). -/
theorem Value.AvoidsNB.rename (hρ : ∀ a, ρ a = γ → a = γ) {v : Value} (h : v.AvoidsNB γ) :
    (v.rename ρ).AvoidsNB γ := by
  cases v with
  | lit =>
      simp only [Value.rename]
      trivial
  | var name v =>
      simp only [Value.rename]
      exact Value.AvoidsNB.rename hρ (v := v) h
  | tuple vs =>
      simp only [Value.rename]
      exact Values.AvoidsNB.rename hρ (vs := vs) h
  | box v =>
      simp only [Value.rename]
      exact Value.AvoidsNB.rename hρ (v := v) h
  | ifThenElse =>
      simp only [Value.rename]
      exact ⟨Value.AvoidsNB.rename hρ h.1, rB hρ h.2.1, rB hρ h.2.2⟩
  | fnPtr =>
      simp only [Value.rename]
      exact ⟨rBs hρ h.1, rB hρ h.2.1, rB hρ h.2.2⟩
  | mutLoan =>
      simp only [Value.rename]
      exact ⟨rL hρ h.1, rL hρ h.2.1, rB hρ h.2.2.1, rBs hρ h.2.2.2⟩
  | mutBorrow =>
      simp only [Value.rename]
      exact ⟨rL hρ h.1, rO hρ h.2.1, rB hρ h.2.2.1, rB hρ h.2.2.2.1,
        Value.AvoidsNB.rename hρ h.2.2.2.2⟩
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none =>
          simp only [Value.rename]
          exact ⟨rO hρ h.1, rB hρ h.2.1, rB hρ h.2.2.1, rB hρ h.2.2.2.1, rB hρ h.2.2.2.2⟩
      | some =>
          simp only [Value.rename]
          exact ⟨rO hρ h.1, rB hρ h.2.1, rB hρ h.2.2.1, rB hρ h.2.2.2.1, rB hρ h.2.2.2.2⟩
  | virtualMutLoan =>
      simp only [Value.rename]
      exact ⟨rL hρ h.1, rL hρ h.2.1, Value.AvoidsNB.rename hρ h.2.2.1, rB hρ h.2.2.2.1,
        rBs hρ h.2.2.2.2⟩
  | cyclicMutLoan =>
      simp only [Value.rename]
      exact ⟨rO hρ h.1, rA hρ h.2.1, rB hρ h.2.2.1, rBs hρ h.2.2.2⟩
  | cyclicMutBorrow =>
      simp only [Value.rename]
      exact ⟨rO hρ h.1, rA hρ h.2.1, rB hρ h.2.2.1, rB hρ h.2.2.2.1, rB hρ h.2.2.2.2.1,
        rB hρ h.2.2.2.2.2.1, Value.AvoidsNB.rename hρ h.2.2.2.2.2.2⟩
  | pinnedMutBorrow =>
      simp only [Value.rename]
      exact ⟨rL hρ h.1, rO hρ h.2.1, rB hρ h.2.2.1, rB hρ h.2.2.2.1, rB hρ h.2.2.2.2.1,
        Value.AvoidsNB.rename hρ h.2.2.2.2.2⟩
  | fakeMutLoan α v =>
      simp only [Value.rename]
      exact ⟨rO hρ h.1, Value.AvoidsNB.rename hρ (v := v) h.2⟩
  | shrLoan a b α v =>
      simp only [Value.rename]
      exact ⟨rO hρ h.1, Value.AvoidsNB.rename hρ (v := v) h.2⟩
  | shrBorrow =>
      simp only [Value.rename]
      exact ⟨rL hρ h.1, rB hρ h.2.1, rO hρ h.2.2.1, rB hρ h.2.2.2⟩
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none =>
          simp only [Value.rename]
          exact ⟨rO hρ h.1, rB hρ h.2.1, rB hρ h.2.2⟩
      | some =>
          simp only [Value.rename]
          exact ⟨rO hρ h.1, rB hρ h.2.1, rB hρ h.2.2⟩
  | resBorrow =>
      simp only [Value.rename]
      exact ⟨rL hρ h.1, rL hρ h.2.1, rL hρ h.2.2.1, rO hρ h.2.2.2.1, rB hρ h.2.2.2.2.1,
        rB hρ h.2.2.2.2.2.1, rB hρ h.2.2.2.2.2.2.1, rBs hρ h.2.2.2.2.2.2.2⟩
  | activatedResBorrow =>
      simp only [Value.rename]
      exact ⟨rO hρ h.1, rO hρ h.2.1, Value.AvoidsNB.rename hρ h.2.2.1, rB hρ h.2.2.2.1,
        rB hρ h.2.2.2.2⟩
  | cyclicResBorrow =>
      simp only [Value.rename]
      exact ⟨rL hρ h.1, rO hρ h.2.1, rA hρ h.2.2.1, rB hρ h.2.2.2.1, rB hρ h.2.2.2.2.1,
        rB hρ h.2.2.2.2.2.1, rBs hρ h.2.2.2.2.2.2⟩
  | resLoan =>
      simp only [Value.rename]
      exact ⟨rL hρ h.1, rO hρ h.2.1, rL hρ h.2.2.1, rO hρ h.2.2.2.1,
        Value.AvoidsNB.rename hρ h.2.2.2.2.1, rB hρ h.2.2.2.2.2.1, rB hρ h.2.2.2.2.2.2.1,
        rBs hρ h.2.2.2.2.2.2.2⟩
  | activatedResLoan =>
      simp only [Value.rename]
      exact ⟨rO hρ h.1, rO hρ h.2.1, Value.AvoidsNB.rename hρ h.2.2.1, rB hρ h.2.2.2.1,
        rB hρ h.2.2.2.2.1, rB hρ h.2.2.2.2.2⟩
  | cyclicResLoan =>
      simp only [Value.rename]
      exact ⟨rL hρ h.1, rL hρ h.2.1, rA hρ h.2.2.1, Value.AvoidsNB.rename hρ h.2.2.2.1,
        rB hρ h.2.2.2.2.1, rBs hρ h.2.2.2.2.2⟩
  | adt T n cons αs ts vs ηs ζ φ =>
      cases αs with
      | none =>
          cases cons with
          | true =>
              simp only [Value.rename]
              exact ⟨rO hρ h.1, Values.AvoidsNB.rename hρ h.2⟩
          | false =>
              simp only [Value.rename]
              exact ⟨rO hρ h.1, Values.AvoidsNB.rename hρ h.2⟩
      | some hdr =>
          obtain ⟨αs, θ₀⟩ := hdr
          simp only [Value.rename, Option.map_some]
          refine ⟨fun α hα => ?_, rBs hρ h.2.1, rB hρ h.2.2.1, rO hρ h.2.2.2.1,
            Values.AvoidsNB.rename hρ h.2.2.2.2⟩
          obtain ⟨α₀, h₀, rfl⟩ := List.mem_map.mp hα
          exact rO hρ (h.1 α₀ h₀)
  | bot inner τ =>
      cases inner with
      | none =>
          simp only [Value.rename]
          trivial
      | some c =>
          simp only [Value.rename]
          trivial
  | variants T n τs vs V =>
      simp only [Value.rename]
      refine ⟨Values.AvoidsNB.rename hρ h.1, fun hm => ?_⟩
      obtain ⟨υs', hυs', υ', hυ', hx⟩ := BC.Ty.mem_lifetimes_variants.mp hm
      obtain ⟨υs?, hυs?, he⟩ := List.mem_map.mp hυs'
      cases υs? with
      | none => simp at he
      | some υs =>
          simp only [Option.some.injEq] at he
          subst he
          obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
          exact rB hρ (fun hγ => h.2 (BC.Ty.mem_lifetimes_variants.mpr ⟨υs, hυs?, υ, hυ, hγ⟩)) hx
termination_by sizeOf v

theorem Values.AvoidsNB.rename (hρ : ∀ a, ρ a = γ → a = γ) {vs : List Value}
    (h : Values.AvoidsNB γ vs) : Values.AvoidsNB γ (vs.map (Value.rename ρ)) := by
  cases vs with
  | nil => trivial
  | cons v vs => exact ⟨Value.AvoidsNB.rename hρ h.1, Values.AvoidsNB.rename hρ h.2⟩
termination_by sizeOf vs
end

end Rename

theorem Env.afterCurFrame_rename (ρ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.rename ρ).afterCurFrame = Ω.afterCurFrame.rename ρ := by
  cases Ω with
  | mk es U =>
      induction es with
      | nil => simp [Env.rename, Env.afterCurFrame]
      | cons e es ih =>
          cases e with
          | frame => simp [Env.rename, Env.afterCurFrame]
          | binding b v =>
              simpa only [Env.rename, Env.afterCurFrame, List.map_cons, List.dropWhile_cons,
                ↓reduceIte] using ih

/-- `renameMap ηs γs` maps onto a `γ ∉ γs` only `γ` itself. -/
theorem renameMap_eq_of_not_mem {γ a : Lifetime} :
    ∀ {ηs γs : List Lifetime}, γ ∉ γs → renameMap ηs γs a = γ → a = γ
  | [], _, _, h => h
  | _ :: _, [], _, h => h
  | η :: ηs, g :: γs, hγ, h => by
      simp only [List.mem_cons, not_or] at hγ
      unfold renameMap at h
      simp only [List.zip_cons_cons, List.lookup_cons] at h
      by_cases he : a = η
      · subst he
        simp only [BEq.rfl, Option.getD_some] at h
        exact absurd h.symm hγ.1
      · have hne : (a == η) = false := by simpa using he
        simp only [hne] at h
        exact renameMap_eq_of_not_mem hγ.2 h

/-- A pointwise choice on the bindings of an environment, frames and upward constraints kept. -/
theorem Env.exists_pointwise {Q : Value → Value → Prop} :
    ∀ {Ω : Env}, (∀ p ∈ Ω.bindings, ∃ v', Q p.2 v') →
      ∃ Ω' : Env, Ω.frames = Ω'.frames ∧
        List.Forall₂ (fun p q : Binder × Value => p.1 = q.1 ∧ Q p.2 q.2) Ω.bindings Ω'.bindings ∧
        Ω'.upConstraints = Ω.upConstraints
  | ⟨[], U⟩, _ => ⟨⟨[], U⟩, rfl, .nil, rfl⟩
  | ⟨.frame :: es, U⟩, h => by
      obtain ⟨⟨es', U'⟩, hf, hb, hu⟩ := Env.exists_pointwise (Ω := ⟨es, U⟩) fun p hp => h p hp
      exact ⟨⟨.frame :: es', U'⟩, by simpa only [Env.frames, List.map_cons, List.cons.injEq,
        true_and] using hf, hb, hu⟩
  | ⟨.binding b v :: es, U⟩, h => by
      obtain ⟨v', hv⟩ := h (b, v) List.mem_cons_self
      obtain ⟨⟨es', U'⟩, hf, hb, hu⟩ := Env.exists_pointwise (Ω := ⟨es, U⟩) fun p hp =>
        h p (List.mem_cons_of_mem _ hp)
      exact ⟨⟨.binding b v' :: es', U'⟩, by simpa only [Env.frames, List.map_cons, List.cons.injEq,
        true_and] using hf, .cons ⟨rfl, hv⟩ hb, hu⟩

namespace Call

/-- Proof-only (design v17.10 R10.2, G-9): the lifetime `γ` occurs at no position inspected by
    validity, outside `⊥` contents, in the frames below the current one. -/
def Env.BelowAvoids (γ : Lifetime) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.afterCurFrame.bindings, p.2.AvoidsNB γ

/-- **G-9 carry** (design v17.10 R10.2): the CallPtr's `γ` is avoided (outside `⊥` contents) by
    the frames below the CallPtr *caller*, i.e. two frames down in the callee body. (`afterCurFrame`
    keeps the frame marker, so the design's `afterCurFrame.afterCurFrame` is read as
    `outFrames.afterCurFrame`.) -/
def Env.OuterAvoids (γ : Lifetime) (Ω : Env) : Prop :=
  Env.BelowAvoids γ Ω.outFrames

/-- Avoidance survives a renaming that maps nothing else onto `γ`. -/
theorem Env.BelowAvoids.rename {γ : Lifetime} {ρ : Lifetime → Lifetime} {Ω : Env}
    (h : Env.BelowAvoids γ Ω) (hρ : ∀ a, ρ a = γ → a = γ) : Env.BelowAvoids γ (Ω.rename ρ) := by
  intro p hp
  rw [LLBCA.Env.afterCurFrame_rename, Env.bindings_rename] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (h q hq).rename hρ

/-- **G-9 carry through Reorg-Unfold's global rename** (design v17.10 R10.2, row "Unfold"): the
    fresh names `γs` do not contain `γ`, so `renameMap ηs γs` maps nothing onto `γ` but `γ`. -/
theorem Env.OuterAvoids.unfold_rename {γ : Lifetime} {ηs γs : List Lifetime} {Ω : Env}
    (h : Env.OuterAvoids γ Ω) (hγ : γ ∉ γs) :
    Env.OuterAvoids γ (Ω.rename (renameMap ηs γs)) := by
  unfold Env.OuterAvoids
  rw [Env.outFrames_rename]
  exact Env.BelowAvoids.rename h fun _ => renameMap_eq_of_not_mem hγ

/-- Avoidance from validity in a context where `γ` is not live (entry: `γ` fresh). -/
theorem Env.BelowAvoids.of_valid {Ξ : BC.LftCtx} {γ : Lifetime}
    {Ω : Env} (h : ∀ p ∈ Ω.afterCurFrame.bindings, p.2.AllValidLifetimes Ξ)
    (hγ : ¬ BC.LftLive Ξ γ) : Env.BelowAvoids γ Ω :=
  fun p hp => (h p hp).avoidsNB hγ

/-- **Entry** (G-9, design v17.10 R10.2): at the call, the caller's own simulation invariant
    makes the frames below the caller valid in `Γ^Ω`; a `γ` fresh for `Γ` and for the hidden
    lifetimes is avoided there. -/
theorem Env.BelowAvoids.of_simInvariant {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γ : Lifetime} {Ω : Env} (hi : Env.SimInvariant D Δ Γ [] Ω) (hγ : γ ∉ Γ.live)
    (hh : γ ∉ Ω.hidden) : Env.BelowAvoids γ Ω :=
  Env.BelowAvoids.of_valid (fun p hp => (Env.OuterValidIn.of_simInvariant hi p hp).2)
    fun hl => by
      rcases Finset.mem_union.mp hl with hl | hl
      · exact hγ hl
      · exact hh (List.mem_toFinset.mp hl)

/-- Steps keeping the frames below the current one verbatim (current- and caller-frame writes)
    keep the avoidance. -/
theorem Env.BelowAvoids.of_afterCurFrame_eq {γ : Lifetime} {Ω Ω' : Env}
    (h : Env.BelowAvoids γ Ω) (heq : Ω'.afterCurFrame = Ω.afterCurFrame) :
    Env.BelowAvoids γ Ω' := by
  intro p hp
  rw [heq] at hp
  exact h p hp

/-- **No outer write at the CallPtr `End {γ}` up to `⊥` contents** (G-9, design v17.10 R10.2 and
    R10.2′). At the return point the simulation invariant at `Γ.freshBelow γ` makes every binding
    weakly well formed and valid; if the frames below the current one avoid `γ` outside `⊥`
    contents, any lifetime-ending step `Ω → Ω'` at `kill(Γ.freshBelow γ, {γ})` has a twin that ends
    the current frame as `Ω'` does and changes the outer frames only inside `⊥ (some c)`. -/
theorem CallPtr.no_outer_write_avoids {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γ : Lifetime} {Ω Ω' : Env}
    (hi : Env.SimInvariant D Δ (Γ.freshBelow γ) [] Ω) (hγ : γ ∉ Γ.live)
    (h : LLBCA.Env.EndLifetimes D ((Γ.freshBelow γ).kill {γ}) Ω Ω')
    (hav : Env.BelowAvoids γ Ω) :
    ∃ Ω_c, LLBCA.Env.EndLifetimes D ((Γ.freshBelow γ).kill {γ}) Ω Ω_c ∧
      Ω_c.curFrame.bindings = Ω'.curFrame.bindings ∧
      List.Forall₂ (fun p q => p.1 = q.1 ∧ q.2.botStrip = p.2.botStrip)
        Ω.afterCurFrame.bindings Ω_c.afterCurFrame.bindings := by
  have hD := hi.core.wellFormedAndLive.declsWf
  have hval := Env.OuterValidIn.of_simInvariant hi
  have hmap : ∀ a, BC.LftLive (LLBCA.Env.hctx (Γ.freshBelow γ) Ω) a → a ≠ γ →
      BC.LftLive (LLBCA.Env.hctx ((Γ.freshBelow γ).kill {γ}) Ω) a := by
    intro a ha hne
    rcases Finset.mem_union.mp ha with ha | ha
    · refine Finset.mem_union_left _ (BC.LftLive.freshBelow_killSet hγ ?_)
      exact (Finset.mem_insert.mp ha).resolve_left hne
    · exact Finset.mem_union_right _ ha
  let Q : Value → Value → Prop := fun v v' =>
    (v.WeakWellFormed D Δ ∧ v.AllValidLifetimes (LLBCA.Env.hctx (Γ.freshBelow γ) Ω) ∧
      v.AvoidsNB γ) →
    v.EndLifetimes D (LLBCA.Env.hctx ((Γ.freshBelow γ).kill {γ}) Ω) v' ∧
      v'.botStrip = v.botStrip
  obtain ⟨E, hEf, hEb, hEu⟩ := LLBCA.Env.exists_pointwise (Q := Q) (Ω := Ω) fun p _ => by
    by_cases hc : p.2.WeakWellFormed D Δ ∧
        p.2.AllValidLifetimes (LLBCA.Env.hctx (Γ.freshBelow γ) Ω) ∧ p.2.AvoidsNB γ
    · obtain ⟨v', he, hb⟩ := Value.EndLifetimes.exists_botStrip hD hmap hc.1 hc.2.1 hc.2.2
      exact ⟨v', fun _ => ⟨he, hb⟩⟩
    · exact ⟨p.2, fun hc' => absurd hc' hc⟩
  obtain ⟨hfr, hb, -⟩ := h
  have hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length :=
    (Env.curFrame_bindings_length_of_frames hfr).symm
  have hlenE : Ω.curFrame.bindings.length = E.curFrame.bindings.length :=
    Env.curFrame_bindings_length_of_frames hEf
  rw [Env.bindings_eq_curFrame_append Ω, Env.bindings_eq_curFrame_append E] at hEb
  have hafter := List.forall₂_drop Ω.curFrame.bindings.length hEb
  rw [List.drop_left' rfl, List.drop_left' hlenE.symm] at hafter
  have hafter' : List.Forall₂ (fun p q => p.1 = q.1 ∧
      p.2.EndLifetimes D (LLBCA.Env.hctx ((Γ.freshBelow γ).kill {γ}) Ω) q.2 ∧
        q.2.botStrip = p.2.botStrip) Ω.afterCurFrame.bindings E.afterCurFrame.bindings := by
    obtain ⟨hl, hz⟩ := List.forall₂_iff_zip.mp hafter
    refine List.forall₂_iff_zip.mpr ⟨hl, fun {p q} hpq => ?_⟩
    have hp := (List.of_mem_zip hpq).1
    obtain ⟨h1, h2⟩ := hz hpq
    obtain ⟨hw, hv⟩ := hval p hp
    exact ⟨h1, h2 ⟨hw, hv, hav p hp⟩⟩
  refine ⟨E.withCurFrame Ω'.curFrame.bindings, ⟨?_, ?_, hEu⟩,
    Env.curFrame_bindings_withCurFrame E _, ?_⟩
  · rw [Env.frames_withCurFrame E _ (hlen.trans hlenE), hEf]
  · rw [Env.bindings_withCurFrame]
    rw [Env.bindings_eq_curFrame_append Ω, Env.bindings_eq_curFrame_append Ω'] at hb
    rw [Env.bindings_eq_curFrame_append Ω]
    have hcur := List.forall₂_take Ω.curFrame.bindings.length hb
    rw [List.take_left' rfl, List.take_left' hlen] at hcur
    exact List.rel_append hcur (hafter'.imp fun {_ _} hpq => ⟨hpq.1, hpq.2.1⟩)
  · rw [Env.afterCurFrame_withCurFrame]
    exact hafter'.imp fun {_ _} hpq => ⟨hpq.1, hpq.2.2⟩

/-- A predicate holding at every dead lifetime and closed downwards along every stored constraint
    is closed downwards along `LftLe` (BC proof lemma). -/
theorem _root_.BorrowCheck.BC.LftLe.down_closed {Γ : BC.LftCtx} (P : Option Lifetime → Prop)
    (hdead : ∀ a, BC.LftDead Γ a → P a)
    (hc : ∀ c ∈ Γ.constraints, P (some c.longer) → P (some c.shorter)) :
    ∀ {a b : Option Lifetime}, BC.LftLe Γ a b → P b → P a := by
  intro a b h
  induction h with
  | refl he => exact fun hb => he ▸ hb
  | assum hc' => exact hc _ hc'
  | trans _ _ ih₁ ih₂ => exact fun hb => ih₁ (ih₂ hb)
  | deadLe hd => exact fun _ => hdead _ hd

/-- **G-9 give-back, `γ_not_ge_frozen`** (design v17.10 R10.2, row "Give-back into an outer²
    loan"). Let `Ξ` be a body context keeping the CallPtr context `Γ.freshBelow γ` live, whose
    stored constraints all hold there, and whose live lifetimes are not hidden in `Ω`. Then in the
    hidden context `Ξ^Ω` no lifetime live at the CallPtr is below `γ`: content typed against a
    caller-era promise cannot hold `γ` where the promise asks for an outliving lifetime. -/
theorem not_le_freshBelow_hctx {Γ Ξ : BC.LftCtx} {Ω : Env} {γ α : Lifetime}
    (hγ : γ ∉ Γ.live) (hα : α ∈ Γ.live)
    (hlive : (Γ.freshBelow γ).live ⊆ Ξ.live)
    (hc : ∀ c ∈ Ξ.constraints, BC.LftLe (Γ.freshBelow γ) (some c.shorter) (some c.longer))
    (hh : ∀ h ∈ Ω.hidden, h ∉ Ξ.live)
    (hup : ∀ c ∈ Ω.upConstraints, c.longer ∈ Γ.live) :
    ¬ BC.LftLe (Env.hctx Ξ Ω) (some α) (some γ) := by
  let P : Option Lifetime → Prop := fun a =>
    a = some γ ∨ (BC.LftDead (Γ.freshBelow γ) a ∧ ∀ h ∈ Ω.hidden, a ≠ some h)
  have hγΞ : γ ∈ Ξ.live := hlive (Finset.mem_insert_self _ _)
  have hnh : ∀ {s : Lifetime}, s ∈ Ξ.live → ∀ h ∈ Ω.hidden, some s ≠ some h := by
    intro s hs h hm he
    cases he
    exact hh _ hm hs
  have hdead : ∀ a, BC.LftDead (Env.hctx Ξ Ω) a → P a := by
    intro a ha
    cases ha with
    | emptyDead hae =>
        subst hae
        exact .inr ⟨.emptyDead rfl, fun _ _ he => nomatch he⟩
    | @dead s hae hn =>
        subst hae
        refine .inr ⟨.dead rfl fun hs => hn (Finset.mem_union_left _ (hlive hs)), ?_⟩
        intro h hm he
        cases he
        exact hn (Finset.mem_union_right _ (List.mem_toFinset.mpr hm))
  have hcl : ∀ c ∈ (Env.hctx Ξ Ω).constraints, P (some c.longer) → P (some c.shorter) := by
    intro c hcm hP
    rcases Env.mem_hctx_constraints.mp hcm with hcm | ⟨hanc, -⟩ | ⟨hcu, -, -, -⟩
    · have hle := hc c hcm
      have hs : c.shorter ∈ Ξ.live := (Ξ.liveValid c hcm).1
      rcases hP with hl | ⟨hd, -⟩
      · rcases BC.LftLe.freshBelow_target hγ hle hl with hs' | hd'
        · exact .inl hs'
        · exact .inr ⟨hd', hnh hs⟩
      · exact .inr ⟨hd.leDead hle, hnh hs⟩
    · have hlh : c.longer ∈ Ω.hidden := Env.mem_hidden_of_mem_anchors hanc
      rcases hP with hl | ⟨-, hn⟩
      · cases hl
        exact absurd hγΞ (hh _ hlh)
      · exact absurd rfl (hn _ hlh)
    · have hlΓ : c.longer ∈ Γ.live := hup c hcu
      rcases hP with hl | ⟨hd, -⟩
      · cases hl
        exact absurd hlΓ hγ
      · exact absurd (Finset.mem_insert_of_mem hlΓ) (BC.LftDead.not_live hd)
  intro hle
  rcases BC.LftLe.down_closed P hdead hcl hle (.inl rfl) with he | ⟨hd, -⟩
  · cases he
    exact hγ hα
  · cases hd with
    | dead he hn =>
        cases he
        exact hn (Finset.mem_insert_of_mem hα)
    | emptyDead he => cases he

/-- `not_le_freshBelow_hctx` at a lifted body context `liftContext (Γ.freshBelow γ) Ξ σ`: only
    the callee's instantiated constraints need to hold at the CallPtr context. -/
theorem not_le_freshBelow_liftContext {Γ Ξ : BC.LftCtx} {σ : Lifetime → Lifetime} {Ω : Env}
    {γ α : Lifetime} (hγ : γ ∉ Γ.live) (hα : α ∈ Γ.live)
    (hc : ∀ c ∈ (Ξ.substLifetimes σ).constraints,
      BC.LftLe (Γ.freshBelow γ) (some c.shorter) (some c.longer))
    (hh : ∀ h ∈ Ω.hidden, h ∉ (liftContext (Γ.freshBelow γ) Ξ σ).live)
    (hup : ∀ c ∈ Ω.upConstraints, c.longer ∈ Γ.live) :
    ¬ BC.LftLe (Env.hctx (liftContext (Γ.freshBelow γ) Ξ σ) Ω) (some α) (some γ) := by
  refine not_le_freshBelow_hctx hγ hα (fun _ hx => Finset.mem_union_left _ hx) ?_ hh hup
  intro c hcm
  rcases Finset.mem_union.mp hcm with hcm | hcm
  · exact .assum hcm
  · exact hc c hcm

/-- **G-9 give-back, `frozen_live_body`** (design v17.10 R10.2): a lifetime live at the call stays
    live through every lifetime-ending step of the body, whose kill set cannot outlive a frozen
    lifetime. Hence no give-back in the body targets a loan whose owning lifetime is caller-era:
    the give-back rules need that lifetime dead. -/
theorem frozen_live_body {Γ Ξ : BC.LftCtx} {σ : Lifetime → Lifetime}
    {Alpha : Finset Lifetime} {Ω : Env} {α : Lifetime} (hα : α ∈ Γ.live)
    (hg : BC.NoOutliveFrozen (liftContext Γ Ξ σ) Alpha) :
    ¬ BC.LftDead (Env.hctx ((liftContext Γ Ξ σ).kill Alpha) Ω) (some α) := by
  intro hd
  cases hd with
  | dead he hn =>
      cases he
      exact hn (Finset.mem_union_left _ (hg α (liftContext_caller_frozen Γ Ξ σ hα)))
  | emptyDead he => cases he

end Call

end BorrowCheck.LLBCA

end
