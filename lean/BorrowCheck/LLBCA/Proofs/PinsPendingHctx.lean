module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.InitLfts

/-!
# `hidden_pinned` up to the pending pins, on the real bodies

`Env.HiddenPinnedPending.of_wf` stated on `Env.hctx` (`Γ^Ω`) and `Env.prot`
(`reports/bc3-assess-o10.md`). A hidden lifetime need not be unconstrained in `Γ^Ω` (anchor pairs
`ζ ≤ η`); the statement holds because of the protected lifetimes:

* **Lemma H** (`Env.hctx_lftLe_hidden`): above a hidden lifetime, `Γ^Ω` only orders hidden ones;
* **Lemma P** (`Env.hctx_lftLe_inv`): `z ∉ hidden ∨ z ∈ prot` is closed upward along a non-dead
  `≤` of `Γ^Ω` — an anchor step out of a visible lifetime needs it live in `Γ`, which puts the
  target in `reach(Γ.live)`.

Node by node (`Value.ownInitLfts_hctx`), a hidden own initial lifetime of a visible node is either
absent (it would make a current lifetime the BC view shows hidden, or a dead one live), protected
(a live current lifetime the view shows lies below it), or that of a dead mutable borrow.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open Classical

/-- **Lemma P.** In `Γ^Ω`, `z ∉ hidden(Ω) ∨ z ∈ prot(Γ, Ω)` is closed upward along a `≤` from a
    lifetime that is not dead. -/
theorem Env.hctx_lftLe_inv {Γ : BC.LftCtx} {Ω : Env} (hhw : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅)
    {u w : Option Lifetime} (h : BC.LftLe (Env.hctx Γ Ω) u w)
    (hu : ¬ BC.LftDead (Env.hctx Γ Ω) u) :
    ∀ z, u = some z → (z ∉ Ω.hidden ∨ z ∈ Env.prot Γ Ω) →
      ¬ BC.LftDead (Env.hctx Γ Ω) w ∧
      ∃ z', w = some z' ∧ (z' ∉ Ω.hidden ∨ z' ∈ Env.prot Γ Ω) := by
  induction h with
  | refl heq => intro z hz hi; subst heq; exact ⟨hu, z, hz, hi⟩
  | @assum a b hc =>
      intro z hz hi
      cases hz
      have hnd : ¬ BC.LftDead (Env.hctx Γ Ω) (some b) := fun hd => by
        cases hd with
        | dead hdeq hn => cases hdeq; exact hn ((Env.hctx Γ Ω).liveValid _ hc).2
        | emptyDead hdeq => cases hdeq
      refine ⟨hnd, b, rfl, ?_⟩
      rcases Env.mem_hctx_constraints.mp hc with hc | ⟨hpa, hs⟩ | ⟨-, -, -, hnh⟩
      · left; intro hb
        have : b ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hb,
            Finset.mem_union_left _ (Γ.liveValid _ hc).2⟩
        rw [hhw] at this; simp at this
      · right
        have hη : b ∈ Ω.hidden := Env.mem_hidden_of_mem_anchors hpa
        have hstep : Env.AnchorStep Ω a b := ⟨hpa, hη⟩
        unfold Env.prot Env.reach
        refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hη, ?_⟩
        rcases hi with hi | hi
        · rcases hs with hs | hs
          · exact ⟨a, hs, .single hstep⟩
          · exact absurd hs hi
        · unfold Env.prot Env.reach at hi
          obtain ⟨ζ, hζ, ht⟩ := (Finset.mem_filter.mp hi).2
          exact ⟨ζ, hζ, .tail ht hstep⟩
      · exact .inl hnh
  | trans h₁ h₂ ih₁ ih₂ =>
      intro z hz hi
      obtain ⟨hnd, z', hz', hi'⟩ := ih₁ hu z hz hi
      exact ih₂ hnd z' hz' hi'
  | deadLe hd => exact absurd hd hu

/-- A hidden lifetime is live in `Γ^Ω`. -/
theorem Env.hctx_not_dead_of_hidden {Γ : BC.LftCtx} {Ω : Env} {b : Lifetime} (hb : b ∈ Ω.hidden) :
    ¬ BC.LftDead (Env.hctx Γ Ω) (some b) := fun hd => by
  cases hd with
  | dead hdeq hn => cases hdeq; exact hn (Finset.mem_union_right _ (List.mem_toFinset.mpr hb))
  | emptyDead hdeq => cases hdeq

/-- A visible lifetime live in `Γ^Ω` below `a` makes a hidden `a` protected (Lemma P). -/
theorem Env.hctx_prot_of_visible_le {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅) {b a : Lifetime}
    (hb : b ∈ (Env.hctx Γ Ω).live) (hbv : b ∉ Ω.hidden)
    (h : BC.LftLe (Env.hctx Γ Ω) (some b) (some a)) (ha : a ∈ Ω.hidden) : a ∈ Env.prot Γ Ω := by
  obtain ⟨-, z', hz', hi⟩ := Env.hctx_lftLe_inv hhw h (fun hd => by
    cases hd with
    | dead hdeq hn => cases hdeq; exact hn hb
    | emptyDead hdeq => cases hdeq) b rfl (.inl hbv)
  cases hz'
  exact hi.resolve_left (not_not.mpr ha)

section
variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **Node-level twin of `Value.ownInitLfts_avoid`, in `Γ^Ω`.** A hidden own initial lifetime of
    a node well formed and valid in `Γ^Ω`, whose BC view avoids the hidden lifetimes, is protected
    or that of a dead mutable borrow. -/
theorem Value.ownInitLfts_hctx {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅) (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    (hupWf : Env.UpWf Γ Ω)
    {N : Value} {Α : BC.LftSet} {ad : Bool} (hwf : N.WellFormed D Δ (Env.hctx Γ Ω) Α ad)
    (hval : N.AllValidLifetimes (Env.hctx Γ Ω)) (hview : ∀ b ∈ N.toBC.lifetimes, b ∉ Ω.hidden)
    (hview_up : ∀ b ∈ N.toBC.lifetimes, ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe Γ (some c.longer) (some b))
    {a : Lifetime} (ha : a ∈ N.ownInitLfts) (hah : a ∈ Ω.hidden) :
    a ∈ Env.prot Γ Ω ∨ ∃ ℓ τ_p_0 τ_p v, N = .mutBorrow ℓ a none τ_p_0 τ_p v := by
  -- above a hidden lifetime: hidden or above an upward target (Lemma H), so neither shown by the
  -- view nor dead
  have hup : ∀ {x : Lifetime} {w : Option Lifetime}, x ∈ Ω.hidden →
      BC.LftLe (Env.hctx Γ Ω) (some x) w →
      (∀ b, w = some b → b ∉ Ω.hidden ∧ ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe Γ (some c.longer) (some b)) →
      False := by
    intro x w hx h hw
    rcases Env.hctx_lftLe_hidden hX hupWf h x rfl hx with ⟨y, hy, hym⟩ | ⟨c, hcu, y, hy, hcy⟩
    · exact (hw y hy).1 hym
    · exact (hw y hy).2 c hcu hcy
  have hdeadc : ∀ {w : Option Lifetime}, BC.LftDead (Env.hctx Γ Ω) w →
      ∀ b, w = some b → b ∉ Ω.hidden ∧ ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe Γ (some c.longer) (some b) :=
    fun hd b hb => by
      subst hb
      refine ⟨fun hbh => Env.hctx_not_dead_of_hidden hbh hd, fun c hcu hcb => ?_⟩
      have hbl : b ∈ Γ.live := hcb.live (hupWf.1 c hcu).2
      exact BC.LftDead.not_live hd (Finset.mem_union_left _ hbl)
  have hshow : ∀ {w : Option Lifetime}, (∀ b, w = some b → b ∈ N.toBC.lifetimes) →
      ∀ b, w = some b → b ∉ Ω.hidden ∧ ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe Γ (some c.longer) (some b) :=
    fun h b hb => ⟨hview b (h b hb), hview_up b (h b hb)⟩
  cases N with
  | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      simp only [Value.ownInitLfts, Finset.mem_singleton] at ha
      subst ha
      cases α with
      | none => exact .inr ⟨ℓ, τ_p_0, τ_p, v, rfl⟩
      | some b =>
          obtain ⟨hlb, -⟩ := hwf
          exact .inl (Env.hctx_prot_of_visible_le hhw (BC.LftValid_some.mp hval.2.1)
            (hview b (by simp [Value.toBC, BC.Ty.lifetimes])) hlb hah)
  | mutLoan vis ℓ α₀ α τ_f τs =>
      simp only [Value.ownInitLfts, Finset.mem_singleton] at ha
      subst ha
      obtain ⟨hla, hvis, -⟩ := hwf
      cases vis with
      | true =>
          exact (hup hah hla (hshow fun b hb => by
            cases hb; simp [Value.toBC, BC.Ty.lifetimes])).elim
      | false => exact (hup hah hla (hdeadc (hvis rfl))).elim
  | virtualMutLoan α₀ α v τ_f τs =>
      simp only [Value.ownInitLfts, Finset.mem_singleton] at ha
      subst ha
      obtain ⟨-, hla, -⟩ := hwf
      exact (hup hah hla (hshow fun b hb => by
        cases hb; simp [Value.toBC, BC.Ty.lifetimes])).elim
  | shrBorrow ℓ α₀ τ₀ α τ =>
      cases α with
      | none => simp [Value.ownInitLfts] at ha
      | some b =>
          simp only [Value.ownInitLfts, reduceCtorEq, ↓reduceIte, Finset.mem_singleton] at ha
          subst ha
          obtain ⟨hlb, -⟩ := hwf
          exact .inl (Env.hctx_prot_of_visible_le hhw (BC.LftValid_some.mp hval.2.2.1)
            (hview b (by simp [Value.toBC, BC.Ty.lifetimes])) hlb hah)
  | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      obtain ⟨hlα, hlβ, -, hres, -⟩ := hwf
      simp only [Value.ownInitLfts, Finset.mem_union, Finset.mem_singleton] at ha
      rcases ha with rfl | ha
      · cases res with
        | true =>
            exact (hup hah hlα (hshow fun b hb => by
              cases hb; simp [Value.toBC, BC.Ty.lifetimes])).elim
        | false => exact (hup hah hlα (hdeadc (hres rfl))).elim
      · cases β with
        | none => simp at ha
        | some b =>
            simp only [reduceCtorEq, ↓reduceIte, Finset.mem_singleton] at ha
            subst ha
            have hbv : b ∉ Ω.hidden := by
              cases res with
              | true => exact hview b (by simp [Value.toBC, BC.Ty.lifetimes])
              | false => exact hview b (by simp [Value.toBC, BC.Ty.lifetimes])
            exact .inl (Env.hctx_prot_of_visible_le hhw (BC.LftValid_some.mp hval.2.2.2.1) hbv hlβ hah)
  | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      cases β with
      | none => simp [Value.ownInitLfts] at ha
      | some b =>
          simp only [Value.ownInitLfts, reduceCtorEq, ↓reduceIte, Finset.mem_singleton] at ha
          subst ha
          obtain ⟨hlb, -⟩ := hwf
          exact .inl (Env.hctx_prot_of_visible_le hhw (BC.LftValid_some.mp hval.2.1)
            (hview b (by simp [Value.toBC, BC.Ty.lifetimes])) hlb hah)
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      obtain ⟨-, hlβ, hlαβ, -, -, -, -, -, hvis, -⟩ := hwf
      -- the current lifetime is shown by the view or dead, hence not hidden nor above `Ω.up`
      have hβ : ∀ b, β = some b →
          b ∉ Ω.hidden ∧ ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe Γ (some c.longer) (some b) := by
        intro b hb
        cases res with
        | true =>
            subst hb
            exact ⟨hview b (by simp [Value.toBC, BC.Ty.lifetimes]),
              hview_up b (by simp [Value.toBC, BC.Ty.lifetimes])⟩
        | false =>
            cases vis with
            | true =>
                subst hb
                exact ⟨hview b (by simp [Value.toBC, BC.Ty.lifetimes]),
                  hview_up b (by simp [Value.toBC, BC.Ty.lifetimes])⟩
            | false => exact hdeadc (hvis rfl) b hb
      simp only [Value.ownInitLfts, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact (hup hah (.trans hlαβ hlβ) hβ).elim
      · exact (hup hah hlβ hβ).elim
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
      simp only [Value.ownInitLfts, Finset.mem_singleton] at ha
      subst ha
      obtain ⟨hlb, hvis, -⟩ := hwf
      cases vis with
      | true =>
          exact (hup hah hlb (hshow fun b hb => by
            cases hb; simp [Value.toBC, BC.Ty.lifetimes])).elim
      | false => exact (hup hah hlb (hdeadc (hvis rfl))).elim
  | _ => simp [Value.ownInitLfts] at ha

/-- **`hidden_pinned` up to the pending pins, in `Γ^Ω`** (`reports/bc3-assess-o10.md` §3), from the
    local well-formedness and validity of the nodes read in `Γ^Ω`, `hidden_wf`, and
    `Env.OuterPinned`. `Env.HiddenPinnedPending.of_wf` is proved from it. -/
theorem Env.hiddenPinnedPending_of_wf_hctx {Γ : BC.LftCtx} {Ω : Env}
    (hnwf : ∀ {π : Path} {N : Value}, EnvRead Ω π N →
      ∃ (Α : BC.LftSet) (ad : Bool), N.WellFormed D Δ (Env.hctx Γ Ω) Α ad)
    (hnval : ∀ {π : Path} {N : Value}, EnvRead Ω π N → N.AllValidLifetimes (Env.hctx Γ Ω))
    (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω)
    (houter : ∀ x v, (BC.Binder.named x, v) ∈ Ω.outFrames.bindings →
      Ω.hidden.toFinset ∩ v.initLfts ⊆ Env.prot Γ Ω) :
    ∀ (π : Path) (N : Value), EnvRead Ω π N → Ω.VisiblePath π → ∀ a ∈ N.ownInitLfts,
      a ∈ Ω.hidden → a ∉ Env.prot Γ Ω →
        ¬ Ω.OutsideCurFrame π ∧
          ∃ (ℓ : LoanId) (τ_p_0 τ_p : BC.Ty) (v_c : Value), N = .mutBorrow ℓ a none τ_p_0 τ_p v_c := by
  intro π N hr hvis a ha hah hap
  obtain ⟨x, root, hget, hva⟩ := hvis
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hrr : Read root π.projs N := by
    cases hr with
    | base hl' hr' =>
        rw [hl] at hl'
        cases hl'
        exact hr'
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hcur : ¬ Ω.OutsideCurFrame π := by
    intro hout
    unfold Env.OutsideCurFrame at hout
    have hroot : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings := by
      have hget' := hget
      rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_right hout] at hget'
      rw [Env.outFrames_bindings]
      exact List.mem_of_getElem? hget'
    exact hap (houter x root hroot (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah,
      hrr.initLfts_subset hva (N.ownInitLfts_subset_initLfts ha)⟩))
  refine ⟨hcur, ?_⟩
  obtain ⟨Α, ad, hNwf⟩ := hnwf hr
  have hview : ∀ b ∈ N.toBC.lifetimes, b ∉ Ω.hidden := fun b hb hbh => by
    have h : b ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hbh, Read.toBC_lifetimes_subset hrr hva hb⟩
    rw [hhw.2.2.1 x root hmem] at h
    simp at h
  have hview_up : ∀ b ∈ N.toBC.lifetimes, ∀ c ∈ Ω.upConstraints,
      ¬ BC.LftLe Γ (some c.longer) (some b) := fun b hb c hcu hle =>
    hup.2.1 c hcu b hle x root hmem (Read.toBC_lifetimes_subset hrr hva hb)
  rcases Value.ownInitLfts_hctx hhw.2.1 hhw.not_live hup hNwf (hnval hr) hview hview_up ha hah with h | h
  · exact absurd h hap
  · exact h

end

end BorrowCheck.LLBCA

end
