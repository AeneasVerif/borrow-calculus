module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.HeaderClosed
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndPins
public import BorrowCheck.BC.Proofs.EndableFolded

/-!
# No dead bad header below a pin (crate PH)

`reports/bc3-inv-crate-ph.md` §2, §2.1. A pin (Reorg-PinDeadMutableBorrow) makes every position
strictly below the pinned borrow header-less, so a dead borrow there that had a BC header loses
the form its header gave it (`Env.headerForm_of_targetB`). Every pin site has BC's `endable` on
the pre-step state, which excludes a *bad* dead header there: this file has

* the proof-side kit facts `Env.NoDeadBadHeaderCur` / `Env.NoDeadBadHeaderOuter` (every
  header-ful dead mutable borrow of a named binding of the current frame / of an outer frame has
  its give-back form in `Γ^Ω`), not `sim_inv` conjuncts, and their preservation by a pin
  (`Env.DeadHeaderFormsOn.pin`: positions not below the pin keep their header status and
  content view, positions below it lose their header);
* their derivation from `endable` (`Env.deadHeaderForm_of_endable`): a visible header is the dead
  clause of Endable-MutableBorrow (`Env.endPinPremise_of_root`); a folded header of a fold at a
  visible position is the folded twin `BC.Ty.Endable.adt_fieldHeader`, at the header lifetime,
  dead because the borrow is (`Env.headerTypingB'`). The residue (`Env.PinHeaderResidue`) is a
  folded header whose fold lies inside another folded value, or a two-state mutable borrow written
  in a declared field type.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### Pins and headers -/

/-- A write keeps the binder of every position. -/
theorem EnvWrite.binder_back {Ω Ω' : Env} {π : Path} {nv : Value} (hw : EnvWrite Ω π nv Ω')
    {i : Nat} {b : BC.Binder} {u : Value} (h : Ω'.bindings[i]? = some (b, u)) :
    ∃ u₀, Ω.bindings[i]? = some (b, u₀) := by
  by_cases hi : i = π.pos
  · subst hi
    obtain ⟨hl, -, hΩ⟩ := hw
    rename_i root out
    subst hΩ
    obtain ⟨⟨b₀, r⟩, hb₀, hr⟩ := Option.map_eq_some_iff.mp hl
    change r = root at hr
    subst hr
    rw [Env.bindings_update Ω π.pos out hb₀,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp hb₀).1] at h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨_, hb₀⟩
  · exact ⟨u, by rw [← hw.bindings_getElem?_ne hi]; exact h⟩

/-- **A pin keeps the header status backwards** at every position not extending the pin position
    (twin of `Env.BCHeaderAt.pin_fwd`, through `Value.HeaderAt.retype_back`). -/
theorem Env.BCHeaderAt.pin_back {D : BC.DeclCtx} {Ω Ω' : Env} {π : Path} {old nt : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π nt Ω') (hbc : nt.toBC = old.toBC) {ρ : Path}
    (hρ : ρ.pos = π.pos → ∀ T, ρ.projs ≠ π.projs ++ T) {β : Option Lifetime} {P C' : BC.Ty}
    (h : Ω'.BCHeaderAt D ρ β P C') : ∃ C, Ω.BCHeaderAt D ρ β P C := by
  obtain ⟨b, v, hb, hh⟩ := Env.bcHeaderAt_iff_value.mp h
  by_cases hpos : ρ.pos = π.pos
  · obtain ⟨u₀, hb₀⟩ := hw.binder_back hb
    obtain ⟨hl, hwr, hΩ⟩ := hw
    rename_i root out
    subst hΩ
    have hro : Read root π.projs old := by
      cases hr with
      | base hl₂ hr₂ =>
          rw [hl] at hl₂
          cases hl₂
          exact hr₂
    have hl₀ : Ω.lookup π.pos = some u₀ := by simp [Env.lookup, ← hpos, hb₀]
    obtain rfl : u₀ = root := Option.some.inj (hl₀.symm.trans hl)
    have hb₁ : (Ω.update π.pos out).bindings[π.pos]? = some (b, out) := by
      rw [Env.bindings_update Ω π.pos out (hpos ▸ hb₀),
        List.getElem?_set_self (List.getElem?_eq_some_iff.mp (hpos ▸ hb₀)).1]
    rw [hpos, hb₁] at hb
    obtain rfl : v = out := (Prod.mk.inj (Option.some.inj hb)).2.symm
    obtain ⟨C, hh₀, -⟩ := hh.retype_back hwr hro
      (Value.RetypeViews.of_toBC_eq (D := D) (Δ := TyVarCtx.empty) (K := BC.LftCtx.empty) hro hbc)
      (hρ hpos)
    exact ⟨C, Env.bcHeaderAt_iff_value.mpr ⟨b, u₀, hpos ▸ hb₀, hh₀⟩⟩
  · exact ⟨C', Env.bcHeaderAt_iff_value.mpr ⟨b, v, by rw [← hw.bindings_getElem?_ne hpos]; exact hb,
      hh⟩⟩

/-! ### The kit facts -/

/-- Proof-side: every header-ful dead mutable borrow of a named binding selected by `S` (position,
    name) has its give-back form in `Γ^Ω`. -/
def Env.DeadHeaderFormsOn (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (S : Path → String → Prop) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (x : String) (u : Value) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value) (β : Option Lifetime) (P C : BC.Ty),
    Ω.bindings[π_b.pos]? = some (.named x, u) → S π_b x →
    EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) → Ω.BCHeaderAt D π_b β P C →
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p

/-- **`no_dead_bad_header_cur`** (`reports/bc3-inv-crate-ph.md` §2.1 item 2; proof-side kit fact,
    not a `sim_inv` conjunct): every header-ful dead mutable borrow of a named binding of the
    current frame has its give-back form in `Γ^Ω`, that is, its header is good there
    (`Env.headerForm_of_target`). Derived at the pin sites from BC's `endable`
    (`Env.deadHeaderForm_of_endable`). -/
def Env.NoDeadBadHeaderCur (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  Env.DeadHeaderFormsOn D Δ Γ (fun π _ => π.pos < Ω.curFrame.bindings.length) Ω

/-- The outer-frame twin of `Env.NoDeadBadHeaderCur`: the pins of the outer frames
    (`end_pins_outer`) need it. Not derived from the step's `endable`, which covers the current
    frame only (`reports/bc3-inv-crate-ph.md` §2: from the frame's own Ends, history). -/
def Env.NoDeadBadHeaderOuter (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  Env.DeadHeaderFormsOn D Δ Γ (fun π _ => Ω.curFrame.bindings.length ≤ π.pos) Ω

/-- **A pin keeps the header-ful dead forms** (Reorg-PinDeadMutableBorrow at a pin path of a named
    binding): a position not below the pin keeps its header status backwards
    (`Env.BCHeaderAt.pin_back`), its binder and its content's BC view; a position strictly below
    the pin is header-less after it (`Env.BCHeaderAt.not_below_closed`). -/
theorem Env.DeadHeaderFormsOn.pin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {S : Path → String → Prop} {Ω Ω' : Env} {π : Path} {x₀ : String} {root : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (h : Env.DeadHeaderFormsOn D Δ Γ S Ω)
    (hget : Ω.bindings[π.pos]? = some (.named x₀, root))
    (hm : Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c)) (hpa : root.PinAlong π.projs)
    (hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) Ω') :
    Env.DeadHeaderFormsOn D Δ Γ S Ω' := by
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := .base hl hm
  have hK : Env.hctx Γ Ω' = Env.hctx Γ Ω := EnvWrite.hctx_eq hw hr (by simp [Value.folds])
  have hbc : (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c).toBC =
      (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).toBC := by simp [Value.toBC]
  intro π_b x u ℓ' α₀' σ_0 σ w' β P C hb hS hr' hh
  rw [hK]
  obtain ⟨u₀, hb₀⟩ := hw.binder_back hb
  have hback : (π_b.pos = π.pos → ∀ T, π_b.projs ≠ π.projs ++ T) → ∃ C₀, Ω.BCHeaderAt D π_b β P C₀ :=
    fun hρ => Env.BCHeaderAt.pin_back hr hw hbc hρ hh
  rcases EnvWrite.keepPin_read_back hl hm hpa hw pin_childAt hr' with ⟨-, he⟩ | hr₀ |
      ⟨e, S', y, hpos, hπ, hry, hwy, -⟩
  · cases he
  · by_cases hbelow : ∃ (e : PathElem) (S' : PathElems), π_b = π ++ (e :: S')
    · obtain ⟨e, S', rfl⟩ := hbelow
      exact absurd hh (Env.BCHeaderAt.not_below_closed hw.read_written
        (fun _ _ hv => by simp [Value.VisibleAlong] at hv)
        (fun _ _ hv => by simp [Value.VisibleAlongUpToFolded] at hv)
        (fun _ _ _ _ _ _ _ _ he => by cases he) e S')
    · obtain ⟨C₀, hh₀⟩ := hback fun hpos T hT => by
        cases T with
        | nil =>
            have hπb : π_b = π := by
              obtain ⟨bp, bs⟩ := π_b
              obtain ⟨pp, ps⟩ := π
              simp only [List.append_nil] at hT hpos
              rw [hpos, hT]
            subst hπb
            cases EnvRead.det hr' hw.read_written
        | cons e S' =>
            refine hbelow ⟨e, S', ?_⟩
            obtain ⟨bp, bs⟩ := π_b
            obtain ⟨pp, ps⟩ := π
            simp only at hT hpos
            rw [hpos, hT]
            rfl
      exact h π_b x u₀ ℓ' α₀' σ_0 σ w' β P C₀ hb₀ hS hr₀ hh₀
  · obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
    have hπ' : π = ⟨π_b.pos, π_b.projs ++ PathElem.deref :: S'⟩ := by
      obtain ⟨pp, ps⟩ := π
      simp only at hpos hπ
      rw [hpos, hπ]
    have hrold : Read w₀ S' (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := by
      rw [hπ'] at hr
      obtain ⟨y', hy', hry'⟩ := EnvRead.split hr
      obtain rfl := EnvRead.det hy' hry
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hry'
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hrc
    have hto : w'.toBC = w₀.toBC := Write.toBC_congr hw₀ hrold hbc
    obtain ⟨C₀, hh₀⟩ := hback fun _ T hT => by
      have := congrArg List.length (hT.trans (congrArg (· ++ T) hπ))
      simp at this
    have hf := h π_b x u₀ ℓ' α₀' σ_0 σ w₀ β P C₀ hb₀ hS hry hh₀
    unfold HasType at hf ⊢
    rw [hto]
    exact hf

/-- `Env.NoDeadBadHeaderCur` is kept by a pin. -/
theorem Env.NoDeadBadHeaderCur.pin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {x₀ : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {v_c : Value} (h : Env.NoDeadBadHeaderCur D Δ Γ Ω)
    (hget : Ω.bindings[π.pos]? = some (.named x₀, root))
    (hm : Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c)) (hpa : root.PinAlong π.projs)
    (hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) Ω') :
    Env.NoDeadBadHeaderCur D Δ Γ Ω' := by
  unfold Env.NoDeadBadHeaderCur
  rw [Call.EnvWrite.curFrame_length_eq hw]
  exact Env.DeadHeaderFormsOn.pin h hget hm hpa hw

/-- `Env.NoDeadBadHeaderOuter` is kept by a pin. -/
theorem Env.NoDeadBadHeaderOuter.pin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {x₀ : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {v_c : Value} (h : Env.NoDeadBadHeaderOuter D Δ Γ Ω)
    (hget : Ω.bindings[π.pos]? = some (.named x₀, root))
    (hm : Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c)) (hpa : root.PinAlong π.projs)
    (hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) Ω') :
    Env.NoDeadBadHeaderOuter D Δ Γ Ω' := by
  unfold Env.NoDeadBadHeaderOuter
  rw [Call.EnvWrite.curFrame_length_eq hw]
  exact Env.DeadHeaderFormsOn.pin h hget hm hpa hw

/-! ### Deriving the facts from `endable` -/

/-- The header lifetime of a dead mutable borrow is dead in `Γ^Ω`, hence in `Γ`
    (`Env.headerTypingB'`: the borrow's view `∅` outlives it), unless a mutable borrow at or above
    it is related to the fold's field type only by Subtype-MutableBorrow-Dead-Right; then the
    borrow has its full form `Γ^Ω ⊢ w : τ_p` (the kill-step form at the view `∅`). -/
theorem Env.deadHeader_lftDead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {ad : Bool} {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {β : Option Lifetime} {P C : BC.Ty}
    (hD : D.WellFormed) (hbw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Env.hctx Γ Ω) ∅ ad)
    (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hh : Ω.BCHeaderAt D π_b β P C) :
    BC.LftDead Γ β ∨ HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p := by
  rcases Env.headerTypingB' hD hbw hr hh with ⟨-, hge, -, -⟩ | hk
  · cases BC.LftDead.leDead (BC.LftDead.emptyDead rfl) hge with
    | emptyDead h => exact .inl (.emptyDead h)
    | dead hα_eq hx =>
        exact .inl (.dead hα_eq fun hl => hx ((Env.hctx_live_mem_iff Γ Ω _).mpr (.inl hl)))
  · simpa only [BC.LftCtx.killOpt] using Or.inr hk

/-- **The residue of the derivation from `endable`**: `π_b` is the position `R` in the field `k` of
    an unanchored folded value at `π_f` whose position is not visible in its binding (the fold lies
    inside another folded value: its type arguments are related to the enclosing field type by
    subtyping only, P-RELAX's view), or whose declared field reads a two-state mutable borrow
    along `R` (`BC.TypeDecl.TwoStateAt`). -/
def Env.PinHeaderResidue (D : BC.DeclCtx) (Ω : Env) (π_b : Path) : Prop :=
  ∃ (π_f : Path) (k : Nat) (R : BC.PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (T_d : BC.TypeDecl),
    π_b.pos = π_f.pos ∧ π_b.projs = π_f.projs ++ .field k :: R.toLLBCA ∧
    EnvRead Ω π_f (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧ D.HasTypeDecl T T_d ∧
    (¬ Ω.VisibleInBinding π_f ∨ T_d.TwoStateAt n k R)

/-- The coercion of a list of optional lifetimes is the pointwise coercion. -/
private theorem coe_list_ofOpt' (αs : List (Option Lifetime)) :
    (αs : List (Option BC.LftVar)) = αs.map BC.LftVar.ofOpt := by
  induction αs with
  | nil => rfl
  | cons a as ih =>
      show BC.LftVar.ofOpt a :: (as : List (Option BC.LftVar)) = _
      rw [ih]
      rfl

/-- **A header-ful dead borrow of a named root endable in `Γ` has its form in `Γ^Ω`, or is in the
    residue** (`reports/bc3-inv-crate-ph.md` §2): a visible header is the dead clause of
    Endable-MutableBorrow (`Env.endPinPremise_of_root`); a folded header of a fold at a visible
    position is the folded twin `BC.Ty.Endable.adt_fieldHeader`, at the header lifetime, dead
    (`Env.deadHeader_lftDead`, whose Dead-Right outcome is the form itself): a single-state header
    is good; one inside a type argument names no
    hidden lifetime (`hidden_wf`), so its goodness lifts to `Γ^Ω` (`BC.Subtype.hctx_hidden`); and
    `Env.headerForm_of_targetB` gives the form. -/
theorem Env.deadHeaderForm_of_endable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {ad : Bool} (hD : D.WellFormed)
    (hbw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Env.hctx Γ Ω) ∅ ad)
    (hhw : Env.HiddenWf Γ Ω) {π_b : Path} {x : String} {root : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hendr : root.toBC.Endable D Δ.toBC Γ)
    {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {β : Option Lifetime} {P C : BC.Ty}
    (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hh : Ω.BCHeaderAt D π_b β P C) :
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p ∨ Env.PinHeaderResidue D Ω π_b := by
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfr := hbw _ hmem
  have hdisj := hhw.2.2.1 x root hmem
  have hrr : Read root π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := by
    obtain ⟨b', v', hb', hr'⟩ := EnvRead.iff_bindings.mp hr
    rw [hget] at hb'
    cases hb'
    exact hr'
  rcases Env.deadHeader_lftDead hD hbw hr hh with hβ | hform
  swap
  · exact .inl hform
  have hh' := hh
  cases hh' with
  | visible hvb _ _ =>
      obtain ⟨b, v, hbv, hva⟩ := hvb
      rw [hget] at hbv
      cases hbv
      exact .inl (Env.endPinPremise_of_root hD hwfr hdisj hendr hrr hva)
  | @folded π_f k R T n αs θ₀ τs vs ηs φ v T_d τf hpos hprojs hvf hrf hk hvR hd hτf hS =>
      by_cases hvis : Ω.VisibleInBinding π_f
      · obtain ⟨b, v', hbv, hva⟩ := hvis
        rw [← hpos, hget] at hbv
        cases hbv
        have hrfr : Read root π_f.projs (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) := by
          obtain ⟨b', v'', hb', hr'⟩ := EnvRead.iff_bindings.mp hrf
          rw [← hpos, hget] at hb'
          cases hb'
          exact hr'
        have hendu := Value.endable_visibleRead hva hrfr hendr
        obtain ⟨Α', hu⟩ := hwfr.read hrfr hD
        have hbcw := (hu.weak hD).toBCWF
        have hlts := Read.toBC_lifetimes_subset hrfr hva
        simp only [Value.toBC] at hendu hbcw hlts
        rw [coe_list_ofOpt'] at hendu hbcw hlts
        rw [BC.LftVar.monadLift_eq_ofOpt] at hS
        have hkτ : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length :=
          (List.getElem?_eq_some_iff.mp hτf).1
        have hτfw : τf.WellFormed D Δ.toBC := by
          rw [← (List.getElem?_eq_some_iff.mp hτf).2]
          exact BC.TypeDecl.fieldTypesExists_wellFormed hD hd hbcw k hkτ
        obtain ⟨-, hPw, hCw, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp (hS.wellFormed hτfw)
        rcases BC.Ty.Endable.adt_fieldHeader hD hbcw hendu hd hτf hS hβ with
          heq | ⟨hsub, j, hj, hCl, hPl⟩ | hts
        · subst heq
          exact .inl (Env.headerForm_of_targetB hD hbw hr hh (BC.Ctx.Le.refl _) (.reflOld rfl))
        · have hjl : τs[j].lifetimes ⊆ root.toBC.lifetimes := by
            refine fun z hz => hlts ?_
            simp only [BC.Ty.lifetimes]
            exact Finset.mem_union_right _
              ((BC.Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨τs[j], List.getElem_mem hj, hz⟩))
          have hnot : ∀ τ : BC.Ty, τ.lifetimes ⊆ τs[j].lifetimes →
              ∀ a ∈ Ω.hidden, a ∉ τ.lifetimes := by
            intro τ hτs a ha hat
            have hm : a ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
              Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha, hjl (hτs hat)⟩
            rw [hdisj] at hm
            simp at hm
          have hCP : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ C P :=
            BC.Subtype.hctx_hidden hD (hnot C hCl) (hnot P hPl) hCw.toL hCw.closed hPw.closed hsub
          exact .inl (Env.headerForm_of_targetB hD hbw hr hh (BC.Ctx.Le.refl _) hCP)
        · exact .inr ⟨π_f, k, R, T, n, αs, θ₀, τs, vs, ηs, φ, T_d, hpos, hprojs, hrf, hd, .inr hts⟩
      · exact .inr ⟨π_f, k, R, T, n, αs, θ₀, τs, vs, ηs, φ, T_d, hpos, hprojs, hrf, hd,
          .inl hvis⟩

/-- **`no_dead_bad_header_cur` from the step's `endable`** (`reports/bc3-inv-crate-ph.md` §2.1
    item 2): BC's `endable` of the current frame's named bindings (`Env.ExitEndable` at every root)
    gives the form of every header-ful dead borrow of the current frame
    (`Env.deadHeaderForm_of_endable`), except in the residue (`Env.PinHeaderResidue`), whose forms
    are the hypothesis `hres`. -/
theorem Env.NoDeadBadHeaderCur.of_endable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {ad : Bool} (hD : D.WellFormed)
    (hbw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Env.hctx Γ Ω) ∅ ad)
    (hhw : Env.HiddenWf Γ Ω)
    (hend : ∀ x τ, (x, τ) ∈ Ω.toBC.bindings → τ.Endable D Δ.toBC Γ)
    (hres : Env.DeadHeaderFormsOn D Δ Γ
      (fun π _ => π.pos < Ω.curFrame.bindings.length ∧ Env.PinHeaderResidue D Ω π) Ω) :
    Env.NoDeadBadHeaderCur D Δ Γ Ω := by
  intro π_b x u ℓ α₀ τ_p_0 τ_p w β P C hget hlt hr hh
  have hcurget : Ω.curFrame.bindings[π_b.pos]? = some (.named x, u) := by
    rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_left hlt] at hget
    exact hget
  have hendr : u.toBC.Endable D Δ.toBC Γ := by
    apply hend x u.toBC
    simp only [Env.toBC, bindingsToBC]
    exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hcurget, rfl⟩
  rcases Env.deadHeaderForm_of_endable hD hbw hhw hget hendr hr hh with hf | hresid
  · exact hf
  · exact hres π_b x u ℓ α₀ τ_p_0 τ_p w β P C hget ⟨hlt, hresid⟩ hr hh

end BorrowCheck.LLBCA

end
