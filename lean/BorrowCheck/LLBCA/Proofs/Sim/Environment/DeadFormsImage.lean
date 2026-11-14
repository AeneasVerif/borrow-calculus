module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.E2Core
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HeaderForms
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnonForms
public import BorrowCheck.BC.Proofs.EndableFolded
public import BorrowCheck.BC.Proofs.EndableGate

@[expose] public section

namespace BorrowCheck.LLBCA.DeadFormsImage

open BorrowCheck BorrowCheck.LLBCA
open BorrowCheck.BC (LftCtx)

/-! # The image lemma of E2 (context-relative dead forms), R0 part (proof layer)

`reports/bc3-hcs-design-v17.md` R27.20–R27.24 (R27.23 §5 "w3", R27.24 §2 and §4). Every lemma is
stated over existing definitions, with an explicit `HasType`/`Subtype`/`Forgettable` conclusion; no
rule, invariant or theorem statement is changed.

* **Visible positions** (`form_of_endable_visible`, ported from `R20Scratch2`): BC's `endable`
  reaches the exact image of a dead plain mutable borrow at a BC-visible position, and its dead
  clause is the give-back form.
* **`atStep`** (`form_atStep_visible`, `form_atStep_visible_hctx`, `form_atStep_of_hidden_nil`): the
  form of a named, current-frame subject at a visible position from BC's premise
  `endable(Γ', Ω)` in a weakening `Γ'` of `Γ`.
* **Mirrors** (`form_of_mirror`, and its WF-tie instances `form_of_pmb_mirror`, `form_of_cmb_mirror`,
  `form_of_arb_mirror`, `form_of_fold_mirror`; the stored `⊥(some v)` case is
  `Value.tiedContent_deadForm`, `FksDeadSources.lean`): a dead plain mutable borrow
  whose BC image is read along a structural path of a value `v` tied by `HasType v τ` to an endable
  stored type `τ` has its form, unless `τ` leaves the structural heads at a non-`⊥` node along the
  path (a loan or an ADT header: the remaining image-lemma cases, left to R2a).
* **Give-back row** (`form_of_pmb_mirror_postEnd`, R27.24 §2/§3 PMB-Kill row): the PMB mirror in
  the post-End context `hctx(Γ.killSet Α, Ω')`, from BC's `endable(Γ.killSet Α, …)`.
* **Activation** (`forgettable_of_endable_resLoan`, ported from `ALScratch1`). -/

/-! ### Visible positions -/

/-! ### The `atStep` shape -/

/-- **`atStep`, visible subjects, in BC's context.** BC's premise `endable(Γ', Ω)` gives a dead plain
    mutable borrow at a visible position of a named binding of the current frame its give-back form
    in `Γ'`. (Visible positions never enter a folded value, so the subject is not IFHC.) -/
theorem form_atStep_visible {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ' : LftCtx} {Ω : Env} {π : Path}
    {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Value} {w : Value} {x : String} {u : Value}
    (hE : BC.Endable D Δ.toBC Γ' Ω.toBC)
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) (hcur : ¬ Ω.OutsideCurFrame π)
    (hb : Ω.bindings[π.pos]? = some (BC.Binder.named x, u)) (hvis : u.VisibleAlong π.projs) :
    HasType D Δ Γ' ∅ w τ_p := by
  obtain ⟨hlk, hrd⟩ := hr
  have hu : Ω.lookup π.pos = some u := by simp [Env.lookup, hb]
  rw [hu] at hlk
  cases hlk
  exact form_of_endable_visible _ _ (hE _ (mem_toBC_of_named_cur hb hcur)) hvis hrd

/-- **`atStep`, visible subjects, in the hidden extension** (the conclusion of E2's `dead_forms` at
    `held = []`, `Env.consAnonList [] Ω = Ω`): as `form_atStep_visible`, lifted to `Γ'^Ω` by the
    `hCP` lift, when no hidden lifetime is live in `Γ'` (`Env.HiddenWf.not_live_killSet` at an End)
    and the subject's types name no hidden lifetime. `Ctx.Le Γ Γ'` is not needed at a visible
    position. -/
theorem form_atStep_visible_hctx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ' : LftCtx} {Ω : Env}
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Value} {w : Value} {x : String}
    {u : Value}
    (hE : BC.Endable D Δ.toBC Γ' Ω.toBC) (hX : ∀ z ∈ Ω.hidden, z ∉ Γ'.live)
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) (hcur : ¬ Ω.OutsideCurFrame π)
    (hb : Ω.bindings[π.pos]? = some (BC.Binder.named x, u)) (hvis : u.VisibleAlong π.projs)
    (hwf : w.toBC.HiddenFree Ω) (hpf : τ_p.HiddenFree Ω) :
    HasType D Δ (Env.hctx Γ' Ω) ∅ w τ_p :=
  Env.hCP_lift hX hwf hpf
    (fun z _ => BC.LftSet.lifetimes_empty (Z := {z}) z (Finset.mem_singleton_self z))
    (form_atStep_visible hE hr hcur hb hvis)

/-- **E2 for BC-visible subjects** (`deadForms_of_visible`, R20Scratch2 [K], explicit conclusion):
    in a hidden-free state, a dead plain mutable borrow at a visible position of a named binding of
    the current frame has its form in `Γ'^Ω` for every `Γ'` in which BC's view is endable. -/
theorem form_atStep_of_hidden_nil {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ' : LftCtx} {Ω : Env}
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Value} {w : Value} {x : String}
    {u : Value} (hhid : Ω.hidden = [])
    (hE : BC.Endable D Δ.toBC Γ' Ω.toBC)
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) (hcur : ¬ Ω.OutsideCurFrame π)
    (hb : Ω.bindings[π.pos]? = some (BC.Binder.named x, u)) (hvis : u.VisibleAlong π.projs) :
    HasType D Δ (Env.hctx Γ' Ω) ∅ w τ_p :=
  (Env.hctx_of_hidden_nil hhid).symm ▸ form_atStep_visible hE hr hcur hb hvis

/-! ### Mirrors: a stored type tied to the content by `HasType` -/

theorem MirrorTransfer.self {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx} {τ : BC.Value} :
    MirrorTransfer D Δ Γ Γ τ :=
  ⟨fun _ h => h, fun _ _ _ _ _ h => h⟩

/-- The lifetimes of a node read along a structural path, layout annotations included, are lifetimes
    of the source (the `allLifetimes` twin of `BC.Value.StructAt.lifetimes_subset`). -/
theorem structAt_allLifetimes_subset : ∀ {τ : BC.Value} {R : BC.PathElems} {m : BC.Value},
    BC.Value.StructAt τ R m → m.allLifetimes ⊆ τ.allLifetimes := by
  intro τ R m h
  induction h with
  | nil => exact Finset.Subset.refl _
  | box _ ih => simpa only [BC.Value.allLifetimes] using ih
  | @tuple τs i τ u P hget _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [BC.Value.allLifetimes]
      exact (BC.Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨τ, List.mem_of_getElem? hget, hx⟩)
  | @cons T n τs υs k υ u P hget _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [BC.Value.allLifetimes, Finset.mem_union]
      exact .inr ((BC.Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨υ, List.mem_of_getElem? hget, hx⟩))
  | mutBorrow _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [BC.Value.allLifetimes, Finset.mem_union]
      exact .inr hx

/-- **The `hCP` lift as a mirror transfer**: from BC's context `Γ'` to the hidden extension
    `Γ'^Ω`, when no hidden lifetime is live in `Γ'` and the stored type names no hidden lifetime
    (`Env.hCP_lift`). -/
theorem MirrorTransfer.hctx {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ' : LftCtx} {Ω : Env}
    {τ : BC.Value} (hX : ∀ z ∈ Ω.hidden, z ∉ Γ'.live) (hτ : τ.HiddenFree Ω) :
    MirrorTransfer D Δ (Env.hctx Γ' Ω) Γ' τ := by
  refine ⟨fun a ha => ?_, fun Q β P C hst h => ?_⟩
  · cases ha with
    | empty => exact .empty
    | mem hn => exact .mem fun hl => hn (Finset.mem_union_left _ hl)
  · have hsub := structAt_allLifetimes_subset hst
    have hC : C.HiddenFree Ω := fun z hz hC => hτ z hz (hsub (by
      simp only [BC.Value.allLifetimes, Finset.mem_union]
      exact .inr hC))
    have hP : P.HiddenFree Ω := fun z hz hP => hτ z hz (hsub (by
      simp only [BC.Value.allLifetimes, Finset.mem_union]
      exact .inl (.inr hP)))
    exact Env.hCP_lift hX hC hP
      (fun z _ => BC.LftSet.lifetimes_empty (Z := {z}) z (Finset.mem_singleton_self z)) h

/-! ### Mirror cases from the WF ties (`LLBCA/WellFormed.lean`) -/

/-- **A mirror through a WF tie** `Γ₁ ⊢ v : τ` (LLBCα `HasType`): a dead plain mutable borrow whose
    BC image `&∅ mut (τ_p | w)` is read along a structural path `R` of `v`'s BC view has its form in
    `Γ₁`, `τ` being endable in `Γ₂`, unless `τ` leaves the structural heads along `R` at a non-`⊥`
    node. -/
theorem form_of_tie {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₁ Γ₂ : LftCtx} {Α Α' : BC.LftSet}
    {ad : Bool} {v : Value} {τ : BC.Value} {R : BC.PathElems} {τ_p : BC.Value} {w : Value}
    (hD : D.WellFormed) (hwf : v.WellFormed D Δ Γ₁ Α' ad) (htie : HasType D Δ Γ₁ Α v τ)
    (hend : τ.Endable D Δ.toBC Γ₂) (htr : MirrorTransfer D Δ.toBC Γ₁ Γ₂ τ)
    (hst : BC.Value.StructAt v.toBC R (.mutBorrow none τ_p w.toBC)) :
    HasType D Δ Γ₁ ∅ w τ_p ∨ MirrorResidue τ R := by
  have hσc : v.toBC.Closed := hwf.toBC_closed
  have hwσ : v.toBC.WellFormed D Δ.toBC := hwf.toBC.toWF hσc
  have hτc : τ.Closed := (BC.Subtype.closed_iff hD htie).mp hσc
  exact form_of_mirror hD hwσ (BC.Subtype.toTransFreeRec hD hwσ hσc hτc htie) hend htr hst

/-- **PMB mirror** (WF tie `HasType v τ_c`): a dead plain mutable borrow inside the content of a
    pinned mutable borrow, at a structural position of the content's BC view, has its form, the PMB's
    BC view `&β mut (τ'_p | τ_c)` being endable (Endable-MutableBorrow recurses into `τ_c`). -/
theorem form_of_pmb_mirror {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₁ Γ₂ : LftCtx} {Α : BC.LftSet}
    {ad : Bool} {ℓ' : LoanId} {α₀' : Lifetime} {β : Option Lifetime} {τ'_p_0 τ'_p τ_c : BC.Value}
    {v : Value} {R : BC.PathElems} {τ_p : BC.Value} {w : Value} (hD : D.WellFormed)
    (hwf : (Value.pinnedMutBorrow ℓ' α₀' β τ'_p_0 τ'_p τ_c v).WellFormed D Δ Γ₁ Α ad)
    (hend : (Value.pinnedMutBorrow ℓ' α₀' β τ'_p_0 τ'_p τ_c v).toBC.Endable D Δ.toBC Γ₂)
    (htr : MirrorTransfer D Δ.toBC Γ₁ Γ₂ τ_c)
    (hst : BC.Value.StructAt v.toBC R (.mutBorrow none τ_p w.toBC)) :
    HasType D Δ Γ₁ ∅ w τ_p ∨ MirrorResidue τ_c R := by
  obtain ⟨-, -, htie, hwfv, -⟩ := hwf
  simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hend
  exact form_of_tie hD hwfv htie (BC.Value.Endable_mutBorrow.mp hend).2 htr hst

/-- **CMB mirror** (WF tie `HasType v τ_c`), as `form_of_pmb_mirror`. -/
theorem form_of_cmb_mirror {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₁ Γ₂ : LftCtx} {Α : BC.LftSet}
    {ad : Bool} {ℓ' : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
    {τ'_p_0 τ'_p τ_c_0 τ_c : BC.Value} {v : Value} {R : BC.PathElems} {τ_p : BC.Value} {w : Value}
    (hD : D.WellFormed)
    (hwf : (Value.cyclicMutBorrow ℓ' Α_c β τ'_p_0 τ'_p τ_c_0 τ_c v).WellFormed D Δ Γ₁ Α ad)
    (hend : (Value.cyclicMutBorrow ℓ' Α_c β τ'_p_0 τ'_p τ_c_0 τ_c v).toBC.Endable D Δ.toBC Γ₂)
    (htr : MirrorTransfer D Δ.toBC Γ₁ Γ₂ τ_c)
    (hst : BC.Value.StructAt v.toBC R (.mutBorrow none τ_p w.toBC)) :
    HasType D Δ Γ₁ ∅ w τ_p ∨ MirrorResidue τ_c R := by
  obtain ⟨-, -, htie, hwfv, -⟩ := hwf
  simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hend
  exact form_of_tie hD hwfv htie (BC.Value.Endable_mutBorrow.mp hend).2 htr hst

/-- **ARB mirror** (WF tie `HasType v_b (&β mut (τ_f | τ'_p))`): the activated reserved borrow's BC
    view `RB(α, τ'_p, β, τ_f)` is endable, hence so is its mirror `&β mut (τ_f | τ'_p)`
    (Endable-ReservedBorrow gives `τ'_p` and the dead clause). -/
theorem form_of_arb_mirror {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₁ Γ₂ : LftCtx} {Α : BC.LftSet}
    {ad : Bool} {α β : Option Lifetime} {τ'_p τ_f : BC.Value} {v_b : Value} {R : BC.PathElems}
    {τ_p : BC.Value} {w : Value} (hD : D.WellFormed)
    (hwf : (Value.activatedResBorrow α τ'_p β τ_f v_b).WellFormed D Δ Γ₁ Α ad)
    (hend : (Value.activatedResBorrow α τ'_p β τ_f v_b).toBC.Endable D Δ.toBC Γ₂)
    (htr : MirrorTransfer D Δ.toBC Γ₁ Γ₂ (.mutBorrow (BC.LftVar.ofOpt β) τ_f τ'_p))
    (hst : BC.Value.StructAt v_b.toBC R (.mutBorrow none τ_p w.toBC)) :
    HasType D Δ Γ₁ ∅ w τ_p ∨ MirrorResidue (.mutBorrow (BC.LftVar.ofOpt β) τ_f τ'_p) R := by
  obtain ⟨-, hwfv, htie⟩ := hwf
  simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hend
  obtain ⟨hp, hd⟩ := BC.Value.Endable_resBorrow.mp hend
  simp only [BC.LftVar.monadLift_eq_ofOpt] at htie
  exact form_of_tie hD hwfv htie (BC.Value.Endable_mutBorrow.mpr ⟨hd, hp⟩) htr hst

/-- **Folded-field mirror** (WF tie of an unanchored fold, `HasType vs[k] τf[k]`, `ζ = none`): a dead
    plain mutable borrow at a structural position `R` of a field's BC view has its form, the fold's
    BC view `T<α⃗, τ⃗>` being endable: the field type reads at `R` a dead mutable-borrow type whose
    header is good (`BC.Value.Endable.adt_fieldHeader`: single-state, or inside a forget-claused
    type argument), unless the declaration writes a two-state borrow there (`TwoStateAt`), or the
    field type leaves the structural heads (residue). `hlift` moves the header obligation from the
    endability context `Γ₂` to the tie context `Γ₁`. -/
theorem form_of_fold_mirror {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₁ Γ₂ : LftCtx} {Α : BC.LftSet}
    {ad : Bool} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Value}
    {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat} {v : Value}
    {T_d : BC.TypeDecl} {τf : BC.Value} {R : BC.PathElems} {τ_p : BC.Value} {w : Value}
    (hD : D.WellFormed)
    (hwf : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).WellFormed D Δ Γ₁ Α ad)
    (hend : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).toBC.Endable D Δ.toBC Γ₂)
    (hdead : ∀ a, BC.LftDead Γ₁ a → BC.LftDead Γ₂ a)
    (hlift : ∀ C P, BC.Subtype D Δ.toBC Γ₂ ∅ C P → BC.Subtype D Δ.toBC Γ₁ ∅ C P)
    (hk : vs[k]? = some v) (hd : D.HasTypeDecl T T_d)
    (hτf : (T_d.fieldTypes n αs τs (ηs.map some))[k]? = some τf)
    (hst : BC.Value.StructAt v.toBC R (.mutBorrow none τ_p w.toBC)) :
    HasType D Δ Γ₁ ∅ w τ_p ∨ T_d.TwoStateAt n k R ∨ MirrorResidue τf R := by
  have hwfBC := hwf.toBC.toWF hwf.toBC_closed
  obtain ⟨T_d', hd', -, -, -, -, -, -, hlenf, -, hhas, hvals, -⟩ := hwf
  obtain rfl := hd.unique hd'
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at hlenf hhas
  obtain ⟨hkv, hvk⟩ := List.getElem?_eq_some_iff.mp hk
  obtain ⟨hkτ, hτk⟩ := List.getElem?_eq_some_iff.mp hτf
  have htie := hhas trivial k hkv hkτ
  simp only [BC.LftCtx.kill, hvk, hτk] at htie
  have hwfv := Values.WellFormed.get hvals k hkv
  rw [hvk] at hwfv
  have hσc : v.toBC.Closed := hwfv.toBC_closed
  have hwσ : v.toBC.WellFormed D Δ.toBC := hwfv.toBC.toWF hσc
  have hτc : τf.Closed := (BC.Subtype.closed_iff hD htie).mp hσc
  have hTF := BC.Subtype.toTransFreeRec hD hwσ hσc hτc htie
  simp only [Value.toBC, adt_args_coe] at hend hwfBC
  by_cases hts : T_d.TwoStateAt n k R
  · exact .inr (.inl hts)
  · have hgood : ∀ β P C, BC.Value.StructAt τf R (.mutBorrow (BC.LftVar.ofOpt β) P C) →
        BC.LftDead Γ₁ β → BC.Subtype D Δ.toBC Γ₁ ∅ C P := by
      intro β P C hstτ hβ
      rcases BC.Value.Endable.adt_fieldHeader hD hwfBC hend hd hτf hstτ (hdead β hβ) with
        rfl | ⟨h, -⟩ | h
      · exact .refl rfl
      · exact hlift C P h
      · exact absurd h hts
    rcases form_of_mirror_gen hD hwσ hTF hgood hst with h | h
    · exact .inl h
    · exact .inr (.inr h)

/-! ### The give-back row (R27.24 §3, PMB-Kill / ReorgEnd-CyclicMutableBorrow) -/

/-- **PMB mirror at a post-End state.** After a give-back at an End of `Α` (PMB-Kill or
    ReorgEnd-CyclicMutableBorrow), a dead plain mutable borrow that lands in the content `v` of
    another pinned mutable borrow, at a structural position of `v`'s BC view, has its form in the
    post-End context `Γ.killSet Α` extended by the post-state `Ω'`: BC's `endable(Γ.killSet Α, …)`
    reaches the landing PMB's BC view, whose stored `τ_c` is tied to `v` by the WF clause
    `HasType v τ_c` in `hctx(Γ.killSet Α, Ω')`. The promise `τ_p` is the subject's post-state promise
    (a promise shrunk by `subtyped_val_sequence` included). The hidden lifetimes of `Ω'` are not
    live in `Γ.killSet Α` (`Env.HiddenWf.not_live_killSet`) and `τ_c` names none of them. -/
theorem form_of_pmb_mirror_postEnd {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {Ω' : Env} {Α : BC.LftSet} {ad : Bool} {ℓ' : LoanId}
    {α₀' : Lifetime} {β : Option Lifetime} {τ'_p_0 τ'_p τ_c : BC.Value} {v : Value}
    {R : BC.PathElems} {τ_p : BC.Value} {w : Value} (hD : D.WellFormed)
    (hwf : (Value.pinnedMutBorrow ℓ' α₀' β τ'_p_0 τ'_p τ_c v).WellFormed D Δ
      (Env.hctx (Γ.killSet Alpha) Ω') Α ad)
    (hend : (Value.pinnedMutBorrow ℓ' α₀' β τ'_p_0 τ'_p τ_c v).toBC.Endable D Δ.toBC
      (Γ.killSet Alpha))
    (hX : ∀ z ∈ Ω'.hidden, z ∉ (Γ.killSet Alpha).live) (hτ : τ_c.HiddenFree Ω')
    (hst : BC.Value.StructAt v.toBC R (.mutBorrow none τ_p w.toBC)) :
    HasType D Δ (Env.hctx (Γ.killSet Alpha) Ω') ∅ w τ_p ∨ MirrorResidue τ_c R :=
  form_of_pmb_mirror hD hwf hend (MirrorTransfer.hctx hX hτ) hst

/-- The CMB twin of `form_of_pmb_mirror_postEnd`. -/
theorem form_of_cmb_mirror_postEnd {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {Ω' : Env} {Α : BC.LftSet} {ad : Bool} {ℓ' : LoanId}
    {Α_c : BC.LftSet} {β : Option Lifetime} {τ'_p_0 τ'_p τ_c_0 τ_c : BC.Value} {v : Value}
    {R : BC.PathElems} {τ_p : BC.Value} {w : Value} (hD : D.WellFormed)
    (hwf : (Value.cyclicMutBorrow ℓ' Α_c β τ'_p_0 τ'_p τ_c_0 τ_c v).WellFormed D Δ
      (Env.hctx (Γ.killSet Alpha) Ω') Α ad)
    (hend : (Value.cyclicMutBorrow ℓ' Α_c β τ'_p_0 τ'_p τ_c_0 τ_c v).toBC.Endable D Δ.toBC
      (Γ.killSet Alpha))
    (hX : ∀ z ∈ Ω'.hidden, z ∉ (Γ.killSet Alpha).live) (hτ : τ_c.HiddenFree Ω')
    (hst : BC.Value.StructAt v.toBC R (.mutBorrow none τ_p w.toBC)) :
    HasType D Δ (Env.hctx (Γ.killSet Alpha) Ω') ∅ w τ_p ∨ MirrorResidue τ_c R :=
  form_of_cmb_mirror hD hwf hend (MirrorTransfer.hctx hX hτ) hst

/-! ### Activation -/

/-- **Endable-ReservedLoan at a dead reservation forces the content to be forgettable**
    (`ALScratch1` [K], generalised from the crate's declarations to any well-formed `D`). An endable
    reserved loan whose reservation lifetime is dead has a forgettable `&α mut (τ_p | τ_c)`
    (Endable-ReservedLoan's dead-`α` clause, Subtype-Bot inverted through the trans-free form). So
    BC's activation End, and every later End while the loan stays reserved, re-checks the content
    `τ_c` (and, through Forgettable-MutableBorrow, every dead borrow nested in it) as a full form in
    the End context. -/
theorem forgettable_of_endable_resLoan {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Θ : BC.LftCtx}
    {α β : Option BC.LftVar} {τ_p τ_c τ_f : BC.Value} (hD : D.WellFormed)
    (hwf : (BC.Value.mutBorrow α τ_p τ_c).WellFormed D Δ)
    (he : BC.Value.Endable D Δ Θ (.resLoan α τ_p τ_c β τ_f))
    (hd : ∀ α' : Option BC.Lifetime, α = α'.map BC.LftVar.free → BC.LftDead Θ α') :
    BC.Forgettable D Δ Θ ∅ false (.mutBorrow α τ_p τ_c) := by
  cases he with
  | @resLoan _ α' _ _ _ _ hv _ _ hdead =>
      simp only [BC.Value.resLoan.injEq] at hv
      obtain ⟨hα, rfl, rfl, -, rfl⟩ := hv
      have hsub := hdead (hd α' (by rw [hα]; cases α' with | none => rfl | some _ => rfl))
      rw [← hα] at hsub
      have htf := BC.Subtype.toTransFree hD hwf hsub
      cases htf with
      | bot h0 h1 hf _ _ => subst h0; exact hf
      | _ => simp_all
  | _ => simp_all

end BorrowCheck.LLBCA.DeadFormsImage

end
