module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetReach
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKitAPS
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.LiveMirror
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedFormSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.Ncd

/-!
# Kill-steps below a forgettability blocker (FoldHide #8, position (B))

`reports/bc3-hcs-design-v17.md` R27.33 §2 (B). Below a `⊥(some v)`, a cyclic reserved loan, a virtual
mutable loan or a non-reserved reserved loan, the blocker's own well-formedness carries an LLBCα
`Forgettable` of its content (`Value.WellFormed.forgetSource`). The descent of a forgettability
derivation (`W3APS.descend`) goes through every child except a type-variable payload, so a mutable
borrow read below it, along a path without type-variable payloads, has its kill-step at its own
view (`W3APS.forms`); no `ForgetAlong` rest is needed. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **The kill-step of a mutable borrow below a forgettability blocker** (R27.33 §2 (B)). -/
theorem Env.blockerForgettable_killStep {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {allowDead : Bool} (hwf : Ω.WellFormed D Δ Γ allowDead) {i : Nat} {b : Binder}
    {root : Value} (hget : Ω.bindings[i]? = some (b, root)) {P₁ P₂ : PathElems} {e : PathElem}
    {y c : Value} (hy : Read root P₁ y) (hc : y.forgetSourceAt e = some c)
    (hnv : ∀ e' ∈ P₂, e' ≠ .var) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hrd : Read c P₂ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ ((Env.hctx Γ Ω).killOpt α) ∅ w τ_p := by
  have hD := hwf.declsWf
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hmem : (b, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hrc : Read root (P₁ ++ [e]) c :=
    Read.append hy (Read.cons_iff.mpr ⟨c, Value.childAt_of_forgetSourceAt hc, .base rfl rfl⟩)
  obtain ⟨Α, hwy⟩ := hwf.wellFormed_read_hctx (π := ⟨i, P₁⟩) (.base hl hy)
  obtain ⟨Α', inside, hfc⟩ := hwy.forgetSource hc
  obtain ⟨Α'', hwc⟩ := hwf.wellFormed_read_hctx (π := ⟨i, P₁ ++ [e]⟩) (.base hl hrc)
  have hlive : ∀ η ∈ c.hidden, η ∈ (Env.hctx Γ Ω).live := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr
      (Or.inr (EnvRead.hidden_subset (π := ⟨i, P₁ ++ [e]⟩) (.base hl hrc) η hη))
  exact W3APS.forms hD hfc hwc hlive ((Env.anchorClosed_of_mem hmem).read hrc) hnv hrd

/-! ### Position (A): below the content of a PMB / CMB (live subject) -/

namespace DeadFormsImage

/-- A live region of `L` below `a`: a lifetime `r` of `L`, not dead in `Γ`, with `r ≤ a` (what a
    live image `LiveImage` of a peeled type naming only lifetimes of `L` leaves, round 28; round 34:
    over a set of lifetimes). -/
def LiveRegion (Γ : BC.LftCtx) (L : Finset Lifetime) (a : Lifetime) : Prop :=
  ∃ r, r ∈ L ∧ ¬ BC.LftDead Γ (some r) ∧ BC.LftLe Γ (some r) (some a)

/-- A live image in a type naming only lifetimes of `L` is a live region of `L`. -/
theorem LiveImage.region {Γ : BC.LftCtx} {V : BC.Ty} {L : Finset Lifetime} {Q : BC.PathElems}
    {a : Lifetime} (h : LiveImage Γ V Q a) (hl : V.lifetimes ⊆ L) : LiveRegion Γ L a := by
  obtain ⟨β, P, C, hst, hnd, hle⟩ := h
  cases β with
  | none => exact absurd (.emptyDead rfl) hnd
  | some r =>
      refine ⟨r, hl (hst.lifetimes_subset ?_), hnd, hle⟩
      simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.ofOpt, BC.LftVar.toFree?]

open PinnedFormSteps in
/-- `FieldGood` types naming only lifetimes of `L` are closed under the peel's steps (round 30):
    a structural child, a loan's content, a reserved loan's future and a reserved borrow's borrow
    name only lifetimes of their parent, and an instantiated field type only lifetimes of its ADT
    type (`BC.TypeDecl.fieldTypes_lifetimes_subset`). -/
theorem fieldGood_peelGoodSub {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ' : BC.LftCtx} {Ω : Env}
    (hD : D.WellFormed) (L : Finset Lifetime) :
    PeelGood D Δ.toBC (Env.hctx Γ' Ω) (fun V => FieldGood D Δ Γ' Ω V ∧ V.lifetimes ⊆ L)
      (fun _ => False) where
  box := fun _ h => ⟨h.1.box hD, by simpa only [BC.Ty.lifetimes] using h.2⟩
  tuple := fun _ τ h hm => ⟨h.1.tuple hD hm, fun x hx => h.2 (by
    simp only [BC.Ty.lifetimes]
    exact (BC.Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨τ, hm, hx⟩))⟩
  cons := fun _ _ _ _ υ h hm => ⟨h.1.cons hD hm, fun x hx => h.2 (by
    simp only [BC.Ty.lifetimes]
    exact (BC.Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨υ, hm, hx⟩))⟩
  mutBorrow := fun _ _ _ h => ⟨h.1.mutBorrow hD, fun x hx => h.2 (by
    simp only [BC.Ty.lifetimes, Finset.mem_union]
    exact .inr hx)⟩
  mutLoan := fun _ _ h => ⟨h.1.mutLoan hD,
    fun x hx => h.2 (BC.SubtypeInvNodes.lifetimes_mutLoan_inner hx)⟩
  shrLoan := fun _ _ h => ⟨h.1.shrLoan hD,
    fun x hx => h.2 (BC.SubtypeInvNodes.lifetimes_shrLoan_inner hx)⟩
  resLoan := fun _ _ _ _ _ h => ⟨h.1.resLoan hD,
    fun x hx => h.2 (BC.SubtypeInvNodes.lifetimes_resLoan_future hx)⟩
  resBorrow := fun _ _ _ _ h => ⟨h.1.resBorrow hD,
    fun x hx => h.2 (BC.SubtypeInvNodes.lifetimes_resBorrow_mutBorrow hx)⟩
  adt := fun _ _ _ h => by
    rcases h.1.adt hD with hF | hf
    · exact .inl hF
    · refine .inr (.inr fun T_d n k τf αs' hαs hd hex hτf => ⟨hf T_d n k τf αs' hαs hd hex hτf,
        fun x hx => h.2 ?_⟩)
      rw [hαs]
      exact BC.TypeDecl.fieldTypes_lifetimes_subset hτf hx
  variants := fun _ _ _ _ υ h hW hm => ⟨h.1.variants hD hW hm, fun x hx => h.2
    (BC.Ty.mem_lifetimes_variants.mpr ⟨_, hW, υ, hm, hx⟩)⟩

open PinnedFormSteps in
/-- **The live mirror with the `…-Right` rules peeled** (FoldHide #8 R-IMG-HDR; round 30: the
    generic peel `PinnedFormSteps.structPath_peelG` through field types; round 33: from any
    `FieldGood` target naming only lifetimes of `τ₀`). Let `σ ≤ U` (trans-free) in `Γ'^Ω`, `U` a
    `FieldGood` type naming only lifetimes of `τ₀`, no hidden lifetime live in `Γ'`,
    and let `σ` read `&a mut (P₀ | C₀)` along a structural path `Q`. Then the kill-step
    `kill(Γ'^Ω, a) ⊢ C₀ ≤ P₀`, or a live region of `τ₀` below `a`. The peel targets are the
    `FieldGood` types naming only lifetimes of `τ₀` (`fieldGood_peelGoodSub`): the `…-Right` rules
    are peeled, a Subtype-Bot / -RightForget node or a tie to a forgettable ADT type gives the
    kill-step (`BC.Forgettable.structAt_kill`), a Subtype-Cons-Adt tie to a non-pending ADT type is
    followed into the field; at the image node (`mirror_node_live`) a dead region has a good header
    (`FieldGood.dead`), a live one is a live region of `τ₀`. -/
theorem form_of_mirror_live_peel {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ' : BC.LftCtx} {Ω : Env}
    {Α : BC.LftSet} {σ U : BC.Ty} {L : Finset Lifetime} {Q : BC.PathElems} {a : Lifetime}
    {P₀ C₀ : BC.Ty}
    (hD : D.WellFormed) (hX : ∀ z ∈ Ω.hidden, z ∉ Γ'.live) (hwσ : σ.WellFormed D Δ.toBC)
    (hTF : BC.SubtypeTF D Δ.toBC (Env.hctx Γ' Ω) Α σ U)
    (hgU : FieldGood D Δ Γ' Ω U ∧ U.lifetimes ⊆ L)
    (hst : BC.Ty.StructAt σ Q (.mutBorrow (BC.LftVar.ofOpt (some a)) P₀ C₀)) :
    BC.Subtype D Δ.toBC ((Env.hctx Γ' Ω).killOpt (some a)) ∅ C₀ P₀ ∨
      LiveRegion (Env.hctx Γ' Ω) L a := by
  have hwm := hst.wellFormed hwσ
  have hkill : ∀ {Α₀ i₀} {x : BC.Ty} {R : BC.PathElems}, BC.Ty.StructAt x R
      (.mutBorrow (BC.LftVar.ofOpt (some a)) P₀ C₀) → x.WellFormed D Δ.toBC →
      BC.Forgettable D Δ.toBC (Env.hctx Γ' Ω) Α₀ i₀ x →
      BC.Subtype D Δ.toBC ((Env.hctx Γ' Ω).killOpt (some a)) ∅ C₀ P₀ :=
    fun hx hxw hf => by
      have h := BC.Forgettable.structAt_kill hD hx rfl hxw hf
      rw [BC.LftVar.toFree?_ofOpt] at h
      exact h
  have hG := fieldGood_peelGoodSub (Δ := Δ) (Γ' := Γ') (Ω := Ω) hD L
  rcases structPath_peelG hG Q hst hwσ hTF hgU with
    ⟨Α', V, hV, hgV⟩ | ⟨Q₁, Q₂, σ₁, rfl, hσ₁, Α₀, i₀, hf⟩ | ⟨-, -, -, -, -, -, -, -, -, hR⟩
  · rcases headInvG hG (σ := .mutBorrow (BC.LftVar.ofOpt (some a)) P₀ C₀) trivial V hV hgV with
      ⟨Α₀, i₀, hf⟩ | ⟨Α'', V', hV', hgV', hV'h | ⟨T, αs, τs, rfl⟩ | ⟨T, τs, W, rfl⟩⟩
    · exact .inl (hkill .nil hwm hf)
    · rcases mirror_node_live hD hwm (τ := V') (Q := []) .nil
          (fun β P C he hβ => (he ▸ hgV'.1).dead hD hX hβ) hV' with
        h | hli | ⟨Q₁, Q₂, τ₁, hQ, hst₁, hn₁, -⟩
      · exact .inl h
      · exact .inr (hli.region hgV'.2)
      · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hQ.symm
        cases hst₁
        exact absurd hV'h hn₁
    · exact absurd hV' (by
        intro h
        cases h with
        | refl h0 => cases h0
        | _ => simp_all)
    · exact absurd hV' (by
        intro h
        cases h with
        | refl h0 => cases h0
        | _ => simp_all)
  · obtain ⟨σ₂, hσ₂, hσ₂'⟩ := BC.Ty.StructAt.split_arlShapes hst
    cases hσ₂.det hσ₁
    exact .inl (hkill hσ₂' (hσ₁.wellFormed hwσ) hf)
  · exact hR.elim

open PinnedFormSteps in
/-- A forgettability-source shape reads its child as its forgettability source. -/
theorem forgetShape_source_fbf {n c' : Value} {e : PathElem} (hf : ForgetShape n)
    (hc : n.childAt e = some c') : n.forgetSourceAt e = some c' := by
  rcases hf with ⟨v, τ, rfl⟩ | ⟨α₀, α, v, τ_f, τs, rfl⟩ |
      ⟨ℓ, α₀, α, τ_p, v, vis, β₀, β, τ_f, τs, rfl⟩ | ⟨vis, ℓ, Α_c, β₀, β, τ_f, τs, v, rfl⟩ |
      ⟨α, a, b, c, d, v, rfl⟩ | ⟨α, a, b, v, rfl⟩
  · cases e with
    | bot => simpa [Value.childAt, Value.forgetSourceAt] using hc
    | _ => simp [Value.childAt] at hc
  · cases e with
    | loan => simpa [Value.childAt, Value.forgetSourceAt] using hc
    | _ => simp [Value.childAt] at hc
  · cases e with
    | loan => simpa [Value.childAt, Value.forgetSourceAt] using hc
    | _ => simp [Value.childAt] at hc
  · cases e with
    | loan => simpa [Value.childAt, Value.forgetSourceAt] using hc
    | _ => simp [Value.childAt] at hc
  · cases e with
    | bot => simpa [Value.childAt, Value.forgetSourceAt] using hc
    | _ => simp [Value.childAt] at hc
  · cases e with
    | bot => simpa [Value.childAt, Value.forgetSourceAt] using hc
    | _ => simp [Value.childAt] at hc

/-- `Env.form_of_bcForgettable` for any mutable borrow: a forgettable BC view at a node gives the
    kill-step at its view of every mutable borrow read below it (round 34). -/
theorem form_of_bcForgettable_kill {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad) (hall : Env.AllValidLifetimes Γ Ω)
    {b : Binder} {root : Value} (hm : (b, root) ∈ Ω.bindings) {Pn : PathElems} {n : Value}
    (hrn : Read root Pn n) (hanc : n.AnchorsHidden) {Α : BC.LftSet} {inside : Bool}
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α inside n.toBC) {Q : PathElems}
    (hnv : ∀ e ∈ Q, e ≠ .var) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hr : Read n Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ ((Env.hctx Γ Ω).killOpt α) ∅ w τ_p := by
  have hD := hwf.declsWf
  have hwn := (hwf.bindingsWf _ hm).read_at hrn hD
  have hHL : n.HiddenLive (Env.hctx Γ Ω) := fun η hη => by
    rw [Env.hctx_live_mem_iff]
    exact .inr (List.mem_flatMap.mpr ⟨_, hm, hrn.hidden_subset η hη⟩)
  have hfv := Forgettable.of_toBC_inside_folds hD hwn ((hall _ hm).read hrn) rfl
    (hf.mono_inside (fun _ => rfl)) hHL (Value.FoldsOk.of_anchorsDead hanc.anchorsDead_e2 hHL)
  obtain ⟨_, _, hmb⟩ := Forgettable.anonDescend hD hfv hwn hHL
    ((Env.anchorClosed_of_mem hm).read hrn) hnv hr
  exact (Forgettable.mutBorrow_inv hmb).1

/-- A trans-free subtyping from a mutable-borrow type to a structurally headed, ADT or
    set-of-variants type ends at a mutable-borrow type. -/
theorem subtypeTF_mutBorrow_target {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {α : Option BC.LftVar} {P C V : BC.Ty}
    (h : BC.SubtypeTF D Δ Γ Α (.mutBorrow α P C) V)
    (hV : V.StructHead ∨ (∃ T αs τs, V = .adt T αs τs) ∨ ∃ T τs W, V = .variants T τs W) :
    ∃ β P' C', V = .mutBorrow β P' C' := by
  cases h with
  | refl h0 => exact ⟨_, _, _, h0.symm⟩
  | mutBorrow h0 h1 => exact ⟨_, _, _, h1⟩
  | _ => simp_all [BC.Ty.StructHead]

/-- The subject's path enters a field of a folded value whose constructor has existentials (the
    live chain's residue, round 34). -/
def FoldExistsOnPath (D : BC.DeclCtx) (root : Value) (P : PathElems) : Prop :=
  ∃ (Pf : PathElems) (k : Nat) (S : PathElems) (T : String) (m : Nat) (hdr : Option AdtHeader)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
    P = Pf ++ .field k :: S ∧ Read root Pf (.adt T m false hdr τs vs ηs ζ φ) ∧
    ∀ T_d, D.HasTypeDecl T T_d → T_d.ctorExists m ≠ []

open PinnedFormSteps in
/-- **The live composed chain** (FoldHide #8 R-IMG-NEST / R-IMG-PATH through an invisible child,
    round 34; `reports/bc3-inv-nest.md` §2). In a state well formed in `Γ` with `hidden_wf` and
    valid lifetimes, let a value `c` read at `Pc` in a binding be tied in `Γ^Ω` to a `FieldGood`
    type `U` naming only lifetimes of `L`, and read a live plain mutable borrow
    `MB(ℓ, α₀, some a, …)` along `P` (no type-variable payload, no forgettability source). Then its
    kill-step at `a`, or a live region of `L` below `a`, or the path enters a field of a folded
    value whose constructor has existentials. The ties compose outward, as in E2's
    `PinnedFormSteps.form_chain`: at each first non-structural node `n` the tie of `n`'s BC view
    is peeled to a `FieldGood` node (`structPath_peelG`) and inverted (`headInvG` at a PMB/CMB,
    whose content's WF tie to `τ_c` composes with the current component; `nodeInvG` elsewhere,
    the WF tie of an activated reserved node's content composing with the component reached); a
    fold goes through its own or related field types (`fold_adt_fields`, `FieldGood.adt`,
    `FieldGood.cons`); a forgettable BC view anywhere gives the kill-step
    (`form_of_bcForgettable_kill`). -/
theorem form_live_chainN {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω ad) (hhw : Env.HiddenWf Γ Ω) (hall : Env.AllValidLifetimes Γ Ω)
    {b : Binder} {root : Value} (hm : (b, root) ∈ Ω.bindings) (L : Finset Lifetime)
    {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} :
    ∀ (P : PathElems) {Pc : PathElems} {c : Value} {U : BC.Ty} {Α : BC.LftSet},
      Read root Pc c → HasType D Δ (Env.hctx Γ Ω) Α c U → FieldGood D Δ Γ Ω U ∧ U.lifetimes ⊆ L →
      c.AnchorsHidden → (∀ e ∈ P, e ≠ .var) →
      (∀ P₁ e P₂ y d, P = P₁ ++ e :: P₂ → Read c P₁ y → y.forgetSourceAt e ≠ some d) →
      Read c P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p ∨ LiveRegion (Env.hctx Γ Ω) L a ∨
        FoldExistsOnPath D root (Pc ++ P)
  | P, Pc, c, U, Α, hc, htie, hgU, hanc, hnv, hnfs, hr => by
    have hD := hwf.declsWf
    have hG := fieldGood_peelGoodSub (Δ := Δ) (Γ' := Γ) (Ω := Ω) hD L
    have hite : ∀ s t₀ t₁, (FieldGood D Δ Γ Ω (.ifThenElse s t₀ t₁) ∧
        (BC.Ty.ifThenElse s t₀ t₁).lifetimes ⊆ L) →
        (FieldGood D Δ Γ Ω t₀ ∧ t₀.lifetimes ⊆ L) ∧ (FieldGood D Δ Γ Ω t₁ ∧ t₁.lifetimes ⊆ L) :=
      fun _ _ _ h => ⟨⟨(h.1.ifThenElse hD).1,
          fun x hx => h.2 (BC.SubtypeInvNodes.lifetimes_ifThenElse_left hx)⟩,
        ⟨(h.1.ifThenElse hD).2,
          fun x hx => h.2 (BC.SubtypeInvNodes.lifetimes_ifThenElse_right hx)⟩⟩
    have hrlc : ∀ a' p c₁ b' f, (FieldGood D Δ Γ Ω (.resLoan a' p c₁ b' f) ∧
        (BC.Ty.resLoan a' p c₁ b' f).lifetimes ⊆ L) → FieldGood D Δ Γ Ω c₁ ∧ c₁.lifetimes ⊆ L :=
      fun _ _ _ _ _ h => ⟨h.1.resLoanContent hD,
        fun x hx => h.2 (BC.SubtypeInvNodes.lifetimes_resLoan_content hx)⟩
    have hX : ∀ z ∈ Ω.hidden, z ∉ Γ.live := hhw.not_live
    have hwfc := (hwf.bindingsWf _ hm).read_at hc hD
    have hσc : c.toBC.Closed := hwfc.toBC_closed
    have hwσ : c.toBC.WellFormed D Δ.toBC := hwfc.toBC.toWF hσc
    have hτc : U.Closed := (BC.Subtype.closed_iff hD htie).mp hσc
    have hTF := BC.Subtype.toTransFreeRec hD hwσ hσc hτc htie
    rcases read_struct_or_stop hr with hs | ⟨Pa, e, Pb, n, c', hP, hs, hn, hc', hr', hns⟩
    · have hst := Read.structAt_toBC hr hs
      simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hst
      rcases form_of_mirror_live_peel hD hX hwσ hTF hgU hst with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · have hrn : Read root (Pc ++ Pa) n := Read.append hc hn
      have hwn := (hwf.bindingsWf _ hm).read_at hrn hD
      have hstn := Read.structAt_toBC hn hs
      have hancn : n.AnchorsHidden := hanc.read_visible (structAlong_visible_e2 hs) hn
      have hrc' : Read root (Pc ++ Pa ++ [e]) c' :=
        Read.append hrn (Read.cons_iff.mpr ⟨c', hc', .base rfl rfl⟩)
      have hrm : Read n (e :: Pb) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :=
        Read.cons_iff.mpr ⟨c', hc', hr'⟩
      have hnvn : ∀ e' ∈ e :: Pb, e' ≠ .var := fun e' he' => hnv e' (by
        rw [hP]
        exact List.mem_append_right _ he')
      have hnvb : ∀ e' ∈ Pb, e' ≠ .var := fun e' he' => hnvn e' (List.mem_cons_of_mem _ he')
      have hfs : ¬ ForgetShape n := fun hf =>
        hnfs Pa e Pb n c' hP hn (forgetShape_source_fbf hf hc')
      have hnfsb : ∀ P₁ e₁ P₂ y d, Pb = P₁ ++ e₁ :: P₂ → Read c' P₁ y →
          y.forgetSourceAt e₁ ≠ some d := fun P₁ e₁ P₂ y d hP₁ hy =>
        hnfs (Pa ++ e :: P₁) e₁ P₂ y d (by rw [hP, hP₁]; simp)
          (Read.append hn (Read.cons_iff.mpr ⟨c', hc', hy⟩))
      have hpath : Pc ++ Pa ++ [e] ++ Pb = Pc ++ P := by simp [hP]
      /- a forgettable BC view at `n`: the kill-step -/
      have hkn : (∃ Α₁ i₁, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α₁ i₁ n.toBC) →
          HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p ∨ LiveRegion (Env.hctx Γ Ω) L a ∨
            FoldExistsOnPath D root (Pc ++ P) := fun ⟨Α₁, i₁, hf⟩ =>
        .inl (form_of_bcForgettable_kill hwf hall hm hrn hancn hf hnvn hrm)
      /- the child tied to a `FieldGood` type naming only lifetimes of `L`: recurse -/
      have hrec : ∀ {Α' : BC.LftSet} {V : BC.Ty}, HasType D Δ (Env.hctx Γ Ω) Α' c' V →
          FieldGood D Δ Γ Ω V ∧ V.lifetimes ⊆ L →
          HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p ∨ LiveRegion (Env.hctx Γ Ω) L a ∨
            FoldExistsOnPath D root (Pc ++ P) := fun htie' hgV' => by
        rw [← hpath]
        exact form_live_chainN hwf hhw hall hm L Pb hrc' htie' hgV'
          (hancn.childAt_e2 hc' (childAt_ne_bot hc' hfs)) hnvb hnfsb hr'
      rcases structPath_peelG hG (PathElems.toBCS Pa) hstn hwσ hTF hgU with
        ⟨Α', V, hV, hgV⟩ | ⟨Q₁, Q₂, σ₁, hQ, hσ₁, Α₀, i₀, hf⟩ | ⟨-, -, -, -, -, -, -, -, -, hR⟩
      · by_cases hps : ∃ τ_c, PinnedStored n c' τ_c
        · /- a PMB/CMB: its content's WF tie to `τ_c`, composed with the current component of
             the node its BC view is tied to -/
          obtain ⟨τ_c, hps⟩ := hps
          obtain ⟨β, τ'_p, hnb⟩ := pinnedStored_toBC hps
          rw [hnb] at hV
          rcases headInvG hG (σ := .mutBorrow β τ'_p τ_c) trivial V hV hgV with
            ⟨Α₁, i₁, hf⟩ | ⟨Α'', V', hV', hgV', hh⟩
          · exact hkn ⟨Α₁, i₁, by rw [hnb]; exact hf⟩
          · obtain ⟨β', P', C, rfl⟩ := subtypeTF_mutBorrow_target hV' hh
            rcases subtypeTF_mutBorrow_cur hV' with ⟨Α₂, hC⟩ | ⟨-, hf⟩
            rotate_left
            · exact hkn ⟨_, _, by rw [hnb]; exact hf⟩
            obtain ⟨Α₁, htie₁⟩ := pinnedStored_tie hps hwn
            exact hrec (BC.Subtype.trans (BC.Subtype.mono_alpha htie₁ Finset.subset_union_left)
              (BC.Subtype.mono_alpha hC Finset.subset_union_right)) (hG.mutBorrow _ _ _ hgV')
        · have hev : e ≠ .var := hnvn e List.mem_cons_self
          have hinv := nodeInvG hG hite hrlc V hV hgV
          have hrefl : HasType D Δ (Env.hctx Γ Ω) ∅ c' c'.toBC := .reflOld rfl
          rcases pathNode_cases hc' hns hps hfs hev with ⟨γ, rfl, rfl⟩ | ⟨vis, ℓ', α, rfl, rfl⟩ |
              ⟨ℓ', α₀', α, τ_p₁, vis, β₀, β, τ_f, τs, rfl, rfl⟩ | ⟨s, bb, τ_i_0, τ, rfl, rfl⟩ |
              ⟨a', τ_p₁, τ_c₁, β, τ_f, rfl, rfl⟩ | ⟨α, τ'_p, β, τ_f, rfl, rfl⟩ |
              ⟨T', m, hdr, τs, vs, ηs, ζ, φ, k, rfl, rfl, hk⟩ | ⟨T', m, τs, vs, W, k, rfl, rfl, hk⟩
          · simp only [Value.toBC] at hinv
            rcases hinv.1 _ _ rfl with ht | ⟨hkf, -⟩
            · obtain ⟨Α₂, U₂, hU₂, hgU₂⟩ := tie_stepG hrefl ht
              exact hrec hU₂ hgU₂
            · exact hkn (by simpa only [Value.toBC] using hkf)
          · cases vis with
            | true =>
                simp only [Value.toBC] at hinv
                rcases hinv.2.1 _ _ rfl with ht | ⟨hkf, -⟩
                · obtain ⟨Α₂, U₂, hU₂, hgU₂⟩ := tie_stepG hrefl ht
                  exact hrec hU₂ hgU₂
                · exact hkn (by simpa only [Value.toBC] using hkf)
            | false =>
                simp only [Value.toBC] at hV
                exact hrec hV.toSubtype hgV
          · simp only [Value.toBC] at hinv
            rcases hinv.2.2.2.1 _ _ _ _ _ rfl with ⟨ht | ⟨Α₂, e₂, hce, hfe⟩, -⟩ | ⟨hkf, -⟩
            · obtain ⟨Α₃, U₂, hU₂, hgU₂⟩ := tie_stepG hrefl ht
              exact hrec hU₂ hgU₂
            · /- Subtype-ReservedLoan-Left: the content is below `e₂`, forgettable inside -/
              have hwc'v := (hwf.bindingsWf _ hm).read_at hrc' hD
              have hwc' := hwc'v.toBC.toWF hwc'v.toBC_closed
              have hwnBC := hwn.toBC.toWF hwn.toBC_closed
              simp only [Value.toBC] at hwnBC
              obtain ⟨hcp, -, hwp, -, -, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hwnBC
              have hwm : (BC.Ty.mutBorrow none τ_p₁ e₂).WellFormed D Δ.toBC :=
                BC.Ty.WellFormed.mutBorrow_iff.mpr
                  ⟨.trans hcp (hce.wf_compat hD hwc'), hwp, hce.wf_fwd hD hwc', trivial⟩
              have hh := hfe.forgetHead hD hwm
              simp only [BC.ForgetHead] at hh
              exact .inl (form_of_bcForgettable_kill hwf hall hm hrc'
                (hancn.childAt_e2 hc' (childAt_ne_bot hc' hfs))
                (BC.Forgettable.subtype hce hh.2.change_alpha_inside) hnvb hr')
            · exact hkn (by simpa only [Value.toBC] using hkf)
          · cases bb with
            | true =>
                simp only [Value.toBC, if_true] at hinv
                rcases hinv.2.2.1 _ _ _ rfl with ⟨ht, -⟩ | ⟨hkf, -⟩
                · obtain ⟨Α₂, U₂, hU₂, hgU₂⟩ := tie_stepG hrefl ht
                  exact hrec hU₂ hgU₂
                · exact hkn (by simpa only [Value.toBC, if_true] using hkf)
            | false =>
                simp only [Value.toBC, Bool.false_eq_true, if_false] at hinv
                rcases hinv.2.2.1 _ _ _ rfl with ⟨-, ht⟩ | ⟨hkf, -⟩
                · obtain ⟨Α₂, U₂, hU₂, hgU₂⟩ := tie_stepG hrefl ht
                  exact hrec hU₂ hgU₂
                · exact hkn (by simpa only [Value.toBC, Bool.false_eq_true, if_false] using hkf)
          · -- an activated reserved loan: the content's WF tie, composed
            obtain ⟨-, -, -, htieC⟩ := hwn
            simp only [Value.toBC] at hinv
            rcases hinv.2.2.2.1 _ _ _ _ _ rfl with ⟨-, ht⟩ | ⟨hkf, -⟩
            · obtain ⟨Α₂, U₂, hU₂, hgU₂⟩ := tie_stepG htieC ht
              exact hrec hU₂ hgU₂
            · exact hkn (by simpa only [Value.toBC] using hkf)
          · -- an activated reserved borrow: the content's WF tie, composed
            obtain ⟨-, -, htieC⟩ := hwn
            simp only [Value.toBC] at hinv
            rcases hinv.2.2.2.2.1 _ _ _ _ rfl with ht | ⟨hkf, -⟩
            · obtain ⟨Α₂, U₂, hU₂, hgU₂⟩ := tie_stepG htieC ht
              exact hrec hU₂ hgU₂
            · exact hkn (by simpa only [Value.toBC] using hkf)
          · -- a folded value: through its own or related field types
            have hζ : ζ = none := hancn.1
            have hres : (∀ T_d, D.HasTypeDecl T' T_d → T_d.ctorExists m ≠ []) →
                HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p ∨
                  LiveRegion (Env.hctx Γ Ω) L a ∨ FoldExistsOnPath D root (Pc ++ P) :=
              fun hne => .inr (.inr ⟨Pc ++ Pa, k, Pb, T', m, hdr, τs, vs, ηs, ζ, φ,
                by simp [hP], hrn, hne⟩)
            obtain ⟨αs, θ₀, T_d, τf, Α₁, rfl, hd, hτf, htie₁, hηe⟩ :=
              fold_ownField_tie hwf hm hrn hζ hk
            have hσ : (Value.adt T' m false (some (αs, θ₀)) τs vs ηs ζ φ).toBC =
                .adt T' (αs.map BC.LftVar.ofOpt) τs := by
              simp only [Value.toBC, adt_args_coe]
            by_cases hex : T_d.ctorExists m = []
            swap
            · exact hres fun T_d' hd' => (hd.unique hd') ▸ hex
            obtain rfl := hηe hex
            simp only [List.map_nil, BC.TypeDecl.fieldTypes_of_ctorExists_nil hex] at hτf
            rcases hinv.2.2.2.2.2.1 _ _ _ hσ with hGσ | ⟨hkf, -⟩ | ⟨V', Α₃, hσV, hgV', hV'⟩
            · rw [hσ] at hGσ
              rcases FieldGood.adt hD hGσ.1 with hFσ | hfg
              · exact hkn ⟨_, _, by rw [hσ]; exact hFσ⟩
              · exact hrec htie₁ ⟨hfg T_d m k τf αs rfl hd hex hτf, fun x hx => hGσ.2
                  (BC.TypeDecl.fieldTypes_lifetimes_subset hτf hx)⟩
            · exact hkn hkf
            · rcases hV' with ⟨αsV, τs', rfl⟩ | ⟨n', τs', υs, rfl⟩ | ⟨τs', W, rfl⟩
              · rcases FieldGood.adt hD hgV'.1 with hFV | hfg
                · exact hkn ⟨Α₃, false, .subtype hσV.toSubtype
                    (hFV.mono_alpha (Finset.empty_subset _))⟩
                · rw [hσ] at hσV
                  obtain ⟨αs₂, θ₂, αsF, heq, rfl, hfs'⟩ := fold_adt_fields hwf hm hrn hζ hσ hσV
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
                  obtain ⟨hk₁, rfl⟩ := List.getElem?_eq_some_iff.mp hτf
                  have hk₂ : k < (T_d.fieldTypes m αsF τs').length := by
                    simpa only [BC.TypeDecl.fieldTypes_eq_substDecl, BC.TypeDecl.fieldTypesExists_eq_substDecl, List.length_map] using hk₁
                  obtain ⟨Α₄, hf'⟩ := hfs' T_d hd k
                    (by simpa [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex] using hk₁)
                    (by simpa [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex] using hk₂)
                  have hτf' : (T_d.fieldTypes m αsF τs')[k]? =
                      some (T_d.fieldTypes m αsF τs')[k] := by
                    simp
                  exact hrec (BC.Subtype.trans (BC.Subtype.mono_alpha htie₁ Finset.subset_union_left)
                      (BC.Subtype.mono_alpha
                        (by simpa [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex] using hf')
                        Finset.subset_union_right))
                    ⟨hfg T_d m k _ αsF rfl hd hex hτf', fun x hx => hgV'.2
                      (BC.TypeDecl.fieldTypes_lifetimes_subset hτf' hx)⟩
              · rw [hσ] at hσV
                obtain ⟨Α₄, U₂, hU₂, hmem⟩ := fold_adtStruct_tie hwf hm hrn hζ hk hσ hσV
                exact hrec hU₂ (hG.cons _ _ _ _ _ hgV' hmem)
              · rw [hσ] at hσV
                obtain ⟨Α₄, U₂, υs', hU₂, hW, hmem⟩ := fold_adtVariants_tie hwf hm hrn hζ hk hσ hσV
                exact hrec hU₂ (hG.variants _ _ _ _ _ hgV' hW hmem)
          · /- a set of variants: the field of its actual constructor `m` (at the position `m` of
               the list of variants of its BC view, `m < |W|` by well-formedness) is tied to a
               field type of a `FieldGood` type, or the BC view is forgettable (the kill-step) -/
            have hmW : m < W.length := hwn.variants_lt_length_ksb
            have hσv : (Value.variants T' m τs vs W).toBC =
                .variants T' τs (W.set m (some (vs.map Value.toBC))) := by
              simp only [Value.toBC]
            have hlk : BC.Variants.lookup (W.set m (some (vs.map Value.toBC))) m =
                some (vs.map Value.toBC) := BC.Variants.lookup_set_self hmW
            obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hk
            have hkm : k < (vs.map Value.toBC).length := by simpa using hkv
            have hmemk : vs[k].toBC ∈ vs.map Value.toBC :=
              List.mem_map_of_mem (List.getElem_mem hkv)
            rcases hinv.2.2.2.2.2.2 _ _ _ hσv with hGσ | ⟨hkf, -⟩ | ⟨V', Α₃, hσV, hgV', hV'⟩
            · rw [hσv] at hGσ
              exact hrec hrefl (hG.variants _ _ _ _ _ hGσ (BC.Variants.lookup_mem hlk) hmemk)
            · exact hkn hkf
            · have hσV' := hσV
              rw [hσv] at hσV'
              rcases hV' with ⟨τs', W', rfl⟩ | ⟨αs', τs', rfl⟩ | ⟨n', τs', υs', rfl⟩
              · obtain ⟨υs', hk', hl', hf⟩ := variants_tie_variants hσV' hlk hkm
                have h := hf.toSubtype
                simp only [List.getElem_map] at h
                exact hrec h (hG.variants _ _ _ _ _ hgV' (BC.Variants.lookup_mem hl')
                  (List.getElem_mem hk'))
              · rcases FieldGood.adt hD hgV'.1 with hFV | hfg
                · exact hkn ⟨Α₃, false, .subtype hσV.toSubtype
                    (hFV.mono_alpha (Finset.empty_subset _))⟩
                · obtain ⟨αs₁, T_d, hk', rfl, hd, hex, hf⟩ := variants_tie_adt hσV' hlk hkm
                  have h := hf.toSubtype
                  simp only [List.getElem_map] at h
                  have hτf := List.getElem?_eq_getElem hk'
                  exact hrec h ⟨hfg T_d m k _ αs₁ rfl hd hex hτf, fun x hx => hgV'.2
                    (BC.TypeDecl.fieldTypes_lifetimes_subset hτf hx)⟩
              · have hm0 : ∀ T_d, D.HasTypeDecl T' T_d → T_d.constructors.length = 1 → m = 0 :=
                  fun T_d hd hone => by
                    obtain ⟨-, ⟨T_d', hd', hmc, -⟩, -⟩ := hwn
                    obtain rfl := hd.unique hd'
                    omega
                obtain ⟨hk', hf⟩ := variants_tie_cons hσV' hlk hkm hm0
                have h := hf.toSubtype
                simp only [List.getElem_map] at h
                exact hrec h (hG.cons _ _ _ _ _ hgV' (List.getElem_mem hk'))
      · rw [hQ] at hstn
        obtain ⟨σ₂, hσ₂, hσ₂'⟩ := BC.Ty.StructAt.split_arlShapes hstn
        cases hσ₂.det hσ₁
        exact hkn (BC.Forgettable.descend hD hσ₂'.forgetAt (hσ₁.wellFormed hwσ) hf)
      · exact hR.elim
  termination_by P => P.length
  decreasing_by
    simp only [hP, List.length_append, List.length_cons]
    omega

/-- A node with an invisible child has no visible child at all (round 34). -/
theorem Value.noVisibleChild_fbf {x c : Value} {e : PathElem} (hc : x.childAt e = some c)
    (hv : x.visibleChildAt e = none) : ∀ e', x.visibleChildAt e' = none := by
  intro e'
  cases x with
  | tuple vs =>
      cases e with
      | field i => simp [Value.childAt, Value.visibleChildAt] at hc hv; simp_all
      | _ => simp [Value.childAt] at hc
  | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      cases e with
      | deref => simp [Value.visibleChildAt] at hv
      | _ => simp [Value.childAt] at hc
  | fakeMutLoan γ v =>
      cases e with
      | loan => simp [Value.visibleChildAt] at hv
      | _ => simp [Value.childAt] at hc
  | shrLoan vis ℓ α v =>
      cases e with
      | loan => simp [Value.visibleChildAt] at hv
      | _ => simp [Value.childAt] at hc
  | resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs =>
      cases res with
      | true =>
          cases e with
          | loan => simp [Value.visibleChildAt] at hv
          | _ => simp [Value.childAt] at hc
      | false => cases e' with | _ => simp [Value.visibleChildAt]
  | box v =>
      cases e with
      | deref => simp [Value.visibleChildAt] at hv
      | _ => simp [Value.childAt] at hc
  | adt T n cons h τs vs ηs ζ φ =>
      cases cons with
      | true =>
          cases e with
          | field i => simp [Value.childAt, Value.visibleChildAt] at hc hv; simp_all
          | _ => simp [Value.childAt] at hc
      | false => cases e' with | _ => simp [Value.visibleChildAt]
  | variants T n τs vs V =>
      by_cases hn : n < V.length
      · cases e with
        | field i => simp [Value.childAt, Value.visibleChildAt, hn] at hc hv; simp_all
        | _ => simp [Value.childAt] at hc
      · cases e' with | _ => simp [Value.visibleChildAt, hn]
  | ifThenElse s b v τ_i_0 τ =>
      cases e with
      | ifThenElse => simp [Value.visibleChildAt] at hv
      | _ => simp [Value.childAt] at hc
  | _ => cases e' with | _ => simp [Value.visibleChildAt]

/-- A read is BC-visible, or stops at its first step into an invisible child (round 34). -/
theorem Read.split_firstInvisible_fbf {m : Value} :
    ∀ {v : Value} {P : PathElems}, Read v P m →
      v.VisibleAlong P ∨ ∃ Q e S x c, P = Q ++ e :: S ∧ v.VisibleAlong Q ∧ Read v Q x ∧
        x.childAt e = some c ∧ x.visibleChildAt e = none ∧ Read c S m
  | _, [], _ => .inl (Value.visibleAlong_nil _)
  | v, e :: P, hr => by
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      cases hv : v.visibleChildAt e with
      | none => exact .inr ⟨[], e, P, v, c, rfl, Value.visibleAlong_nil _, .base rfl rfl, hc, hv, hr'⟩
      | some c' =>
          obtain rfl : c' = c :=
            Option.some.inj ((Value.childAt_of_visibleChildAt hv).symm.trans hc)
          rcases Read.split_firstInvisible_fbf hr' with h | ⟨Q, e₁, S, x, d, rfl, hQ, hx, hd, hdv, hs⟩
          · exact .inl (Value.visibleAlong_cons.mpr ⟨c', hv, h⟩)
          · exact .inr ⟨e :: Q, e₁, S, x, d, rfl, Value.visibleAlong_cons.mpr ⟨c', hv, hQ⟩,
              Read.cons_iff.mpr ⟨c', hc, hx⟩, hd, hdv, hs⟩

open PinnedFormSteps in
/-- **The kill-step of a live mutable borrow below an invisible child** (FoldHide #8, position (A),
    round 34; replaces the PMB/CMB mirror of rounds 19–33): in a state well formed in
    `Γ'` with `hidden_wf`, valid lifetimes and `Ω.toBC` endable in `Γ'`, a live plain mutable
    borrow `MB(ℓ, α₀, some a, …)` read along `Q ++ e :: S` in a named current-frame binding whose
    BC view names no hidden lifetime, `Q` being BC-visible and `e` the first step into an invisible
    child of `x` (read at `Q`), with no type-variable payload and no forgettability source on the
    path, has its kill-step at `α₀`, or `x`'s BC view has a live region below `a`, or the path
    enters a field of a folded value whose constructor has existentials. The live composed chain
    (`form_live_chainN`) starts at `x`, tied to its own (endable) BC view. -/
theorem form_live_fromVisible {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ' : BC.LftCtx} {Ω : Env}
    {ad : Bool} (hwf : Env.WellFormed D Δ Γ' Ω ad) (hhw : Env.HiddenWf Γ' Ω)
    (hall : Env.AllValidLifetimes Γ' Ω) (hE : BC.Env.Endable D Δ.toBC Γ' Ω.toBC) {π : Path}
    {x₀ : String} {root : Value} (hb : Ω.bindings[π.pos]? = some (BC.Binder.named x₀, root))
    (hcur : ¬ Ω.OutsideCurFrame π) {Q S : PathElems} {e : PathElem} {x c : Value}
    (hπ : π.projs = Q ++ e :: S) (hvis : root.VisibleAlong Q) (hx : Read root Q x)
    (hc : x.childAt e = some c) {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hrc : Read c S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hle : BC.LftLe (Env.hctx Γ' Ω) (some a) (some α₀))
    (hhf : Ω.hidden.toFinset ∩ root.toBC.lifetimes = ∅) (hnv : ∀ e' ∈ π.projs, e' ≠ .var)
    (hnfs : ∀ P₁ e₁ P₂ y d, π.projs = P₁ ++ e₁ :: P₂ → Read root P₁ y →
      y.forgetSourceAt e₁ ≠ some d) :
    HasType D Δ ((Env.hctx Γ' Ω).killOpt (some α₀)) ∅ w τ_p ∨
      LiveRegion (Env.hctx Γ' Ω) x.toBC.lifetimes a ∨ FoldExistsOnPath D root π.projs := by
  have hD := hwf.declsWf
  have hm : (BC.Binder.named x₀, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hwx := (hwf.bindingsWf _ hm).read_at hx hD
  have hxw : x.toBC.WellFormed D Δ.toBC := hwx.toBC.toWF hwx.toBC_closed
  have hxe := endable_of_visible Q root (hE _ _ (mem_toBC_of_named_cur hb hcur)) hvis hx
  have hxh : ∀ z ∈ Ω.hidden, z ∉ x.toBC.lifetimes := fun z hz hzx => by
    have hm' : z ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hz, Read.toBC_lifetimes_subset hx hvis hzx⟩
    rw [hhf] at hm'
    exact absurd hm' (Finset.notMem_empty z)
  have hrx : Read x (e :: S) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :=
    Read.cons_iff.mpr ⟨c, hc, hrc⟩
  rcases form_live_chainN hwf hhw hall hm x.toBC.lifetimes (e :: S) (Α := ∅) hx (.reflOld rfl)
      ⟨.endable hxe hxw hxh, subset_rfl⟩ ((hhw.2.2.2 _ root hm).read_visible hvis hx)
      (fun e' he' => hnv e' (by rw [hπ]; exact List.mem_append_right _ he'))
      (fun P₁ e₁ P₂ y d hP hy => hnfs (Q ++ P₁) e₁ P₂ y d (by rw [hπ, hP]; simp)
        (Read.append hx hy)) hrx with hk | hreg | hfe
  · exact .inl (hk.mono (BC.Ctx.Le.kill_le hle))
  · exact .inr (.inl hreg)
  · rw [hπ]
    exact .inr (.inr hfe)

end DeadFormsImage

/-- **The child of a pin blocker** (`Value.PinBlocks`): a forgettability source (`⊥(some v)`, CRL,
    VML, `RL(false)`), a PMB/CMB content, or a field of an ADT value hiding a lifetime of `H`. -/
theorem Value.pinBlocks_childAt {H : Lifetime → Prop} {w c : Value} {e : PathElem}
    (h : w.PinBlocks H) (hc : w.childAt e = some c) :
    w.forgetSourceAt e = some c ∨ (∃ τ_c, PinnedFormSteps.PinnedStored w c τ_c) ∨
      ∃ (T : String) (n : Nat) (cons : Bool) (hdr : Option AdtHeader) (τs : List BC.Ty)
        (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
        w = .adt T n cons hdr τs vs ηs ζ φ ∧ ∃ η ∈ ηs, H η := by
  cases w with
  | bot ov τ =>
      cases ov with
      | none => simp [Value.childAt] at hc
      | some v =>
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .inl rfl
          | _ => simp [Value.childAt] at hc
  | pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inr (.inl ⟨τ_c, .inl ⟨ℓ, α₀, β, τ_p_0, τ_p, rfl⟩⟩)
      | _ => simp [Value.childAt] at hc
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v =>
      cases e with
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inr (.inl ⟨τ_c, .inr ⟨ℓ, Α_c, α, τ_p_0, τ_p, τ_c_0, rfl⟩⟩)
      | _ => simp [Value.childAt] at hc
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inl rfl
      | _ => simp [Value.childAt] at hc
  | virtualMutLoan α₀ α v τ_f τs =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inl rfl
      | _ => simp [Value.childAt] at hc
  | resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs =>
      cases res with
      | false =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .inl rfl
          | _ => simp [Value.childAt] at hc
      | true => simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at h
  | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none => cases e with | _ => simp [Value.childAt] at hc
      | some w =>
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .inl rfl
          | _ => simp [Value.childAt] at hc
  | adt T n cons hdr τs vs ηs ζ φ =>
      simp only [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at h
      exact .inr (.inr ⟨T, n, cons, hdr, τs, vs, ηs, ζ, φ, rfl, h⟩)
  | _ => simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at h

/-- **A pin blocker has no BC-visible child**, except a constructed ADT value hiding a lifetime of
    `H` (which `Value.ConsHidesNothing` excludes). -/
theorem Value.pinBlocks_visibleChildAt {H : Lifetime → Prop} {w c : Value} {e : PathElem}
    (h : w.PinBlocks H) (hc : w.visibleChildAt e = some c) :
    ∃ (T : String) (n : Nat) (hdr : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
      (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
      w = .adt T n true hdr τs vs ηs ζ φ ∧ ∃ η ∈ ηs, H η := by
  cases w with
  | bot | pinnedMutBorrow | cyclicMutBorrow | cyclicResLoan | virtualMutLoan | deadMutBorrow
    | deadShrBorrow =>
      simp [Value.visibleChildAt] at hc
  | resLoan res =>
      cases res with
      | false => simp [Value.visibleChildAt] at hc
      | true => simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at h
  | adt T n cons hdr τs vs ηs ζ φ =>
      cases cons with
      | false => simp [Value.visibleChildAt] at hc
      | true =>
          simp only [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at h
          exact ⟨T, n, hdr, τs, vs, ηs, ζ, φ, rfl, h⟩
  | _ => simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at h

end BorrowCheck.LLBCA

end
