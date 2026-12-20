module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.EndKS294
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RForms297

/-!
# The reach-tracked forms along the post-phase walk of a callee's End (round m297A)

The kill-step forms of the End kit are carried along the post-phase walk by m294A's source
relation (`Env.KSSource_m294A`: every outer, non-visible selected borrow of the target comes from
the source with its typings, its fold exemption and its frame), for the selection "member". This
file is that relation for ANY selection `Sel` (`Env.RSource_m297A`), with the typings carried in
every context above the step's, and the two step kinds' crossing arguments made explicit:
- W and ARL-LIFT cross no selected borrow when the selection is unexposed
  (`Env.SelUnexposed_m297A`; the reach-tracked subjects of a callee body are, by P3-NR);
- a gated DEAD-RIGHT-F step retypes a crossed borrow only if its gate selects it
  (`Env.WalkGate ∨ Env.DrMemberSel_m294A`); the hypothesis `hselDR` of
  `Env.PostWalkStepDRG.rSource_m297A` asks exactly that for the selection at an outer anchor —
  **the DRG point of RET-KS V2**: the reach-tracked subjects (hidden `α₀`, frozen-reached in the
  callee) are selected by neither disjunct today; widening `Env.DrMemberSel_m294A` to them closes
  it (cost: the row `Env.ProgressOpen.deadRightUngated`, as in round m294A).
The gated forms (`Env.RFormsG_m297A`, the reach-tracked forms off the folds hiding the chain) move
along such a source (`Env.RFormsG_m297A.ofSource`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Sel : Lifetime → Lifetime → Prop}

/-- Proof-only (round m297A): **where the outer, non-visible selected borrows of `Ω₁` come from**
    (`Env.KSSource_m294A` for the selection `Sel`): a borrow of `Ω` with the same loan, lifetimes
    and promise, whose content's typings in every context above `Γ^Ω` carry to the new content,
    which does not leave a fold hiding the chain of its initial lifetime, outside the current frame
    and not visible. -/
def Env.RSource_m297A (D : BC.DeclCtx) (Δ : TyVarCtx) (k : Nat)
    (Sel : Lifetime → Lifetime → Prop) (Γ : BC.LftCtx) (Ω Ω₁ : Env) : Prop :=
  ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω₁ q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → Call.Env.outOffset (k + 1) Ω₁ ≤ q.pos →
    ¬ Ω₁.VisiblePath q → Sel α₀ a →
    ∃ (q₀ : Path) (w₀ : Value), EnvRead Ω q₀ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) ∧
      (∀ G : BC.LftCtx, BC.Ctx.Le (Env.hctx Γ Ω) G → HasType D Δ G ∅ w₀ τ_p →
        HasType D Δ G ∅ w τ_p) ∧
      (Ω.InsideFoldedHidingChain q₀ α₀ → Ω₁.InsideFoldedHidingChain q α₀) ∧
      Call.Env.outOffset (k + 1) Ω ≤ q₀.pos ∧ ¬ Ω.VisiblePath q₀

/-- Proof-only (round m297A): **the gated reach-tracked forms**: `Env.RFormsS_m297A` off the folds
    hiding the chain of the initial lifetime. -/
def Env.RFormsG_m297A (D : BC.DeclCtx) (Δ : TyVarCtx) (k : Nat) (S _H : Finset Lifetime)
    (Θ : LftCtx) (E : Env) : Prop :=
  (∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead E π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ E.VisiblePath π_b →
    Call.Env.outOffset (k + 1) E ≤ π_b.pos → α₀ ∈ S → ¬ E.InsideFoldedHidingChain π_b α₀ →
    HasType D Δ (Θ.killOpt (some α₀)) ∅ w τ_p) ∧
  (∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead E π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ E.VisiblePath π_b →
    Call.Env.outOffset (k + 1) E ≤ π_b.pos → a ∈ S →
    HasType D Δ (Θ.killOpt (some a)) ∅ w τ_p)

/-- Proof-only (round m342B): **the reach-tracked forms at the frames below depth `k`**
    (`Env.RFormsS_m297A` at depth `0`, up to `Call.Env.outOffset 1 E = E.curFrame.bindings.length`). -/
def Env.RFormsSK_m342 (D : BC.DeclCtx) (Δ : TyVarCtx) (k : Nat) (S _H : Finset Lifetime)
    (Θ : LftCtx) (E : Env) : Prop :=
  (∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead E π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ E.VisiblePath π_b →
    Call.Env.outOffset (k + 1) E ≤ π_b.pos → α₀ ∈ S →
    HasType D Δ (Θ.killOpt (some α₀)) ∅ w τ_p) ∧
  (∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead E π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ E.VisiblePath π_b →
    Call.Env.outOffset (k + 1) E ≤ π_b.pos → a ∈ S →
    HasType D Δ (Θ.killOpt (some a)) ∅ w τ_p)

/-- The gate-free forms at depth `k` give the gated ones. -/
theorem Env.RFormsSK_m342.toG {k : Nat} {S H : Finset Lifetime} {Θ : LftCtx} {E : Env}
    (h : Env.RFormsSK_m342 D Δ k S H Θ E) : Env.RFormsG_m297A D Δ k S H Θ E :=
  ⟨fun π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hS _ => h.1 π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hS, h.2⟩

theorem Env.RFormsS_m297A.toG {S H : Finset Lifetime} {Θ : LftCtx} {E : Env}
    (h : Env.RFormsS_m297A D Δ S H Θ E) : Env.RFormsG_m297A D Δ 0 S H Θ E :=
  ⟨fun π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hS _ => h.1 π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hS, h.2⟩

/-- **The gated forms along a source relation** whose context weakens to the forms'. -/
theorem Env.RFormsG_m297A.ofSource {k : Nat} {S H : Finset Lifetime} {Θ : LftCtx}
    {Γ : BC.LftCtx} {Ω Ω₁ : Env} (h : Env.RFormsG_m297A D Δ k S H Θ Ω)
    (hsrc : Env.RSource_m297A D Δ k (fun α₀ a => α₀ ∈ S ∨ a ∈ S) Γ Ω Ω₁)
    (hΘ : BC.Ctx.Le (Env.hctx Γ Ω) Θ) : Env.RFormsG_m297A D Δ k S H Θ Ω₁ := by
  refine ⟨fun q ℓ α₀ a τ_p_0 τ_p w hr hnv hout hS hc => ?_,
    fun q ℓ α₀ a τ_p_0 τ_p w hr hnv hout hS => ?_⟩
  · obtain ⟨q₀, w₀, hr₀, key, hifhc, hout₀, hnv₀⟩ := hsrc q ℓ α₀ a τ_p_0 τ_p w hr hout hnv (.inl hS)
    exact key _ (hΘ.trans (BC.Ctx.Le.kill_self _ _))
      (h.1 q₀ ℓ α₀ a τ_p_0 τ_p w₀ hr₀ hnv₀ hout₀ hS fun hc₀ => hc (hifhc hc₀))
  · obtain ⟨q₀, w₀, hr₀, key, -, hout₀, hnv₀⟩ :=
      hsrc q ℓ α₀ a τ_p_0 τ_p w hr hout hnv (.inr hS)
    exact key _ (hΘ.trans (BC.Ctx.Le.kill_self _ _))
      (h.2 q₀ ℓ α₀ a τ_p_0 τ_p w₀ hr₀ hnv₀ hout₀ hS)

/-- **The sources across a write whose BC view does not rise** (round m297A, after m294A; the twin of
    `Call.Env.CallerKillStepsV.write_le_below`): off the written path a borrow is unchanged
    (visibility and the fold exemption by `EnvWrite.visiblePath_iff` /
    `EnvWrite.insideFoldedHiding_iff`, the chains kept), a borrow above it has a lower content
    (`Write.subtype_back_le`), a borrow below it is given (`hin`). -/
theorem Env.rSource_of_write_m297A {k : Nat} {Γ : BC.LftCtx} {E E' : Env} {π : Path}
    {old new : Value}
    (hr : EnvRead E π old) (hw : EnvWrite E π new E')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Γ E) Α new.toBC old.toBC)
    (hvw : Env.VariantsWf D Δ E ∨ new.toBC = old.toBC)
    (hh : E'.hidden = E.hidden) (ha : E'.anchors = E.anchors)
    (hin : ∀ (S : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead E' (π ++ S) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      Call.Env.outOffset (k + 1) E' ≤ (π ++ S).pos →
      ¬ E'.VisiblePath (π ++ S) →
      Sel α₀ a →
      ∃ (q₀ : Path) (w₀ : Value), EnvRead E q₀ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) ∧
        (∀ G : BC.LftCtx, BC.Ctx.Le (Env.hctx Γ E) G → HasType D Δ G ∅ w₀ τ_p →
          HasType D Δ G ∅ w τ_p) ∧
        (E.InsideFoldedHidingChain q₀ α₀ → E'.InsideFoldedHidingChain (π ++ S) α₀) ∧
        Call.Env.outOffset (k + 1) E ≤ q₀.pos ∧ ¬ E.VisiblePath q₀) :
    Env.RSource_m297A D Δ k Sel Γ E E' := by
  have hlen : Call.Env.outOffset (k + 1) E' = Call.Env.outOffset (k + 1) E :=
    Env.outOffset_write_m342 hw k
  intro q ℓ α₀ a τ_p_0 τ_p w hx hout hnv hmem
  by_cases hbelow : ∃ S : PathElems, q = π ++ S
  · obtain ⟨S, rfl⟩ := hbelow
    exact hin S ℓ α₀ a τ_p_0 τ_p w hx hout hnv hmem
  have hρ : ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S) :=
    fun e S he => hbelow ⟨e :: S, he⟩
  have hout₀ : Call.Env.outOffset (k + 1) E ≤ q.pos := by
    rwa [hlen] at hout
  have hnv₀ : ¬ E.VisiblePath q := fun hv => hnv ((hw.visiblePath_iff _ hρ).mpr hv)
  have hch : ∀ η ∈ Env.chain E α₀, η ∈ Env.chain E' α₀ := fun η hη => by
    rwa [Env.chain_congr_perm (Ω := E) (Ω' := E') (fun x => by rw [hh]) (fun p => by rw [ha])
      α₀] at hη
  have hifh : E.InsideFoldedHidingChain q α₀ → E'.InsideFoldedHidingChain q α₀ :=
    Env.InsideFoldedHidingChain.transport hch fun β hi =>
      (hw.insideFoldedHiding_iff q hρ).mpr hi
  rcases EnvWrite.read_cases hw hx with ⟨-, hx₀⟩ | ⟨S, hS, -⟩ | ⟨S, hS, hSne, y, hy, hwy⟩
  · exact ⟨q, w, hx₀, fun _ _ h => h, hifh, hout₀, hnv₀⟩
  · exact absurd ⟨S, hS⟩ hbelow
  · cases S with
    | nil => exact absurd rfl hSne
    | cons e S =>
        obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
        have hread₀ : Read w₀ S old := by
          obtain ⟨πp, πP⟩ := π
          obtain ⟨bp, bP⟩ := q
          have hpos : πp = bp := congrArg Path.pos hS
          have hprojs : πP = bP ++ PathElem.deref :: S := congrArg Path.projs hS
          subst hpos hprojs
          obtain ⟨m, hm, hmr⟩ := EnvRead.split hr
          obtain rfl := EnvRead.det hm hy
          obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hmr
          simp only [Value.childAt, Option.some.injEq] at hce
          subst hce
          exact hcs
        have hle : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Γ E) Α w.toBC w₀.toBC := by
          rcases hvw with hvw | heq
          · exact hw₀.subtype_back_le hread₀ hsub ((hvw _ _ hy).child (e := .deref) rfl)
          · exact fun _ => .reflOld (Write.toBC_congr hw₀ hread₀ heq)
        refine ⟨q, w₀, hy, fun G hG h₀ => ?_, hifh, hout₀, hnv₀⟩
        unfold HasType at h₀ ⊢
        exact ((hle ∅).mono hG).trans h₀

variable {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {vs vs' : List Value}
  {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}

/-- **The sources below a rewritten fold anchor** (round m297A, after m294A): a borrow below the anchor is one
    of the source (`EnvWrite.anchorBack_m183A`), with its content unless the rewrite's path crosses
    it; a crossed member at an outer anchor is given (`hcr`). -/
theorem Env.rSourceBelow_anchor_m297A {k : Nat} {Γ : BC.LftCtx} {E E' : Env} {p : Nat}
    {Q Pf : PathElems}
    (hr : EnvRead E ⟨p, Q⟩ (.adt T n false hd τs vs ηs ζ φ))
    (hw : EnvWrite E ⟨p, Q⟩ (.adt T n false hd τs vs' ηs ζ φ) E')
    (hmc : Value.MbCorr (.adt T n false hd τs vs ηs ζ φ) (.adt T n false hd τs vs' ηs ζ φ) Pf)
    (hvb : Value.VisBack_m183A (.adt T n false hd τs vs ηs ζ φ) (.adt T n false hd τs vs' ηs ζ φ)
      Pf)
    (hh : E'.hidden = E.hidden) (ha : E'.anchors = E.anchors)
    (hcr : Call.Env.outOffset (k + 1) E ≤ p →
      ∀ (S P₂ : PathElems) (ℓ : LoanId) (α₀ a : Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w₀ w : Value), Pf = S ++ .deref :: P₂ →
      Read (.adt T n false hd τs vs ηs ζ φ) S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
      Read (.adt T n false hd τs vs' ηs ζ φ) S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      Sel α₀ a →
      ∀ G : BC.LftCtx, BC.Ctx.Le (Env.hctx Γ E) G → HasType D Δ G ∅ w₀ τ_p →
        HasType D Δ G ∅ w τ_p)
    (S : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value)
    (hx : EnvRead E' ((⟨p, Q⟩ : Path) ++ S) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hout : Call.Env.outOffset (k + 1) E' ≤ ((⟨p, Q⟩ : Path) ++ S).pos)
    (hmem : Sel α₀ a) :
    ∃ (q₀ : Path) (w₀ : Value), EnvRead E q₀ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) ∧
      (∀ G : BC.LftCtx, BC.Ctx.Le (Env.hctx Γ E) G → HasType D Δ G ∅ w₀ τ_p →
        HasType D Δ G ∅ w τ_p) ∧
      (E.InsideFoldedHidingChain q₀ α₀ → E'.InsideFoldedHidingChain ((⟨p, Q⟩ : Path) ++ S) α₀) ∧
      Call.Env.outOffset (k + 1) E ≤ q₀.pos ∧ ¬ E.VisiblePath q₀ := by
  obtain ⟨S₀, w₀, hx₀, hnv₀, -, hIFH, -, hcase⟩ :=
    Call.EnvWrite.anchorBack_m183A hr hw hmc hvb hx
  have hi : Call.Env.outOffset (k + 1) E ≤ p := by
    have h' := hout
    rw [Env.outOffset_write_m342 hw k] at h'
    exact h'

  have hch : ∀ η ∈ Env.chain E α₀, η ∈ Env.chain E' α₀ := fun η hη => by
    rwa [Env.chain_congr_perm (Ω := E) (Ω' := E') (fun x => by rw [hh]) (fun p => by rw [ha])
      α₀] at hη
  refine ⟨_, w₀, hx₀, ?_, Env.InsideFoldedHidingChain.transport hch hIFH, hi, hnv₀⟩
  rcases hcase with rfl | ⟨P₂, hP, hr₁, hr₂⟩
  · exact fun _ _ h => h
  · exact hcr hi S P₂ ℓ α₀ a τ_p_0 τ_p w₀ w hP hr₁ hr₂ hmem

/-- **The sources below a folded value whose field has a node inserted at depth** (round m297A;
    ARL-LIFT): a borrow below the anchor is one of the source (`EnvWrite.fieldInsert_back_m163B`),
    with its content unless the inserted node's path crosses it; a crossed member at an outer
    anchor is given (`hcr`). -/
theorem Env.rSourceBelow_insert_m297A {d : Nat} {Γ : BC.LftCtx} {E E' : Env} {p k : Nat}
    {Q P R : PathElems} {c nd f' : Value} (hk : k < vs.length)
    (hr : EnvRead E ⟨p, Q⟩ (.adt T n false hd τs vs ηs ζ φ))
    (hw : EnvWrite E ⟨p, Q⟩ (.adt T n false hd τs (vs.set k f') ηs ζ φ) E')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P nd f') (hnd : Read nd R c)
    (hb : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read nd S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ∃ T', S = R ++ T' ∧ Read c T' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnv : ∀ T', ¬ nd.VisibleAlongUpToFolded (R ++ T'))
    (hh : E'.hidden = E.hidden) (ha : E'.anchors = E.anchors)
    (hcr : Call.Env.outOffset (d + 1) E ≤ p →
      ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ a : Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w₀ w : Value), P = P₁ ++ .deref :: P₂ →
      Read vs[k] P₁ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) → Write w₀ P₂ nd w →
      Sel α₀ a →
      ∀ G : BC.LftCtx, BC.Ctx.Le (Env.hctx Γ E) G → HasType D Δ G ∅ w₀ τ_p →
        HasType D Δ G ∅ w τ_p)
    (S : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value)
    (hx : EnvRead E' ((⟨p, Q⟩ : Path) ++ S) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hout : Call.Env.outOffset (d + 1) E' ≤ ((⟨p, Q⟩ : Path) ++ S).pos)
    (hnvis : ¬ E'.VisiblePath ((⟨p, Q⟩ : Path) ++ S))
    (hmem : Sel α₀ a) :
    ∃ (q₀ : Path) (w₀ : Value), EnvRead E q₀ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) ∧
      (∀ G : BC.LftCtx, BC.Ctx.Le (Env.hctx Γ E) G → HasType D Δ G ∅ w₀ τ_p →
        HasType D Δ G ∅ w τ_p) ∧
      (E.InsideFoldedHidingChain q₀ α₀ → E'.InsideFoldedHidingChain ((⟨p, Q⟩ : Path) ++ S) α₀) ∧
      Call.Env.outOffset (d + 1) E ≤ q₀.pos ∧ ¬ E.VisiblePath q₀ := by
  obtain ⟨S', w₀, hx₀, hnv₀, -, hIFH, -, hcase, -⟩ :=
    Call.EnvWrite.fieldInsert_back_m163B hk hr hw hrc hwP hnd hb hnv hx hnvis
  have hi : Call.Env.outOffset (d + 1) E ≤ p := by
    have h' := hout
    rw [Env.outOffset_write_m342 hw d] at h'
    exact h'

  have hch : ∀ η ∈ Env.chain E α₀, η ∈ Env.chain E' α₀ := fun η hη => by
    rwa [Env.chain_congr_perm (Ω := E) (Ω' := E') (fun x => by rw [hh]) (fun p => by rw [ha])
      α₀] at hη
  refine ⟨_, w₀, hx₀, ?_, Env.InsideFoldedHidingChain.transport hch hIFH, hi, hnv₀⟩
  rcases hcase with rfl | ⟨P₁, P₂, hP, hr₁, hw₁⟩
  · exact fun _ _ h => h
  · exact hcr hi P₁ P₂ ℓ α₀ a τ_p_0 τ_p w₀ w hP hr₁ hw₁ hmem

/-- Proof-only (round m297A): **the selected outer borrows are not exposed** (P3-N at the selection
    `Sel` on initial lifetime and view, at the frame below the current one). -/
def Env.SelUnexposed_m297A (D : BC.DeclCtx) (k : Nat) (Sel : Lifetime → Lifetime → Prop)
    (Ω : Env) : Prop :=
  ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), Call.Env.outOffset (k + 1) Ω ≤ π.pos →
    Ω.bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → Sel α₀ a →
    ¬ root.ExposedMB D π.projs

/-- **No selected borrow is crossed by a W or ARL-LIFT step at an outer binding** (round m297A;
    `Env.MembersUnexposed_m210C.notCrossed_m294A` for any unexposed selection). -/
theorem Env.SelUnexposed_m297A.notCrossed {k : Nat} {Sel : Lifetime → Lifetime → Prop} {E : Env}
    {p : Nat} {x : String} {root : Value} {Pleaf : PathElems}
    (hmu : Env.SelUnexposed_m297A D k Sel E)
    (hget : E.bindings[p]? = some (.named x, root)) (hi : Call.Env.outOffset (k + 1) E ≤ p)
    (hu : Env.CrossedUnburied D E p root Pleaf) {P₁ P₂ : PathElems} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} (hP : Pleaf = P₁ ++ .deref :: P₂)
    (hr : Read root P₁ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hsp : root.FoldedSpineAlong P₁)
    (hmem : Sel α₀ a) : False := by
  obtain ⟨h1, h2⟩ := hu P₁ P₂ ℓ α₀ (some a) τ_p_0 τ_p w hP hr
    (le_trans (Env.curFrame_le_outOffset_m342 k E) hi)
  exact hmu ⟨p, P₁⟩ x root ℓ α₀ a τ_p_0 τ_p w hi hget hr hmem ⟨hsp, h1, h2⟩

/-- **The sources across a W step of the post-phase walk** (round m297A, after m294A): the anchor rewrite, its
    crossed members impossible (`Env.MembersUnexposed_m210C.notCrossed_m294A`; the raise's path is
    a folded spine, `Value.RaiseWrap.foldedSpine_m294A`). -/
theorem Env.PostWalkStepW.rSource_m297A {k : Nat} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω Ω' : Env} (hmu : Env.SelUnexposed_m297A D k Sel Ω)
    (hs : Env.PostWalkStepW D Δ Γ Tr Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) : Env.RSource_m297A D Δ k Sel Γ Ω Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, ζ, φ, P, c, lf, hget, hQ, hrK, hrw,
    -, -, -, -, hcu, -, -, hwK, rfl, -⟩ := hs
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrE : EnvRead Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) := .base hl hrK
  have hwE : EnvWrite Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs' ηs ζ φ) (Ω.update i out) :=
    .base hl hwK rfl
  refine Env.rSource_of_write_m297A hrE hwE
    (fun _ => by rw [Value.toBC_fold_content _ vs]; exact BC.Subtype.refl' _)
    (.inr (by rw [Value.toBC_fold_content _ vs])) hh ha
    fun S ℓ α₀ a τ_p_0 τ_p w hx hout _ hmem =>
      Env.rSourceBelow_anchor_m297A hrE hwE hrw.mbCorr hrw.visBack_m183A hh ha
        (fun hi S₁ P₂ ℓ₁ α₁ a₁ τ₁ τ₂ w₁ w₂ hP hr₁ _ hmem₁ => False.elim ?_) S ℓ α₀ a τ_p_0 τ_p w hx
        hout hmem
  have hsp : root.FoldedSpineAlong (Q ++ S₁) := by
    have hK := hrw.foldedSpine_m294A
    rw [hP] at hK
    exact (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr
      ⟨hQ, Value.FoldedSpineAlong.of_append_m21 hK⟩
  exact hmu.notCrossed hget hi hcu (P₁ := Q ++ S₁) (P₂ := P₂)
    (by rw [hP, List.append_assoc]) (hrK.append hr₁) hsp hmem₁

/-- **The sources across a gated DEAD-RIGHT-F step** (round m297A, after m294A): the anchor rewrite
    (`Env.PostWalkStepDRG.anchorM_m294A`), a crossed member at an outer anchor retyped by the
    gate's crossing fact (its selection `Env.DrMemberSel_m294A`) in every killed context. -/
theorem Env.PostWalkStepDRG.rSource_m297A {k : Nat} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env}
    (hvl : ∀ {π : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value},
      EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      BC.LftLe (Env.hctx Γ Ω) (some a) (some α₀))
    (hselDR : ∀ (i : Nat) (root : Value) (Q : PathElems) (α₀ a : Lifetime),
      Ω.curFrame.bindings.length ≤ i → BC.LftLe (Env.hctx Γ Ω) (some a) (some α₀) → Sel α₀ a →
      Env.WalkGate D Γ Tr Ω i root Q α₀ (some a) ∨ Env.DrMemberSel_m294A Γ Ω i α₀ (some a))
    (hs : Env.PostWalkStepDRG D Δ Γ Tr Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) : Env.RSource_m297A D Δ k Sel Γ Ω Ω' := by
  obtain ⟨i, x, root, out, Q, Pf, T, n, hd, τs, vs, vs', ηs, ζ, φ, hget, hrK, hwK, hmc, hvb, -,
    hcr, rfl⟩ := hs.anchorM_m294A
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrE : EnvRead Ω ⟨i, Q⟩ (.adt T n false hd τs vs ηs ζ φ) := .base hl hrK
  have hwE : EnvWrite Ω ⟨i, Q⟩ (.adt T n false hd τs vs' ηs ζ φ) (Ω.update i out) :=
    .base hl hwK rfl
  exact Env.rSource_of_write_m297A hrE hwE
    (fun _ => by rw [Value.toBC_fold_content _ vs]; exact BC.Subtype.refl' _)
    (.inr (by rw [Value.toBC_fold_content _ vs])) hh ha
    fun S ℓ α₀ a τ_p_0 τ_p w hx hout _ hmem =>
      Env.rSourceBelow_anchor_m297A hrE hwE hmc hvb hh ha
        (fun hi S₁ P₂ ℓ₁ α₁ a₁ τ₁ τ₂ w₁ w₂ hP hr₁ hr₂ hmem₁ G hG h₀ =>
          hcr S₁ P₂ ℓ₁ α₁ (some a₁) τ₁ τ₂ w₁ w₂ hP hr₁ hr₂
            (hselDR i root Q α₁ a₁ (le_trans (Env.curFrame_le_outOffset_m342 k Ω) hi)
              (hvl (hrE.append hr₁)) hmem₁)
            G hG h₀)
        S ℓ α₀ a τ_p_0 τ_p w hx hout hmem

/-- **The sources across an ARL-LIFT step** (round m297A, after m294A): the insertion below the anchor, its
    crossed members impossible (`Env.MembersUnexposed_m210C.notCrossed_m294A`; the path is a loan
    spine of the field). -/
theorem Env.PostWalkStepAL_m140D.rSource_m297A {k : Nat} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (hmu : Env.SelUnexposed_m297A D k Sel Ω)
    (hs : Env.PostWalkStepAL_m140D D Δ Γ Tr Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) : Env.RSource_m297A D Δ k Sel Γ Ω Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, Ls, α', β', τ_p', τ_c',
    X, f', -, hget, hQ, hrK, hwK, -, -, hsp, hrN, hwP, -, -, -, -, hcu, -, -, rfl, -⟩ := hs
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrE : EnvRead Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) := .base hl hrK
  have hwE : EnvWrite Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
      (Ω.update i out) := .base hl hwK rfl
  refine Env.rSource_of_write_m297A hrE hwE
    (fun _ => by rw [Value.toBC_fold_content _ vs]; exact BC.Subtype.refl' _)
    (.inr (by rw [Value.toBC_fold_content _ vs])) hh ha
    fun S ℓ α₀ a τ_p_0 τ_p w hx hout hnvis hmem =>
      Env.rSourceBelow_insert_m297A hk hrE hwE hrN hwP
        (Value.arlLift_read_m163B Ls α' β' τ_p' τ_c' X N)
        (fun _ _ _ _ _ _ _ hS => Value.arlLift_mutBorrow_m163B hS)
        (Value.arlLift_not_visibleUpToFolded_m163B Ls α' β' τ_p' τ_c' X N) hh ha
        (fun hi P₁ P₂ ℓ₁ α₁ a₁ τ₁ τ₂ w₁ w₂ hP hr₁ _ hmem₁ => False.elim ?_) S ℓ α₀ a τ_p_0 τ_p w
        hx hout hnvis hmem
  have hrf : Read (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P₁)
      (.mutBorrow ℓ₁ α₁ (some a₁) τ₁ τ₂ w₁) :=
    Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hr₁⟩
  have hfs : root.FoldedSpineAlong (Q ++ .field k :: P₁) := by
    have hP' := Value.LoanSpineAlong.foldedSpine P hsp
    rw [hP] at hP'
    exact (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr
      ⟨hQ, ⟨_, List.getElem?_eq_getElem hk, Value.FoldedSpineAlong.of_append_m21 hP'⟩⟩
  exact hmu.notCrossed hget hi hcu (P₁ := Q ++ .field k :: P₁) (P₂ := P₂)
    (by rw [hP]; simp) (hrK.append hrf) hfs hmem₁

/-- **The sources across an AWc step** (round m332A; round m423B: AWc): a current-frame update
    keeping the root's BC view (`Env.rSource_of_write_m297A` at the root), no outer borrow below
    it. -/
theorem Env.PostWalkStepAWc_m419I.rSource_m332A {k : Nat} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hs : Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) : Env.RSource_m297A D Δ k Sel Γ Ω Ω' := by
  obtain ⟨i, x, root, out, hget, hi, hto, rfl⟩ := hs.rootData
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  refine Env.rSource_of_write_m297A (π := ⟨i, []⟩) (.base hl (.base rfl rfl))
    (.base hl (.base rfl rfl) rfl) (fun _ => by rw [hto]; exact BC.Subtype.refl' _) (.inr hto) hh ha
    fun S ℓ α₀ a τ_p_0 τ_p w _ hout _ _ => absurd hout ?_
  have hc := Env.curFrame_le_outOffset_m342 k (Ω.update i out)
  rw [Env.curFrame_bindings_length_update] at hc
  change ¬ Call.Env.outOffset (k + 1) (Ω.update i out) ≤ i
  omega

/-- **The sources across a RAISE-DR step** (round m391A): as AW, a current-frame update keeping
    the root's BC view (`Env.rSource_of_write_m297A` at the root), no outer borrow below it. -/
theorem Env.PostWalkStepRD_m385I.rSource_m391A {k : Nat} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (hs : Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω')
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors) :
    Env.RSource_m297A D Δ k Sel Γ Ω Ω' := by
  obtain ⟨i, x, root, out, hget, hi, hto, rfl⟩ := hs.rootData
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  refine Env.rSource_of_write_m297A (π := ⟨i, []⟩) (.base hl (.base rfl rfl))
    (.base hl (.base rfl rfl) rfl) (fun _ => by rw [hto]; exact BC.Subtype.refl' _) (.inr hto) hh ha
    fun S ℓ α₀ a τ_p_0 τ_p w _ hout _ _ => absurd hout ?_
  have hc := Env.curFrame_le_outOffset_m342 k (Ω.update i out)
  rw [Env.curFrame_bindings_length_update] at hc
  change ¬ Call.Env.outOffset (k + 1) (Ω.update i out) ≤ i
  omega

/-- **The sources across an FF-NORM step** (round m605B): as RAISE-DR, a current-frame update keeping
    the root's BC view (`Env.rSource_of_write_m297A` at the root), no outer borrow below it. -/
theorem Env.PostWalkStepFF_m605B.rSource_m605B {k : Nat} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hs : Env.PostWalkStepFF_m605B D Δ Γ Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) : Env.RSource_m297A D Δ k Sel Γ Ω Ω' := by
  obtain ⟨i, x, root, out, hget, hi, hto, rfl⟩ := hs.rootData
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  refine Env.rSource_of_write_m297A (π := ⟨i, []⟩) (.base hl (.base rfl rfl))
    (.base hl (.base rfl rfl) rfl) (fun _ => by rw [hto]; exact BC.Subtype.refl' _) (.inr hto) hh ha
    fun S ℓ α₀ a τ_p_0 τ_p w _ hout _ _ => absurd hout ?_
  have hc := Env.curFrame_le_outOffset_m342 k (Ω.update i out)
  rw [Env.curFrame_bindings_length_update] at hc
  change ¬ Call.Env.outOffset (k + 1) (Ω.update i out) ≤ i
  omega

/-- **The sources across an RC-W step** (round m620A): as FF-NORM, a current-frame update keeping
    the root's BC view (`Env.rSource_of_write_m297A` at the root), no outer borrow below it. -/
theorem Env.PostWalkStepRC_m620A.rSource_m620A {k : Nat} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hs : Env.PostWalkStepRC_m620A D Δ Γ Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) : Env.RSource_m297A D Δ k Sel Γ Ω Ω' := by
  obtain ⟨i, x, root, out, hget, hi, hto, rfl⟩ := hs.rootData
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  refine Env.rSource_of_write_m297A (π := ⟨i, []⟩) (.base hl (.base rfl rfl))
    (.base hl (.base rfl rfl) rfl) (fun _ => by rw [hto]; exact BC.Subtype.refl' _) (.inr hto) hh ha
    fun S ℓ α₀ a τ_p_0 τ_p w _ hout _ _ => absurd hout ?_
  have hc := Env.curFrame_le_outOffset_m342 k (Ω.update i out)
  rw [Env.curFrame_bindings_length_update] at hc
  change ¬ Call.Env.outOffset (k + 1) (Ω.update i out) ≤ i
  omega

/-- **The sources across a step of the post-phase walk** (round m297A, after m294A): W, gated DEAD-RIGHT-F,
    ARL-LIFT, AW (round m332A), the hidden lifetimes and anchor pairs kept (`Env.PostWalkStep.carry`). -/
theorem Env.PostWalkStep.rSource_m297A {k : Nat} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω) (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (hmu : Env.SelUnexposed_m297A D k Sel Ω)
    (hselDR : ∀ (i : Nat) (root : Value) (Q : PathElems) (α₀ a : Lifetime),
      Ω.curFrame.bindings.length ≤ i → BC.LftLe (Env.hctx Γ Ω) (some a) (some α₀) → Sel α₀ a →
      Env.WalkGate D Γ Tr Ω i root Q α₀ (some a) ∨ Env.DrMemberSel_m294A Γ Ω i α₀ (some a))
    (hs : Env.PostWalkStep D Δ Γ Tr Ω Ω') :
    Env.RSource_m297A D Δ k Sel Γ Ω Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨-, -, -, -, hh, ha, -⟩ := hs.carry hinv hfks
  rcases hs with hW | hDR | hAL | hAW | hRD | hFF | hRC
  · exact hW.rSource_m297A hmu hh ha
  · exact hDR.rSource_m297A (fun hr => hwf.toWellFormed.viewLe_m107B hr) hselDR hh ha
  · exact hAL.rSource_m297A hmu hh ha
  · exact hAW.rSource_m332A hh ha
  · exact hRD.rSource_m391A hh ha
  · exact hFF.rSource_m605B hh ha
  · exact hRC.rSource_m620A hh ha


/-- **The gated reach-tracked forms across a step of the post-phase walk** (round m297A): the
    hidden lifetimes and the anchor pairs kept (`Env.PostWalkStep.carry`), so the subjects; W and
    ARL-LIFT cross no unexposed subject; DEAD-RIGHT-F under the selection hypothesis `hselDR`. -/
theorem Env.RFormsG_m297A.postWalkStep_m297A {k : Nat} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop}
    {Ω Ω' : Env} {S H : Finset Lifetime} {Θ : LftCtx} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (hmu : Env.SelUnexposed_m297A D k (fun α₀ a => α₀ ∈ S ∨ a ∈ S) Ω)
    (hselDR : ∀ (i : Nat) (root : Value) (Q : PathElems) (α₀ a : Lifetime),
      Ω.curFrame.bindings.length ≤ i → BC.LftLe (Env.hctx Γ Ω) (some a) (some α₀) →
      (α₀ ∈ S ∨ a ∈ S) →
      Env.WalkGate D Γ Tr Ω i root Q α₀ (some a) ∨ Env.DrMemberSel_m294A Γ Ω i α₀ (some a))
    (hs : Env.PostWalkStep D Δ Γ Tr Ω Ω') (hΘ : BC.Ctx.Le (Env.hctx Γ Ω) Θ)
    (h : Env.RFormsG_m297A D Δ k S H Θ Ω) : Env.RFormsG_m297A D Δ k S H Θ Ω' :=
  h.ofSource (hs.rSource_m297A hinv hfks hmu hselDR) hΘ

/-- **The gated reach-tracked forms across phases 2–3 of an End** (the closing End of the metadata
    and the drop of the dead hidden lifetimes; round m297A). -/
theorem Env.RFormsG_m297A.endExit_m297A {k : Nat} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω_f Ω' : Env} {Ω'_r : BC.Env} {S H : Finset Lifetime}
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω')
    (hoff : Call.Env.outOffset (k + 1) Ω' = Call.Env.outOffset (k + 1) Ω_f)
    (hoff' : Call.Env.outOffset (k + 1) Ω'.dropDeadHidden = Call.Env.outOffset (k + 1) Ω')
    (h : Env.RFormsG_m297A D Δ k S H (Env.hctx (Γ.kill Alpha) Ω_f) Ω_f) :
    Env.RFormsG_m297A D Δ k S H (Env.hctx (Γ.endLifetimes Alpha) Ω'.dropDeadHidden)
      Ω'.dropDeadHidden := by
  have hnv : ∀ π, ¬ Ω'.VisiblePath π → ¬ Ω_f.VisiblePath π := fun π h h' =>
    h ((hend.visiblePath_iff π).mpr h')
  have hfold : ∀ π α₀, ¬ Ω'.InsideFoldedHidingChain π α₀ →
      ¬ Ω_f.InsideFoldedHidingChain π α₀ := by
    intro π α₀ h hc
    refine h ?_
    obtain ⟨η, hη, hi⟩ := hc.exists_hiding
    exact (hend.insideFoldedHiding hi).toChain (hη.imp id (hend.chain_subset_m209C α₀ η))
  /- phase 2 -/
  have h' : Env.RFormsG_m297A D Δ k S H (Env.hctx (Γ.endLifetimes Alpha) Ω') Ω' :=
    ⟨fun π ℓ α₀ a τ0 τp w' hr h1 h2 hS h3 => by
        obtain ⟨σ0, σp, w, hsrc, key⟩ := hinvf.killForm_endLifetimes_m209C hend hr
        exact key _ (h.1 π ℓ α₀ a σ0 σp w hsrc (hnv π h1) (by rw [← hoff]; exact h2) hS
          (hfold π α₀ h3)),
      fun π ℓ α₀ a τ0 τp w' hr h1 h2 hS => by
        obtain ⟨σ0, σp, w, hsrc, key⟩ := hinvf.killForm_endLifetimes_m209C hend hr
        exact key _ (h.2 π ℓ α₀ a σ0 σp w hsrc (hnv π h1) (by rw [← hoff]; exact h2) hS)⟩
  /- phase 3 -/
  refine ⟨fun ⟨p, Q⟩ ℓ α₀ a τ0 τp c hr h1 h2 hS h3 => ?_,
    fun ⟨p, Q⟩ ℓ α₀ a τ0 τp c hr h1 h2 hS => ?_⟩
  · obtain ⟨Q', c', hr', hcc, hnv', _, hfold'⟩ := Env.read_mutBorrow_dropDeadHidden_m209C hr
    have ht := h'.1 ⟨p, Q'⟩ ℓ α₀ a τ0 τp c' hr' (hnv' h1) (by rw [← hoff']; exact h2) hS
      (hfold' α₀ h3)
    rw [Env.hctx_dropDeadHidden]
    unfold HasType at ht ⊢
    rwa [hcc]
  · obtain ⟨Q', c', hr', hcc, hnv', _, _⟩ := Env.read_mutBorrow_dropDeadHidden_m209C hr
    have ht := h'.2 ⟨p, Q'⟩ ℓ α₀ a τ0 τp c' hr' (hnv' h1) (by rw [← hoff']; exact h2) hS
    rw [Env.hctx_dropDeadHidden]
    unfold HasType at ht ⊢
    rwa [hcc]

/-- **The gated reach-tracked forms along the post-phase walk** (round m297A), the unexposedness of
    the subjects and the DEAD-RIGHT-F selection asked at every walk state. -/
theorem Env.RFormsG_m297A.postWalk_m297A {k : Nat} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω_w : Env} {S H : Finset Lifetime}
    (hwalk : Relation.ReflTransGen (Env.PostWalkStep D Δ Γ Tr) Ω Ω_w)
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (hmu : ∀ X, Relation.ReflTransGen (Env.PostWalkStep D Δ Γ Tr) Ω X →
      Env.SelUnexposed_m297A D k (fun α₀ a => α₀ ∈ S ∨ a ∈ S) X)
    (hselDR : ∀ X, Relation.ReflTransGen (Env.PostWalkStep D Δ Γ Tr) Ω X →
      ∀ (i : Nat) (root : Value) (Q : PathElems) (α₀ a : Lifetime),
        X.curFrame.bindings.length ≤ i → BC.LftLe (Env.hctx Γ X) (some a) (some α₀) →
        (α₀ ∈ S ∨ a ∈ S) →
        Env.WalkGate D Γ Tr X i root Q α₀ (some a) ∨ Env.DrMemberSel_m294A Γ X i α₀ (some a))
    (h : Env.RFormsG_m297A D Δ k S H (Env.hctx Γ Ω) Ω) :
    Env.RFormsG_m297A D Δ k S H (Env.hctx Γ Ω) Ω_w := by
  induction hwalk with
  | refl => exact h
  | @tail X X' hpre hstep ih =>
      obtain ⟨-, hinv₁, hfks₁, -, hh₁, ha₁, -⟩ := Env.postWalk_carry hpre hinv hfks
      have hu₁ : X.upConstraints = Ω.upConstraints := by
        clear ih hstep hinv₁ hfks₁ hh₁ ha₁
        induction hpre with
        | refl => rfl
        | tail _ hs ihu =>
            refine Eq.trans ?_ ihu
            rcases hs with hW | hDR | hAL | hAW | hRD | hFF | hRC
            · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := hW
              rfl
            · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hDR.anchorM_m294A
              rfl
            · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := hAL
              rfl
            · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hAW.rootData; rfl
            · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hRD.rootData; rfl
            · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hFF.rootData; rfl
            · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hRC.rootData; rfl
      have hK : Env.hctx Γ X = Env.hctx Γ Ω :=
        Env.hctx_congr (fun x => by rw [hh₁]) (fun q => by rw [ha₁]) hu₁
      have hX := ih
      exact hX.postWalkStep_m297A hinv₁ hfks₁ (hmu X hpre) (hselDR X hpre) hstep
        (by rw [hK]; exact BC.Ctx.Le.refl _)

/-- **The DEAD-RIGHT-F selection of the reach-tracked subjects** (round m302A, R3): both
    `α₀ ∈ S` and `a ∈ S` (with `S ⊆ frz`) are selected by `Env.DrMemberSel_m294A`. -/
theorem Env.drMemberSel_of_frz_m302A {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {Ω : Env}
    {S : Finset Lifetime} (hS : S ⊆ Env.frz Γ Ω) (i : Nat) (root : Value) (Q : PathElems)
    (α₀ a : Lifetime) (hi : Ω.curFrame.bindings.length ≤ i)
    (h : α₀ ∈ S ∨ a ∈ S) :
    Env.WalkGate D Γ Tr Ω i root Q α₀ (some a) ∨ Env.DrMemberSel_m294A Γ Ω i α₀ (some a) := by
  rcases h with hα | haS
  · exact .inr ⟨hi, .inr (.inl ⟨List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω (hS hα)), hS hα⟩)⟩
  · exact .inr ⟨hi, .inr (.inr ⟨a, rfl,
      List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω (hS haS)), hS haS⟩)⟩

/-- **The gated reach-tracked forms along the post-phase walk, the DEAD-RIGHT-F point discharged**
    (round m302A, R3). -/
theorem Env.RFormsG_m297A.postWalkFrz_m302A {k : Nat} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω_w : Env} {S H : Finset Lifetime}
    (hwalk : Relation.ReflTransGen (Env.PostWalkStep D Δ Γ Tr) Ω Ω_w)
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (hmu : ∀ X, Relation.ReflTransGen (Env.PostWalkStep D Δ Γ Tr) Ω X →
      Env.SelUnexposed_m297A D k (fun α₀ a => α₀ ∈ S ∨ a ∈ S) X)
    (hS : S ⊆ Env.frz Γ Ω)
    (h : Env.RFormsG_m297A D Δ k S H (Env.hctx Γ Ω) Ω) :
    Env.RFormsG_m297A D Δ k S H (Env.hctx Γ Ω) Ω_w := by
  refine h.postWalk_m297A hwalk hinv hfks hmu (fun X hX => ?_)
  obtain ⟨-, -, -, -, -, haX, -⟩ := Env.postWalk_carry hX hinv hfks
  have hSX : S ⊆ Env.frz Γ X := hS.trans
    (Env.reach_mono_of_anchors subset_rfl fun p hp => by rwa [haX])
  exact fun i root Q α₀ a hi _ => Env.drMemberSel_of_frz_m302A hSX i root Q α₀ a hi

/- Round m342B: `Env.RFormsG_m297A.toS_m297A` (the gate removed at a state with the stored WF
   facts) moved to `Call/Frame/RGate342.lean` (it reads `RFormsEntry297.lean`, downstream of B8). -/

end BorrowCheck.LLBCA

end
