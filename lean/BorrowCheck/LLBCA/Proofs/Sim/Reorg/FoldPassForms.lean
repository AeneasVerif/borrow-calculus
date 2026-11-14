module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterFormsTouch
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDSame
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WrapWalkEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.InsideFolded

@[expose] public section

/-! # The outer forms of the fold pass's own outer steps (proof layer)

Round 53 (`reports/bc3-w1-r53.md`): the outer-forms slice (`Call.Env.OuterFormsCarry`) of the
`structWrap` and `norm` fields of `Env.FoldPassCrossOn` is derived from narrower facts.

* **structWrap** (`Env.WrapStepAtDepthF.outerForms_fp`): the ⊥-wrap at depth along any
  structural path is `Call.Env.OuterFormsCarry.outerWrapAt_oft`, given the crossing fact of the
  crossed dead hidden-`α₀` borrows (`Env.OuterWrapCrossH`, as the `wrap` field).
* **norm** (`Env.NormStepAtDepthF.outerForms_fp`): the NORM at depth is one write of the folded
  value `K` (BC view unchanged). Inside `K`, a subject off the normed borrow's path or below it is
  the source's, with the same content; a dead hidden-`α₀` ancestor of the normed borrow inside
  `K` is retyped by the crossing fact `Env.NormCrossH`; the normed borrow itself, when its view
  was a lifetime, is a new subject, whose form is `Env.NormNewForm`. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- Proof-only: **the crossing fact of a NORM at depth**: a dead hidden-`α₀` mutable borrow
    strictly above the normed borrow inside the folded value keeps the typing of its content. -/
def Env.NormCrossH (D : BC.DeclCtx) (Δ : TyVarCtx) (Ω Ω' : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root out u u' : Value) (Q W T S : PathElems) (nv : Value)
    (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₀ w' : Value),
    Ω.bindings[i]? = some (.named x, root) → Read root Q u → Write u W nv u' →
    Write root Q u' out → Ω' = Ω.update i out → W = T ++ S → S ≠ [] →
    Read u T (.mutBorrow ℓ α₀ none τ_p_0 τ_p w₀) →
    Write (.mutBorrow ℓ α₀ none τ_p_0 τ_p w₀) S nv (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') →
    α₀ ∈ Ω.hidden → ∀ G : LftCtx, HasType D Δ G ∅ w₀ τ_p → HasType D Δ G ∅ w' τ_p

/-- Proof-only: **the data of a NORM at depth** (the body of `Env.NormStepAtDepthF`, round 55): the
    step's own data, so that facts about the normed borrow can be stated over them. -/
def Env.NormStepAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat) (Ω Ω' : Env)
    (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w f' : Value) (act : Bool) : Prop :=
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].LoanSpineAlong act P ∧ (act = true → BC.LftDead (Env.hctx Γ Ω) α) ∧
    Read vs[k] P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
    Write vs[k] P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) f' ∧
    (Ω.curFrame.bindings.length ≤ i → ∀ P' S x, P = P' ++ S → Read vs[k] P' x →
      vs[k].ForgetFreeAlong P' → ∀ a ∈ x.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) ∧
    (.mutBorrow ℓ α₀ α τ_p_0 τ_p w : Value).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    Ω' = Ω.update i out

/-- Proof-only: **a NORM at depth whose normed borrow's initial lifetime is in the pass set `A`**
    (`reports/bc3-inv-normform.md` §1.1: the pass normalises its own subjects). -/
def Env.NormStepAtDepthFA (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (A : Lifetime → Prop)
    (i : Nat) (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w f' : Value) (act : Bool),
    A α₀ ∧ Env.NormStepAt D Δ Γ i Ω Ω' x root out Q T n αs θ₀ τs vs ηs ζ φ k hk P ℓ α₀ α τ_p_0
      τ_p w f' act

theorem Env.NormStepAtDepthFA.toF {Γ : BC.LftCtx} {A : Lifetime → Prop} {i : Nat} {Ω Ω' : Env}
    (h : Env.NormStepAtDepthFA D Δ Γ A i Ω Ω') : Env.NormStepAtDepthF D Δ Γ i Ω Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w, f',
    act, -, hs⟩ := h
  exact ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w, f',
    act, hs⟩

/-- Proof-only: **the form of the borrow a NORM at depth makes dead** (in an outer frame), over the
    step's own data, the normed borrow's initial lifetime in the pass set (`A α₀`), when it is not
    inside a folded value hiding its initial lifetime or a lifetime of its chain (round 55, route
    N1 of `reports/bc3-inv-normform.md`). -/
def Env.NormNewForm (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (A : Lifetime → Prop) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∀ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w f' : Value)
    (act : Bool), A α₀ →
    Env.NormStepAt D Δ Γ i Ω Ω' x root out Q T n αs θ₀ τs vs ηs ζ φ k hk P ℓ α₀ (some a) τ_p_0
      τ_p w f' act →
    Ω.curFrame.bindings.length ≤ i →
    ¬ Ω'.InsideFoldedHidingChain ⟨i, Q ++ .field k :: P⟩ α₀ → α₀ ∈ Ω.hidden →
    HasType D Δ (Env.hctx Γ.thaw Ω) ∅ w τ_p

/-- Proof-only (claim 4 of `reports/bc3-inv-normform.md`): a hidden lifetime of the pass set is
    protected. -/
def Env.NormProtA (Γ : LftCtx) (A : Lifetime → Prop) (Ω : Env) : Prop :=
  ∀ α₀, A α₀ → α₀ ∈ Ω.hidden → α₀ ∈ Env.prot Γ Ω

/-- Proof-only: **`Env.NormNewForm` at a live view** (round 55): the live-view part of route N1 —
    the one-sided re-check rows and the reflexive image pairs (`Env.NormNewFormLive.of_residue`,
    round 56) and the residue `Env.NormImageDeadClauseOuter` (a congruent, non-reflexive image of
    the normed borrow in an outer folded value: its dead clause; UNKNOWN, TRUE-expected). -/
def Env.NormNewFormLive (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (A : Lifetime → Prop)
    (i : Nat) (Ω Ω' : Env) : Prop :=
  ∀ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w f' : Value)
    (act : Bool), A α₀ →
    Env.NormStepAt D Δ Γ i Ω Ω' x root out Q T n αs θ₀ τs vs ηs ζ φ k hk P ℓ α₀ (some a) τ_p_0
      τ_p w f' act →
    Ω.curFrame.bindings.length ≤ i → ¬ BC.LftDead (Env.hctx Γ Ω) (some a) →
    ¬ Ω'.InsideFoldedHidingChain ⟨i, Q ++ .field k :: P⟩ α₀ → α₀ ∈ Ω.hidden →
    HasType D Δ (Env.hctx Γ.thaw Ω) ∅ w τ_p

/-- **The dead-view row of route N1** (`reports/bc3-inv-normform.md` §2.2): the normed borrow's view
    `a` is dead, so P2-K's gate holds (killing a dead `a` changes no live set; `a` is neither
    hidden nor frozen) and its kill-step at `a` is the full form. -/
theorem Env.NormNewForm.of_parts {Γ : LftCtx} {A : Lifetime → Prop} {i : Nat} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hp : Env.NormProtA Γ A Ω)
    (hl : Env.NormNewFormLive D Δ Γ A i Ω Ω') : Env.NormNewForm D Δ Γ A i Ω Ω' := by
  intro x root out Q T n αs θ₀ τs vs ηs ζ φ k hk P ℓ α₀ a τ_p_0 τ_p w f' act hA hs hcur hex hhid
  by_cases hda : BC.LftDead (Env.hctx Γ Ω) (some a)
  swap
  · exact hl x root out Q T n αs θ₀ τs vs ηs ζ φ k hk P ℓ α₀ a τ_p_0 τ_p w f' act hA hs hcur hda
      hex hhid
  obtain ⟨hget, -, hrK, -, -, -, -, hrc, -⟩ := hs
  have hfk : Env.FksViewKillProt D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.fksViewKillProt
  have hl' : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrW : Read (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P)
      (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :=
    Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrc⟩
  have hrE : EnvRead Ω ⟨i, Q ++ .field k :: P⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :=
    .base hl' (hrK.append hrW)
  have hnv : ¬ Ω.VisiblePath ⟨i, Q ++ .field k :: P⟩ := by
    rintro ⟨y, v, hb, hv⟩
    simp only at hb hv
    rw [hget, Option.some.injEq] at hb
    obtain ⟨-, rfl⟩ := Prod.mk.inj hb
    have hK := Value.visibleAlong_append_read hv hrK
    simp [Value.VisibleAlong] at hK
  have hlive : a ∉ (Env.hctx Γ Ω).live := by
    cases hda with
    | emptyDead hα_eq => cases hα_eq
    | dead hα_eq hn => cases hα_eq; exact hn
  have hah : a ∉ Ω.hidden := fun h => hlive ((Env.hctx_live_mem_iff Γ Ω a).2 (.inr h))
  have haΓ : a ∉ Γ.live := fun h => hlive ((Env.hctx_live_mem_iff Γ Ω a).2 (.inl h))
  have haf : a ∉ Γ.frozen := fun h => haΓ (Γ.frozenLive h)
  have hsub : Γ.live ⊆ (Γ.kill {a}).live := by
    intro y hy
    simp only [BC.LftCtx.kill, Finset.mem_filter]
    refine ⟨hy, ?_⟩
    rintro ⟨b, hb, hle⟩
    rw [Finset.mem_singleton] at hb
    subst hb
    cases BC.LftDead.leDead (.dead rfl haΓ) hle with
    | emptyDead hα_eq => cases hα_eq
    | dead hα_eq hn => cases hα_eq; exact hn hy
  have hk := hfk ⟨i, Q ++ .field k :: P⟩ ℓ α₀ a τ_p_0 τ_p w hrE hnv hcur
    (List.mem_toFinset.mpr hhid) (Env.prot_mono Ω hsub (hp α₀ hA hhid))
    (fun h => hah (List.mem_toFinset.mp h)) haf
  rw [BC.LftCtx.kill_eq_of_dead hda] at hk
  exact HasType.mono (Env.hctx_le_thaw Γ Ω) hk

/-- A folded value read in the source of a write is one of the target, with the same hidden list,
    when the written node and the replaced one read the same folded values below them. -/
theorem Read.adt_write_fp {u u' x y : Value} {W a : PathElems} (hw : Write u W x u')
    (hr : Read u W y)
    (hxy : ∀ (b : PathElems) (Tau : String) (n : Nat) (αs : Option AdtHeader)
      (τs : List BC.Ty) (υs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime)
      (φ : Bool), Read y b (.adt Tau n false αs τs υs ηs ζ φ) →
      ∃ (Tau' : String) (n' : Nat) (αs' : Option AdtHeader) (τs' : List BC.Ty)
        (υs' : List Value) (ζ' : Option Lifetime) (φ' : Bool),
        Read x b (.adt Tau' n' false αs' τs' υs' ηs ζ' φ'))
    {Tau : String} {n : Nat} {αs : Option AdtHeader} {τs : List BC.Ty} {υs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (ha : Read u a (.adt Tau n false αs τs υs ηs ζ φ)) :
    ∃ (Tau' : String) (n' : Nat) (αs' : Option AdtHeader) (τs' : List BC.Ty)
      (υs' : List Value) (ζ' : Option Lifetime) (φ' : Bool),
      Read u' a (.adt Tau' n' false αs' τs' υs' ηs ζ' φ') := by
  by_cases hWa : W <+: a
  · obtain ⟨b, rfl⟩ := hWa
    obtain ⟨y', hy', hb⟩ := Read.split ha
    obtain rfl := Read.det hy' hr
    obtain ⟨Tau', n', αs', τs', υs', ζ', φ', hx⟩ := hxy b Tau n αs τs υs ηs ζ φ hb
    exact ⟨Tau', n', αs', τs', υs', ζ', φ', hw.readback.append hx⟩
  · obtain ⟨n'', hr', hn⟩ := Write.read_not_below_tuD hw ha hWa
    rcases hn with rfl | ⟨Z, -, hZ, hwZ⟩
    · exact ⟨Tau, n, αs, τs, υs, ζ, φ, hr'⟩
    · obtain ⟨υs', rfl⟩ := Write.adt_fwd_tuD hwZ hZ
      exact ⟨Tau, n, αs, τs, υs', ζ, φ, hr'⟩

/-- A borrow and its view change read the same folded values below them. -/
theorem Value.mutBorrow_view_adt_fp {ℓ : LoanId} {α₀ : Lifetime} {α β : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (b : PathElems) (Tau : String) (n : Nat)
    (αs : Option AdtHeader) (τs : List BC.Ty) (υs : List Value) (ηs : List Lifetime)
    (ζ : Option Lifetime) (φ : Bool)
    (h : Read (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) b (.adt Tau n false αs τs υs ηs ζ φ)) :
    ∃ (Tau' : String) (n' : Nat) (αs' : Option AdtHeader) (τs' : List BC.Ty)
      (υs' : List Value) (ζ' : Option Lifetime) (φ' : Bool),
      Read (.mutBorrow ℓ α₀ β τ_p_0 τ_p w) b (.adt Tau' n' false αs' τs' υs' ηs ζ' φ') := by
  cases b with
  | nil => cases Read.det h (.base rfl rfl)
  | cons e b =>
      obtain ⟨c, hc, hcb⟩ := Read.cons_iff.mp h
      exact ⟨Tau, n, αs, τs, υs, ζ, φ, Read.cons_iff.mpr
        ⟨c, (Value.childAt_mutBorrow_view e).trans hc, hcb⟩⟩

/-- The folded values hiding a lifetime along a path are kept by a write whose new node reads the
    same folded values as the replaced one. -/
theorem Value.along_write_fp {u u' x y : Value} {W T : PathElems} (hw : Write u W x u')
    (hr : Read u W y)
    (hxy : ∀ (b : PathElems) (Tau : String) (n : Nat) (αs : Option AdtHeader)
      (τs : List BC.Ty) (υs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime)
      (φ : Bool), Read y b (.adt Tau n false αs τs υs ηs ζ φ) →
      ∃ (Tau' : String) (n' : Nat) (αs' : Option AdtHeader) (τs' : List BC.Ty)
        (υs' : List Value) (ζ' : Option Lifetime) (φ' : Bool),
        Read x b (.adt Tau' n' false αs' τs' υs' ηs ζ' φ')) :
    ∀ β, u.InsideFoldedHidingAlong T β → u'.InsideFoldedHidingAlong T β :=
  Env.along_of_corr_oft fun a e S _ _ _ _ _ _ _ _ hS ha => by
    obtain ⟨Tau', n', αs', τs', υs', ζ', φ', h'⟩ := Read.adt_write_fp hw hr hxy ha
    exact ⟨a, e, S, Tau', n', αs', τs', υs', ζ', φ', hS, h'⟩

/-- The folded values hiding a lifetime at a path of the environment are kept by a write in a
    binding whose new node reads the same folded values as the replaced one. -/
theorem Env.insideFoldedHiding_write_fp {Ω : Env} {i : Nat} {b : BC.Binder}
    {root out x y : Value} {V : PathElems} (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root V x out) (hr : Read root V y)
    (hxy : ∀ (c : PathElems) (Tau : String) (n : Nat) (αs : Option AdtHeader)
      (τs : List BC.Ty) (υs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime)
      (φ : Bool), Read y c (.adt Tau n false αs τs υs ηs ζ φ) →
      ∃ (Tau' : String) (n' : Nat) (αs' : Option AdtHeader) (τs' : List BC.Ty)
        (υs' : List Value) (ζ' : Option Lifetime) (φ' : Bool),
        Read x c (.adt Tau' n' false αs' τs' υs' ηs ζ' φ'))
    (q : Path) (β : Lifetime) (h : Ω.InsideFoldedHiding q β) :
    (Ω.update i out).InsideFoldedHiding q β := by
  obtain ⟨π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hq, hrf, hη⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  by_cases hi : π_f.pos = i
  · cases hrf with
    | @base r hlr hrr =>
        rw [hi, hl, Option.some.injEq] at hlr
        subst hlr
        obtain ⟨Tau', n', αs', τs', υs', ζ', φ', h'⟩ := Read.adt_write_fp hw hr hxy hrr
        exact ⟨π_f, e, S, Tau', n', αs', τs', υs', ηs, ζ', φ', hpos, hq,
          .base (by rw [hi]; exact Env.lookup_update_self hl) h', hη⟩
  · cases hrf with
    | @base r hlr hrr =>
        exact ⟨π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hq,
          .base (by rw [Env.lookup_update_ne (Ne.symm hi)]; exact hlr) hrr, hη⟩

/-- **The outer forms across a ⊥-wrap at depth along any structural path**
    (`Call.Env.OuterFormsCarry.outerWrapAt_oft`), given the crossing fact of the crossed dead
    hidden-`α₀` borrows. -/
theorem Env.WrapStepAtDepthF.outerForms_fp {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.WrapStepAtDepthF D Δ Γ Ω Ω') (hH : Env.OuterWrapCrossH D Δ Ω Ω')
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors) (L : Nat → Finset Lifetime)
    (Ξ : LftCtx) : Call.Env.OuterFormsCarry D Δ L Ξ Ω Ξ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, -,
    hrK, hw, -, -, hrc, hwP, -, -, -, -, -, -, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  exact Call.Env.OuterFormsCarry.outerWrapAt_oft hk (p := i) (Q := Q) (.base hl hrK)
    (.base hl hw rfl) hrc hwP hh ha
    (hH i x root out Q T n _ τs vs ηs ζ φ k hk P c f' τ_b hget hrK hw rfl hrc hwP)

/-- **The outer forms across a NORM at depth**, given the crossing fact of the dead hidden-`α₀`
    borrows above the normed one inside the folded value (`Env.NormCrossH`) and the form of the
    normed borrow (`Env.NormNewForm`). -/
theorem Env.NormStepAtDepthF.outerForms_fp {Γ : BC.LftCtx} {A : Lifetime → Prop} {i : Nat}
    {Ω Ω' : Env} (h : Env.NormStepAtDepthFA D Δ Γ A i Ω Ω') (hcross : Env.NormCrossH D Δ Ω Ω')
    (hnew : Env.NormNewForm D Δ Γ A i Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) (L : Nat → Finset Lifetime) :
    Call.Env.OuterFormsCarry D Δ L Γ Ω Γ Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
    f', act, hA, hstep⟩ := h
  have hstep' := hstep
  obtain ⟨hget, -, hrK, hwK, -, -, -, hrc, hwP, -, -, -, rfl⟩ := hstep'
  set K : Value := .adt T n false (some (αs, θ₀)) τs vs ηs ζ φ
  set K' : Value := .adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ
  set W : PathElems := .field k :: P
  set nv : Value := .mutBorrow ℓ α₀ none τ_p_0 τ_p w
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwW : Write K W nv K' := .fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP
  have hrW : Read K W (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    Read.cons_iff.mpr ⟨vs[k], by simp [K, Value.childAt, hk], hrc⟩
  have hrE : EnvRead Ω ⟨i, Q⟩ K := .base hl hrK
  have hwE : EnvWrite Ω ⟨i, Q⟩ K' (Ω.update i out) := .base hl hwK rfl
  have hwR : Write root (Q ++ W) nv out := Write.append hrK hwW hwK
  have hrR : Read root (Q ++ W) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := hrK.append hrW
  have hxy := Value.mutBorrow_view_adt_fp (ℓ := ℓ) (α₀ := α₀) (α := α) (β := none)
    (τ_p_0 := τ_p_0) (τ_p := τ_p) (w := w)
  have halong : ∀ T' β, K.InsideFoldedHidingAlong T' β → K'.InsideFoldedHidingAlong T' β :=
    fun T' => Value.along_write_fp hwW hrW hxy
  have hIFH : ∀ q β, Ω.InsideFoldedHiding q β → (Ω.update i out).InsideFoldedHiding q β :=
    Env.insideFoldedHiding_write_fp hget hwR hrR hxy
  have hch : ∀ β, Env.chain Ω β = Env.chain (Ω.update i out) β :=
    Env.chain_congr_perm (fun y => by rw [hh]) (fun q => by rw [ha])
  have hctx : Env.hctx Γ.thaw (Ω.update i out) = Env.hctx Γ.thaw Ω :=
    Env.hctx_congr (fun y => by rw [hh]) (fun q => by rw [ha])
  have hbc : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Γ.thaw Ω) Α K'.toBC K.toBC := fun Α => by
    have he : K'.toBC = K.toBC := Value.toBC_wrapFoldedField k _
    rw [he]
    exact BC.Subtype.refl' _
  have hreach : ∀ F, Ω.reach F ⊆ (Ω.update i out).reach F := fun F =>
    Env.reach_mono_of_anchors subset_rfl fun q hq => by rw [ha]; exact hq
  intro k' F _ hf
  rw [hctx]
  refine Env.OuterFormsF.write_ofc_core hrE hwE hbc ?_ (fun y => by rw [hh])
    (fun q => by rw [ha]) (BC.Ctx.Le.refl _) hf
  intro T' ℓ' β₀ p0 p w' hT
  rcases Write.read_cases hwW hT with ⟨hdj, hr₀⟩ | ⟨S, rfl, hS⟩ | ⟨S, hWT, hne, old, hold, hwo⟩
  · exact .inl ⟨T', w', hr₀, fun _ => BC.Subtype.refl' _, halong T'⟩
  · cases S with
    | nil =>
        have he : nv = .mutBorrow ℓ' β₀ none p0 p w' := Read.det (.base rfl rfl) hS
        simp only [nv, Value.mutBorrow.injEq, true_and] at he
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
        cases α with
        | none =>
            exact .inl ⟨W, w, hrW, fun _ => BC.Subtype.refl' _, by
              rw [List.append_nil]
              exact halong W⟩
        | some a =>
            refine .inr fun hd hex hhid => .inl ?_
            have hd₀ : 1 ≤ Ω.frameDepth i := by
              rw [hwE.frameDepth_oe2] at hd
              exact le_trans (Nat.le_add_left 1 k') hd
            exact hnew x root out Q T n αs θ₀ τs vs ηs ζ φ k hk P ℓ α₀ a τ_p_0 τ_p w f' act hA
              hstep (Env.outsideCurFrame_of_depth (π := ⟨i, []⟩) hd₀)
              (by rw [List.append_nil] at hex; exact hex) (by rwa [hh] at hhid)
    | cons e S' =>
        obtain ⟨c, hc, hcS⟩ := Read.cons_iff.mp hS
        refine .inl ⟨W ++ e :: S', w', hrW.append (Read.cons_iff.mpr
          ⟨c, (Value.childAt_mutBorrow_view e).trans hc, hcS⟩), fun _ => BC.Subtype.refl' _,
          halong _⟩
  · have hrold : Read old S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
      rw [hWT] at hrW
      obtain ⟨o, ho, hoS⟩ := Read.split hrW
      obtain rfl := Read.det ho hold
      exact hoS
    obtain ⟨w₀, rfl⟩ := Write.mutBorrow_fwd_tuD (Write.reverse_tuD hwo hrold) hne
    refine .inr fun hd hex hhid => ?_
    have hd₀ : k' + 1 ≤ Ω.frameDepth i := by rwa [hwE.frameDepth_oe2] at hd
    have hhid₀ : β₀ ∈ Ω.hidden := by rwa [hh] at hhid
    have hex₀ : ¬ Ω.InsideFoldedHidingChain ((⟨i, Q⟩ : Path) ++ T') β₀ := fun hi =>
      hex (Env.InsideFoldedHidingChain.transport (fun η hη => hch _ ▸ hη)
        (fun β => hIFH _ β) hi)
    refine (hf ((⟨i, Q⟩ : Path) ++ T') ℓ' β₀ p0 p w₀ hd₀ (hrE.append hold) hex₀ hhid₀).imp
      (fun ht => hcross i x root out K K' Q W T' S nv ℓ' β₀ p0 p w₀ w' hget hrK hwW hwK rfl
        hWT hne hold hwo hhid₀ _ ht)
      fun hz => Finset.union_subset_union subset_rfl (hreach F) hz

end BorrowCheck.LLBCA

end
