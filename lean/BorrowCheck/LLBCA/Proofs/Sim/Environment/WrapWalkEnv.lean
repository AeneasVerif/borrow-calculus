module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WrapWalk
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Spines
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedReloc
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.RetargetAcyclic
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.ViewUpdatePreserve
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinementViews
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnvLemmas
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Pin
public import BorrowCheck.BC.Proofs.ReplaceBot
public import BorrowCheck.LLBCA.Proofs.Typing.BotRegionPin

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # The eager ⊥-wrap walk at the environment level (proof layer, frame-generic)

One wrap (`Env.WrapStep`) replaces the `k`-th field of a folded ADT value held by a named binding,
in any frame, by `⊥(field) τ_b` (`Value.WellFormed.wrapFoldedField`). It is an LLBCα
`Reorg-Subtype` step: the bindings are retargeted (`RetargetedBindings.updateNamed`), the BC view
of the binding is kept (`Value.toBC_wrapFoldedField`), and the structural invariants are kept:
local well-formedness and validity (`RetargetedBindings.wellFormedAndLive_of_hidden_eq`), the
hidden lifetimes and anchor pairs, `BorrowDepAcyclic`. A walk is a finite sequence of wraps
(`Env.WrapWalk`), a composite `Reorg`. No `frozen_kill_steps` clause is involved. -/

variable {D : BC.DeclCtx}

/-- One wrap of a folded field under `⊥` at a named binding of `Ω` (any frame). The `⊥`-region
    premise (`hbot` of `Value.WellFormed.wrapFoldedField`) and the Subtype-Bot premises are read
    in `Env.hctx Γ Ω` with no enclosing shared loan. -/
def Env.WrapStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool)
    (k : Nat) (τ_b : BC.Ty) (hk : k < vs.length),
    Ω.bindings[i]? = some (.named x, .adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Compat D (.bot τ_b) (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) ∅ (.bot τ_b)
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    Forgettable D Δ (Env.hctx Γ Ω) ∅ false vs[k] ∧ CompatType D vs[k] τ_b ∧
    BC.Ty.WellFormed D Δ.toBC τ_b ∧
    Ω' = Ω.update i (.adt T n false (some (αs, θ₀)) τs (vs.set k (.bot (some vs[k]) τ_b)) ηs ζ φ)

/-! ### The other variants stay valid (`Env.VariantsValid`, round m637A)

A wrap only rewrites the fields of a folded ADT value, which are invisible: the sets of variants
at visible positions, and their other variants, are kept. -/

/-- A write at a nonempty path into a set of variants comes from a set of variants with the same
    type arguments and other variants. -/
theorem Write.variants_inv {old x W : Value} {S : PathElems} (hw : Write old S x W)
    (hS : S ≠ []) {T : String} {n : Nat} {τs : List BC.Ty} {vs : List Value}
    {V : List (Option (List BC.Ty))} (hW : W = .variants T n τs vs V) :
    ∃ vs₀, old = .variants T n τs vs₀ V := by
  cases hw with
  | base hP => exact absurd hP hS
  | fieldVariants hv _ _ hout _ =>
      subst hv
      rw [hW] at hout
      cases hout
      exact ⟨_, rfl⟩
  | _ => simp_all

/-- A folded ADT value has no visible set of variants. -/
theorem Value.VariantsValid.foldedAdt {Γ : BC.LftCtx} {T : String} {n : Nat}
    {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} :
    (Value.adt T n false hdr τs vs ηs ζ φ).VariantsValid Γ := by
  intro P T' n' τs' vs' V hvis hr
  cases P with
  | nil => cases hr.det (.base rfl rfl)
  | cons e P =>
      obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp hvis
      cases e with
      | _ => simp [Value.visibleChildAt] at hc

/-- A write keeps `VariantsValid` when the written value has it: a visible read of the result
    either is a visible read of the written value, or reads (at the same position, with the same
    visibility) a set of variants of the source with the same other variants. -/
theorem Value.VariantsValid.write {Γ : BC.LftCtx} {root new out : Value} {Q : PathElems}
    (hw : Write root Q new out) (h : root.VariantsValid Γ) (hn : new.VariantsValid Γ) :
    out.VariantsValid Γ := by
  intro P T n τs vs V hvis hrd
  rcases hw.read_cases hrd with ⟨hd, hr⟩ | ⟨S, rfl, hS⟩ | ⟨S, rfl, hS, old, hold, hwo⟩
  · refine h P T n τs vs V ((hw.visibleAlong_iff P fun e S he => ?_).mp hvis) hr
    exact hd.1 ⟨e :: S, he.symm⟩
  · exact hn S T n τs vs V (Value.visibleAlong_append_read hvis hw.readback) hS
  · obtain ⟨vs₀, rfl⟩ := hwo.variants_inv hS rfl
    refine h P T n τs vs₀ V ((hw.visibleAlong_iff P fun e S' he => ?_).mp hvis) hold
    have hlen := congrArg List.length he
    simp only [List.length_append, List.length_cons] at hlen
    omega

/-- Updating a named binding by a write of a value with `VariantsValid` keeps
    `Env.VariantsValid`. -/
theorem Env.VariantsValid.update_write {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {x : String}
    {root new out : Value} {Q : PathElems} (hvv : Env.VariantsValid Γ Ω)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hw : Write root Q new out)
    (hn : new.VariantsValid Γ) : Env.VariantsValid Γ (Ω.update i out) := by
  intro y v hv
  rcases Env.mem_bindings_update Ω i out _ hv with hv | ⟨hv, w, hmem, hl⟩
  · exact hvv y v hv
  · have hl' : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have hwr : w = root := Option.some.inj (hl.symm.trans hl')
    rw [hwr] at hmem
    simp only at hv
    rw [hv]
    exact Value.VariantsValid.write hw (hvv y root hmem) hn

/-- A root wrap keeps `Env.VariantsValid`. -/
theorem Env.WrapStep.variantsValid {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hvv : Env.VariantsValid Γ Ω) (h : Env.WrapStep D Δ Γ Ω Ω') : Env.VariantsValid Γ Ω' := by
  obtain ⟨i, x, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, τ_b, hk, hget, -, -, -, -, rfl⟩ := h
  exact hvv.update_write hget (.base rfl rfl) Value.VariantsValid.foldedAdt

/-- **One wrap is a `Reorg-Subtype` keeping the structural invariants.** -/
theorem Env.WrapStep.reorg {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (h : Env.WrapStep D Δ Γ Ω Ω') (hvv : Env.VariantsValid Γ Ω) :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨i, x, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, τ_b, hk, hget, hbot, hforg, hcomp, hτb,
    rfl⟩ := h
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∈ Ω.bindings :=
    List.mem_of_getElem? hget
  have hl : Ω.lookup i = some (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) := by
    simp [Env.lookup, hget]
  obtain ⟨hwfOut, hsub⟩ := Value.WellFormed.wrapFoldedField (Λ := Ω.loanSet)
    (hwf.bindingsWf _ hmem) hk hbot hforg hcomp hτb
  have halOut := Value.AllValidLifetimes.wrapFoldedField hk τ_b (hwf.allLive _ hmem)
  have hmutK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).MutBorrowLinked D Δ
      (Env.hctx Γ Ω) Ω := fun hr => hwf.mbToMlH (EnvRead.base (π := ⟨i, _⟩) hl hr)
  have hshrK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).SharedBorrowLinked D Δ
      (Env.hctx Γ Ω) Ω := fun hr => hwf.sbToSlH (EnvRead.base (π := ⟨i, _⟩) hl hr)
  have hmut : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k (.bot (some vs[k]) τ_b)) ηs ζ
      φ).MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω :=
    Value.MutBorrowLinked.wrapFoldedField hk τ_b hmutK
  have hshr : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k (.bot (some vs[k]) τ_b)) ηs ζ
      φ).SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω :=
    Value.SharedBorrowLinked.wrapFoldedField hk τ_b hshrK
  have hb := RetargetedBindings.updateNamed hwf hget rfl hsub halOut hwfOut hmut hshr
    (Value.ACKept.of_anchors
      (Value.anchors_setField hk (u := .bot (some vs[k]) τ_b) ⟨fun _ => trivial, id⟩))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  exact ⟨Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive (hvv.update_write hget (.base rfl rfl) Value.VariantsValid.foldedAdt)),
    hwf', hb.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed hacyc, hb, hb.hidden_eq,
    hb.anchors_eq⟩

/-- A wrap walk: a finite sequence of wraps. -/
def Env.WrapWalk (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) : Env → Env → Prop :=
  Relation.ReflTransGen (Env.WrapStep D Δ Γ)

/-- A root wrap walk keeps `Env.VariantsValid`. -/
theorem Env.WrapWalk.variantsValid {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hvv : Env.VariantsValid Γ Ω) (h : Env.WrapWalk D Δ Γ Ω Ω') : Env.VariantsValid Γ Ω' := by
  induction h with
  | refl => exact hvv
  | tail _ hstep ih => exact hstep.variantsValid ih

/-- **A wrap walk is a composite `Reorg` keeping the structural invariants**, the hidden
    lifetimes and the anchor pairs. -/
theorem Env.WrapWalk.reorg {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.WrapWalk D Δ Γ Ω Ω') :
    Env.WellFormedAndLive D Δ Γ Ω → Ω.BorrowDepAcyclic → Env.VariantsValid Γ Ω →
      Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
        Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  induction h with
  | refl => exact fun hwf hacyc _ => ⟨.refl, hwf, hacyc, rfl, rfl⟩
  | tail hw hstep ih =>
      intro hwf hacyc hvv
      obtain ⟨hr, hwf₁, hacyc₁, hh₁, ha₁⟩ := ih hwf hacyc hvv
      obtain ⟨hr₂, hwf₂, hacyc₂, -, hh₂, ha₂⟩ := hstep.reorg hwf₁ hacyc₁
        (Env.WrapWalk.variantsValid hvv hw)
      exact ⟨hr.trans hr₂, hwf₂, hacyc₂, hh₂.trans hh₁, ha₂.trans ha₁⟩

/-- A wrap keeps `closed_cycles`: the rewritten root is an LLBCα subtype of the old one
    (`Subtype.closedCycles`), the other roots are kept. -/
theorem Env.ClosedCycles.update_subtype {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {Ω : Env} {i : Nat} {root out : Value}
    (h : Ω.ClosedCycles) (hl : Ω.lookup i = some root) (hsub : Subtype D Δ Γ Α Λ root out) :
    (Ω.update i out).ClosedCycles := by
  refine Env.ClosedCycles.of_roots fun {j v} hj => ?_
  by_cases hij : i = j
  · subst hij
    rw [Env.lookup_update_self hl] at hj
    cases hj
    exact hsub.closedCycles (h.root hl)
  · rw [Env.lookup_update_ne hij] at hj
    exact h.root hj

/-- **One wrap below the root of a named binding** (any frame): the folded value `K` read at
    `Q` (along a writable path, `WriteRead`) has its `k`-th field wrapped under `⊥`. The premises
    are read at the enclosing-shared-loan set of `Q` (`Value.alphaAt`), as `WriteRead.subtype_write`
    lifts the subtyping: `K`'s local well-formedness there, the `⊥`-region premise `hbot`, and the
    Subtype-Bot premises. -/
def Env.WrapStepAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (τ_b : BC.Ty)
    (hk : k < vs.length),
    Ω.bindings[i]? = some (.named x, root) ∧
    WriteRead root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k (.bot (some vs[k]) τ_b)) ηs ζ φ)
      out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Compat D (.bot τ_b) (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          (.bot τ_b) (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    Forgettable D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) false vs[k] ∧
    CompatType D vs[k] τ_b ∧ BC.Ty.WellFormed D Δ.toBC τ_b ∧
    Ω' = Ω.update i out

/-- A nested wrap keeps `Env.VariantsValid`. -/
theorem Env.WrapStepAt.variantsValid {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hvv : Env.VariantsValid Γ Ω) (h : Env.WrapStepAt D Δ Γ Ω Ω') : Env.VariantsValid Γ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, τ_b, hk, hget, -, hw, -, -, -,
    -, -, rfl⟩ := h
  exact hvv.update_write hget hw Value.VariantsValid.foldedAdt

/-- **One nested wrap is a `Reorg-Subtype` keeping the structural invariants and the BC view.** -/
theorem Env.WrapStepAt.reorg {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles)
    (h : Env.WrapStepAt D Δ Γ Ω Ω') (hvv : Env.VariantsValid Γ Ω) :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, τ_b, hk, hget, hr, hw, hwfK,
    hbot, hforg, hcomp, hτb, rfl⟩ := h
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  obtain ⟨hwfNew, hsubK⟩ := Value.WellFormed.wrapFoldedField (Λ := Ω.loanSet) hwfK hk hbot hforg
    hcomp hτb
  have halRoot : root.AllValidLifetimes (Env.hctx Γ Ω) := hwf.allLive_read_hctx hrootRead
  have halNew := Value.AllValidLifetimes.wrapFoldedField hk τ_b (halRoot.read hr.toRead)
  have hHL : root.HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hto : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k (.bot (some vs[k]) τ_b)) ηs ζ
      φ).toBC = (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).toBC :=
    Value.toBC_wrapFoldedField k _
  have hs : Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet root out :=
    hr.subtype_write hD halNew hw hwfRoot hrootRead.loanSet_subset hsubK
      (fun _ _ _ _ _ _ _ hf => Forgettable.wrapFoldedField hk τ_b hf)
      (fun _ _ => by rw [hto]; exact .reflOld rfl) halRoot hHL
  have hwfOut := hw.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs) hwfNew
  have halOut := halRoot.write hw halNew
  have hmbK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).MutBorrowLinked D Δ
      (Env.hctx Γ Ω) Ω := hwf.mutBorrowLinked_hctx_of_envRead (EnvRead.base (π := ⟨i, Q⟩) hl
        hr.toRead)
  have hsbK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).SharedBorrowLinked D Δ
      (Env.hctx Γ Ω) Ω := hwf.sharedBorrowLinked_hctx_of_envRead (EnvRead.base (π := ⟨i, Q⟩) hl
        hr.toRead)
  have hmbOut : out.MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω :=
    hw.mutBorrowLinked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
      (Value.MutBorrowLinked.wrapFoldedField hk τ_b hmbK)
  have hsbOut : out.SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω :=
    hw.sharedBorrowLinked (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
      (Value.SharedBorrowLinked.wrapFoldedField hk τ_b hsbK)
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs halOut hwfOut hmbOut hsbOut
    (Value.ACKept.of_anchors (hw.anchors_of_anchors hr.toRead
      (Value.anchors_setField hk (u := .bot (some vs[k]) τ_b) ⟨fun _ => trivial, id⟩)))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  exact ⟨Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive (hvv.update_write hget hw Value.VariantsValid.foldedAdt)),
    hwf', hb.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed hacyc,
    hcc.update_subtype hl hs, Env.toBC_update_of_toBC hl (hw.toBC_congr hr.toRead hto),
    hb, hb.hidden_eq, hb.anchors_eq⟩

/-- A nested wrap walk: a finite sequence of nested wraps. -/
def Env.WrapWalkAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) : Env → Env → Prop :=
  Relation.ReflTransGen (Env.WrapStepAt D Δ Γ)

/-- A nested wrap walk keeps `Env.VariantsValid`. -/
theorem Env.WrapWalkAt.variantsValid {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hvv : Env.VariantsValid Γ Ω) (h : Env.WrapWalkAt D Δ Γ Ω Ω') : Env.VariantsValid Γ Ω' := by
  induction h with
  | refl => exact hvv
  | tail _ hstep ih => exact hstep.variantsValid ih

/-- **A nested wrap walk is a composite `Reorg`** keeping the structural invariants (local
    well-formedness and validity, `BorrowDepAcyclic`, `closed_cycles`), the BC view, the hidden
    lifetimes and the anchor pairs. -/
theorem Env.WrapWalkAt.reorg {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.WrapWalkAt D Δ Γ Ω Ω') :
    Env.WellFormedAndLive D Δ Γ Ω → Ω.BorrowDepAcyclic → Ω.ClosedCycles →
      Env.VariantsValid Γ Ω →
      Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
        Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  induction h with
  | refl => exact fun hwf hacyc hcc _ => ⟨.refl, hwf, hacyc, hcc, rfl, rfl, rfl⟩
  | tail hw hstep ih =>
      intro hwf hacyc hcc hvv
      obtain ⟨hr, hwf₁, hacyc₁, hcc₁, ht₁, hh₁, ha₁⟩ := ih hwf hacyc hcc hvv
      obtain ⟨hr₂, hwf₂, hacyc₂, hcc₂, ht₂, -, hh₂, ha₂⟩ := hstep.reorg hwf₁ hacyc₁ hcc₁
        (Env.WrapWalkAt.variantsValid hvv hw)
      exact ⟨hr.trans hr₂, hwf₂, hacyc₂, hcc₂, ht₂.trans ht₁, hh₂.trans hh₁, ha₂.trans ha₁⟩

/-- A root wrap keeps `closed_cycles` and the BC view. -/
theorem Env.WrapStep.closedCycles_toBC {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hcc : Ω.ClosedCycles) (h : Env.WrapStep D Δ Γ Ω Ω') :
    Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC := by
  obtain ⟨i, x, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, τ_b, hk, hget, hbot, hforg, hcomp, hτb,
    rfl⟩ := h
  have hl : Ω.lookup i = some (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) := by
    simp [Env.lookup, hget]
  obtain ⟨-, hsub⟩ := Value.WellFormed.wrapFoldedField (Λ := Ω.loanSet)
    (hwf.bindingsWf _ (List.mem_of_getElem? hget)) hk hbot hforg hcomp hτb
  exact ⟨hcc.update_subtype hl hsub, Env.toBC_update_of_toBC hl (Value.toBC_wrapFoldedField k _)⟩

/-! ### Depth wraps: the mechanical part (v17.1 G-16)

A wrap at depth `P` inside a field crosses boxes, tuples and mutable borrows. The LLBCα
subtyping lifts through these with no BC side condition (Subtype-Box, Subtype-Tuple,
Subtype-MutableBorrow with the same promise); the remaining obligation, the field typing of the
folded container, is BC's `replace_botAt` (Round 47). -/

/-- The enclosing-shared-loan index at the end of a box/tuple/borrow path (filtered at each
    mutable borrow, as in Subtype-MutableBorrow). -/
noncomputable def Value.alphaBB (Γ : BC.LftCtx) : BC.LftSet → Value → PathElems → BC.LftSet
  | Α, .box v, .deref :: P => Value.alphaBB Γ Α v P
  | Α, .mutBorrow _ α₀ _ _ _ v, .deref :: P => Value.alphaBB Γ (BC.LftSet.filterLe Γ (some α₀) Α) v P
  | Α, .tuple vs, .field i :: P =>
      match vs[i]? with
      | some v => Value.alphaBB Γ Α v P
      | none => Α
  | Α, _, _ => Α

/-- **LLBCα subtyping through a box/tuple/borrow write**, with no BC side condition. -/
theorem Subtype.write_boxBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    ∀ (P : PathElems) {source old new target : Value} {Α : BC.LftSet} {Λ : Finset LoanId},
      source.BoxBorrowAlong P → Read source P old → Write source P new target →
      source.loanSet ⊆ Λ →
      (∀ Λ', Λ ⊆ Λ' → Subtype D Δ Γ (Value.alphaBB Γ Α source P) Λ' old new) →
      Subtype D Δ Γ Α Λ source target
  | [], source, old, new, target, Α, Λ, _, hr, hw, _, hleaf => by
      obtain rfl : old = source := hr.det (.base rfl rfl)
      cases hw with
      | base hp ho => subst ho; simpa [Value.alphaBB] using hleaf Λ subset_rfl
      | _ => simp_all
  | e :: P, source, old, new, target, Α, Λ, hP, hr, hw, hΛ, hleaf => by
      cases source with
      | box v =>
          cases e <;> simp only [Value.BoxBorrowAlong] at hP
          cases hw with
          | derefBox hv hp ho hin =>
              cases hv; cases hp; subst ho
              obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
              simp only [Value.childAt, Option.some.injEq] at hc; subst hc
              exact .box rfl rfl (Subtype.write_boxBorrow P hP hrc hin
                ((Read.loanSet_subset (P := [.deref]) (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ)
                (by simpa [Value.alphaBB] using hleaf))
          | _ => simp_all
      | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
          cases e <;> simp only [Value.BoxBorrowAlong] at hP
          cases hw with
          | derefMutBorrow hv hp ho hin =>
              cases hv; cases hp; subst ho
              obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
              simp only [Value.childAt, Option.some.injEq] at hc; subst hc
              exact .mutBorrow rfl rfl (BC.LftLe.reflOld rfl) (.reflOld rfl)
                (Subtype.write_boxBorrow P hP hrc hin
                  (((Read.loanSet_subset (P := [.deref])
                    (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ).trans
                      (Finset.subset_insert _ _))
                  (fun Λ' h => by
                    simpa [Value.alphaBB] using hleaf Λ' ((Finset.subset_insert _ _).trans h)))
          | _ => simp_all
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨v, hv, hPv⟩ := hP
              cases hw with
              | fieldTuple hvs hget hp ho hin =>
                  cases hvs; cases hp; subst ho
                  rw [hv] at hget; cases hget
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hv, Option.some.injEq] at hc; subst hc
                  have hrv : Read (.tuple vs) [.field i] v :=
                    Read.cons_iff.mpr ⟨v, by simp [Value.childAt, hv], .base rfl rfl⟩
                  have hsub := Subtype.write_boxBorrow P (Α := Α) (Λ := Λ) hPv hrc hin
                    ((Read.loanSet_subset hrv).trans hΛ)
                    (by simpa [Value.alphaBB, hv] using hleaf)
                  exact .tuple rfl rfl (by simp)
                    (fun j hj => subtype_set_fields hv hΛ hsub j hj)
              | _ => simp_all
          | _ => simp [Value.BoxBorrowAlong] at hP
      | _ => cases e <;> simp [Value.BoxBorrowAlong] at hP

/-- **Layout compatibility through a box/tuple/borrow write**: a write of a node compatible with
    the old one keeps the BC layout. For a depth wrap (`new = ⊥(some c) τ_b`, `compat(c, τ_b)`)
    every crossed mutable borrow keeps `CompatType` with its promise (its local well-formedness
    asks no subtyping of its content). -/
theorem Compat.write_boxBorrow {D : BC.DeclCtx} :
    ∀ (P : PathElems) {source old new target : Value},
      source.BoxBorrowAlong P → Read source P old → Write source P new target →
      BC.Compat D new.toBC old.toBC → BC.Compat D target.toBC source.toBC
  | [], source, old, new, target, _, hr, hw, hc => by
      obtain rfl : old = source := hr.det (.base rfl rfl)
      cases hw with
      | base hp ho => subst ho; exact hc
      | _ => simp_all
  | e :: P, source, old, new, target, hP, hr, hw, hc => by
      cases source with
      | box v =>
          cases e <;> simp only [Value.BoxBorrowAlong] at hP
          cases hw with
          | derefBox hv hp ho hin =>
              cases hv; cases hp; subst ho
              obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
              simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
              simp only [Value.toBC]
              exact .box rfl rfl (Compat.write_boxBorrow P hP hrc hin hc)
          | _ => simp_all
      | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
          cases e <;> simp only [Value.BoxBorrowAlong] at hP
          cases hw with
          | derefMutBorrow hv hp ho hin =>
              cases hv; cases hp; subst ho
              obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
              simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
              simp only [Value.toBC]
              exact .mutBorrow rfl rfl (.reflOld rfl) (Compat.write_boxBorrow P hP hrc hin hc)
          | _ => simp_all
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨v, hv, hPv⟩ := hP
              cases hw with
              | fieldTuple hvs hget hp ho hin =>
                  cases hvs; cases hp; subst ho
                  rw [hv] at hget; cases hget
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hv, Option.some.injEq] at hcc; subst hcc
                  have ih := Compat.write_boxBorrow P hPv hrc hin hc
                  have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hv).1
                  simp only [Value.toBC]
                  refine .tuple rfl rfl (by simp) fun j hj => ?_
                  by_cases hji : j = i
                  · subst hji
                    simp only [List.getElem_map, List.getElem_set_self]
                    have : vs[j] = v := (List.getElem?_eq_some_iff.mp hv).2
                    rw [this]; exact ih
                  · simp only [List.getElem_map, List.getElem_set_ne (Ne.symm hji)]
                    exact .reflOld rfl
              | _ => simp_all
          | _ => simp [Value.BoxBorrowAlong] at hP
      | _ => cases e <;> simp [Value.BoxBorrowAlong] at hP

/-- The leaf of a depth wrap is compatible with the wrapped node. -/
theorem Compat.bot_wrap {D : BC.DeclCtx} {c : Value} {τ_b : BC.Ty}
    (hc : CompatType D c τ_b) : BC.Compat D (Value.bot (some c) τ_b).toBC c.toBC := by
  simp only [Value.toBC]
  exact .bot rfl (.symm hc)

/-- The leaf of a depth wrap is an LLBCα subtyping (Subtype-Bot), at every loan set. -/
theorem Subtype.bot_wrap {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {c : Value} {τ_b : BC.Ty} (hf : Forgettable D Δ Γ Α false c) (hc : CompatType D c τ_b)
    (Λ : Finset LoanId) : Subtype D Δ Γ Α Λ c (.bot (some c) τ_b) :=
  .bot rfl rfl (.refl rfl) hf hc

/-- The BC value path of a box/tuple/borrow path (`deref` and `field` are kept). -/
def PathElems.toBCBB : PathElems → BC.PathElems
  | [] => []
  | .field i :: P => .field i :: PathElems.toBCBB P
  | _ :: P => .deref :: PathElems.toBCBB P

theorem PathElems.toBCBB_eq_toBCS : ∀ (P : PathElems), PathElems.toBCBB P = PathElems.toBCS P
  | [] => rfl
  | .field i :: P => by simp only [PathElems.toBCBB, PathElems.toBCS, PathElems.toBCBB_eq_toBCS P]
  | .deref :: P | .var :: P | .bot :: P | .loan :: P | .cycle :: P | .ifThenElse :: P => by
      simp only [PathElems.toBCBB, PathElems.toBCS, PathElems.toBCBB_eq_toBCS P]

/-- **A box/tuple/borrow write is a structural replacement of the BC view** (the input of
    `BC.Subtype.replace_botAt`). -/
theorem Write.toBC_replaceAt :
    ∀ (P : PathElems) {source old new target : Value},
      source.BoxBorrowAlong P → Read source P old → Write source P new target →
      BC.Ty.ReplaceAt source.toBC (PathElems.toBCBB P) old.toBC new.toBC target.toBC
  | [], source, old, new, target, _, hr, hw => by
      obtain rfl : old = source := hr.det (.base rfl rfl)
      cases hw with
      | base hp ho => subst ho; exact .nil
      | _ => simp_all
  | e :: P, source, old, new, target, hP, hr, hw => by
      cases source with
      | box v =>
          cases e <;> simp only [Value.BoxBorrowAlong] at hP
          cases hw with
          | derefBox hv hp ho hin =>
              cases hv; cases hp; subst ho
              obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
              simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
              simp only [Value.toBC, PathElems.toBCBB]
              exact .box (Write.toBC_replaceAt P hP hrc hin)
          | _ => simp_all
      | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
          cases e <;> simp only [Value.BoxBorrowAlong] at hP
          cases hw with
          | derefMutBorrow hv hp ho hin =>
              cases hv; cases hp; subst ho
              obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
              simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
              simp only [Value.toBC, PathElems.toBCBB]
              exact .mutBorrow (Write.toBC_replaceAt P hP hrc hin)
          | _ => simp_all
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨v, hv, hPv⟩ := hP
              cases hw with
              | fieldTuple hvs hget hp ho hin =>
                  cases hvs; cases hp; subst ho
                  rw [hv] at hget; cases hget
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hv, Option.some.injEq] at hcc; subst hcc
                  simp only [Value.toBC, PathElems.toBCBB, List.map_set]
                  exact .tuple (by simp [hv]) (Write.toBC_replaceAt P hPv hrc hin)
              | _ => simp_all
          | _ => simp [Value.BoxBorrowAlong] at hP
      | _ => cases e <;> simp [Value.BoxBorrowAlong] at hP

private theorem vwf_getElem {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} :
    ∀ {vs : List Value}, Values.WellFormed D Δ Γ Α vs ad →
      ∀ k (hk : k < vs.length), vs[k].WellFormed D Δ Γ Α ad
  | [], _, k, hk => by simp at hk
  | _ :: _, h, 0, _ => h.1
  | _ :: _, h, k + 1, hk => vwf_getElem h.2 k (by simpa using hk)

private theorem vwf_set {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {w : Value} (hw : w.WellFormed D Δ Γ Α ad) :
    ∀ {vs : List Value}, Values.WellFormed D Δ Γ Α vs ad → ∀ k,
      Values.WellFormed D Δ Γ Α (vs.set k w) ad
  | [], _, _ => by simp [Values.WellFormed]
  | _ :: _, h, 0 => ⟨hw, h.2⟩
  | _ :: _, h, k + 1 => ⟨h.1, vwf_set hw h.2 k⟩

/-- **A folded field replaced by a subtype of it** keeps local well-formedness given the field
    typing of the new field (Subtype-Adt folded→folded, the other fields Refl). -/
theorem Value.WellFormed.replaceFoldedField {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {ad : Bool} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} {f' : Value}
    (hwf : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ Γ Α ad)
    (hk : k < vs.length)
    (hfty : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Compat D f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
        BC.Subtype D Δ.toBC (Γ.killOpt ζ) Α f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hwff : f'.WellFormed D Δ Γ Α ad) (hsub : ∀ Λ', Λ ⊆ Λ' → Subtype D Δ Γ Α Λ' vs[k] f') :
    (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).WellFormed D Δ Γ Α ad ∧
      Subtype D Δ Γ Α Λ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
        (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) := by
  obtain ⟨T_d, hT, hcons, hhdr, hτs, hn, hc1, hc2, hlen, hcompat, hty, hvs, hτwf⟩ := hwf
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hcompat hty
  have hfold := hc2 rfl
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
  obtain ⟨hbc, hbs⟩ := hfty T_d hT hk'
  have hnew : ∀ j (hj : j < (vs.set k f').length)
      (hj' : j < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
      CompatType D (vs.set k f')[j] (T_d.fieldTypesExists n αs τs (ηs.map some))[j] ∧
      HasType D Δ (Γ.killOpt ζ) Α (vs.set k f')[j] (T_d.fieldTypesExists n αs τs (ηs.map some))[j] := by
    intro j hj hj'
    by_cases hjk : j = k
    · subst hjk
      simp only [List.getElem_set_self]
      exact ⟨hbc, hbs⟩
    · simp only [List.getElem_set_ne (Ne.symm hjk)]
      have hj₀ : j < vs.length := by simpa using hj
      exact ⟨hcompat j hj₀ hj', hty trivial j hj₀ hj'⟩
  refine ⟨⟨T_d, hT, hcons, hhdr, hτs, hn, hc1, hc2, ?_, ?_, ?_, vwf_set hwff hvs k, hτwf⟩, ?_⟩
  · simpa using hlen
  · simpa using fun j hj hj' => (hnew j hj hj').1
  · simpa using fun j hj hj' => (hnew j hj hj').2
  · refine .adt rfl rfl (by simp) (by simp) rfl (fun j _ => BC.Compat.reflOld rfl)
      (fun _ _ _ _ h h' => ?_) (fun _ => ⟨rfl, rfl⟩) (by simp) (by simp) (fun h => absurd rfl h)
      (by simp) (fun j hj => ?_)
      (fun _ => ⟨T_d, αs, θ₀, rfl, by simp, hT, (hhdr αs θ₀ rfl).1, hn, hfold.1,
        fieldsσ_of_fieldTypesExists fun τf hτf j hj hj' => by
          subst hτf; exact (hnew j hj hj').2⟩)
    · cases h; cases h'
      exact ⟨rfl, .reflOld rfl⟩
    · by_cases hjk : j = k
      · subst hjk
        simp only [List.getElem_set_self]
        exact hsub _ (Finset.subset_union_left.trans Finset.subset_union_left)
      · rw [List.getElem_set_ne (Ne.symm hjk)]
        exact .refl rfl

theorem Value.alphaBB_eq_alphaAt {Γ : BC.LftCtx} :
    ∀ (P : PathElems) {v : Value} {Α : BC.LftSet}, v.BoxBorrowAlong P →
      Value.alphaBB Γ Α v P = Value.alphaAt Γ Α v P
  | [], v, Α, _ => by cases v <;> simp [Value.alphaBB, Value.alphaAt]
  | e :: P, v, Α, h => by
      cases v with
      | box w =>
          cases e <;> simp only [Value.BoxBorrowAlong] at h
          simpa [Value.alphaBB, Value.alphaAt] using Value.alphaBB_eq_alphaAt P h
      | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
          cases e <;> simp only [Value.BoxBorrowAlong] at h
          simpa [Value.alphaBB, Value.alphaAt] using Value.alphaBB_eq_alphaAt P h
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨w, hw, hP⟩ := h
              simpa [Value.alphaBB, Value.alphaAt, hw] using Value.alphaBB_eq_alphaAt P hP
          | _ => simp [Value.BoxBorrowAlong] at h
      | _ => cases e <;> simp [Value.BoxBorrowAlong] at h

/-- The field facts of a folded value's local well-formedness, for any declaration of its type. -/
theorem Value.WellFormed.foldedField {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (hwf : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ Γ Α ad)
    (hk : k < vs.length) :
    vs[k].WellFormed D Δ Γ Α ad ∧ ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        CompatType D vs[k] (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
        HasType D Δ (Γ.killOpt ζ) Α vs[k] (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
  obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, hcompat, hty, hvs, -⟩ := hwf
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hcompat hty
  refine ⟨vwf_getElem hvs k hk, fun T_d' hT' hk' => ?_⟩
  obtain rfl := hT.unique hT'
  exact ⟨hcompat k hk hk', hty trivial k hk hk'⟩


private theorem vav_getElem {Γ : BC.LftCtx} :
    ∀ {vs : List Value}, Values.AllValidLifetimes Γ vs →
      ∀ k (hk : k < vs.length), vs[k].AllValidLifetimes Γ
  | [], _, k, hk => by simp at hk
  | _ :: _, h, 0, _ => h.1
  | _ :: _, h, k + 1, hk => vav_getElem h.2 k (by simpa using hk)

private theorem vav_set {Γ : BC.LftCtx} {w : Value} (hw : w.AllValidLifetimes Γ) :
    ∀ {vs : List Value}, Values.AllValidLifetimes Γ vs → ∀ k,
      Values.AllValidLifetimes Γ (vs.set k w)
  | [], _, _ => by simp [Values.AllValidLifetimes]
  | _ :: _, h, 0 => ⟨hw, h.2⟩
  | _ :: _, h, k + 1 => ⟨h.1, vav_set hw h.2 k⟩

/-- A node read in a folded value with a replaced field, other than the value itself, is read in
    the original value or in the new field. -/
theorem Read.of_replaceFoldedField {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) {f' : Value}
    {Q : PathElems} {x : Value}
    (h : Read (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) Q x)
    (hxa : ∀ T' n' c' a' τs' vs' ηs' ζ' φ', x ≠ .adt T' n' c' a' τs' vs' ηs' ζ' φ') :
    (∃ Q', Read (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) Q' x) ∨ ∃ R, Read f' R x := by
  cases Q with
  | nil => exact absurd (h.det (.base rfl rfl)) (hxa _ _ _ _ _ _ _ _ _)
  | cons e P =>
      obtain ⟨c, hc, hP⟩ := Read.cons_iff.mp h
      cases e with
      | field j =>
          simp only [Value.childAt] at hc
          by_cases hjk : j = k
          · subst hjk
            rw [List.getElem?_set_self hk] at hc
            cases hc
            exact .inr ⟨P, hP⟩
          · rw [List.getElem?_set_ne (Ne.symm hjk)] at hc
            exact .inl ⟨.field j :: P, Read.cons_iff.mpr ⟨c, by simpa [Value.childAt] using hc, hP⟩⟩
      | _ => simp [Value.childAt] at hc

/-- A wrapped node `⊥(some c)` has the borrows of `c`. -/
theorem Read.of_botSome {c x : Value} {τ_b : BC.Ty} {Q : PathElems}
    (h : Read (.bot (some c) τ_b) Q x) (hxb : ∀ o τ, x ≠ .bot o τ) : ∃ R, Read c R x := by
  cases Q with
  | nil => exact absurd (h.det (.base rfl rfl)) (hxb _ _)
  | cons e P =>
      obtain ⟨c', hc, hP⟩ := Read.cons_iff.mp h
      cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at hc
      subst hc
      exact ⟨P, hP⟩

/-- **One wrap at depth** (v17.1 G-16; v17.2 §R2.3): the folded value `K` is read at `Q` from a
    named binding root along boxes, tuples and mutable borrows; inside its field `k` the node `c`
    at the box/tuple/borrow path `P` is wrapped under `⊥ τ_b`. The `⊥`-region premise: the
    declared field type has `⊥ A` exactly at `P` (`BC.Ty.StructAt`), with
    `Compat A (⊥ τ_b)`; the legality of the field typing is `BC.Subtype.replace_botAt`. -/
def Env.WrapStepAtDepth (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (c : Value) (τ_b A : BC.Ty) (f' : Value),
    Ω.bindings[i]? = some (.named x, root) ∧
    root.BoxBorrowAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].BoxBorrowAlong P ∧ Read vs[k] P c ∧ Write vs[k] P (.bot (some c) τ_b) f' ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCBB P)
          (.bot A) ∧
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC) ∧
    BC.Compat D A (.bot τ_b) ∧
    c.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) false c ∧
    CompatType D c τ_b ∧ BC.Ty.WellFormed D Δ.toBC τ_b ∧
    Ω' = Ω.update i out

/-! ### Congruence above a `toBC`-preserving change (v17.6 R6.2) -/

/-- **Congruence above a change that keeps the BC view** (`reports/bc3-hcs-design-v17.md` R6.2):
    an LLBCα subtyping at `P` whose two sides have the same BC view lifts through boxes, tuples,
    mutable borrows (same promise) and ADT fields. At a folded ADT (Subtype-Adt folded→folded,
    header kept) the field re-check is the old field typing, since the field's BC view is
    unchanged. -/
theorem Subtype.congr_of_toBC_eq {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} :
    ∀ (P : PathElems) {source old new target : Value} {Α : BC.LftSet} {Λ : Finset LoanId},
      source.FoldedSpineAlong P → Read source P old → Write source P new target →
      new.toBC = old.toBC → source.WellFormed D Δ Γ Α true →
      (∀ Λ', Λ ⊆ Λ' → Subtype D Δ Γ (Value.alphaAt Γ Α source P) Λ' old new) →
      ∀ Λ', Λ ⊆ Λ' → Subtype D Δ Γ Α Λ' source target
  | [], source, old, new, target, Α, Λ, _, hr, hw, _, _, hleaf => by
      obtain rfl : old = source := hr.det (.base rfl rfl)
      cases hw with
      | base hp ho => subst ho; simpa [Value.alphaAt] using hleaf
      | _ => simp_all
  | e :: P, source, old, new, target, Α, Λ, hP, hr, hw, hto, hwf, hleaf => by
      cases source with
      | box v =>
          cases e with
          | deref =>
              simp only [Value.FoldedSpineAlong] at hP
              cases hw with
              | derefBox hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  have hwfc := hwf.read_at (P := [.deref])
                    (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
                  simp only [Value.alphaAt] at hwfc
                  intro Λ' hΛ'
                  exact .box rfl rfl (Subtype.congr_of_toBC_eq hD P hP hrc hin hto hwfc
                    (by simpa [Value.alphaAt] using hleaf) Λ' hΛ')
              | _ => simp_all
          | _ => simp [Value.FoldedSpineAlong] at hP
      | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
          cases e with
          | deref =>
              simp only [Value.FoldedSpineAlong] at hP
              cases hw with
              | derefMutBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  have hwfc := hwf.read_at (P := [.deref])
                    (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
                  simp only [Value.alphaAt] at hwfc
                  intro Λ' hΛ'
                  exact .mutBorrow rfl rfl (BC.LftLe.reflOld rfl) (.reflOld rfl)
                    (Subtype.congr_of_toBC_eq hD P hP hrc hin hto hwfc
                      (by simpa [Value.alphaAt] using hleaf) _
                      (hΛ'.trans (Finset.subset_insert _ _)))
              | _ => simp_all
          | _ => simp [Value.FoldedSpineAlong] at hP
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨v, hv, hPv⟩ := hP
              cases hw with
              | fieldTuple hvs hget hp ho hin =>
                  cases hvs; cases hp; subst ho
                  rw [hv] at hget; cases hget
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hv, Option.some.injEq] at hc; subst hc
                  have hwfc := hwf.read_at (P := [.field i])
                    (Read.cons_iff.mpr ⟨v, by simp [Value.childAt, hv], .base rfl rfl⟩)
                  simp only [Value.alphaAt, hv] at hwfc
                  have ih := Subtype.congr_of_toBC_eq hD P hPv hrc hin hto hwfc
                    (by simpa [Value.alphaAt, hv] using hleaf)
                  have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hv).1
                  intro Λ' hΛ'
                  refine .tuple rfl rfl (by simp) fun j hj => ?_
                  by_cases hji : j = i
                  · subst hji
                    have : vs[j] = v := (List.getElem?_eq_some_iff.mp hv).2
                    simp only [List.getElem_set_self, this]
                    exact ih _ (hΛ'.trans (Finset.subset_union_left.trans Finset.subset_union_left))
                  · simp only [List.getElem_set_ne (Ne.symm hji)]
                    exact .refl rfl
              | _ => simp_all
          | _ => simp [Value.FoldedSpineAlong] at hP
      | adt T n cons αs? τs vs ηs ζ φ =>
          cases e with
          | field i =>
              obtain ⟨v, hv, hPv⟩ := hP
              cases hw with
              | fieldAdt hvs hget hp ho hin =>
                  cases hvs; cases hp; subst ho
                  rw [hv] at hget; cases hget
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hv, Option.some.injEq] at hc; subst hc
                  have hwfc := hwf.read_at (P := [.field i])
                    (Read.cons_iff.mpr ⟨v, by simp [Value.childAt, hv], .base rfl rfl⟩)
                  simp only [Value.alphaAt, hv] at hwfc
                  have ih := Subtype.congr_of_toBC_eq hD P hPv hrc hin hto hwfc
                    (by simpa [Value.alphaAt, hv] using hleaf)
                  have hto' := hin.toBC_congr hrc hto
                  have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hv).1
                  have hvi : vs[i] = v := (List.getElem?_eq_some_iff.mp hv).2
                  obtain ⟨T_d, hT, hcons, hhdr, -, hn, hc1, hc2, -, -, hty, -, -⟩ := hwf
                  intro Λ' hΛ'
                  rename_i υ'
                  have hfields : ∀ j (hj : j < vs.length),
                      Subtype D Δ Γ Α
                        ((Λ' ∪ (Value.tuple (vs.take j ++ vs.drop (j + 1))).loanSet) ∪
                          (Value.tuple ((vs.set i υ').take j)).loanSet)
                        vs[j] ((vs.set i υ')[j]'(by simpa using hj)) := by
                    intro j hj
                    by_cases hji : j = i
                    · subst hji
                      simp only [List.getElem_set_self, hvi]
                      exact ih _
                        (hΛ'.trans (Finset.subset_union_left.trans Finset.subset_union_left))
                    · simp only [List.getElem_set_ne (Ne.symm hji)]
                      exact .refl rfl
                  cases cons with
                  | true =>
                      obtain ⟨rfl, rfl, rfl⟩ := hc1 rfl
                      refine .adt rfl rfl hcons hcons rfl (fun j _ => BC.Compat.reflOld rfl)
                        (fun _ _ _ _ h => ?_) (fun h => absurd rfl h) (by simp) (by simp)
                        (fun h => absurd rfl h) (by simp) hfields (fun h => absurd h (by simp))
                      cases (hcons.mp rfl).symm.trans h
                  | false =>
                      cases αs? with
                      | none => simp at hcons
                      | some hdr =>
                      obtain ⟨αs, θ₀⟩ := hdr
                      refine .adt rfl rfl hcons hcons rfl (fun j _ => BC.Compat.reflOld rfl)
                        (fun _ _ _ _ h h' => ?_) (fun _ => ⟨rfl, rfl⟩) (by simp) (by simp)
                        (fun h => absurd rfl h) (by simp) hfields
                        (fun _ => ⟨T_d, αs, θ₀, rfl, by simp, hT, (hhdr αs θ₀ rfl).1, hn,
                          (hc2 rfl).1, fieldsσ_of_fieldTypesExists fun τf hτf j hj hj' => ?_⟩)
                      · cases h; cases h'
                        exact ⟨rfl, .reflOld rfl⟩
                      · subst hτf
                        simp only [Bool.false_eq_true, if_false, Option.map_some,
                          Option.getD_some] at hty
                        have hj₀ : j < vs.length := by simpa using hj
                        by_cases hji : j = i
                        · subst hji
                          simp only [List.getElem_set_self, hto']
                          have h := hty trivial j hj₀ hj'
                          rw [hvi] at h
                          exact h
                        · simp only [List.getElem_set_ne (Ne.symm hji)]
                          exact hty trivial j hj₀ hj'
              | _ => simp_all
          | _ => simp [Value.FoldedSpineAlong] at hP
      | fakeMutLoan a v =>
          cases e with
          | loan =>
              simp only [Value.FoldedSpineAlong] at hP
              cases hw with
              | fakeMutLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  have hwfc := hwf.read_at (P := [.loan])
                    (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
                  simp only [Value.alphaAt] at hwfc
                  have ih := Subtype.congr_of_toBC_eq hD P hP hrc hin hto hwfc
                    (by simpa [Value.alphaAt] using hleaf)
                  intro Λ' hΛ'
                  exact .fakeMutLoan rfl rfl (BC.LftLe.reflOld rfl) (ih Λ' hΛ')
              | _ => simp_all
          | _ => simp [Value.FoldedSpineAlong] at hP
      | shrLoan vis ℓ a v =>
          cases e with
          | loan =>
              simp only [Value.FoldedSpineAlong] at hP
              cases hw with
              | shrLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  have hwfc := hwf.read_at (P := [.loan])
                    (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
                  simp only [Value.alphaAt] at hwfc
                  have ih := Subtype.congr_of_toBC_eq hD P hP hrc hin hto hwfc
                    (by simpa [Value.alphaAt] using hleaf)
                  intro Λ' hΛ'
                  exact .shrLoan rfl rfl (BC.LftLe.reflOld rfl)
                    (fun h => (hwf.1 h).imp (fun h' => h'.2) fun ⟨γ, hγ, hle, _⟩ => ⟨γ, hγ, hle⟩)
                    (ih _ (hΛ'.trans (Finset.subset_insert _ _)))
              | _ => simp_all
          | _ => simp [Value.FoldedSpineAlong] at hP
      | resLoan res ℓ α₀ a τ_p v vis β₀ β τ_f τs =>
          cases res with
          | false =>
              cases e with
              | loan => simp [Value.FoldedSpineAlong] at hP
              | _ => simp [Value.FoldedSpineAlong] at hP
          | true =>
              cases e with
              | loan =>
                  simp only [Value.FoldedSpineAlong] at hP
                  cases hw with
                  | resLoan hv hp ho hin =>
                      cases hv; cases hp; subst ho
                      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                      simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                      have hwfc := hwf.read_at (P := [.loan])
                        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
                      simp only [Value.alphaAt] at hwfc
                      have ih := Subtype.congr_of_toBC_eq hD P hP hrc hin hto hwfc
                        (by simpa [Value.alphaAt] using hleaf)
                      intro Λ' hΛ'
                      obtain ⟨-, -, -, -, -, -, hseq, -, hvis, -⟩ := hwf
                      exact .resLoan rfl rfl (BC.LftLe.reflOld rfl) (BC.LftLe.reflOld rfl) (.reflOld rfl)
                        (ih _ (hΛ'.trans (Finset.subset_insert _ _))) (List.prefix_refl _) hseq
                        (fun h => absurd h (by simp)) (fun h => absurd h (by simp))
                        (fun h => absurd h (by simp)) hvis
                  | _ => simp_all
              | _ => simp [Value.FoldedSpineAlong] at hP

      | activatedResLoan a τ_p τ_c β τ_f v =>
          cases e with
          | loan =>
              simp only [Value.FoldedSpineAlong] at hP
              cases hw with
              | activatedResLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  have hwfc := hwf.read_at (P := [.loan])
                    (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
                  simp only [Value.alphaAt] at hwfc
                  have ih := Subtype.congr_of_toBC_eq hD P hP hrc hin hto hwfc
                    (by simpa [Value.alphaAt] using hleaf)
                  intro Λ' hΛ'
                  obtain ⟨hdead, -, -, hty⟩ := hwf
                  refine .activatedResLoan rfl rfl (.reflOld rfl) hdead (ih Λ' hΛ') ?_
                  rw [hin.toBC_congr hrc hto]
                  exact hty
              | _ => simp_all
          | _ => simp [Value.FoldedSpineAlong] at hP
      | activatedResBorrow a τ_p β τ_f v =>
          cases e with
          | loan =>
              simp only [Value.FoldedSpineAlong] at hP
              cases hw with
              | activatedResBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  have hwfc := hwf.read_at (P := [.loan])
                    (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
                  simp only [Value.alphaAt] at hwfc
                  have ih := Subtype.congr_of_toBC_eq hD P hP hrc hin hto hwfc
                    (by simpa [Value.alphaAt] using hleaf)
                  intro Λ' hΛ'
                  obtain ⟨-, -, hty⟩ := hwf
                  refine .activatedResBorrow rfl rfl (.reflOld rfl) (ih Λ' hΛ') ?_
                  rw [hin.toBC_congr hrc hto]
                  exact hty
              | _ => simp_all
          | _ => simp [Value.FoldedSpineAlong] at hP
      | ifThenElse sy b v τ_i_0 τ =>
          cases e with
          | ifThenElse =>
              simp only [Value.FoldedSpineAlong] at hP
              cases hw with
              | ifThenElse hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  have hwfc := hwf.read_at (P := [.ifThenElse])
                    (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
                  simp only [Value.alphaAt] at hwfc
                  have ih := Subtype.congr_of_toBC_eq hD P hP hrc hin hto hwfc
                    (by simpa [Value.alphaAt] using hleaf)
                  intro Λ' hΛ'
                  exact .ifThenElse rfl rfl (ih Λ' hΛ') (.reflOld rfl)
              | _ => simp_all
          | _ => simp [Value.FoldedSpineAlong] at hP
      | variants T n τs vs V =>
          cases e with
          | field i =>
              obtain ⟨v, hv, hPv⟩ := hP
              cases hw with
              | fieldVariants hvs hget hp ho hin =>
                  cases hvs; cases hp; subst ho
                  rw [hv] at hget; cases hget
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hv, Option.some.injEq] at hc; subst hc
                  have hwfc := hwf.read_at (P := [.field i])
                    (Read.cons_iff.mpr ⟨v, by simp [Value.childAt, hv], .base rfl rfl⟩)
                  simp only [Value.alphaAt, hv] at hwfc
                  have ih := Subtype.congr_of_toBC_eq hD P hPv hrc hin hto hwfc
                    (by simpa [Value.alphaAt, hv] using hleaf)
                  have hvi : vs[i] = v := (List.getElem?_eq_some_iff.mp hv).2
                  obtain ⟨hnone, ⟨T_d, -, -, hVwf, -⟩, -⟩ := hwf
                  obtain ⟨-, ⟨T_d', hd, harity, hVlen, -⟩, -⟩ :=
                    BC.Ty.WellFormedL.variants_iff.mp hVwf.toL
                  rw [List.length_set] at hVlen
                  intro Λ' hΛ'
                  rename_i υ'
                  refine .variants rfl rfl hd rfl harity.symm (fun _ _ => .refl) rfl hVlen.symm
                    hnone (fun _ h => h) (fun m μs μs' h => ?_) (fun m μs μs' h l hl hl' => ?_)
                    rfl (fun m μs' h => ?_) (fun m μs' h l hl hl' => ?_) (by simp) (fun j hj => ?_)
                  · obtain ⟨h₁, h₂⟩ := h
                    rw [h₁] at h₂
                    cases h₂
                    rfl
                  · obtain ⟨h₁, h₂⟩ := h
                    rw [h₁] at h₂
                    cases h₂
                    exact .refl
                  · obtain ⟨h₁, h₂⟩ := h
                    rw [h₁] at h₂
                    cases h₂
                  · obtain ⟨h₁, h₂⟩ := h
                    rw [h₁] at h₂
                    cases h₂
                  · by_cases hji : j = i
                    · subst hji
                      simp only [List.getElem_set_self, hvi]
                      exact ih _
                        (hΛ'.trans (Finset.subset_union_left.trans Finset.subset_union_left))
                    · simp only [List.getElem_set_ne (Ne.symm hji)]
                      exact .refl rfl
              | _ => simp_all
          | _ => simp [Value.FoldedSpineAlong] at hP
      | _ => simp [Value.FoldedSpineAlong] at hP

/-! ### Depth wraps through constructed ADT fields (R6.2)

`Value.StructAlong` (boxes, tuples, mutable borrows and constructed ADT fields) generalizes
`Value.BoxBorrowAlong`; a constructed field is crossed by the Subtype-Adt constructed congruence,
whose side conditions are the constructed-value facts of well-formedness. -/

theorem Value.StructAlong.foldedSpine :
    ∀ (P : PathElems) {v : Value}, v.StructAlong P → v.FoldedSpineAlong P
  | [], _, _ => trivial
  | e :: P, v, h => by
      cases v with
      | box w =>
          cases e with
          | deref => exact Value.StructAlong.foldedSpine P (v := w) h
          | _ => exact h.elim
      | mutBorrow _ _ _ _ _ w =>
          cases e with
          | deref => exact Value.StructAlong.foldedSpine P (v := w) h
          | _ => exact h.elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨w, hw, hP⟩ := h
              exact ⟨w, hw, Value.StructAlong.foldedSpine P hP⟩
          | _ => exact h.elim
      | adt T n cons αs τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨w, hw, hP⟩ := h
                  exact ⟨w, hw, Value.StructAlong.foldedSpine P hP⟩
              | _ => exact h.elim
          | false =>
              cases e with
              | _ => exact h.elim
      | _ =>
          cases e with
          | _ => exact h.elim

theorem Value.BoxBorrowAlong.structAlong :
    ∀ (P : PathElems) {v : Value}, v.BoxBorrowAlong P → v.StructAlong P
  | [], _, _ => trivial
  | e :: P, v, h => by
      cases v with
      | box w =>
          cases e with
          | deref => exact Value.BoxBorrowAlong.structAlong P (v := w) h
          | _ => exact h.elim
      | mutBorrow _ _ _ _ _ w =>
          cases e with
          | deref => exact Value.BoxBorrowAlong.structAlong P (v := w) h
          | _ => exact h.elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨w, hw, hP⟩ := h
              exact ⟨w, hw, Value.BoxBorrowAlong.structAlong P hP⟩
          | _ => exact h.elim
      | _ =>
          cases e with
          | _ => exact h.elim

/-- **LLBCα subtyping through a structural write** (boxes, tuples, mutable borrows with the same
    promise, constructed ADT fields), with no BC side condition. -/
theorem Subtype.write_struct {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    ∀ (P : PathElems) {source old new target : Value} {Α Αw : BC.LftSet} {ad : Bool}
      {Λ : Finset LoanId},
      source.StructAlong P → source.WellFormed D Δ Γ Αw ad → Read source P old →
      Write source P new target → source.loanSet ⊆ Λ →
      (∀ Λ', Λ ⊆ Λ' → Subtype D Δ Γ (Value.alphaAt Γ Α source P) Λ' old new) →
      Subtype D Δ Γ Α Λ source target
  | [], source, old, new, target, Α, Αw, ad, Λ, _, _, hr, hw, _, hleaf => by
      obtain rfl : old = source := hr.det (.base rfl rfl)
      cases hw with
      | base hp ho => subst ho; simpa [Value.alphaAt] using hleaf Λ subset_rfl
      | _ => simp_all
  | e :: P, source, old, new, target, Α, Αw, ad, Λ, hP, hwf, hr, hw, hΛ, hleaf => by
      cases source with
      | box v =>
          cases e with
          | deref =>
              cases hw with
              | derefBox hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  exact .box rfl rfl (Subtype.write_struct P (Αw := Αw) (ad := ad) hP hwf hrc hin
                    ((Read.loanSet_subset (P := [.deref])
                      (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ)
                    (by simpa [Value.alphaAt] using hleaf))
              | _ => simp_all
          | _ => exact hP.elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
          cases e with
          | deref =>
              cases hw with
              | derefMutBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  exact .mutBorrow rfl rfl (BC.LftLe.reflOld rfl) (.reflOld rfl)
                    (Subtype.write_struct P hP hwf.2.2.2.1 hrc hin
                      (((Read.loanSet_subset (P := [.deref])
                        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ).trans
                          (Finset.subset_insert _ _))
                      (fun Λ' h => by
                        simpa [Value.alphaAt] using hleaf Λ' ((Finset.subset_insert _ _).trans h)))
              | _ => simp_all
          | _ => exact hP.elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨v, hv, hPv⟩ := hP
              cases hw with
              | fieldTuple hvs hget hp ho hin =>
                  cases hvs; cases hp; subst ho
                  rw [hv] at hget; cases hget
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hv, Option.some.injEq] at hc; subst hc
                  have hrv : Read (.tuple vs) [.field i] v :=
                    Read.cons_iff.mpr ⟨v, by simp [Value.childAt, hv], .base rfl rfl⟩
                  have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hv).1
                  have hwfv : v.WellFormed D Δ Γ Αw ad := by
                    have h := Values.WellFormed.get hwf i hi
                    rwa [(List.getElem?_eq_some_iff.mp hv).2] at h
                  have hsub := Subtype.write_struct P (Α := Α) (Λ := Λ) hPv hwfv hrc hin
                    ((Read.loanSet_subset hrv).trans hΛ)
                    (by simpa [Value.alphaAt, hv] using hleaf)
                  exact .tuple rfl rfl (by simp)
                    (fun j hj => subtype_set_fields hv hΛ hsub j hj)
              | _ => simp_all
          | _ => exact hP.elim
      | adt T n cons αs? τs vs ηs ζ φ =>
          cases cons with
          | false =>
              cases e with
              | _ => exact hP.elim
          | true =>
              cases e with
              | field i =>
                  obtain ⟨v, hv, hPv⟩ := hP
                  obtain ⟨-, -, hiff, -, -, -, hcf, -, -, -, -, hvsw, -⟩ := hwf
                  obtain ⟨rfl, rfl, rfl⟩ := hcf rfl
                  have hαs : αs? = none := hiff.mp rfl
                  subst hαs
                  cases hw with
                  | fieldAdt hvs hget hp ho hin =>
                      cases hvs; cases hp; subst ho
                      rw [hv] at hget; cases hget
                      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                      simp only [Value.childAt, hv, Option.some.injEq] at hc; subst hc
                      have hrv : Read (.adt T n true none τs vs [] none false) [.field i] v :=
                        Read.cons_iff.mpr ⟨v, by simp [Value.childAt, hv], .base rfl rfl⟩
                      have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hv).1
                      have hwfv : v.WellFormed D Δ Γ Αw ad := by
                        have h := Values.WellFormed.get hvsw i hi
                        rwa [(List.getElem?_eq_some_iff.mp hv).2] at h
                      have hsub := Subtype.write_struct P (Α := Α) (Λ := Λ) hPv hwfv hrc hin
                        ((Read.loanSet_subset hrv).trans hΛ)
                        (by simpa [Value.alphaAt, hv] using hleaf)
                      have hΛt : (Value.tuple vs).loanSet ⊆ Λ := by
                        simpa [Value.loanSet, Value.loans] using hΛ
                      exact .adt rfl rfl hiff hiff rfl (fun _ _ => .reflOld rfl)
                        (fun _ _ _ _ h => by cases h) (fun h => (h rfl).elim) (by simp)
                        (by simp) (fun h => (h rfl).elim) (by simp)
                        (fun j hj => subtype_set_fields hv hΛt hsub j hj) (fun h => by cases h)
                  | _ => simp_all
              | _ => exact hP.elim
      | _ =>
          cases e with
          | _ => exact hP.elim

/-- **A structural write is a structural replacement of the BC view** (the input of
    `BC.Subtype.replace_botAt`). -/
theorem Write.toBC_replaceAt_struct :
    ∀ (P : PathElems) {source old new target : Value},
      source.StructAlong P → Read source P old → Write source P new target →
      BC.Ty.ReplaceAt source.toBC (PathElems.toBCS P) old.toBC new.toBC target.toBC
  | [], source, old, new, target, _, hr, hw => by
      obtain rfl : old = source := hr.det (.base rfl rfl)
      cases hw with
      | base hp ho => subst ho; exact .nil
      | _ => simp_all
  | e :: P, source, old, new, target, hP, hr, hw => by
      cases source with
      | box v =>
          cases e with
          | deref =>
              cases hw with
              | derefBox hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                  simp only [Value.toBC, PathElems.toBCS]
                  exact .box (Write.toBC_replaceAt_struct P hP hrc hin)
              | _ => simp_all
          | _ => exact hP.elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
          cases e with
          | deref =>
              cases hw with
              | derefMutBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                  simp only [Value.toBC, PathElems.toBCS]
                  exact .mutBorrow (Write.toBC_replaceAt_struct P hP hrc hin)
              | _ => simp_all
          | _ => exact hP.elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨v, hv, hPv⟩ := hP
              cases hw with
              | fieldTuple hvs hget hp ho hin =>
                  cases hvs; cases hp; subst ho
                  rw [hv] at hget; cases hget
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hv, Option.some.injEq] at hcc; subst hcc
                  simp only [Value.toBC, PathElems.toBCS, List.map_set]
                  exact .tuple (by simp [hv]) (Write.toBC_replaceAt_struct P hPv hrc hin)
              | _ => simp_all
          | _ => exact hP.elim
      | adt T n cons αs? τs vs ηs ζ φ =>
          cases cons with
          | false =>
              cases e with
              | _ => exact hP.elim
          | true =>
              cases e with
              | field i =>
                  obtain ⟨v, hv, hPv⟩ := hP
                  cases hw with
                  | fieldAdt hvs hget hp ho hin =>
                      cases hvs; cases hp; subst ho
                      rw [hv] at hget; cases hget
                      obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                      simp only [Value.childAt, hv, Option.some.injEq] at hcc; subst hcc
                      simp only [Value.toBC, PathElems.toBCS, List.map_set]
                      exact .cons (by simp [hv]) (Write.toBC_replaceAt_struct P hPv hrc hin)
                  | _ => simp_all
              | _ => exact hP.elim
      | _ =>
          cases e with
          | _ => exact hP.elim

/-! ### Spines below a folded value through loans and conditionals (v17.9 R9.2 (ii)) -/

/-- `P` crosses only boxes, tuples, mutable borrows, constructed ADT fields, fake mutable loans,
    shared loans, reserved loans (`res = true`) and if-then-else nodes of `v`, and, when `act`,
    the contents of activated reserved borrows and loans: the spine of a NORM inside a folded
    value's field (`reports/bc3-hcs-design-v17.md` R9.2 (ii)). Every node crossed is a
    congruence position of the LLBCα subtyping; an activated node hides its content from the BC
    view and re-checks it against its stored type. -/
def Value.LoanSpineAlong (act : Bool) : Value → PathElems → Prop
  | _, [] => True
  | .tuple vs, .field i :: P => ∃ v, vs[i]? = some v ∧ v.LoanSpineAlong act P
  | .box v, .deref :: P => v.LoanSpineAlong act P
  | .mutBorrow _ _ _ _ _ v, .deref :: P => v.LoanSpineAlong act P
  | .adt _ _ true _ _ vs _ _ _, .field i :: P => ∃ v, vs[i]? = some v ∧ v.LoanSpineAlong act P
  | .variants _ _ _ vs _, .field i :: P => ∃ v, vs[i]? = some v ∧ v.LoanSpineAlong act P
  | .fakeMutLoan _ v, .loan :: P => v.LoanSpineAlong act P
  | .shrLoan _ _ _ v, .loan :: P => v.LoanSpineAlong act P
  | .resLoan true _ _ _ _ v _ _ _ _ _, .loan :: P => v.LoanSpineAlong act P
  | .ifThenElse _ _ v _ _, .ifThenElse :: P => v.LoanSpineAlong act P
  | .activatedResBorrow _ _ _ _ v, .loan :: P => act = true ∧ v.LoanSpineAlong act P
  | .activatedResLoan _ _ _ _ _ v, .loan :: P => act = true ∧ v.LoanSpineAlong act P
  | _, _ :: _ => False

/-- A visible path is a loan spine crossing no activated node (round m141A: moved here from
    `Reorg/EndLifetimes/ExitLive.lean`, for the post-phase walk). -/
theorem Value.VisibleAlong.loanSpine : ∀ (P : PathElems) {v : Value}, v.VisibleAlong P →
    v.LoanSpineAlong false P
  | [], _, _ => trivial
  | e :: P, v, h => by
      obtain ⟨c, hc, hp⟩ := Value.visibleAlong_cons.mp h
      have ih := Value.VisibleAlong.loanSpine P hp
      unfold Value.visibleChildAt at hc
      split at hc
      next vs i => exact ⟨c, hc, ih⟩
      next => cases hc; exact ih
      next => cases hc; exact ih
      next => cases hc; exact ih
      next => cases hc; exact ih
      next => cases hc; exact ih
      next vs i => exact ⟨c, hc, ih⟩
      next T n τs vs V i =>
        split at hc
        · exact ⟨c, hc, ih⟩
        · cases hc
      next => cases hc; exact ih
      next => cases hc

theorem Value.StructAlong.loanSpine {act : Bool} :
    ∀ (P : PathElems) {v : Value}, v.StructAlong P → v.LoanSpineAlong act P
  | [], _, _ => trivial
  | e :: P, v, h => by
      cases v with
      | box w =>
          cases e with
          | deref => exact Value.StructAlong.loanSpine P (v := w) h
          | _ => exact h.elim
      | mutBorrow _ _ _ _ _ w =>
          cases e with
          | deref => exact Value.StructAlong.loanSpine P (v := w) h
          | _ => exact h.elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨w, hw, hP⟩ := h
              exact ⟨w, hw, Value.StructAlong.loanSpine P hP⟩
          | _ => exact h.elim
      | adt T n cons αs τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨w, hw, hP⟩ := h
                  exact ⟨w, hw, Value.StructAlong.loanSpine P hP⟩
              | _ => exact h.elim
          | false =>
              cases e with
              | _ => exact h.elim
      | _ =>
          cases e with
          | _ => exact h.elim

theorem Value.LoanSpineAlong.foldedSpine {act : Bool} :
    ∀ (P : PathElems) {v : Value}, v.LoanSpineAlong act P → v.FoldedSpineAlong P
  | [], _, _ => trivial
  | e :: P, v, h => by
      cases v with
      | box w =>
          cases e with
          | deref => exact Value.LoanSpineAlong.foldedSpine P (v := w) h
          | _ => exact h.elim
      | mutBorrow _ _ _ _ _ w =>
          cases e with
          | deref => exact Value.LoanSpineAlong.foldedSpine P (v := w) h
          | _ => exact h.elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨w, hw, hP⟩ := h
              exact ⟨w, hw, Value.LoanSpineAlong.foldedSpine P hP⟩
          | _ => exact h.elim
      | adt T n cons αs τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨w, hw, hP⟩ := h
                  exact ⟨w, hw, Value.LoanSpineAlong.foldedSpine P hP⟩
              | _ => exact h.elim
          | false =>
              cases e with
              | _ => exact h.elim
      | fakeMutLoan _ w =>
          cases e with
          | loan => exact Value.LoanSpineAlong.foldedSpine P (v := w) h
          | _ => exact h.elim
      | shrLoan _ _ _ w =>
          cases e with
          | loan => exact Value.LoanSpineAlong.foldedSpine P (v := w) h
          | _ => exact h.elim
      | resLoan res _ _ _ _ w _ _ _ _ _ =>
          cases res with
          | true =>
              cases e with
              | loan => exact Value.LoanSpineAlong.foldedSpine P (v := w) h
              | _ => exact h.elim
          | false =>
              cases e with
              | _ => exact h.elim
      | ifThenElse _ _ w _ _ =>
          cases e with
          | ifThenElse => exact Value.LoanSpineAlong.foldedSpine P (v := w) h
          | _ => exact h.elim
      | activatedResBorrow _ _ _ _ w =>
          cases e with
          | loan => exact Value.LoanSpineAlong.foldedSpine P (v := w) h.2
          | _ => exact h.elim
      | activatedResLoan _ _ _ _ _ w =>
          cases e with
          | loan => exact Value.LoanSpineAlong.foldedSpine P (v := w) h.2
          | _ => exact h.elim
      | variants =>
          cases e with
          | field i =>
              obtain ⟨w, hw, hP⟩ := h
              exact ⟨w, hw, Value.LoanSpineAlong.foldedSpine P hP⟩
          | _ => exact h.elim
      | _ =>
          cases e with
          | _ => exact h.elim

/-- **A write along a loan spine is a congruence replacement of the BC view** (a hidden shared
    loan is transparent; a conditional replaces the branch it carries). -/
theorem Write.toBC_replaceIn {act : Bool} :
    ∀ (P : PathElems) {source old new target : Value},
      source.LoanSpineAlong act P → Read source P old → Write source P new target →
      BC.Ty.ReplaceIn source.toBC old.toBC new.toBC target.toBC
  | [], source, old, new, target, _, hr, hw => by
      obtain rfl : old = source := hr.det (.base rfl rfl)
      cases hw with
      | base hp ho => subst ho; exact .nil
      | _ => simp_all
  | e :: P, source, old, new, target, hP, hr, hw => by
      cases source with
      | box v =>
          cases e with
          | deref =>
              cases hw with
              | derefBox hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                  simp only [Value.toBC]
                  exact .box (Write.toBC_replaceIn P hP hrc hin)
              | _ => simp_all
          | _ => exact hP.elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
          cases e with
          | deref =>
              cases hw with
              | derefMutBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                  simp only [Value.toBC]
                  exact .mutBorrow (Write.toBC_replaceIn P hP hrc hin)
              | _ => simp_all
          | _ => exact hP.elim
      | fakeMutLoan α v =>
          cases e with
          | loan =>
              cases hw with
              | fakeMutLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                  simp only [Value.toBC]
                  exact .mutLoan (Write.toBC_replaceIn P hP hrc hin)
              | _ => simp_all
          | _ => exact hP.elim
      | shrLoan vis ℓ α v =>
          cases e with
          | loan =>
              cases hw with
              | shrLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                  cases vis with
                  | true =>
                      simp only [Value.toBC]
                      exact .shrLoan (Write.toBC_replaceIn P hP hrc hin)
                  | false =>
                      simp only [Value.toBC]
                      exact Write.toBC_replaceIn P hP hrc hin
              | _ => simp_all
          | _ => exact hP.elim
      | resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs =>
          cases res with
          | true =>
              cases e with
              | loan =>
                  cases hw with
                  | resLoan hv hp ho hin =>
                      cases hv; cases hp; subst ho
                      obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                      simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                      simp only [Value.toBC]
                      exact .resLoan (Write.toBC_replaceIn P hP hrc hin)
                  | _ => simp_all
              | _ => exact hP.elim
          | false =>
              cases e with
              | _ => exact hP.elim
      | ifThenElse s b v τ_i_0 τ =>
          cases e with
          | ifThenElse =>
              cases hw with
              | ifThenElse hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                  cases b with
                  | true =>
                      simp only [Value.toBC, if_true]
                      exact .iteLeft (Write.toBC_replaceIn P hP hrc hin)
                  | false =>
                      simp only [Value.toBC, Bool.false_eq_true, if_false]
                      exact .iteRight (Write.toBC_replaceIn P hP hrc hin)
              | _ => simp_all
          | _ => exact hP.elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨v, hv, hPv⟩ := hP
              cases hw with
              | fieldTuple hvs hget hp ho hin =>
                  cases hvs; cases hp; subst ho
                  rw [hv] at hget; cases hget
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hv, Option.some.injEq] at hcc; subst hcc
                  simp only [Value.toBC, List.map_set]
                  exact .tuple (by simp [hv]) (Write.toBC_replaceIn P hPv hrc hin)
              | _ => simp_all
          | _ => exact hP.elim
      | adt T n cons αs? τs vs ηs ζ φ =>
          cases cons with
          | false =>
              cases e with
              | _ => exact hP.elim
          | true =>
              cases e with
              | field i =>
                  obtain ⟨v, hv, hPv⟩ := hP
                  cases hw with
                  | fieldAdt hvs hget hp ho hin =>
                      cases hvs; cases hp; subst ho
                      rw [hv] at hget; cases hget
                      obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                      simp only [Value.childAt, hv, Option.some.injEq] at hcc; subst hcc
                      simp only [Value.toBC, List.map_set]
                      exact .cons (by simp [hv]) (Write.toBC_replaceIn P hPv hrc hin)
                  | _ => simp_all
              | _ => exact hP.elim
      | activatedResBorrow α τ_p β τ_f v =>
          cases e with
          | loan =>
              cases hw with
              | activatedResBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  simp only [Value.toBC]
                  exact .keep
              | _ => simp_all
          | _ => exact hP.elim
      | activatedResLoan α τ_p τ_c β τ_f v =>
          cases e with
          | loan =>
              cases hw with
              | activatedResLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  simp only [Value.toBC]
                  exact .keep
              | _ => simp_all
          | _ => exact hP.elim
      | variants T n τs vs V =>
          cases e with
          | field i =>
              obtain ⟨v, hv, hPv⟩ := hP
              cases hw with
              | fieldVariants hvs hget hp ho hin =>
                  cases hvs; cases hp; subst ho
                  rw [hv] at hget; cases hget
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hv, Option.some.injEq] at hcc; subst hcc
                  by_cases hn : n < V.length
                  · have hlk : BC.Variants.lookup (V.set n (some (vs.map Value.toBC))) n =
                        some (vs.map Value.toBC) := by
                      simp [BC.Variants.lookup, hn]
                    have h := BC.Ty.ReplaceIn.variants (T := T) (τs := τs) (k := i) hlk
                      (by simp [hv]) (Write.toBC_replaceIn P hPv hrc hin)
                    rw [List.set_set] at h
                    simpa only [Value.toBC, List.map_set] using h
                  · simp only [Value.toBC, List.set_eq_of_length_le (show V.length ≤ n by omega)]
                    exact .keep
              | _ => simp_all
          | _ => exact hP.elim
      | _ =>
          cases e with
          | _ => exact hP.elim


/-- **LLBCα subtyping through a write along a loan spine** (`Value.LoanSpineAlong`): the
    congruences of boxes, tuples, mutable borrows, constructed ADT fields, fake mutable loans,
    shared loans (a hidden one keeps its justification from the well-formedness at the same
    index), reserved loans and conditionals. -/
theorem Subtype.write_spine {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {act : Bool} :
    ∀ (P : PathElems) {source old new target : Value} {Α : BC.LftSet} {ad : Bool}
      {Λ : Finset LoanId},
      source.LoanSpineAlong act P →
      (act = true → ∀ Α', BC.SubtypeTF D Δ.toBC Γ Α' new.toBC old.toBC) →
      source.WellFormed D Δ Γ Α ad → Read source P old →
      Write source P new target → source.loanSet ⊆ Λ →
      (∀ Λ', Λ ⊆ Λ' → Subtype D Δ Γ (Value.alphaAt Γ Α source P) Λ' old new) →
      Subtype D Δ Γ Α Λ source target
  | [], source, old, new, target, Α, ad, Λ, _, _, _, hr, hw, _, hleaf => by
      obtain rfl : old = source := hr.det (.base rfl rfl)
      cases hw with
      | base hp ho => subst ho; simpa [Value.alphaAt] using hleaf Λ subset_rfl
      | _ => simp_all
  | e :: P, source, old, new, target, Α, ad, Λ, hP, hbc, hwf, hr, hw, hΛ, hleaf => by
      cases source with
      | box v =>
          cases e with
          | deref =>
              cases hw with
              | derefBox hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  exact .box rfl rfl (Subtype.write_spine hD P (ad := ad) hP hbc hwf hrc hin
                    ((Read.loanSet_subset (P := [.deref])
                      (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ)
                    (by simpa [Value.alphaAt] using hleaf))
              | _ => simp_all
          | _ => exact hP.elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
          cases e with
          | deref =>
              cases hw with
              | derefMutBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  exact .mutBorrow rfl rfl (BC.LftLe.reflOld rfl) (.reflOld rfl)
                    (Subtype.write_spine hD P hP hbc hwf.2.2.2.1 hrc hin
                      (((Read.loanSet_subset (P := [.deref])
                        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ).trans
                          (Finset.subset_insert _ _))
                      (fun Λ' h => by
                        simpa [Value.alphaAt] using hleaf Λ' ((Finset.subset_insert _ _).trans h)))
              | _ => simp_all
          | _ => exact hP.elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨v, hv, hPv⟩ := hP
              cases hw with
              | fieldTuple hvs hget hp ho hin =>
                  cases hvs; cases hp; subst ho
                  rw [hv] at hget; cases hget
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hv, Option.some.injEq] at hc; subst hc
                  have hrv : Read (.tuple vs) [.field i] v :=
                    Read.cons_iff.mpr ⟨v, by simp [Value.childAt, hv], .base rfl rfl⟩
                  have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hv).1
                  have hwfv : v.WellFormed D Δ Γ Α ad := by
                    have h := Values.WellFormed.get hwf i hi
                    rwa [(List.getElem?_eq_some_iff.mp hv).2] at h
                  have hsub := Subtype.write_spine hD P (Α := Α) (Λ := Λ) hPv hbc hwfv hrc hin
                    ((Read.loanSet_subset hrv).trans hΛ)
                    (by simpa [Value.alphaAt, hv] using hleaf)
                  exact .tuple rfl rfl (by simp)
                    (fun j hj => subtype_set_fields hv hΛ hsub j hj)
              | _ => simp_all
          | _ => exact hP.elim
      | adt T n cons αs? τs vs ηs ζ φ =>
          cases cons with
          | false =>
              cases e with
              | _ => exact hP.elim
          | true =>
              cases e with
              | field i =>
                  obtain ⟨v, hv, hPv⟩ := hP
                  obtain ⟨-, -, hiff, -, -, -, hcf, -, -, -, -, hvsw, -⟩ := hwf
                  obtain ⟨rfl, rfl, rfl⟩ := hcf rfl
                  have hαs : αs? = none := hiff.mp rfl
                  subst hαs
                  cases hw with
                  | fieldAdt hvs hget hp ho hin =>
                      cases hvs; cases hp; subst ho
                      rw [hv] at hget; cases hget
                      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                      simp only [Value.childAt, hv, Option.some.injEq] at hc; subst hc
                      have hrv : Read (.adt T n true none τs vs [] none false) [.field i] v :=
                        Read.cons_iff.mpr ⟨v, by simp [Value.childAt, hv], .base rfl rfl⟩
                      have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hv).1
                      have hwfv : v.WellFormed D Δ Γ Α ad := by
                        have h := Values.WellFormed.get hvsw i hi
                        rwa [(List.getElem?_eq_some_iff.mp hv).2] at h
                      have hsub := Subtype.write_spine hD P (Α := Α) (Λ := Λ) hPv hbc hwfv hrc
                        hin
                        ((Read.loanSet_subset hrv).trans hΛ)
                        (by simpa [Value.alphaAt, hv] using hleaf)
                      have hΛt : (Value.tuple vs).loanSet ⊆ Λ := by
                        simpa [Value.loanSet, Value.loans] using hΛ
                      exact .adt rfl rfl hiff hiff rfl (fun _ _ => .reflOld rfl)
                        (fun _ _ _ _ h => by cases h) (fun h => (h rfl).elim) (by simp)
                        (by simp) (fun h => (h rfl).elim) (by simp)
                        (fun j hj => subtype_set_fields hv hΛt hsub j hj) (fun h => by cases h)
                  | _ => simp_all
              | _ => exact hP.elim
      | fakeMutLoan α v =>
          cases e with
          | loan =>
              cases hw with
              | fakeMutLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  exact .fakeMutLoan rfl rfl (BC.LftLe.reflOld rfl)
                    (Subtype.write_spine hD P hP hbc hwf hrc hin
                      ((Read.loanSet_subset (P := [.loan])
                        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ)
                      (by simpa [Value.alphaAt] using hleaf))
              | _ => simp_all
          | _ => exact hP.elim
      | shrLoan vis ℓ α v =>
          cases e with
          | loan =>
              cases hw with
              | shrLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  obtain ⟨hside, hwfc⟩ := hwf
                  refine .shrLoan rfl rfl (BC.LftLe.reflOld rfl) (fun hvis => ?_)
                    (Subtype.write_spine hD P hP hbc hwfc hrc hin
                      (((Read.loanSet_subset (P := [.loan])
                        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ).trans
                          (Finset.subset_insert _ _))
                      (fun Λ' h => by
                        simpa [Value.alphaAt] using hleaf Λ' ((Finset.subset_insert _ _).trans h)))
                  rcases hside hvis with ⟨-, hd⟩ | ⟨γ, hγ, hle, -⟩
                  · exact .inl hd
                  · exact .inr ⟨γ, hγ, hle⟩
              | _ => simp_all
          | _ => exact hP.elim
      | resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs =>
          cases res with
          | true =>
              cases e with
              | loan =>
                  cases hw with
                  | resLoan hv hp ho hin =>
                      cases hv; cases hp; subst ho
                      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                      simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                      obtain ⟨-, -, -, hwfc, -, -, hseq, -, hvis, -⟩ := hwf
                      exact .resLoan rfl rfl (BC.LftLe.reflOld rfl) (BC.LftLe.reflOld rfl) (.reflOld rfl)
                        (Subtype.write_spine hD P hP hbc hwfc hrc hin
                          (((Read.loanSet_subset (P := [.loan])
                            (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ).trans
                              (Finset.subset_insert _ _))
                          (fun Λ' h => by
                            simpa [Value.alphaAt] using
                              hleaf Λ' ((Finset.subset_insert _ _).trans h)))
                        (List.prefix_refl _) hseq (fun h => by cases h) (fun h => by cases h)
                        (fun h => by cases h) hvis
                  | _ => simp_all
              | _ => exact hP.elim
          | false =>
              cases e with
              | _ => exact hP.elim
      | ifThenElse s b v τ_i_0 τ =>
          cases e with
          | ifThenElse =>
              cases hw with
              | ifThenElse hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  exact .ifThenElse rfl rfl
                    (Subtype.write_spine hD P hP hbc hwf.1 hrc hin
                      ((Read.loanSet_subset (P := [.ifThenElse])
                        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ)
                      (by simpa [Value.alphaAt] using hleaf))
                    (.reflOld rfl)
              | _ => simp_all
          | _ => exact hP.elim
      | activatedResBorrow α τ_p β τ_f v =>
          cases e with
          | loan =>
              obtain ⟨hact, hPv⟩ := hP
              cases hw with
              | activatedResBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  obtain ⟨-, hwfb, hty⟩ := hwf
                  have hre : BC.Subtype D Δ.toBC Γ Α _ _ :=
                    (BC.SubtypeTF.replaceIn_le (Write.toBC_replaceIn P hPv hrc hin)
                      (hwfb.weak hD).toBCWF (hbc hact)).toSubtype
                  exact .activatedResBorrow rfl rfl (.reflOld rfl)
                    (Subtype.write_spine hD P hPv hbc hwfb hrc hin
                      ((Read.loanSet_subset (P := [.loan])
                        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ)
                      (by simpa [Value.alphaAt] using hleaf))
                    (BC.Subtype.trans hre hty)
              | _ => simp_all
          | _ => exact hP.elim
      | activatedResLoan α τ_p τ_c β τ_f v =>
          cases e with
          | loan =>
              obtain ⟨hact, hPv⟩ := hP
              cases hw with
              | activatedResLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  obtain ⟨hdα, -, hwfl, hty⟩ := hwf
                  have hre : BC.Subtype D Δ.toBC Γ Α _ _ :=
                    (BC.SubtypeTF.replaceIn_le (Write.toBC_replaceIn P hPv hrc hin)
                      (hwfl.weak hD).toBCWF (hbc hact)).toSubtype
                  exact .activatedResLoan rfl rfl (.reflOld rfl) hdα
                    (Subtype.write_spine hD P hPv hbc hwfl hrc hin
                      ((Read.loanSet_subset (P := [.loan])
                        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ)
                      (by simpa [Value.alphaAt] using hleaf))
                    (BC.Subtype.trans hre hty)
              | _ => simp_all
          | _ => exact hP.elim
      | variants T n τs vs V =>
          cases e with
          | field i =>
              obtain ⟨v, hv, hPv⟩ := hP
              obtain ⟨hnone, ⟨T_d, hd, -, hbcw, -⟩, hvsw⟩ := hwf
              cases hw with
              | fieldVariants hvs hget hp ho hin =>
                  cases hvs; cases hp; subst ho
                  rw [hv] at hget; cases hget
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hv, Option.some.injEq] at hc; subst hc
                  have hrv : Read (.variants T n τs vs V) [.field i] v :=
                    Read.cons_iff.mpr ⟨v, by simp [Value.childAt, hv], .base rfl rfl⟩
                  have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hv).1
                  have hwfv : v.WellFormed D Δ Γ Α ad := by
                    have h := Values.WellFormed.get hvsw i hi
                    rwa [(List.getElem?_eq_some_iff.mp hv).2] at h
                  have hsub := Subtype.write_spine hD P (Α := Α) (Λ := Λ) hPv hbc hwfv hrc hin
                    ((Read.loanSet_subset hrv).trans hΛ)
                    (by simpa [Value.alphaAt, hv] using hleaf)
                  have hΛt : (Value.tuple vs).loanSet ⊆ Λ := by
                    simpa [Value.loanSet, Value.loans] using hΛ
                  exact Subtype.variants_same hd hbcw.toL hnone (by simp)
                    (fun j hj => subtype_set_fields hv hΛt hsub j hj)
              | _ => simp_all
          | _ => exact hP.elim
      | _ =>
          cases e with
          | _ => exact hP.elim

/-- **One wrap at depth below folded values** (v17.6 R6.2): as `Env.WrapStepAtDepth`, the folded
    value `K` being read at `Q` along boxes, tuples, mutable borrows and ADT fields (constructed or
    folded); inside its field `k` the node `c`
    at the structural path `P` (boxes, tuples, mutable borrows, constructed ADT fields) is wrapped
    under `⊥ τ_b`. The `⊥`-region premise: the
    declared field type has `⊥ A` exactly at `P` (`BC.Ty.StructAt`), with
    `Compat A (⊥ τ_b)`; the legality of the field typing is `BC.Subtype.replace_botAt`. -/
def Env.WrapStepAtDepthF (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (c : Value) (τ_b A : BC.Ty) (f' : Value),
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].StructAlong P ∧ Read vs[k] P c ∧ Write vs[k] P (.bot (some c) τ_b) f' ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
          (.bot A) ∧
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC) ∧
    BC.Compat D A (.bot τ_b) ∧
    c.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) false c ∧
    CompatType D c τ_b ∧ BC.Ty.WellFormed D Δ.toBC τ_b ∧
    Ω' = Ω.update i out

/-- **One wrap at depth below folded values is a `Reorg-Subtype`** keeping the structural
    invariants and the BC view, its data given explicitly and the retyping of the wrapped field
    against its declared type at the folded value's index (`hrt`, by `BC.Subtype.replace_botAt`,
    `BC.Subtype.replace_botAtOf` or `BC.Subtype.replace_botAt_or_deadRight`) a premise. -/
theorem Env.wrapAtDepthF_reorg {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles)
    {i : Nat} {x : String} {root out : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    {P : PathElems} {c : Value} {τ_b : BC.Ty} {f' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hP : vs[k].StructAlong P) (hrc : Read vs[k] P c)
    (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hcwf : c.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P))
    (hforg : Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) false c)
    (hcomp : CompatType D c τ_b) (hτb : BC.Ty.WellFormed D Δ.toBC τ_b)
    (hrt : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          vs[k].toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] →
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hvv : Env.VariantsValid Γ Ω) :
    Reorg D Δ Γ Ω Γ (Ω.update i out) ∧ Env.WellFormedAndLive D Δ Γ (Ω.update i out) ∧
      (Ω.update i out).BorrowDepAcyclic ∧ (Ω.update i out).ClosedCycles ∧
      (Ω.update i out).toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update i out).bindings ∧
      (Ω.update i out).hidden = Ω.hidden ∧ (Ω.update i out).anchors = Ω.anchors := by
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hHLf : vs[k].HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  -- the field: LLBCα subtyping and well-formedness
  have hsubf : ∀ Λ', Ω.loanSet ⊆ Λ' → Subtype D Δ Γh ΑK Λ' vs[k] f' := fun Λ' hΛ' =>
    Subtype.write_struct P hP hwff hrc hwP (hrf.loanSet_subset.trans hΛ') fun Λ'' _ =>
      Subtype.bot_wrap hforg hcomp Λ''
  have hwff' : f'.WellFormed D Δ Γh ΑK :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD (hsubf _ subset_rfl))
      (by unfold Value.WellFormed; exact ⟨hforg, hcomp, hcwf, hτb⟩)
  have hfty : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Compat D f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
        BC.Subtype D Δ.toBC (Γh.killOpt ζ) ΑK f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d hT hk'
    obtain ⟨hcf, htf⟩ := hfield T_d hT hk'
    exact ⟨.trans (BC.Compat.symm
      (Subtype.weak_compat (hsubf _ subset_rfl) hD (hwff.weak hD)).2) hcf,
      hrt T_d hT hk' htf⟩
  obtain ⟨hwfK', hsubK⟩ := Value.WellFormed.replaceFoldedField (Λ := Ω.loanSet) hwfK hk hfty
    hwff' hsubf
  -- the root
  have hto : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).toBC =
      (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).toBC := Value.toBC_wrapFoldedField k _
  have hs : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq hD Q hQ hrK hwK hto hwfRoot.to_allowDead (fun Λ' hΛ' =>
      (Value.WellFormed.replaceFoldedField (Λ := Λ') hwfK hk hfty hwff'
        fun Λ'' h => hsubf Λ'' (hΛ'.trans h)).2) _ subset_rfl
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs) hwfK'
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).AllValidLifetimes Γh :=
    halRoot.read hrK
  obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₅⟩ := halK
  have half : vs[k].AllValidLifetimes Γh := vav_getElem ha₅ k hk
  have half' : f'.AllValidLifetimes Γh := half.write hwP (by
    simp only [Value.AllValidLifetimes]; exact half.read hrc)
  have halOut := halRoot.write hwK
    (show (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).AllValidLifetimes Γh from
      ⟨ha₁, ha₂, ha₃, ha₄, vav_set half' ha₅ k⟩)
  -- linkage
  have hmbK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).MutBorrowLinked D Δ Γh Ω :=
    hwf.mutBorrowLinked_hctx_of_envRead (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
  have hsbK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).SharedBorrowLinked D Δ Γh Ω :=
    hwf.sharedBorrowLinked_hctx_of_envRead (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
  have hmbf : vs[k].MutBorrowLinked D Δ Γh Ω := hwf.mutBorrowLinked_hctx_of_envRead hrf
  have hsbf : vs[k].SharedBorrowLinked D Δ Γh Ω := hwf.sharedBorrowLinked_hctx_of_envRead hrf
  have hmbc : (Value.bot (some c) τ_b).MutBorrowLinked D Δ Γh Ω := fun hr => by
    obtain ⟨R, hR⟩ := Read.of_botSome hr (fun _ _ h => by cases h)
    exact hmbf (hrc.append hR)
  have hsbc : (Value.bot (some c) τ_b).SharedBorrowLinked D Δ Γh Ω := fun hr => by
    obtain ⟨R, hR⟩ := Read.of_botSome hr (fun _ _ h => by cases h)
    exact hsbf (hrc.append hR)
  have hmbf' : f'.MutBorrowLinked D Δ Γh Ω := hwP.mutBorrowLinked hmbf hmbc
  have hsbf' : f'.SharedBorrowLinked D Δ Γh Ω := hwP.sharedBorrowLinked hsbf hsbc
  have hmbK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).MutBorrowLinked
      D Δ Γh Ω := fun hr => by
    rcases Read.of_replaceFoldedField hk hr (fun _ _ _ _ _ _ _ _ _ h => by cases h) with
      ⟨Q', hQ'⟩ | ⟨R, hR⟩
    · exact hmbK hQ'
    · exact hmbf' hR
  have hsbK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).SharedBorrowLinked
      D Δ Γh Ω := fun hr => by
    rcases Read.of_replaceFoldedField hk hr (fun _ _ _ _ _ _ _ _ _ h => by cases h) with
      ⟨Q', hQ'⟩ | ⟨R, hR⟩
    · exact hsbK hQ'
    · exact hsbf' hR
  have hmbOut : out.MutBorrowLinked D Δ Γh Ω :=
    hwK.mutBorrowLinked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead) hmbK'
  have hsbOut : out.SharedBorrowLinked D Δ Γh Ω :=
    hwK.sharedBorrowLinked (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead) hsbK'
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs halOut hwfOut hmbOut hsbOut
    (Value.ACKept.of_anchors (hwK.anchors_of_anchors hrK
      (Value.anchors_setField hk (hwP.anchors_of_anchors hrc ⟨fun _ => trivial, id⟩))))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  exact ⟨Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive (hvv.update_write hget hwK Value.VariantsValid.foldedAdt)),
    hwf', hb.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed hacyc,
    hcc.update_subtype hl hs, Env.toBC_update_of_toBC hl (hwK.toBC_congr hrK hto),
    hb, hb.hidden_eq, hb.anchors_eq⟩
/-- Proof-only: the mutable borrows of the declared field type crossed by the path of a depth
    wrap from `Ω` to `Ω'` are not dead in the field's context `(hctx Γ Ω).killOpt ζ`
    (`BC.Ty.PathLive`): the premise `BC.Subtype.replace_botAt` needs for the wrap steps that carry
    no crossing fact (Subtype-MutableBorrow-Dead-Right does not compare the contents). -/
def Env.WrapStepPathLive (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (c : Value) (τ_b : BC.Ty) (f' : Value) (T_d : BC.TypeDecl),
    Ω.bindings[i]? = some (.named x, root) →
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) →
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out →
    Read vs[k] P c → Write vs[k] P (.bot (some c) τ_b) f' → Ω' = Ω.update i out →
    D.HasTypeDecl T T_d →
    ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
      BC.Ty.PathLive ((Env.hctx Γ Ω).killOpt ζ) (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
        (PathElems.toBCBB P)

/-- **One wrap at depth below folded values is a `Reorg-Subtype`** keeping the structural
    invariants and the BC view, given that the wrap path crosses no dead mutable borrow of the
    declared field type (`Env.WrapStepPathLive`, for `BC.Subtype.replace_botAt`). -/
theorem Env.WrapStepAtDepthF.reorg {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles)
    (h : Env.WrapStepAtDepthF D Δ Γ Ω Ω') (hlive : Env.WrapStepPathLive D Γ Ω Ω')
    (hvv : Env.VariantsValid Γ Ω) :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, hQ,
    hrK, hwK, hwfK, hP, hrc, hwP, hbot, hcA, hcwf, hforg, hcomp, hτb, rfl⟩ := h
  have hD : D.WellFormed := hwf.declsWf
  refine Env.wrapAtDepthF_reorg hwf hacyc hcc hk hget hQ hrK hwK hwfK hP hrc hwP hcwf hforg hcomp
    hτb ?_ hvv
  intro T_d hT hk' htf
  obtain ⟨hst, hwfτ⟩ := hbot T_d hT hk'
  have hwff := (hwfK.foldedField hk).1
  have hl := hlive i x root out Q T n αs θ₀ τs vs ηs ζ φ k hk P c τ_b f' T_d hget hrK hwK hrc hwP
    rfl hT hk'
  rw [PathElems.toBCBB_eq_toBCS] at hl
  exact BC.Subtype.replace_botAt hD htf ((hwff.weak hD).toBCWF) hwfτ
    (by simpa only [Value.toBC] using Write.toBC_replaceAt_struct P hP hrc hwP) hst hcA hl

/-- A wrap under `⊥` keeps the unreserved loans (`⊥(some u)` has those of `u`). -/
theorem Write.resKept_wrap {w w' u : Value} {P : PathElems} {τ_b : BC.Ty}
    (hw : Write w P (.bot (some u) τ_b) w') (hr : Read w P u) : w.ResKept w' :=
  hw.resKept_of fun r hr' x hx => by
    obtain rfl := hr'.det hr
    simpa [Value.resFalseLoans] using hx

/-- A depth wrap inside the field `k` of a folded value read at `Q` keeps the unreserved loans
    of the root (the `ResKept` premise of `Env.RetargetFacts.updateCur` for WRAP). -/
theorem Write.resKept_wrapAtDepth {root out c f' : Value} {Q P : PathElems} {T : String}
    {n : Nat} {αs : List (Option Lifetime)} {θ₀ τ_b : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f') : root.ResKept out := by
  have hget : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hwK' : Write (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P)
      (.bot (some c) τ_b) (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
    .fieldAdt rfl hget rfl rfl hwP
  have hrK' : Read (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P) c :=
    .fieldAdt rfl hget rfl hrc
  exact hwK.resKept_of fun r hr => by
    obtain rfl := hr.det hrK
    exact hwK'.resKept_wrap hrK'

theorem Value.BoxBorrowAlong.foldedSpine :
    ∀ (P : PathElems) {v : Value}, v.BoxBorrowAlong P → v.FoldedSpineAlong P
  | [], _, _ => trivial
  | e :: P, v, h => by
      cases v with
      | box w =>
          cases e with
          | deref => exact Value.BoxBorrowAlong.foldedSpine P (v := w) h
          | _ => simp [Value.BoxBorrowAlong] at h
      | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
          cases e with
          | deref => exact Value.BoxBorrowAlong.foldedSpine P (v := w) h
          | _ => simp [Value.BoxBorrowAlong] at h
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨w, hw, hP⟩ := h
              exact ⟨w, hw, Value.BoxBorrowAlong.foldedSpine P hP⟩
          | _ => simp [Value.BoxBorrowAlong] at h
      | _ => simp [Value.BoxBorrowAlong] at h

theorem Env.WrapStepAtDepth.toF {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.WrapStepAtDepth D Δ Γ Ω Ω') : Env.WrapStepAtDepthF D Δ Γ Ω Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, hQ,
    hrK, hwK, hwfK, hP, hrc, hwP, hbot, h⟩ := h
  refine ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget,
    hQ.foldedSpine Q, hrK, hwK, hwfK, hP.structAlong P, hrc, hwP, fun T_d hT hk' => ?_, h⟩
  rw [← PathElems.toBCBB_eq_toBCS]
  exact hbot T_d hT hk'

/-- **One wrap at depth is a `Reorg-Subtype`** keeping the structural invariants and the BC view,
    given `Env.WrapStepPathLive`. -/
theorem Env.WrapStepAtDepth.reorg {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles)
    (h : Env.WrapStepAtDepth D Δ Γ Ω Ω') (hlive : Env.WrapStepPathLive D Γ Ω Ω')
    (hvv : Env.VariantsValid Γ Ω) :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors :=
  h.toF.reorg hwf hacyc hcc hlive hvv

/-! ### LOWER: lowering the header of an unanchored folded value (v17.6 R6.3) -/

/-- **LOWER** (`reports/bc3-hcs-design-v17.md` R6.3): the header lifetimes of an unanchored folded
    value may move along their declared variance (`LftComp`; for LOWER, `αs'[i] = ∅` where the
    variance is covariant or `αs[i]` is dead). LLBCα Subtype-Adt folded→folded, with the initial
    header `θ₀` kept and the fields Refl; the fields are re-checked against the new field types by
    `TypeDecl.fieldTypes_subtype`, and `θ₀ ⊑ T<αs'>` by transitivity. -/
theorem Subtype.lowerFoldedHeader {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {ad : Bool} {T : String} {n : Nat}
    {αs αs' : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), BC.LftComp Γ (T_d.lftVariance i) αs[i] (αs'[i]'(hlenα ▸ hi)))
    (hwf : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).WellFormed D Δ Γ Α ad) :
    (∀ Λ, Subtype D Δ Γ Α Λ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)
      (.adt T n false (some (αs', θ₀)) τs vs ηs none φ)) ∧
    (Value.adt T n false (some (αs', θ₀)) τs vs ηs none φ).WellFormed D Δ Γ Α ad := by
  obtain ⟨T_d', hT', hcons, hhdr, hτs, hn, hc1, hc2, hlen, hcompat, hty, hvs, hτwf⟩ := hwf
  cases hT.unique hT'
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hcompat hty
  obtain ⟨hαlen, hθ, hθwf, hsh⟩ := hhdr αs θ₀ rfl
  have hH : BC.Subtype D Δ.toBC Γ Α (.adt T (αs.map BC.LftVar.ofOpt) τs)
      (.adt T (αs'.map BC.LftVar.ofOpt) τs) :=
    .adtOld rfl rfl hT hlenα hα rfl fun _ _ => BC.SubtypeMV.refl_self
  have hok : BC.SubstWfOk D T_d Δ.toBC τs τs :=
    ⟨hD, hτs.symm, hτs.symm, fun v hv => (hτwf v hv).toL, fun v hv => (hτwf v hv).toL, rfl,
      fun v hv => (hτwf v hv).closed, fun v hv => (hτwf v hv).closed⟩
  have hfs := BC.TypeDecl.fieldTypesExists_subtype (Α := Α) (γs := ηs.map some) (n := n)
    (hD.consistent hT) (hD.wfVarianceCond hT) (hD.wellFormedCtors hT) (hD.wfCall hT) hok hlenα hα
    rfl (fun _ _ => BC.SubtypeMV.refl_self) hτwf hτwf
  have hlenF : (T_d.fieldTypesExists n αs' τs (ηs.map some)).length =
      (T_d.fieldTypesExists n αs τs (ηs.map some)).length := by
    simp only [BC.TypeDecl.length_fieldTypesExists]
  have hnew : ∀ k (hk : k < vs.length) (hk' : k < (T_d.fieldTypesExists n αs' τs (ηs.map some)).length),
      CompatType D vs[k] (T_d.fieldTypesExists n αs' τs (ηs.map some))[k] ∧
      HasType D Δ (Γ.killOpt none) Α vs[k] (T_d.fieldTypesExists n αs' τs (ηs.map some))[k] := by
    intro k hk hk'
    have hk₀ : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlenF ▸ hk'
    have hsub := hfs k hk₀
    refine ⟨.trans (hcompat k hk hk₀) (BC.Subtype.toCompat hD hsub
      (BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk₀)), ?_⟩
    exact BC.Subtype.trans (hty trivial k hk hk₀) hsub
  have hwf' : (Value.adt T n false (some (αs', θ₀)) τs vs ηs none φ).WellFormed D Δ Γ Α ad := by
    refine ⟨T_d, hT, by simp, fun a t h => ?_, hτs, hn, hc1, hc2, ?_, ?_, ?_, hvs, hτwf⟩
    · cases h
      exact ⟨hlenα ▸ hαlen, hθ, hθwf, BC.SharedSubtype.trans hD hθwf hsh hH.toShared⟩
    · simpa [hlenF] using hlen
    · simpa using fun k hk hk' => (hnew k hk hk').1
    · simpa using fun k hk hk' => (hnew k hk hk').2
  refine ⟨fun Λ => ?_, hwf'⟩
  refine .adt rfl rfl (by simp) (by simp) rfl (fun j _ => BC.Compat.reflOld rfl)
    (fun _ _ _ _ h h' => ?_) (fun _ => ⟨rfl, rfl⟩) (by simp) (by simp) (fun h => absurd rfl h)
    rfl (fun j _ => .refl rfl)
    (fun _ => ⟨T_d, αs', θ₀, rfl, by simp, hT, hlenα ▸ hαlen, hn, (hc2 rfl).1,
      fieldsσ_of_fieldTypesExists fun τf hτf j hj hj' => by
        subst hτf; exact (hnew j hj hj').2⟩)
  cases h
  cases h'
  refine ⟨rfl, ?_⟩
  simpa only [List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap] using hH

/-! ### NORM below a folded value (v17.6 §3.0, R6.3) -/

/-- The children of a mutable borrow do not depend on its current lifetime. -/
theorem Value.childAt_mutBorrow_view {ℓ : LoanId} {α₀ : Lifetime} {α β : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (e : PathElem) :
    (Value.mutBorrow ℓ α₀ β τ_p_0 τ_p w).childAt e = (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).childAt e := by
  cases e with
  | _ => rfl

/-- A mutable borrow node whose current lifetime is set to `∅` keeps the links of the old one. -/
theorem Value.mutBorrowLinked_norm {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (h : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).MutBorrowLinked D Δ Γ Ω) :
    (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).MutBorrowLinked D Δ Γ Ω := by
  intro Q ℓ' α_b₀ α_b τ_p_0' τ_p' v_c hr
  cases Q with
  | nil =>
      cases hr.det (.base rfl rfl)
      exact h (.base rfl rfl)
  | cons e Q =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      exact h (Read.cons_iff.mpr ⟨c, (Value.childAt_mutBorrow_view e) ▸ hc, hrc⟩)

/-- A mutable borrow node whose current lifetime is set to `∅` keeps the shared links. -/
theorem Value.sharedBorrowLinked_norm {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (h : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).SharedBorrowLinked D Δ Γ Ω) :
    (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).SharedBorrowLinked D Δ Γ Ω := by
  intro Q ℓ' β₀ τ₀ β τ hr
  cases Q with
  | nil => cases hr.det (.base rfl rfl)
  | cons e Q =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      exact h (Read.cons_iff.mpr ⟨c, (Value.childAt_mutBorrow_view e) ▸ hc, hrc⟩)

/-- **NORM at depth below a folded value** (`reports/bc3-hcs-design-v17.md` §3.0, R6.3): in the
    named binding `i`, the unanchored-or-not folded value `K` is read at `Q` along a folded spine;
    inside its field `k`, the mutable borrow at the loan spine `P` (`Value.LoanSpineAlong`) gets
    the current lifetime `∅` (Subtype-MutableBorrow, `LftGe α ∅`). The nodes on `P` with a hard
    initial lifetime (reserved loans) have it frozen or hidden (P37 (b) of the walk), in an outer
    frame only (`reports/bc3-inv-fp1326-residues.md` item 2 (d2): P37 is consumed only by
    `outer_revealed_covered`, which a current-frame step does not touch). Crossing
    an activated reserved borrow or loan (`act`) needs `α` dead (the re-check of its content
    against its stored type). The BC view of `K` (its header) is unchanged; the field re-check
    of the new field against `K`'s field type is the premise (R6.3 precision 1). -/
def Env.NormStepAtDepthF (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w f' : Value) (act : Bool),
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

/-- **One NORM at depth below a folded value is a `Reorg-Subtype`** keeping the structural
    invariants and the BC view. -/
theorem Env.NormStepAtDepthF.reorg {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles)
    (h : Env.NormStepAtDepthF D Δ Γ i Ω Ω') (hvv : Env.VariantsValid Γ Ω) :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
    f', act, hget, hQ, hrK, hwK, hwfK, hP, hact, hrc, hwP, -, hcwf, hre, rfl⟩ := h
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hHLf : vs[k].HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  -- the field: LLBCα subtyping and well-formedness
  have hsubf : ∀ Λ', Ω.loanSet ⊆ Λ' → Subtype D Δ Γh ΑK Λ' vs[k] f' := fun Λ' hΛ' =>
    Subtype.write_spine hD P hP (fun h _ => by
        rw [Value.toBC, Value.toBC]
        exact BC.SubtypeTF.mutBorrow_none_le_dead (hact h) hcwf.2.2.2.2)
      hwff hrc hwP (hrf.loanSet_subset.trans hΛ') fun _ _ =>
        .mutBorrow rfl rfl (BC.LftLe.deadLe (.emptyDead rfl)) (.reflOld rfl) (.refl rfl)
  have hnwf : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).WellFormed D Δ Γh
      (Value.alphaAt Γh ΑK vs[k] P) := by
    obtain ⟨-, h2⟩ := hcwf
    exact ⟨BC.LftLe.deadLe (.emptyDead rfl), h2⟩
  have hwff' : f'.WellFormed D Δ Γh ΑK :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hnwf
  have hfty : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Compat D f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
        BC.Subtype D Δ.toBC (Γh.killOpt ζ) ΑK f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d hT hk'
    obtain ⟨hcf, -⟩ := hfield T_d hT hk'
    exact ⟨.trans (BC.Compat.symm
      (Subtype.weak_compat (hsubf _ subset_rfl) hD (hwff.weak hD)).2) hcf, hre T_d hT hk'⟩
  obtain ⟨hwfK', -⟩ := Value.WellFormed.replaceFoldedField (Λ := Ω.loanSet) hwfK hk hfty
    hwff' hsubf
  -- the root
  have hto : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).toBC =
      (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).toBC := Value.toBC_wrapFoldedField k _
  have hs : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq hD Q hQ hrK hwK hto hwfRoot.to_allowDead (fun Λ' hΛ' =>
      (Value.WellFormed.replaceFoldedField (Λ := Λ') hwfK hk hfty hwff'
        fun Λ'' h => hsubf Λ'' (hΛ'.trans h)).2) _ subset_rfl
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs) hwfK'
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).AllValidLifetimes Γh :=
    halRoot.read hrK
  obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₅⟩ := halK
  have half : vs[k].AllValidLifetimes Γh := vav_getElem ha₅ k hk
  have half' : f'.AllValidLifetimes Γh := half.write hwP (by
    obtain ⟨h1, -, h3, h4, h5⟩ := half.read hrc
    exact ⟨h1, BC.LftValid_none, h3, h4, h5⟩)
  have halOut := halRoot.write hwK
    (show (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).AllValidLifetimes Γh from
      ⟨ha₁, ha₂, ha₃, ha₄, vav_set half' ha₅ k⟩)
  -- linkage
  have hmbK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).MutBorrowLinked D Δ Γh Ω :=
    hwf.mutBorrowLinked_hctx_of_envRead (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
  have hsbK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).SharedBorrowLinked D Δ Γh Ω :=
    hwf.sharedBorrowLinked_hctx_of_envRead (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
  have hmbf : vs[k].MutBorrowLinked D Δ Γh Ω := hwf.mutBorrowLinked_hctx_of_envRead hrf
  have hsbf : vs[k].SharedBorrowLinked D Δ Γh Ω := hwf.sharedBorrowLinked_hctx_of_envRead hrf
  have hrcE : EnvRead Ω ⟨i, (Q ++ [.field k]) ++ P⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    EnvRead.append hrf hrc
  have hmbf' : f'.MutBorrowLinked D Δ Γh Ω := hwP.mutBorrowLinked hmbf
    (Value.mutBorrowLinked_norm (hwf.mutBorrowLinked_hctx_of_envRead hrcE))
  have hsbf' : f'.SharedBorrowLinked D Δ Γh Ω := hwP.sharedBorrowLinked hsbf
    (Value.sharedBorrowLinked_norm (hwf.sharedBorrowLinked_hctx_of_envRead hrcE))
  have hmbK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).MutBorrowLinked
      D Δ Γh Ω := fun hr => by
    rcases Read.of_replaceFoldedField hk hr (fun _ _ _ _ _ _ _ _ _ h => by cases h) with
      ⟨Q', hQ'⟩ | ⟨R, hR⟩
    · exact hmbK hQ'
    · exact hmbf' hR
  have hsbK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).SharedBorrowLinked
      D Δ Γh Ω := fun hr => by
    rcases Read.of_replaceFoldedField hk hr (fun _ _ _ _ _ _ _ _ _ h => by cases h) with
      ⟨Q', hQ'⟩ | ⟨R, hR⟩
    · exact hsbK hQ'
    · exact hsbf' hR
  have hmbOut : out.MutBorrowLinked D Δ Γh Ω :=
    hwK.mutBorrowLinked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead) hmbK'
  have hsbOut : out.SharedBorrowLinked D Δ Γh Ω :=
    hwK.sharedBorrowLinked (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead) hsbK'
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs halOut hwfOut hmbOut hsbOut
    (Value.ACKept.of_anchors (hwK.anchors_of_anchors hrK
      (Value.anchors_setField hk (hwP.anchors_of_anchors hrc ⟨id, id⟩))))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  exact ⟨Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive (hvv.update_write hget hwK Value.VariantsValid.foldedAdt)),
    hwf', hb.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed hacyc,
    hcc.update_subtype hl hs, Env.toBC_update_of_toBC hl (hwK.toBC_congr hrK hto),
    hb, hb.hidden_eq, hb.anchors_eq⟩

end BorrowCheck.LLBCA

end
