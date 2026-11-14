module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeadForms
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.NotSubject
public import BorrowCheck.LLBCA.Proofs.ProtWP2
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PmbAnchorsHidden

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # The invariant kit at the Reorg producers: generic transports (proof layer)

`reports/bc3-hcs-design-v17.md` R27.13, R27.16; `reports/bc3-w2-ki-reorg.md`. Proof-only.

The conjuncts `Env.SimKitB` (`pmb_anchors_hidden`, `phi_fold_exists`) at the
target of a producer of `Env.SimInvariant`, from those at its source:

* `Value.PhiFoldExists`: the value-level form of `phi_fold_exists`, and its transport along writes;
* `Env.SimKitB.of_noReads`: an environment with no mutable borrow, pinned mutable borrow nor `φ`-fold;
* `Env.SimKitB.of_ctx`: a step that only changes `Γ`, weakening `Γ^Ω`;
* `Env.SimKitH.of_noReads`, `Env.SimKitH.of_ctx` (R27.26 route (K)): the same for the kit
  `Env.SimKitH`. -/

/-! ### `phi_fold_exists`, value level -/

/-- The value-level form of `Env.PhiFoldExists`: every `φ`-fold read in `v` hides a lifetime. -/
def Value.PhiFoldExists (v : Value) : Prop :=
  ∀ (P : PathElems) (T : String) (n : Nat) (cons : Bool) (hdr : Option AdtHeader)
    (τs : List BC.Value) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime),
    Read v P (.adt T n cons hdr τs vs ηs ζ true) → ηs ≠ []

/-- `Env.PhiFoldExists` is the value-level form at every binding. -/
theorem Env.phiFoldExists_iff {Ω : Env} :
    Env.PhiFoldExists Ω ↔ ∀ b v, (b, v) ∈ Ω.bindings → v.PhiFoldExists := by
  constructor
  · intro h b v hm P T n cons hdr τs vs ηs ζ hr
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    exact h (π := ⟨i, P⟩) (.base (by simp [Env.lookup, hi]) hr)
  · intro h π T n cons hdr τs vs ηs ζ hr
    cases hr with
    | base hl hr =>
        obtain ⟨b, hm⟩ := Env.mem_bindings_of_lookup hl
        exact h b _ hm _ T n cons hdr τs vs ηs ζ hr

/-- The value-level form descends along reads. -/
theorem Value.PhiFoldExists.read {v c : Value} {P : PathElems} (h : v.PhiFoldExists)
    (hr : Read v P c) : c.PhiFoldExists :=
  fun Q T n cons hdr τs vs ηs ζ hc => h (P ++ Q) T n cons hdr τs vs ηs ζ (hr.append hc)

/-- A value read at a position of an environment with `phi_fold_exists` has the value-level
    form. -/
theorem Env.PhiFoldExists.envRead {Ω : Env} {π : Path} {v : Value} (h : Env.PhiFoldExists Ω)
    (hr : EnvRead Ω π v) : v.PhiFoldExists := by
  cases hr with
  | base hl hr₀ =>
      obtain ⟨b, hm⟩ := Env.mem_bindings_of_lookup hl
      exact (Env.phiFoldExists_iff.mp h b _ hm).read hr₀

/-- Inversion of a write whose result is an ADT value, below the root: the overwritten value was
    an ADT value with the same constructor, header, hidden lifetimes, anchor and `φ`. -/
theorem Write.adt_inv {old nt : Value} {S : PathElems} {T : String} {n : Nat} {cons : Bool}
    {hdr : Option AdtHeader} {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool}
    (hw : Write old S nt (.adt T n cons hdr τs vs ηs ζ φ)) (hS : S ≠ []) :
    ∃ vs₀, old = .adt T n cons hdr τs vs₀ ηs ζ φ := by
  cases hw with
  | base hp _ => exact absurd hp hS
  | fieldAdt hv _ _ hout _ =>
      subst hv
      injection hout with h₁ h₂ h₃ h₄ h₅ _ h₇ h₈ h₉
      subst h₁ h₂ h₃ h₄ h₅ h₇ h₈ h₉
      exact ⟨_, rfl⟩
  | _ => simp_all

/-- **Writes keep the value-level form of `phi_fold_exists`** when the written value has it. -/
theorem Value.PhiFoldExists.write {w w' nt : Value} {P : PathElems} (hw : Write w P nt w')
    (h : w.PhiFoldExists) (hnt : nt.PhiFoldExists) : w'.PhiFoldExists := by
  intro Q T n cons hdr τs vs ηs ζ hread
  rcases hw.read_cases hread with ⟨-, hr'⟩ | ⟨S, rfl, hn⟩ | ⟨S, rfl, hS, old, hro, hwo⟩
  · exact h Q T n cons hdr τs vs ηs ζ hr'
  · exact hnt S T n cons hdr τs vs ηs ζ hn
  · obtain ⟨vs₀, rfl⟩ := hwo.adt_inv hS
    exact h Q T n cons hdr τs vs₀ ηs ζ hro

/-- **Environment writes keep `phi_fold_exists`** when the written value has the value-level
    form. -/
theorem Env.PhiFoldExists.envWrite {Ω Ω' : Env} {π : Path} {nt : Value}
    (h : Env.PhiFoldExists Ω) (hw : EnvWrite Ω π nt Ω') (hnt : nt.PhiFoldExists) :
    Env.PhiFoldExists Ω' := by
  intro π' T n cons hdr τs vs ηs ζ hr
  rcases hw.read_cases hr with ⟨-, hr'⟩ | ⟨S, rfl, hn⟩ | ⟨S, hp, hS, old, hro, hwo⟩
  · exact h hr'
  · exact hnt S T n cons hdr τs vs ηs ζ hn
  · obtain ⟨vs₀, rfl⟩ := hwo.adt_inv hS
    exact h hro

/-- `phi_fold_exists` only reads the bindings. -/
theorem Env.PhiFoldExists.of_bindings {Ω Ω' : Env} (h : Env.PhiFoldExists Ω)
    (hb : ∀ b v, (b, v) ∈ Ω'.bindings → v.PhiFoldExists ∨ (b, v) ∈ Ω.bindings) :
    Env.PhiFoldExists Ω' :=
  Env.phiFoldExists_iff.mpr fun b v hm =>
    (hb b v hm).elim id fun hm' => Env.phiFoldExists_iff.mp h b v hm'

/-! ### The kit of an environment with no subject -/

/-- **The kit holds vacuously** in an environment with no pinned mutable borrow and no
    `φ`-fold. -/
theorem Env.SimKitB.of_noReads {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hpmb : ∀ {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c : BC.Value} {u : Value},
      ¬ EnvRead Ω π (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u))
    (hadt : ∀ {π : Path} {T : String} {n : Nat} {cons : Bool} {hdr : Option AdtHeader}
      {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime},
      ¬ EnvRead Ω π (.adt T n cons hdr τs vs ηs ζ true)) :
    Env.SimKitB D Δ Γ Ω :=
  ⟨fun _ _ _ _ _ _ _ _ hr => absurd hr hpmb, fun hr => absurd hr hadt⟩

/-! ### Steps that only change `Γ` -/

/-- **A step that only changes `Γ`** (Reorg-FreshLifetime, the weakenings of `Γ`) keeps the
    conjuncts, when the source has valid lifetimes (for `pmb_anchors_hidden`,
    `Env.PmbAnchorsHidden.of_valid`). -/
theorem Env.SimKitB.of_ctx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env}
    (hk : Env.SimKitB D Δ Γ Ω) (hval : Env.AllValidLifetimes Γ Ω) :
    Env.SimKitB D Δ Γ' Ω :=
  ⟨hk.pmbAnchorsHidden.of_valid hval rfl, hk.phiFoldExists⟩

/-! ### The kit `Env.SimKitH` (route (K), R27.26 §4) -/

/-- **`Env.SimKitB.of_noReads` for the kit**: with no mutable borrow, pinned mutable borrow nor
    `φ`-fold read in `Ω_H`, every conjunct of the kit is vacuous. -/
theorem Env.SimKitH.of_noReads {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env}
    (hmb : ∀ {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Value} {w : Value},
      ¬ EnvRead (Env.consAnonList held Ω) π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hpmb : ∀ {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c : BC.Value} {u : Value},
      ¬ EnvRead (Env.consAnonList held Ω) π (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u))
    (hadt : ∀ {π : Path} {T : String} {n : Nat} {cons : Bool} {hdr : Option AdtHeader}
      {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime},
      ¬ EnvRead (Env.consAnonList held Ω) π (.adt T n cons hdr τs vs ηs ζ true)) :
    Env.SimKitH D Δ Γ held Ω :=
  have hk : Env.SimKitB D Δ Γ (Env.consAnonList held Ω) := Env.SimKitB.of_noReads hpmb hadt
  ⟨hk.pmbAnchorsHidden, hk.phiFoldExists,
    fun _ _ _ _ _ _ hr => absurd hr hmb⟩

/-- **A step that only weakens `Γ`, keeping its live lifetimes, keeps the kit** (the
    `Env.SimKitH` form of `Env.SimKitB.of_ctx`): `Γ ≤ Γ'` with no more live lifetimes and more
    frozen ones, `Γ^(Ω_H) ≤ Γ'^(Ω_H)`. The stored forms move along `Γ^(Ω_H) ≤ Γ'^(Ω_H)`; the class
    of `outer_prot_forms` (protected, not frozen) shrinks. -/
theorem Env.SimKitH.of_ctx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {held : List Value}
    {Ω : Env} (hk : Env.SimKitH D Δ Γ held Ω)
    (hval : Env.AllValidLifetimes Γ (Env.consAnonList held Ω))
    (hle : BC.Ctx.Le (Env.hctx Γ (Env.consAnonList held Ω)) (Env.hctx Γ' (Env.consAnonList held Ω)))
    (hfr : Γ.frozen ⊆ Γ'.frozen) (hlive : Γ'.live ⊆ Γ.live) :
    Env.SimKitH D Δ Γ' held Ω := by
  have hfz : Γ.frozen ∪ Env.frz Γ (Env.consAnonList held Ω) ⊆
      Γ'.frozen ∪ Env.frz Γ' (Env.consAnonList held Ω) :=
    Finset.union_subset_union hfr (Env.frz_mono_of_sub hfr (fun _ h => h) (fun _ h => h))
  refine ⟨hk.pmbAnchorsHidden.of_valid hval rfl, hk.phiFoldExists,
    fun π_b ℓ α₀ τ_p_0 τ_p w hr hex ho hvis hh hp hnf =>
      HasType.mono hle (hk.outerProtForms π_b ℓ α₀ τ_p_0 τ_p w hr hex ho hvis hh
        (Env.prot_mono_of_anchors hlive (fun _ h => h) hp) fun h => hnf (hfz h))⟩

/-! ### Writes touching no borrow -/

/-- **A write whose target reads its pinned mutable borrows at positions disjoint from the written
    one** (the replaced subtree holds none, and none lies above it), and which keeps the folds,
    keeps the kit, if the written value has `phi_fold_exists`. -/
theorem Env.SimKitB.envWrite_disjoint {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {π : Path} {old nv : Value} (hk : Env.SimKitB D Δ Γ Ω) (hw : EnvWrite Ω π nv Ω')
    (hr : EnvRead Ω π old) (hfolds : nv.folds = old.folds)
    (hpmb : ∀ {q : Path} {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c : BC.Value} {u : Value},
      EnvRead Ω' q (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u) → Path.Disjoint π q)
    (hpfe : nv.PhiFoldExists) :
    Env.SimKitB D Δ Γ Ω' := by
  have hW : Env.hctx Γ Ω' = Env.hctx Γ Ω := hw.hctx_eq hr hfolds
  refine ⟨?_, Env.PhiFoldExists.envWrite hk.phiFoldExists hw hpfe⟩
  · refine Env.pmbAnchorsHidden_iff_in.mpr ?_
    rw [hW]
    intro b v hm Q ℓ α₀ β τ_p_0 τ_p τ_c u hrd hα
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    have hrd' : EnvRead Ω' ⟨i, Q⟩ (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u) :=
      .base (by simp [Env.lookup, hi]) hrd
    exact hk.pmbAnchorsHidden _ ℓ α₀ β τ_p_0 τ_p τ_c u ((hw.read_disjoint (hpmb hrd')).mp hrd') hα

/-- A read of the target of a write of a leaf at a visible position, of a value other than the
    leaf through whose content no position is visible (a mutable or pinned mutable borrow), is at a
    position disjoint from the written one. -/
theorem EnvWrite.disjoint_of_visibleLeaf {Ω Ω' : Env} {π q : Path} {nv v : Value}
    (hw : EnvWrite Ω π nv Ω') (hvis : Ω.VisiblePath π) (hln : ∀ e, nv.childAt e = none)
    (hrq : EnvRead Ω' q v) (hne : v ≠ nv) (hnv : ∀ e S, ¬ v.VisibleAlong (e :: S)) :
    Path.Disjoint π q := by
  have hnoext : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := by
    intro e S he
    have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs he
    simp at h'
  rcases hw.read_cases hrq with ⟨hd, -⟩ | ⟨S, -, hS⟩ | ⟨S, hπ, hS, -⟩
  · exact hd
  · exact absurd (Read.leaf_eq hln hS) hne
  · have hvis' : Ω'.VisiblePath π := (hw.visiblePath_iff π hnoext).mpr hvis
    rw [hπ] at hvis'
    obtain ⟨-, hvS⟩ := (hrq.visiblePath_append S).mp hvis'
    cases S with
    | nil => exact absurd rfl hS
    | cons e S => exact absurd hvS (hnv e S)

/-- A leaf other than a `φ`-fold has `phi_fold_exists`. -/
theorem Value.PhiFoldExists.of_leaf {v : Value} (hln : ∀ e, v.childAt e = none)
    (hna : ∀ {T : String} {n : Nat} {cons : Bool} {hdr : Option AdtHeader} {τs : List BC.Value}
      {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime},
      v ≠ .adt T n cons hdr τs vs ηs ζ true) :
    v.PhiFoldExists :=
  fun _ _ _ _ _ _ _ _ _ hr => absurd (Read.leaf_eq hln hr).symm hna

/-! ### Steps changing one named binding of the current frame -/

/-- A dead mutable borrow read at a position visible in its binding has a BC header (its own
    view). -/
theorem Env.BCHeaderAt.of_visible_mutBorrow {D : BC.DeclCtx} {Ω : Env} {π : Path}
    {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Value} {w : Value}
    (hv : Ω.VisibleInBinding π) (hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) :
    Ω.BCHeaderAt D π none τ_p w.toBC :=
  .visible hv hr (by simp [Value.toBC])

/-- **A write of a leaf over a leaf at a visible position** (the retagging of a literal by a fresh
    symbol) keeps the conjuncts. -/
theorem Env.SimKitB.leafWrite {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {π : Path} {old nv : Value} (hk : Env.SimKitB D Δ Γ Ω) (hw : EnvWrite Ω π nv Ω')
    (hr : EnvRead Ω π old) (hvis : Ω.VisiblePath π)
    (hln : ∀ e, nv.childAt e = none) (hfolds : nv.folds = old.folds)
    (hnpmb : ∀ {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Value}
      {u : Value}, Value.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u ≠ nv)
    (hpfe : nv.PhiFoldExists) :
    Env.SimKitB D Δ Γ Ω' := by
  have hW : Env.hctx Γ Ω' = Env.hctx Γ Ω := hw.hctx_eq hr hfolds
  refine ⟨?_, Env.PhiFoldExists.envWrite hk.phiFoldExists hw hpfe⟩
  · refine Env.pmbAnchorsHidden_iff_in.mpr ?_
    rw [hW]
    intro b v hm Q ℓ α₀ β τ_p_0 τ_p τ_c u hrd hα
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    have hrd' : EnvRead Ω' ⟨i, Q⟩ (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u) :=
      .base (by simp [Env.lookup, hi]) hrd
    have hd := hw.disjoint_of_visibleLeaf hvis hln hrd' hnpmb
      (fun e S => by simp [Value.visibleAlong_cons, Value.visibleChildAt])
    exact hk.pmbAnchorsHidden _ ℓ α₀ β τ_p_0 τ_p τ_c u ((hw.read_disjoint hd).mp hrd') hα

end BorrowCheck.LLBCA

end
