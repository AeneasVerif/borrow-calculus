module

public import BorrowCheck.BL.Typing.View
public import BorrowCheck.BL.Typing.ViewAtom
public import BorrowCheck.BL.Logic.Islands
public import BorrowCheck.BL.Spec.Interp
public import BorrowCheck.BL.Typing.BCLevel
public import BorrowCheck.BL.Sem.CodeLoc
public import BorrowCheck.BL.Spec.InterpLft
public import BorrowCheck.BL.Spec.SoundMove
public import BorrowCheck.BL.Sem.SeenI
public import BorrowCheck.BL.Spec.InterpCall
public import BorrowCheck.BL.Spec.SoundEndAdt
public import BorrowCheck.BL.Spec.FnRealize
public import BorrowCheck.BL.Spec.FnReadOk
public import BorrowCheck.BL.Spec.FnCodesSubst
public import BorrowCheck.BL.Spec.FnServeOpen
public import BorrowCheck.BL.Spec.SolidIn
public import BorrowCheck.BL.Sem.CopyI
public import BorrowCheck.BL.Sem.CopyRdLoc
public import BorrowCheck.BL.Sem.OwnRefinePureLoc
public import BorrowCheck.BL.Spec.HerMap

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

/-! L5, the clock: BC's lifetime context read on the registry. `ClGo ι F Γ P`: the clock reads `Γ` under
    `ι`, inside the interface `F` agreed with the caller, and `P` is the whole registry. Every world,
    counter and `View` stays inside this file. -/

set_option linter.concreteInstances false

namespace BorrowCheck.BL.Clock

variable [Adts]

open Iris Iris.BI BorrowCheck.BC BorrowCheck.BL.Timed BorrowCheck.BL.IslandsI FromBC
open Islands2 (Codes)

/-- What a caller and its callee agree on: the frozen names, the caller's world at the call, and the
    level below which every atom is the caller's. -/
structure Iface where
  names : Finset Lifetime
  base : World
  level : Nat

/-- A world with one dead atom `0` and every other atom fresh. -/
def startW : World where
  le := (· = ·)
  dead := {0}
  le_refl _ := rfl
  le_trans := Eq.trans
  dead_down h ha := h ▸ ha

/-- The interface of `main`: nothing frozen, nothing below. -/
def Iface.top : Iface := ⟨∅, startW, 0⟩

/-- `Returns ι Γ F Γf F'`: `F'` is the interface of a callee with context `Γf` entered from the clock
    `ι, F, Γ`. -/
def Returns (ι : Interp CAtom) (Γ : LftCtx) (F : Iface) (Γf : LftCtx) (F' : Iface) : Prop :=
  F'.names = Γf.live ∧ BL.View (catom ∘ ι.lft) Γ F.names F.base F.level F'.level F'.base

/-- The atoms of the lifetimes that end with `Α`: those of the live lifetimes below `Α`. -/
def ended (ι : Interp CAtom) (Γ : LftCtx) (Α : Finset Lifetime) : Finset Atom :=
  open Classical in (Γ.live.filter fun β => ∃ α ∈ Α, LftLe Γ (some β) (some α)).image fun β => (ι.lft (some β)).atom

/-- The naming of a callee: its lifetimes name the atoms of the actuals, every other name the empty lifetime. -/
def callLft (ι : Interp CAtom) (act : Lifetime → Lifetime) (L : Finset Lifetime) : Option Lifetime → CAtom :=
  callNaming ι.lft act L

universe uG

variable {GF : BundledGFunctors.{uG, uG, uG}} {C : Type} [DecidableEq C] [Codes World C] [IslandsTok GF C]
  {interp : C → tProp GF C} {X₀ : Type} [Islands2.Seat.SeatCodes C X₀] [IslandsG GF C interp]

/-- The clock reads `Γ` under `ι` inside `F`, and `P` is the whole registry (the OPEN form: the reader's token is
    not hidden). -/
def ClGo (ι : Interp CAtom) (F : Iface) (Γ : LftCtx) (P : tProp GF C) : IProp GF :=
  iprop(∃ w hi, ⌜BL.View (catom ∘ ι.lft) Γ F.names F.base F.level hi w⌝ ∗ Cl w P)

variable {ι ι' : Interp CAtom} {F F' : Iface} {Γ Γ' Γf : LftCtx} {P Q : tProp GF C} {R : IProp GF}
  {Α : Finset Lifetime} {α β : Lifetime}

section Internal

private theorem clGo_intro {w : World} {hi : Nat} (hv : BL.View (catom ∘ ι.lft) Γ F.names F.base F.level hi w) :
    Cl w P ⊢ ClGo ι F Γ P := by
  unfold ClGo
  iintro Hc
  iexists w, hi
  isplitr
  · ipureintro; exact hv
  · iexact Hc

private theorem clGo_elim {Q' : IProp GF}
    (h : ∀ w hi, BL.View (catom ∘ ι.lft) Γ F.names F.base F.level hi w → Cl w P ⊢ Q') : ClGo ι F Γ P ⊢ Q' := by
  unfold ClGo
  iintro ⟨%w, %hi, %hv, Hc⟩
  iapply (h w hi hv)
  iexact Hc

private theorem clGo_now {φ : World → Prop}
    (hφ : ∀ w hi, BL.View (catom ∘ ι.lft) Γ F.names F.base F.level hi w → φ w) :
    ClGo ι F Γ P ⊢ ClGo ι F Γ iprop(now φ ∗ P) :=
  clGo_elim fun _ _ hv => IslandsG.get.trans <|
    (IslandsG.cl_mono (sep_mono_left (now_mono fun _ e => e ▸ hφ _ _ hv))).trans (clGo_intro hv)

end Internal

/-! ## Structure -/

theorem clGo_mono (h : P ⊢ Q) : ClGo ι F Γ P ⊢ ClGo ι F Γ Q :=
  clGo_elim fun _ _ hv => (IslandsG.cl_mono h).trans (clGo_intro hv)

theorem clGo_run : ClGo ι F Γ (upd (interp := interp) P) ⊢ |==> ClGo ι F Γ P :=
  clGo_elim fun _ _ hv => IslandsG.run.trans (BIUpdate.mono (clGo_intro hv))

theorem clGo_embed : ClGo ι F Γ iprop(liftI R ∗ P) ⊣⊢ R ∗ ClGo ι F Γ P := by
  constructor
  · exact clGo_elim fun _ _ hv => IslandsG.cl_embed.mp.trans (sep_mono_right (clGo_intro hv))
  · iintro ⟨HR, Hc⟩
    unfold ClGo
    icases Hc with ⟨%w, %hi, %hv, Hc⟩
    iexists w, hi
    isplitr
    · ipureintro; exact hv
    · iapply IslandsG.cl_embed.mpr
      isplitl [HR]
      · iexact HR
      · iexact Hc

/-- The sealed state commutes with an existential over the universe of the propositions: a law of the model not
    yet in the interface, taken as a hypothesis by the lemmas that need it (to be discharged in one place). -/
def ClExists.{u} (GF : BundledGFunctors.{u, u, u}) (C : Type) [DecidableEq C] [Codes World C] [IslandsTok GF C]
    (interp : C → tProp GF C) {X₀ : Type} [Islands2.Seat.SeatCodes C X₀] [IslandsG GF C interp] : Prop :=
  ∀ (w : World) (X : Type u) (P : X → tProp GF C), Cl (interp := interp) w iprop(∃ x, P x) ⊢ ∃ x, Cl (interp := interp) w (P x)

theorem clExists : ClExists GF C interp := fun _ _ _ => IslandsI.cl_exists

theorem clGo_existsU (hE : ClExists GF C interp) {X : Type uG} {P : X → tProp GF C} :
    ClGo ι F Γ iprop(∃ x, P x) ⊢ ∃ x, ClGo ι F Γ (P x) :=
  clGo_elim fun w _ hv => (hE w X P).trans (exists_mono fun _ => clGo_intro hv)

theorem clGo_exists (hE : ClExists GF C interp) {X : Type} {P : X → tProp GF C} :
    ClGo ι F Γ iprop(∃ x, P x) ⊢ ∃ x, ClGo ι F Γ (P x) :=
  (clGo_mono (exists_elim fun x => exists_intro (Ψ := fun y : ULift.{uG} X => P y.down) ⟨x⟩)).trans <|
    (clGo_existsU hE).trans (exists_elim fun y => exists_intro (Ψ := fun x => ClGo ι F Γ (P x)) y.down)

/-! ## Facts -/

theorem clGo_alive (hα : LftLive Γ α) : ClGo ι F Γ P ⊢ ClGo ι F Γ iprop(Timed.alive (ι.lft (some α)).atom ∗ P) :=
  clGo_now fun _ _ hv => hv.alive_name hα

/-- Every live lifetime of `Γ` is alive, every dead one dead. -/
def Lives (ι : Interp CAtom) (Γ : LftCtx) : tProp GF C :=
  iprop(□ (∀ α, ⌜LftLive Γ α⌝ → Timed.alive (ι.lft (some α)).atom) ∗ □ (∀ a, ⌜LftDead Γ a⌝ → Timed.dead (ι.lft a).atom))

instance lives_persistent : Persistent (Lives (GF := GF) (C := C) ι Γ) := by unfold Lives; infer_instance
instance lives_affine : Affine (Lives (GF := GF) (C := C) ι Γ) := by unfold Lives; infer_instance

theorem clGo_lives : ClGo ι F Γ P ⊢ ClGo ι F Γ iprop(Lives ι Γ ∗ P) := by
  refine (clGo_now (φ := fun w => ∀ a, LftDead Γ a → (ι.lft a).atom ∈ w.dead) fun _ _ hv a ha => (hv.dead a).mpr ha).trans
    ((clGo_now (φ := fun w => ∀ α, LftLive Γ α → (ι.lft (some α)).atom ∉ w.dead)
      fun _ _ hv _ hα => hv.alive_name hα).trans (clGo_mono ?_))
  unfold Lives Timed.alive Timed.dead
  iintro ⟨#H, #H', HP⟩
  iframe HP
  isplitl []
  · imodintro
    iintro %α %hα
    have h : now (fun w => ∀ α, LftLive Γ α → (ι.lft (some α)).atom ∉ w.dead) ⊢@{tProp GF C}
        now (fun w => (ι.lft (some α)).atom ∉ w.dead) := now_mono fun _ h => h α hα
    iapply h
    iexact H
  · imodintro
    iintro %a %ha
    have h : now (fun w => ∀ a, LftDead Γ a → (ι.lft a).atom ∈ w.dead) ⊢@{tProp GF C}
        now (fun w => (ι.lft a).atom ∈ w.dead) := now_mono fun _ h => h a ha
    iapply h
    iexact H'

theorem clGo_dead {a : Option Lifetime} (ha : LftDead Γ a) : ClGo ι F Γ P ⊢ ClGo ι F Γ iprop(Timed.dead (ι.lft a).atom ∗ P) :=
  clGo_now fun _ _ hv => (hv.dead a).mpr ha

theorem clGo_incl {b : Option Lifetime} (hα : LftLive Γ α) (hl : LftLe Γ (some α) b) :
    ClGo ι F Γ P ⊢ ClGo ι F Γ iprop(Timed.incl (ι.lft (some α)).atom (ι.lft b).atom ∗ P) :=
  clGo_now fun _ _ hv => by
    obtain ⟨δ, rfl, -⟩ := hl.live_right α rfl hα
    exact hv.le_name hα hl

/-! ## Reorganisations -/

theorem clGo_equiv (h₁ : LftCtx.Le Γ Γ') (h₂ : LftCtx.Le Γ' Γ) : ClGo ι F Γ P ⊢ ClGo ι F Γ' P :=
  clGo_elim fun _ _ hv => clGo_intro (hv.equiv h₁ h₂)

private theorem view_killT {ρ : Option Lifetime → Atom} {I : Finset Lifetime} {w₀ w : World} {m hi : Nat}
    (h : BL.View ρ Γ I w₀ m hi w) (hno : NoOutliveFrozen Γ Α) {A : Finset Atom}
    (hA : ∀ x, x ∈ A ↔ x ∈ killed ρ Γ Α) :
    BL.View ρ (Γ.kill Α) I w₀ m hi (killT A w) := by
  have hw : killT A w = w.kill {x | x ∈ killed ρ Γ Α} := by
    show w.kill {x | x ∈ A.toList} = _
    congr 1; ext x; simp [hA]
  rw [hw]
  exact h.kill hno

private theorem mem_ended {x : Atom} : x ∈ ended ι Γ Α ↔ x ∈ killed (catom ∘ ι.lft) Γ Α := by
  classical
  simp only [ended, Finset.mem_image, Finset.mem_filter, mem_killed]
  constructor
  · rintro ⟨β, ⟨hβ, hk⟩, e⟩; exact ⟨β, hβ, hk, e⟩
  · rintro ⟨β, hβ, hk, e⟩; exact ⟨β, ⟨hβ, hk⟩, e⟩

/-- Reorg-AddConstraint: the tick `constrain` on the atoms of `α ⊑ β`. -/
theorem clGo_constrain (hα : LftLive Γ α) (hβ : LftLive Γ β) :
    ClGo ι F Γ (tick (Islands.IWorld.constrain · (ι.lft (some α)).atom (ι.lft (some β)).atom) P) ⊢
      |==> ClGo ι F (Γ.addConstraint ⟨α, β⟩ hα hβ) P :=
  clGo_elim fun _ _ hv => (IslandsG.tick_constrain _ _ (hv.alive_name hβ)).trans <|
    BIUpdate.mono (clGo_intro (hv.addConstraint hα hβ))

/-! ## The start -/

/-- The clock of `main` from the registry at the start world: no live lifetime, every name read as the
    dead atom `0`. -/
theorem clGo_start (hl : Γ.live = ∅) (hι : ∀ a, (ι.lft a).atom = 0) : Cl startW P ⊢ ClGo ι Iface.top Γ P :=
  clGo_intro (hi := 1) {
    level := Nat.zero_le _
    iface := fun _ h => absurd h (Finset.notMem_empty _)
    loc := fun _ h => by simp [hl] at h
    inj := fun h => by simp [hl] at h
    dead := fun a => by
      show (ι.lft a).atom ∈ startW.dead ↔ _
      rw [hι]
      refine iff_of_true rfl ?_
      rcases a with _ | a
      · exact .emptyDead rfl
      · exact .dead rfl (by simp [hl])
    old := fun _ h => absurd h (Nat.not_lt_zero _)
    le := fun hx _ _ => by
      rcases hx with hx | ⟨_, hα, -⟩
      · exact absurd hx (Nat.not_lt_zero _)
      · simp [hl] at hα
    named := fun _ _ hy => by
      rcases hy with hy | ⟨_, hα, -⟩
      · exact absurd hy (Nat.not_lt_zero _)
      · simp [hl] at hα
    above := fun z hz => ⟨fun h => by have : z = 0 := h; omega, fun b hb => hb.elim Eq.symm id⟩ }

/-! ## Frames, agreement, and BC's type-level judgements read on the clock -/

private theorem view_frameOf {ρ : Option Lifetime → Atom} {Γ : LftCtx} {I : Finset Lifetime} {w₀ w : World}
    {m hi : Nat} (h : BL.View ρ Γ I w₀ m hi w) : FrameOf w₀ m w := by
  refine ⟨h.old, fun x y hx hy hxd hle => ?_⟩
  have hxd' : x ∉ w.dead := fun k => hxd ((h.old x hx).1 k)
  exact (h.le (.inl hx) (.inl hy) hxd').2 (.single (.inl ⟨hx, hy, hle⟩))

/-- The type arguments of `ι` agree with PL's substitution `σ` inside the interface `F`, and each has a head
    once every atom is dead. -/
structure AgreeI (D : DeclCtx) [AdtsDecls D] (Δ : TyVarCtx) (ι : Interp CAtom) (σ : Subst) (F : Iface) : Prop where
  shape : ∀ a ∈ Δ.names, ι.args.shp a = (σ.tyVars a).shape
  ground : ∀ a ∈ Δ.names, (σ.tyVars a).WellFormed D .empty
  frameH : ∀ a v, FrameOf F.base F.level v → (ι.args.ty a).SettlesH v
  forgetH : ∀ a, TyVarForget Δ a → ∀ v, FrameOf F.base F.level v → (ι.args.ty a).DroppableH v
  move : ∀ a, TyVarMove Δ a → ∀ v : World, (∀ x < F.level, x ∈ F.base.dead → x ∈ v.dead) → (ι.args.ty a).Movable v
  solid : ∀ a, (ι.args.ty a).silent (fun _ => true) = false
  copy : ∀ a, TyVarCopy Δ a → (ι.args.ty a).Dup
  codes : ∀ w : World, CodesOk ι w
  fin : ∃ vs : List String, ∀ a ∈ Δ.names, a ∈ vs
  reads : ReadsOn ι.args
  /-- The atoms of the type arguments' codes stay alive for the frame. -/
  codeLive : ∀ a, ∀ b ∈ ι.args.codeAtoms a, ∀ v, FrameOf F.base F.level v → Worlds.dead v b = false
  /-- The reference leaves on a copy route of a copyable type argument stay alive for the frame. -/
  copyRd : ∀ a, TyVarCopy Δ a → ∀ b, (ι.args.ty a).CopyRd b → ∀ v, FrameOf F.base F.level v → Worlds.dead v b = false
  /-- A variable with a forget bound is a variable of the context. -/
  forgetNames : ∀ a, TyVarForget Δ a → a ∈ Δ.names
  /-- Each variable of `Δ` has a reading of its code that satisfies BC's clauses for its bounds, in a context its
      naming models on the frames, its live names alive. -/
  readOk : ∀ a ∈ Δ.names, ∃ (τ : Ty) (ρ : Option Lifetime → CAtom) (Γa : LftCtx),
    CodeReading (ι.args.codeSk a) (ι.args.codeAtoms a) (ι.lft none) (ι.args.ty a) τ ρ ∧
    τ.resolveIte (fun _ _ => default) = τ ∧ none ∉ τ.slots ∧ τ.LiveLifetimes Γa ∧
    (∀ v, FrameOf F.base F.level v → Models ρ Γa v ∧ ∀ x ∈ Γa.live, Worlds.dead v (ρ (some x)) = false) ∧
    (TyVarMove Δ a → τ.Moveable D .empty) ∧ (TyVarCopy Δ a → Copyable D .empty τ) ∧
    (TyVarForget Δ a → Forgettable D .empty Γa ∅ false τ)

theorem AgreeI.forgetsHf {D : DeclCtx} [AdtsDecls D] {Δ : TyVarCtx} {σ : Subst} {w : World} (hA : AgreeI D Δ ι σ F)
    (hv : FrameOf F.base F.level w) : Sound.ForgetsHf Δ ι.args w := ⟨fun a ha => hA.forgetH a ha w hv,
  let ⟨vs, h⟩ := hA.fin; vs.finite_toSet.subset fun a ha => h a ha, hA.reads⟩

theorem AgreeI.aliveHf {D : DeclCtx} [AdtsDecls D] {Δ : TyVarCtx} {σ : Subst} {w : World} (hA : AgreeI D Δ ι σ F)
    (hv : FrameOf F.base F.level w) : Sound.ArgsAliveHf World CAtom ι.args w := fun a => hA.frameH a w hv

/-- `ι'` keeps the type arguments of `ι`, the atoms of the interface names and the atom of `∅`. -/
def Iface.Keeps (F : Iface) (ι ι' : Interp CAtom) : Prop :=
  ι'.args = ι.args ∧ (∀ α ∈ F.names, ι'.lft (some α) = ι.lft (some α)) ∧ ι'.lft none = ι.lft none

theorem Iface.Keeps.refl : F.Keeps ι ι := ⟨rfl, fun _ _ => rfl, rfl⟩

theorem Iface.Keeps.trans {ι'' : Interp CAtom} (h₁ : F.Keeps ι ι') (h₂ : F.Keeps ι' ι'') : F.Keeps ι ι'' :=
  ⟨h₂.1.trans h₁.1, fun α hα => (h₂.2.1 α hα).trans (h₁.2.1 α hα), h₂.2.2.trans h₁.2.2⟩

theorem AgreeI.keeps {D : DeclCtx} [AdtsDecls D] {Δ : TyVarCtx} {σ : Subst} (h : AgreeI D Δ ι σ F)
    (hk : F.Keeps ι ι') : AgreeI D Δ ι' σ F := by
  obtain ⟨l, A, s⟩ := ι'
  obtain ⟨e, -, h0⟩ := hk
  subst e
  exact ⟨h.shape, h.ground, h.frameH, h.forgetH, h.move, h.solid, h.copy,
    fun w => (h.codes w).congr rfl h0, h.fin, h.reads, h.codeLive, h.copyRd, h.forgetNames,
    fun a ha => by rw [h0]; exact h.readOk a ha⟩

theorem AgreeI.args_congr {D : DeclCtx} [AdtsDecls D] {Δ : TyVarCtx} {σ : Subst} {ι₁ ι₂ : Interp CAtom}
    (he : ι₁.args = ι₂.args) (h0 : ι₁.lft none = ι₂.lft none) (h : AgreeI D Δ ι₁ σ F) : AgreeI D Δ ι₂ σ F where
  shape a ha := by rw [← he]; exact h.shape a ha
  ground := h.ground
  frameH a v hv := by rw [← he]; exact h.frameH a v hv
  forgetH a ha v hv := by rw [← he]; exact h.forgetH a ha v hv
  move a ha v hv := by rw [← he]; exact h.move a ha v hv
  solid a := by rw [← he]; exact h.solid a
  copy a ha := by rw [← he]; exact h.copy a ha
  codes w := (h.codes w).congr he.symm h0.symm
  fin := h.fin
  reads := by rw [← he]; exact h.reads
  codeLive a b hb v hv := by rw [← he] at hb; exact h.codeLive a b hb v hv
  copyRd a ha b hb v hv := by rw [← he] at hb; exact h.copyRd a ha b hb v hv
  forgetNames := h.forgetNames
  readOk a ha := by rw [← he, ← h0]; exact h.readOk a ha

/-- The frame of a body in the interface `F`: every end it holds mentions only atoms below the level. -/
def frameI (F : Iface) (J₀ : tProp GF C) : tProp GF C :=
  only (fun _ e => (∀ a, e.supp (W := World) a → a < F.level) ∧ ∀ t, e ≠ Islands2.End.busy t) J₀

/-- `R` holds no busy end. -/
abbrev NoBusyT (R : tProp GF C) : Prop := R ⊢ only (fun _ e => ∀ t, e ≠ Islands2.End.busy t) R

theorem only_and_of {φ ψ : World → Islands2.End C → Prop} {R : tProp GF C} (h : R ⊢ only ψ R) :
    only φ R ⊢ only (fun w e => φ w e ∧ ψ w e) R := fun w f => by
  show Graded.only (φ w) (R w) f ⊢ Graded.only _ (R w) f
  rw [Graded.only_at, Graded.only_at]
  refine pure_elim_left fun h₁ => (h w f).trans ?_
  show Graded.only (ψ w) (R w) f ⊢ _
  rw [Graded.only_at]
  exact pure_elim_left fun h₂ => and_intro (pure_intro fun i hi => ⟨h₁ i hi, h₂ i hi⟩) .rfl

/-- An admissible frame: stable, and holding only ends below the level of the interface. -/
def Adm (F : Iface) (J : tProp GF C) : Prop := Stable J ∧ (J ⊢ frameI F J)

/-- The registry mentions boundedly many atoms: a law of the model (`Laws.supp_finite`, the ends held are
    finitely many) not yet in the interface, taken as a hypothesis by the call. -/
def ClBound.{u} (GF : BundledGFunctors.{u, u, u}) (C : Type) [DecidableEq C] [Codes World C] [IslandsTok GF C]
    (interp : C → tProp GF C) {X₀ : Type} [Islands2.Seat.SeatCodes C X₀] [IslandsG GF C interp] : Prop :=
  ∀ (w : World) (P : tProp GF C),
    Cl (interp := interp) w P ⊢ ∃ L : Nat, Cl (interp := interp) w (only (fun _ e => ∀ a, e.supp (W := World) a → a < L) P)

theorem clBound : ClBound GF C interp := fun _ _ => IslandsG.cl_bound

private theorem stable_onlyC {ψ : Islands2.End C → Prop} {P : tProp GF C} (h : Stable P) :
    Stable (only (fun _ e => ψ e) P) := fun w f =>
  hence_intro_at fun _ hv => and_intro and_elim_l (and_elim_r.trans ((at₂ h w f).trans (hence_at_le hv)))

theorem stable_frameI {J₀ : tProp GF C} (h : Stable J₀) : Stable (frameI F J₀) := stable_onlyC h

theorem adm_emp : Adm F (emp : tProp GF C) := ⟨stable_emp, only_emp.2⟩

theorem frameI_elim {J₀ : tProp GF C} : frameI F J₀ ⊢ J₀ := only_elim

theorem adm_noBusy {J : tProp GF C} (h : Adm F J) : NoBusyT J := h.2.trans (only_imp fun _ _ h => h.2)

theorem noBusyT_sep {A B : tProp GF C} (hA : NoBusyT A) (hB : NoBusyT B) : NoBusyT iprop(A ∗ B) :=
  (sep_mono hA hB).trans only_sep.2

/-- The atoms that newly die when `Α` ends were made inside the interface. -/
private theorem newly_local {w : World} {hi : Nat} (hv : BL.View (catom ∘ ι.lft) Γ F.names F.base F.level hi w)
    (hno : NoOutliveFrozen Γ Α) :
    ∀ a, Islands.Newly w (killT (ended ι Γ Α) w) a → a ∈ (Finset.range hi).filter (F.level ≤ ·) := fun a ⟨hd, hnd⟩ => by
  have hk := view_killT hv hno (A := ended ι Γ Α) fun _ => mem_ended
  have hd' : a ∈ (killT (ended ι Γ Α) w).dead := hd
  have hnd' : a ∉ w.dead := hnd
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (not_le.mp fun k => (hk.above a k).1 hd'), ?_⟩
  exact not_lt.mp fun k => hnd' ((hv.old a k).mpr ((hk.old a k).mp hd'))

private theorem frame_ready [Islands2.Laws World C] {J : tProp GF C} {w : World} {hi : Nat}
    (hv : BL.View (catom ∘ ι.lft) Γ F.names F.base F.level hi w) (hno : NoOutliveFrozen Γ Α) (hJ : Adm F J) :
    now (· = w) ∗ J ⊢ ready (ended ι Γ Α) (tick (killT (ended ι Γ Α)) J) :=
  sep_comm.1.trans <| (sep_mono (hJ.2.trans (only_imp fun _ e h a ha hs =>
      absurd (h.1 a hs) (not_lt.mpr (Finset.mem_filter.mp ha).2)))
    (now_mono fun _ e => e ▸ newly_local hv hno)).trans <|
    avoidN_ready.trans (only_mono (stable_tick (killT_infl _) hJ.1))

/-- `clGo_end` through a log held (C26). -/
theorem clGo_endX [Islands2.Laws World C] (hno : NoOutliveFrozen Γ Α) (Zs : List (Slot × C × Finset (Islands2.End C))) :
    ClGo ι F Γ iprop(evFin Zs ∗ readyX (ended ι Γ Α) Zs (tick (killT (ended ι Γ Α)) P)) ⊢ |==> ClGo ι F (Γ.kill Α) P :=
  clGo_elim fun _ _ hv => (tick_killX _ Zs).trans <| BIUpdate.mono <| clGo_intro <|
    view_killT hv hno fun _ => mem_ended

/-- `frame_ready` on any log (C26). -/
theorem frame_readyX [Islands2.Laws World C] {J : tProp GF C} {w : World} {hi : Nat}
    (hv : BL.View (catom ∘ ι.lft) Γ F.names F.base F.level hi w) (hno : NoOutliveFrozen Γ Α) (hJ : Adm F J)
    (Zs : List (Slot × C × Finset (Islands2.End C))) :
    now (· = w) ∗ J ⊢ readyX (ended ι Γ Α) Zs (tick (killT (ended ι Γ Α)) J) :=
  (frame_ready hv hno hJ).trans ready_readyX

/-- `clGo_endJ` through a log held: the frame is ready on the same log, no update (C26). -/
theorem clGo_endJX [Islands2.Laws World C] {J : tProp GF C} (hno : NoOutliveFrozen Γ Α) (hJ : Adm F J)
    (Zs : List (Slot × C × Finset (Islands2.End C))) :
    ClGo ι F Γ iprop((evFin Zs ∗ readyX (ended ι Γ Α) Zs (tick (killT (ended ι Γ Α)) P)) ∗ J) ⊢
      |==> ClGo ι F (Γ.kill Α) iprop(P ∗ J) :=
  clGo_elim fun w _ hv => IslandsG.get.trans <| (IslandsG.cl_mono (by
      iintro ⟨#Hw, ⟨HZ, HR⟩, HJ⟩
      ihave HJ' := (frame_readyX hv hno hJ Zs) $$ [HJ]
      · isplitl []; iexact Hw; iexact HJ
      isplitl [HZ]
      · iexact HZ
      · iapply (only_sep.2.trans (only_mono tick_sep.2) :
          readyX (ended ι Γ Α) Zs (tick (killT (ended ι Γ Α)) P) ∗ readyX (ended ι Γ Α) Zs (tick (killT (ended ι Γ Α)) J)
            ⊢ readyX (ended ι Γ Α) Zs (tick (killT (ended ι Γ Α)) iprop(P ∗ J)))
        isplitl [HR]; iexact HR; iexact HJ')).trans
    ((clGo_intro hv).trans (clGo_endX hno Zs))

/-- Reorg-FreshLifetime, the interface kept. -/
theorem clGo_freshK (hα : α ∉ Γ) :
    ClGo ι F Γ P ⊢ |==> ∃ a, ⌜F.Keeps ι { ι with lft := Function.update ι.lft (some α) a }⌝ ∗
      ClGo { ι with lft := Function.update ι.lft (some α) a } F (Γ.addLive α) P :=
  clGo_elim fun w hi hv => by
    refine ((IslandsG.fresh (Finset.range hi)).trans (BIUpdate.mono (exists_mono fun _ =>
      sep_mono_right (IslandsG.cl_mono only_elim)))).trans (BIUpdate.mono ?_)
    iintro ⟨%a, %ha, Hc⟩
    iexists ⟨a, 0⟩
    isplitr
    · ipureintro
      refine ⟨rfl, fun β hβ => Function.update_of_ne ?_ _ _, by simp⟩
      intro e
      cases Option.some_inj.mp e
      exact hα (Γ.frozenLive (hv.iface _ hβ).1)
    · iapply (clGo_intro (ι := { ι with lft := Function.update ι.lft (some α) ⟨a, 0⟩ })
        (by rw [Function.comp_update]; exact hv.fresh hα (not_lt.mp fun k => ha.1 (Finset.mem_range.mpr k))))
      iexact Hc

/-- Reorg-AddConstraint on a stable registry. -/
theorem clGo_constrainS (hα : LftLive Γ α) (hβ : LftLive Γ β) (hP : Stable P) :
    ClGo ι F Γ P ⊢ |==> ClGo ι F (Γ.addConstraint ⟨α, β⟩ hα hβ) P :=
  (clGo_mono (stable_tick (constrain_infl _ _) hP)).trans (clGo_constrain hα hβ)

private theorem clGo_addAll (hP : Stable P) : ∀ (cs : List LftConstraint) {Γ : LftCtx},
    (∀ c ∈ cs, c.shorter ∈ Γ.live ∧ c.longer ∈ Γ.live) →
    ClGo ι F Γ P ⊢ |==> ∃ Γc : LftCtx, ⌜Γc.live = Γ.live ∧ Γc.frozen = Γ.frozen ∧
      ∀ c, c ∈ Γc.constraints ↔ c ∈ Γ.constraints ∨ c ∈ cs⌝ ∗ ClGo ι F Γc P
  | [], Γ, _ => by
    iintro H
    imodintro
    iexists Γ
    isplitr
    · ipureintro; exact ⟨rfl, rfl, fun c => by simp⟩
    · iexact H
  | c :: cs, Γ, h => by
    have hc := h c List.mem_cons_self
    refine (clGo_constrainS (α := c.shorter) (β := c.longer) hc.1 hc.2 hP).trans
      ((BIUpdate.mono ((clGo_addAll hP cs (Γ := Γ.addConstraint ⟨c.shorter, c.longer⟩ hc.1 hc.2)
        fun d hd => h d (List.mem_cons_of_mem _ hd)).trans (BIUpdate.mono ?_))).trans BIUpdate.trans)
    iintro ⟨%Γc, %⟨hl, hf, hcs⟩, H⟩
    iexists Γc
    isplitr
    · ipureintro
      refine ⟨hl, hf, fun d => ?_⟩
      rw [hcs d]
      simp only [LftCtx.addConstraint, Finset.mem_insert, List.mem_cons]
      have : (⟨c.shorter, c.longer⟩ : LftConstraint) = c := rfl
      rw [this]
      tauto
    · iexact H

/-- More constraints on the same live lifetimes, on a stable registry: constrain ticks, no fresh atom (what
    `Eval-Loop` needs to enter its invariant). -/
theorem clGo_enter {Γ₂ : LftCtx} (hle : Γ.Le Γ₂) (hP : Stable P) : ClGo ι F Γ P ⊢ |==> ClGo ι F Γ₂ P := by
  have hl := le_live_eq hle
  refine (clGo_addAll hP Γ₂.constraints.toList fun c hc => by
    rw [← hl]; exact Γ₂.liveValid c (Finset.mem_toList.mp hc)).trans (BIUpdate.mono ?_)
  iintro ⟨%Γc, %h, H⟩
  obtain ⟨hl', hf, hcs⟩ := h
  iapply (clGo_elim (Γ := Γc) (P := P) fun _ _ hv => clGo_intro (hv.of_le hle hl'
    (fun α hα => hle.2.1 α (hf ▸ hα)) fun c => (hcs c).trans (by rw [Finset.mem_toList])))
  iexact H

/-! ### The bracket of a call at atoms -/

/-- Allocating below live atoms on the registry: a stable `P` survives the constraints `d ≼ b`. -/
theorem cl_below (hP : Stable P) (d : Atom) : ∀ (L : List Atom) {w : World}, (∀ b ∈ L, b ∉ w.dead) →
    Cl (interp := interp) w P ⊢ |==> Cl (w.below d L) P
  | [], _, _ => BIUpdate.intro
  | b :: L, w, h => by
    have hb := h b List.mem_cons_self
    refine ((IslandsG.cl_mono (stable_tick (constrain_infl d b) hP)).trans (IslandsG.tick_constrain d b hb)).trans
      ((BIUpdate.mono (cl_below hP d L (w := w.constrain d b) fun c hc => ?_)).trans BIUpdate.trans)
    rw [World.constrain_dead _ hb]
    exact h c (List.mem_cons_of_mem _ hc)

theorem cl_below' {L : List Atom} {w : World} (hP : L = [] ∨ Stable P) (d : Atom) (hL : ∀ b ∈ L, b ∉ w.dead) :
    Cl (interp := interp) w P ⊢ |==> Cl (w.below d L) P := by
  rcases hP with rfl | hP
  · exact BIUpdate.intro
  · exact cl_below hP d L hL

/-- Opening the bracket below atoms chosen at the clock's world (the atoms of a context that the world
    models there), the world also known to satisfy `ψ`, a fact the registry's content tells. -/
theorem clGo_openBracketWψ (hB : ClBound GF C interp) {ψ : World → Prop}
    (hψ : ∀ w, Cl (interp := interp) w P ⊢ ⌜ψ w⌝ ∗ Cl (interp := interp) w P)
    (L : World → List Atom) (hP : ∀ w, L w = [] ∨ Stable P)
    (hL : ∀ w hi, BL.View (catom ∘ ι.lft) Γ F.names F.base F.level hi w → ψ w → ∀ b ∈ L w, b ∉ w.dead) :
    ClGo ι F Γ P ⊢ |==> ∃ w d, ⌜BL.View (catom ∘ ι.lft) Γ F.names F.base F.level d w ∧ ψ w ∧
      (∀ b ∈ L w, b < d ∧ b ∉ w.dead)⌝ ∗
      Cl (interp := interp) (w.below d (L w)) (only (fun _ e => ∀ a, e.supp (W := World) a → a < d) P) :=
  clGo_elim fun w hi hv => by
    refine (hψ w).trans ?_
    iintro ⟨%hw, Hc⟩
    have key : Cl (interp := interp) w P ⊢ |==> ∃ w d, ⌜BL.View (catom ∘ ι.lft) Γ F.names F.base F.level d w ∧ ψ w ∧
        (∀ b ∈ L w, b < d ∧ b ∉ w.dead)⌝ ∗
        Cl (interp := interp) (w.below d (L w)) (only (fun _ e => ∀ a, e.supp (W := World) a → a < d) P) :=
     (hB w _).trans <| exists_elim fun Lb => by
        have hsum : ∀ (l : List Nat) (b : Nat), b ∈ l → b ≤ l.sum := by
          intro l
          induction l with
          | nil => intro b hb; exact absurd hb List.not_mem_nil
          | cons x l ih =>
            intro b hb
            rcases List.mem_cons.mp hb with rfl | hb
            · simp
            · have := ih b hb; simp only [List.sum_cons]; omega
        set d := max (max hi Lb) ((L w).sum + 1)
        have hv' := hv.raise ((le_max_left hi Lb).trans (le_max_left _ ((L w).sum + 1)))
        have hL' : ∀ b ∈ L w, b < d ∧ b ∉ w.dead := fun b hb =>
          ⟨lt_of_lt_of_le (Nat.lt_succ_of_le (hsum (L w) b hb)) (le_max_right _ _), hL w hi hv hw b hb⟩
        refine ((IslandsG.cl_mono (only_imp (φ := fun _ (e : Islands2.End C) => ∀ a, e.supp (W := World) a → a < Lb)
          (ψ := fun _ (e : Islands2.End C) => ∀ a, e.supp (W := World) a → a < d)
          fun _ _ h a ha => lt_of_lt_of_le (h a ha) ((le_max_right hi Lb).trans (le_max_left _ _)))).trans
          (cl_below' ((hP w).imp_right stable_onlyC) d fun b hb => (hL' b hb).2)).trans (BIUpdate.mono ?_)
        refine Entails.trans ?_ (exists_intro w)
        refine Entails.trans ?_ (exists_intro d)
        exact emp_sep.2.trans (sep_mono_left (pure_intro ⟨hv', hw, hL'⟩))
    iapply key
    iexact Hc

/-- Opening the bracket: the bound is raised above every end held, the bracket atom `d` is that bound,
    allocated below the given live atoms (old atoms of the frame or atoms of live names); no end held
    mentions `d`. The caller's view at `d` is kept as a fact for the return. -/
theorem clGo_openBracket (hB : ClBound GF C interp) {L : List Atom} (hP : L = [] ∨ Stable P)
    (hL : ∀ w hi, BL.View (catom ∘ ι.lft) Γ F.names F.base F.level hi w → ∀ b ∈ L, b ∉ w.dead) :
    ClGo ι F Γ P ⊢ |==> ∃ w d, ⌜BL.View (catom ∘ ι.lft) Γ F.names F.base F.level d w ∧ (∀ b ∈ L, b < d ∧ b ∉ w.dead)⌝ ∗
      Cl (interp := interp) (w.below d L) (only (fun _ e => ∀ a, e.supp (W := World) a → a < d) P) :=
  clGo_elim fun w hi hv => (hB w _).trans <| exists_elim fun Lb => by
    have hsum : ∀ (l : List Nat) (b : Nat), b ∈ l → b ≤ l.sum := by
      intro l
      induction l with
      | nil => intro b hb; exact absurd hb List.not_mem_nil
      | cons x l ih =>
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · simp
        · have := ih b hb; simp only [List.sum_cons]; omega
    set d := max (max hi Lb) (L.sum + 1)
    have hv' := hv.raise ((le_max_left hi Lb).trans (le_max_left _ (L.sum + 1)))
    have hL' : ∀ b ∈ L, b < d ∧ b ∉ w.dead := fun b hb =>
      ⟨lt_of_lt_of_le (Nat.lt_succ_of_le (hsum L b hb)) (le_max_right _ _), hL w hi hv b hb⟩
    refine ((IslandsG.cl_mono (only_imp (φ := fun _ (e : Islands2.End C) => ∀ a, e.supp (W := World) a → a < Lb)
      (ψ := fun _ (e : Islands2.End C) => ∀ a, e.supp (W := World) a → a < d)
      fun _ _ h a ha => lt_of_lt_of_le (h a ha) ((le_max_right hi Lb).trans (le_max_left _ _)))).trans
      (cl_below' (hP.imp_right stable_onlyC) d fun b hb => (hL' b hb).2)).trans (BIUpdate.mono ?_)
    iintro Hc
    iexists w, d
    isplitr
    · ipureintro; exact ⟨hv', hL'⟩
    · iexact Hc

/-- Entering the callee at atoms inside the bracket: its lifetimes frozen, at live atoms `bs` below `d + 1`
    (the bracket atom `d` included), related as its constraints ask in the allocation world; its frame is
    everything below `d + 1`. -/
theorem clGo_enterAt {w : World} {d : Nat} {L : List Atom} {bs : Lifetime → CAtom}
    (hv : BL.View (catom ∘ ι.lft) Γ F.names F.base F.level d w) (hL : ∀ b ∈ L, b < d ∧ b ∉ w.dead)
    (hfr : Γf.frozen = Γf.live) (hι : ι'.lft = atNaming bs (ι.lft none) Γf.live)
    (hb : ∀ α ∈ Γf.live, (bs α).atom < d + 1 ∧ (bs α).atom ∉ (w.below d L).dead)
    (hc : ∀ c ∈ Γf.constraints, (w.below d L).le (bs c.shorter).atom (bs c.longer).atom) :
    Cl (interp := interp) (w.below d L) P ⊢ ClGo ι' ⟨Γf.live, w.below d L, d + 1⟩ Γf P := by
  have hd₁ : (w.below d L).dead = w.dead := World.below_dead fun b hb' => (hL b hb').2
  have h0 : (ι.lft none).atom ∈ (w.below d L).dead := by rw [hd₁]; exact (hv.dead none).mpr (.emptyDead rfl)
  have hv' := View.callAt (Γf := Γf) (bs := catom ∘ bs) hfr h0 hb hc (hv.allocAt hL).2.2
  rw [← comp_atNaming, ← hι] at hv'
  exact clGo_intro hv'

/-- Closing the bracket without killing it: the callee, entered at level `d + 1` over the allocation world with
    its lifetimes at the atoms `bs`, has returned in a context included in its own; the bracket atom stays alive
    as junk and the caller's clock holds again, at the world and the bound the callee reached. No update, no
    guard. -/
theorem clGo_closeBracket {w : World} {d : Nat} {L : List Atom} {bs : Lifetime → CAtom} {Γ'' : LftCtx}
    {ι'' : Interp CAtom} {F' : Iface}
    (hv : BL.View (catom ∘ ι.lft) Γ F.names F.base F.level d w) (hL : ∀ b ∈ L, b < d ∧ b ∉ w.dead)
    (hF' : F' = ⟨Γf.live, w.below d L, d + 1⟩) (hb : ∀ α ∈ Γf.live, (bs α).atom < d + 1)
    (hc : ∀ c ∈ Γf.constraints, (w.below d L).le (bs c.shorter).atom (bs c.longer).atom)
    (hle : Γ''.Le Γf) (hρ : ∀ α ∈ Γf.live, ι''.lft (some α) = bs α) :
    ClGo ι'' F' Γ'' P ⊢ ClGo ι F Γ P := by
  subst hF'
  exact clGo_elim fun w' hi' hv' =>
    clGo_intro (hv.closeAtKeep (fun b hb' => (hL b hb').2) (View.retAt (a₀ := (ι.lft none).atom) (bs := catom ∘ bs)
      hb hc hv' hle fun α hα => congrArg Slot.atom (hρ α hα)))

/-- Reorg-CollapseLifetimes, the interface kept. -/
theorem clGo_collapseK {σ : Lifetime → Lifetime} (hmap : σ α = β) (heq : LftEq Γ (some α) (some β))
    (hfr : α ∉ Γ.frozen) (hfix : ∀ α' ≠ α, σ α' = α') :
    ClGo ι F Γ P ⊢ ⌜F.Keeps ι { ι with lft := collapseNaming α β ι.lft }⌝ ∗
      ClGo { ι with lft := collapseNaming α β ι.lft } F (Γ.substLifetimes σ) P :=
  clGo_elim fun _ hi hv => by
    iintro Hc
    isplitr
    · ipureintro
      exact ⟨rfl, fun γ hγ => collapseNaming_of fun e => by subst e; exact (hfr (hv.iface _ hγ).1).elim,
        by simp [collapseNaming]⟩
    · iapply (clGo_intro (ι := { ι with lft := collapseNaming α β ι.lft }) (hi := hi)
        (by rw [comp_collapseNaming]; exact hv.collapse hmap heq hfr hfix))
      iexact Hc

/-- Reorg-SubstLifetimes, the interface kept. -/
theorem clGo_substK {σ : Lifetime → Lifetime} (hσ : Function.Injective σ) (hf : ∀ α ∈ Γ.frozen, σ α = α) :
    ClGo ι F Γ P ⊢ ⌜F.Keeps ι { ι with lft := substNaming σ ι.lft }⌝ ∗
      ClGo { ι with lft := substNaming σ ι.lft } F (Γ.substLifetimes σ) P :=
  clGo_elim fun _ hi hv => by
    iintro Hc
    isplitr
    · ipureintro
      refine ⟨rfl, fun γ hγ => ?_, rfl⟩
      have k := substNaming_map (ρ := ι.lft) hσ (some γ)
      rwa [Option.map_some, hf γ (hv.iface γ hγ).1] at k
    · iapply (clGo_intro (ι := { ι with lft := substNaming σ ι.lft }) (hi := hi)
        (by rw [comp_substNaming]; exact hv.substNaming hσ hf))
      iexact Hc

section Types

open RawI

variable {Loc : Type} [LocGeom Loc] [DecidableEq Loc] {D : DeclCtx} [AdtsDecls D] {Δ : TyVarCtx} {s : Subst}

variable [IslandsTok GF (LCode Loc BCK BC.Shape)]
  {interpL : LCode Loc BCK BC.Shape → tProp GF (LCode Loc BCK BC.Shape)}
  [IslandsG GF (LCode Loc BCK BC.Shape) interpL] {PL : tProp GF (LCode Loc BCK BC.Shape)}

private theorem clGo_leAll {X : Type} {R : X → Prop} {r q : X → LCode Loc BCK BC.Shape}
    (h : ∀ w hi, BL.View (catom ∘ ι.lft) Γ F.names F.base F.level hi w → ∀ x, R x → Codes.le w (r x) (q x)) :
    ClGo ι F Γ PL ⊢ ClGo ι F Γ iprop(□ (∀ x, ⌜R x⌝ → leF (r x) (q x)) ∗ PL) :=
  (clGo_now (φ := fun w => ∀ x, R x → Codes.le w (r x) (q x)) h).trans <| clGo_mono <| sep_mono_left <|
    intuitionistically_intro <| forall_intro fun x => imp_intro_swap <| pure_elim_left fun hx =>
      (now_mono fun _ k => k x hx).trans (fact_of_stable fun _ _ hv k => Islands2.Laws.le_mono hv k)

/-- BC's subtyping, read on the clock: every subtyping judgement of `Γ` is an order between shares. -/
theorem clGo_subtype (ts : TypeSound D) (hA : AgreeI D Δ ι s F) :
    ClGo ι F Γ PL ⊢ ClGo ι F Γ iprop(□ (∀ (x : Ty × Ty × Loc), ⌜Subtype D Δ Γ ∅ x.1 x.2.1 ∧ x.1.WellFormed D Δ⌝ →
      leF (shareIn ι x.1, x.2.2) (shareIn ι x.2.1, x.2.2)) ∗ PL) :=
  clGo_leAll fun w _ hv _ hx => ⟨rfl, ts.subtype hx.1 hx.2 ι w (hA.forgetsHf (view_frameOf hv)) (hA.codes w) hv.models⟩

/-- BC's ending of lifetimes in a type, read on the clock. -/
theorem clGo_endLft (ts : TypeSound D) (hA : AgreeI D Δ ι s F) :
    ClGo ι F Γ PL ⊢ ClGo ι F Γ iprop(□ (∀ (x : Ty × Ty × Loc), ⌜Ty.EndLifetimes D Γ x.1 x.2.1 ∧ x.1.WellFormed D Δ⌝ →
      leF (shareIn ι x.1, x.2.2) (shareIn ι x.2.1, x.2.2)) ∗ PL) :=
  clGo_leAll fun w _ hv _ hx => ⟨rfl, (ts.endLft hx.1 (let ⟨vs, h⟩ := hA.fin; vs.finite_toSet.subset fun a ha => h a ha)
    hx.2 ι w hA.reads (hA.codes w) hv.models).1⟩

/-- BC's endability after ending `Α`, read on the clock: the shares settle once the atoms that end are dead. -/
theorem clGo_endable (ts : TypeSound D) (hA : AgreeI D Δ ι s F) (hno : NoOutliveFrozen Γ Α) :
    ClGo ι F Γ PL ⊢ ClGo ι F Γ iprop(□ (∀ (x : Ty × Loc), ⌜Ty.Endable D Δ (Γ.kill Α) x.1 ∧ x.1.WellFormed D Δ⌝ →
      settledAfter (ended ι Γ Α) (shareIn ι x.1, x.2)) ∗ PL) :=
  (clGo_now (φ := fun w => ∀ x : Ty × Loc, Ty.Endable D Δ (Γ.kill Α) x.1 ∧ x.1.WellFormed D Δ →
      Codes.settles (killT (ended ι Γ Α) w) ((shareIn ι x.1, x.2) : LCode Loc BCK BC.Shape))
    fun w _ hv x hx => by
      have hv' := view_killT hv hno fun _ => mem_ended
      exact ts.endable hx.1 hx.2 ι _ (hA.forgetsHf (view_frameOf hv')) (hA.codes _) (hA.aliveHf (view_frameOf hv'))
        hv'.models
        fun a hd => (hv'.dead a).mp (World.dead_iff.mp hd)).trans <| clGo_mono <| sep_mono_left <|
    intuitionistically_intro <| forall_intro fun x => imp_intro_swap <| pure_elim_left fun hx => now_mono fun _ k => k x hx

/-- Collapsing `α` into `β`: the shares of the context before are below their renaming after. -/
theorem clGo_collapse_le {σ : Lifetime → Lifetime} (hmap : σ α = β) (heq : LftEq Γ (some α) (some β))
    (hfix : ∀ α' ≠ α, σ α' = α') :
    ClGo ι F Γ PL ⊢ ClGo ι F Γ iprop(□ (∀ (x : Ty × Loc), leF (shareIn ι x.1, x.2)
      (shareIn { ι with lft := collapseNaming α β ι.lft } (x.1.substLifetimes σ), x.2)) ∗ PL) :=
  (clGo_leAll (R := fun _ => True) (r := fun x : Ty × Loc => (shareIn ι x.1, x.2))
    (q := fun x : Ty × Loc => (shareIn { ι with lft := collapseNaming α β ι.lft } (x.1.substLifetimes σ), x.2))
    fun w _ hv x _ => ⟨rfl, (shareIn_rename_deathEqH (ρ := collapseNaming α β ι.lft) (c := σ) (fun v hvv a => by
      rcases a with _ | z
      · show Worlds.dead v (collapseNaming α β ι.lft none) = Worlds.dead v (ι.lft none)
        rw [collapseNaming_none]
      by_cases e : z = α
      · subst e
        show Worlds.dead v (collapseNaming z β ι.lft (some (σ z))) = Worlds.dead v (ι.lft (some z))
        rw [hmap, collapseNaming_of fun e => e.symm]
        exact Bool.eq_iff_iff.mpr ⟨hv.models.le heq.1 v hvv, hv.models.le heq.2 v hvv⟩
      · show Worlds.dead v (collapseNaming α β ι.lft (some (σ z))) = Worlds.dead v (ι.lft (some z))
        rw [hfix z e, collapseNaming_of fun e' => (e e').elim]) x.1).2⟩).trans <| clGo_mono <| sep_mono_left <| intuitionistically_mono (forall_mono fun _ =>
      pure_imp_elim trivial)

/-- BC's moveability read on shares (the type-level stream's theorem, taken as a hypothesis). -/
def MoveSound (D : DeclCtx) [AdtsDecls D] : Prop :=
  ∀ {Δ : TyVarCtx} {τ : Ty}, Ty.Moveable D Δ τ → Sound.MoveSem World CAtom Δ τ

/-- BC's `Ty.Moveable`, read on the clock: the share is complete now. -/
theorem clGo_complete (ms : MoveSound D) (hA : AgreeI D Δ ι s F) {τ : Ty} (hm : Ty.Moveable D Δ τ) :
    ClGo ι F Γ PL ⊢ ClGo ι F Γ iprop(completeN (GF := GF) (Loc := Loc) (shareIn ι τ) ∗ PL) :=
  clGo_now fun w _ hv => (ms hm ι w (fun a ha => hA.move a ha w fun x hx hd => (hv.old x hx).2 hd)
    (World.dead_iff.mpr ((hv.dead none).mpr (.emptyDead rfl)))).complete

/-! ## The agreement of a callee -/

private theorem frameOf_trans {w₀ w v : World} {m n : Nat} (h₁ : FrameOf w₀ m w) (hmn : m ≤ n) (h₂ : FrameOf w n v) :
    FrameOf w₀ m v :=
  ⟨fun x hx => (h₂.1 x (lt_of_lt_of_le hx hmn)).trans (h₁.1 x hx), fun x y hx hy hxd hle =>
    h₂.2 x y (lt_of_lt_of_le hx hmn) (lt_of_lt_of_le hy hmn) (fun k => hxd ((h₁.1 x hx).1 k)) (h₁.2 x y hx hy hxd hle)⟩

private theorem models_frame {ρ : Option Lifetime → CAtom} {I : Finset Lifetime} {w₀ w v : World} {m hi n : Nat}
    (hv : BL.View (catom ∘ ρ) Γ I w₀ m hi w) (hle : hi ≤ n) (hf : FrameOf w n v) : Models ρ Γ v := by
  have hdv : ∀ {a}, LftDead Γ a → (ρ a).atom ∈ v.dead := fun hd =>
    (hf.1 _ (lt_of_lt_of_le (hv.naming_lt _) hle)).2 ((hv.dead _).2 hd)
  refine ⟨fun {a b} hl u hu hb => ?_, fun hd => World.dead_iff.2 (hdv hd)⟩
  by_cases hd : LftDead Γ a
  · exact Worlds.dead_mono hu (World.dead_iff.2 (hdv hd))
  obtain ⟨γ, rfl, hγ⟩ := LftLiveOpt.iff_exists.mp (LftLiveOpt.of_not_dead hd)
  obtain ⟨δ, rfl, -⟩ := hl.live_right γ rfl hγ
  have hw : w.le (ρ (some γ)).atom (ρ (some δ)).atom := hv.le_name hγ hl
  have hvl := hf.2 _ _ (lt_of_lt_of_le (hv.naming_lt _) hle) (lt_of_lt_of_le (hv.naming_lt _) hle) (hv.alive_name hγ) hw
  exact World.dead_iff.2 (u.dead_down (hu.1 _ _ hvl) (World.dead_iff.1 hb))

private theorem tyVarCopy_idx {f_d : FunDecl} {a : String} (h : TyVarCopy f_d.tyVarCtx a) :
    ∃ i, ∃ hi : i < f_d.typeVars.length, f_d.varIsCopy i = true ∧ a = f_d.typeVars[i] := by
  simp only [TyVarCopy, FunDecl.tyVarCtx, Set.mem_setOf_eq] at h
  rcases h with ⟨_, _, _, he⟩ | ⟨i, hi, hm, he⟩ | ⟨_, _, _, he⟩
  · exact absurd (TyVarConstraint.mk.inj he).2 (by decide)
  · exact ⟨i, hi, hm, (TyVarConstraint.mk.inj he).1⟩
  · exact absurd (TyVarConstraint.mk.inj he).2 (by decide)

/-- The callee's interpretation `ι.subst σc` agrees with PL's substitution of the call in an interface `F'` whose
    frames are frames of `F`, keep the deaths of `F`, kill the atom of `∅`, and model `Γ` through `ι.lft`, its
    live lifetimes alive. -/
theorem AgreeI.callOf [PLDecls D] (ts : TypeSound D) (ms : MoveSound D) (hA : AgreeI D Δ ι s F) {f_d : FunDecl}
    {αc αp : List (Option Lifetime)} {τs : List Ty} (hnd : f_d.typeVars.Nodup) (hτl : τs.length = f_d.typeVars.length)
    (hlive : ∀ j (hj : j < τs.length), Ty.LiveLifetimes Γ τs[j])
    (hwf : ∀ j (hj : j < τs.length), Ty.WellFormed D Δ τs[j])
    (hmove : ∀ j (hj : j < τs.length), f_d.varIsMove j = true → τs[j].Moveable D Δ)
    (hforget : ∀ j (hj : j < τs.length), f_d.varIsForget j = true → Forgettable D Δ Γ ∅ false τs[j])
    (hcopy : ∀ j (hj : j < τs.length), f_d.varIsCopy j = true → Copyable D Δ τs[j])
    (hsy : ∀ j (hj : j < τs.length), τs[j].symbolicIds = ∅)
    (hfr : ∀ v, FrameOf F'.base F'.level v → FrameOf F.base F.level v)
    (hdd : ∀ v : World, (∀ x < F'.level, x ∈ F'.base.dead → x ∈ v.dead) →
      ∀ x < F.level, x ∈ F.base.dead → x ∈ v.dead)
    (hn : ∀ v : World, (∀ x < F'.level, x ∈ F'.base.dead → x ∈ v.dead) → (ι.lft none).atom ∈ v.dead)
    (hal : ∀ α ∈ Γ.live, ∀ v, FrameOf F'.base F'.level v → Worlds.dead v (ι.lft (some α)) = false)
    (hmo : ∀ v, FrameOf F'.base F'.level v → Models ι.lft Γ v) :
    AgreeI D f_d.tyVarCtx (ι.subst (f_d.substParams αc τs)) (f_d.substParams αp (τs.map (Ty.subst s))) F' := by
  have hmem : ∀ τ ∈ τs, τ.WellFormed D Δ ∧ τ.LiveLifetimes Γ := fun τ hτ => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
    exact ⟨hwf j hj, hlive j hj⟩
  have hin : ∀ a ∈ f_d.typeVars, (f_d.substParams αc τs).tyVars a ∈ τs := fun a ha =>
    callSubst_tyVars_mem hτl ha
  have hget : ∀ i (hi : i < f_d.typeVars.length),
      (ι.subst (f_d.substParams αc τs)).args.ty f_d.typeVars[i] = shareIn ι (τs[i]'(hτl ▸ hi)) := fun i hi => by
    rw [Interp.subst_ty, callSubst_tyVars_get hnd hτl hi]
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a v hfv => ?_, fun a ha v hfv => ?_, fun a ha v hdv => ?_,
    fun a => shareIn_solid ι hA.solid _, fun a ha => ?_, fun v => ?_, ⟨f_d.typeVars, fun a ha => ha⟩,
    ReadsOn.subst (AdtsDecls.decls_eq (D := D) ▸ PLDecls.wf) hA.reads
      (let ⟨vs, h⟩ := hA.fin; vs.finite_toSet.subset fun a ha => h a ha) fun b => by
        by_cases hb : b ∈ f_d.typeVars
        · exact .inl (AdtsDecls.decls_eq (D := D) ▸ (hmem _ (hin b hb)).1)
        · exact .inr ⟨b, callSubst_tyVars_not hb⟩,
    fun a b hb v hfv => ?_, fun a ha b hb v hfv => ?_, fun a ha => by
      obtain ⟨i, hi, -, rfl⟩ := tyVarForget_idx ha
      exact List.getElem_mem hi, fun b hb => ?_⟩
  · have hw := (hmem _ (hin a ha)).1
    show ι.shapeOf _ = _
    rw [callSubst_tyVars_map (αs := αc) _ hτl ha, Interp.shapeOf, Ty.shape_subst]
    exact shapeSubst_shape_congr _ fun b hb => hA.shape b (allTypeVars_of_wellFormed hw b hb)
  · rw [callSubst_tyVars_map (αs := αc) _ hτl ha]
    exact (hmem _ (hin a ha)).1.subst_ground PLDecls.wf hA.ground
  · have hfv' := hfr v hfv
    by_cases ha : a ∈ f_d.typeVars
    · obtain ⟨hw, hl⟩ := hmem _ (hin a ha)
      exact Sound.settlesH_shareIn_live PLDecls.wf hw (fun α hα => hal α hα v hfv) (fun b => hA.frameH b v hfv') hl
    · rw [Interp.subst_ty, callSubst_tyVars_not ha, shareIn_var]
      exact hA.frameH a v hfv'
  · obtain ⟨i, hi, hf, rfl⟩ := tyVarForget_idx ha
    rw [hget i hi]
    exact ts.forget (hforget i (hτl ▸ hi) hf) (hwf i (hτl ▸ hi)) ι v
      (hA.forgetsHf (hfr v hfv)) (hA.codes v) (hmo v hfv)
  · obtain ⟨i, hi, hm, rfl⟩ := tyVarMove_idx ha
    rw [hget i hi]
    exact ms (hmove i (hτl ▸ hi) hm) ι v (fun b hb => hA.move b hb v (hdd v hdv)) (World.dead_iff.2 (hn v hdv))
  · obtain ⟨i, hi, hc, rfl⟩ := tyVarCopy_idx ha
    rw [hget i hi]
    exact Sound.dup_of_copyable (A := CAtom) PLDecls.wf (hcopy i (hτl ▸ hi) hc) (hwf i (hτl ▸ hi)).formed hA.copy
  · obtain ⟨vs, hvs⟩ := hA.fin
    refine CodesOk.subst (AdtsDecls.decls_eq (D := D) ▸ PLDecls.wf) (hA.codes v) hvs fun b => ?_
    by_cases hb : b ∈ f_d.typeVars
    · obtain ⟨j, hj, e⟩ := List.getElem_of_mem (hin b hb)
      exact .inl ⟨AdtsDecls.decls_eq (D := D) ▸ (hmem _ (hin b hb)).1, e ▸ hsy j hj,
        fun hn => Ty.slots_live _ (hmem _ (hin b hb)).2 none hn⟩
    · exact .inr ⟨b, callSubst_tyVars_not hb⟩
  · have hfv' := hfr v hfv
    simp only [Interp.subst_codeAtoms] at hb
    refine Ty.atomsIn_forall (P := fun b => Worlds.dead v b = false) _ (fun x hx => ?_)
      (fun c _ b hb => hA.codeLive c b hb v hfv') b hb
    by_cases ha : a ∈ f_d.typeVars
    · obtain ⟨-, hl⟩ := hmem _ (hin a ha)
      rw [← Ty.slots_resolveIte_eq_resolve] at hx
      have hlx := Ty.slots_live _ (Ty.LiveLifetimes.resolveIte ι.sym hl) x hx
      rcases x with _ | α
      · exact absurd hlx (by simp [LftLiveOpt])
      · exact hal α hlx v hfv
    · rw [callSubst_tyVars_not ha] at hx; simp [Ty.resolve, Ty.slots] at hx
  · have hfv' := hfr v hfv
    obtain ⟨i, hi, hc, rfl⟩ := tyVarCopy_idx ha
    rw [hget i hi] at hb
    have hj : i < τs.length := hτl ▸ hi
    rcases RawI.copyRd_of_step (fun _ hx => RawI.good_step PLDecls.wf hx) hb
      (.top (hcopy i hj hc) (Ty.LiveLifetimes.allValid _ (hlive i hj)) (hwf i hj).formed) with ⟨α, hα, rfl⟩ | ⟨c, hc', hr⟩
    · exact hal α hα v hfv
    · exact hA.copyRd c hc' b hr v hfv'
  · have hbv : b ∈ f_d.typeVars := by simpa [FunDecl.tyVarCtx, TyVarCtx.names] using hb
    obtain ⟨T, hT⟩ : ∃ T, (f_d.substParams αc τs).tyVars b = T := ⟨_, rfl⟩
    have hTm : T ∈ τs := hT ▸ hin b hbv
    obtain ⟨hTw, hTl⟩ := hmem T hTm
    obtain ⟨j₀, hj₀, hTj⟩ := List.getElem_of_mem hTm
    have hTs : T.symbolicIds = ∅ := hTj ▸ hsy j₀ hj₀
    have hidx : ∀ i (hi : i < f_d.typeVars.length), b = f_d.typeVars[i] → T = τs[i]'(hτl ▸ hi) :=
      fun i hi e => by rw [← hT, e, callSubst_tyVars_get hnd hτl hi]
    have hDA : Adts.decls = D := AdtsDecls.decls_eq
    have hD : D.WellFormed := PLDecls.wf
    have hDw : Adts.decls.WellFormed := hDA ▸ hD
    obtain ⟨vs, hvs⟩ := hA.fin
    have hTvΔ : ∀ a ∈ T.allTypeVars.toList, a ∈ Δ.names := fun a ha =>
      allTypeVars_of_wellFormed hTw a (Finset.mem_toList.1 ha)
    obtain ⟨θ, R, G, ρ, P⟩ := Packed.exists (D := D) (Δ := Δ) (ι := ι) (S := fun v => FrameOf F.base F.level v)
      T.allTypeVars.toList (Finset.nodup_toList _) (fun a ha => hA.readOk a (hTvΔ a ha)) (T.fullLifetimes ∪ Γ.live)
    have hTvs : ∀ a ∈ T.allTypeVars.toList, a ∈ vs := fun a ha => hvs a (hTvΔ a ha)
    have hUv : ∀ a ∈ T.allTypeVars, a ∈ T.allTypeVars.toList := fun a ha => Finset.mem_toList.2 ha
    have hUX : ∀ x ∈ T.fullLifetimes, x ∈ T.fullLifetimes ∪ Γ.live := fun x hx => Finset.mem_union_left _ hx
    have hΓX : ∀ x ∈ Γ.live, x ∈ T.fullLifetimes ∪ Γ.live := fun x hx => Finset.mem_union_right _ hx
    have hcode := P.code hTvs hUv hUX hTs
    have hTwA : T.WellFormed Adts.decls Δ := hDA ▸ hTw
    simp only [Interp.subst_codeSk, Interp.subst_codeAtoms, Interp.subst_ty, hT]
    refine ⟨_, ρ, LftCtx.unionOn Γ G T.allTypeVars.toList,
      ⟨P.wellFormed hDw hTwA hvs, hcode.1, hcode.2, P.h0, P.share hDw hTvs hvs hTwA hUv hUX hTs,
        (P.subst_sym T hTs).1⟩, (P.subst_sym T hTs).2 _, P.noneSlot hUX fun h => Ty.slots_live _ hTl none h,
      P.live hTvs hΓX hTl hUv hTs, P.models hΓX (fun v hv => hfr v hv) (fun v hv => ⟨hmo v hv, fun x hx => hal x hx v hv⟩),
      fun hm => ?_, fun hc => ?_, fun hf => ?_⟩
    · obtain ⟨i, hi, hmv, e⟩ := tyVarMove_idx hm
      have e' := hidx i hi e
      exact P.move hDA hvs (e' ▸ hmove i (hτl ▸ hi) hmv) hTw hUX
    · obtain ⟨i, hi, hcv, e⟩ := tyVarCopy_idx hc
      have e' := hidx i hi e
      exact P.copy hDA hvs (e' ▸ hcopy i (hτl ▸ hi) hcv) hTw hUX
    · obtain ⟨i, hi, hfv, e⟩ := tyVarForget_idx hf
      have e' := hidx i hi e
      exact P.forget hD hDA hvs (P.leExcept hΓX) hΓX hA.forgetNames
        (fun a ha hfa => P.forget_union hD hDA hΓX ha hfa) (e' ▸ hforget i (hτl ▸ hi) hfv) hTw

/-- The callee's interpretation `ι.subst σc` agrees with PL's substitution of the call, in the interface the call
    enters. -/
theorem AgreeI.call [PLDecls D] (ts : TypeSound D) (ms : MoveSound D) (hA : AgreeI D Δ ι s F) {f_d : FunDecl}
    {αc αp : List (Option Lifetime)} {τs : List Ty} (hnd : f_d.typeVars.Nodup) (hτl : τs.length = f_d.typeVars.length)
    (hlive : ∀ j (hj : j < τs.length), Ty.LiveLifetimes Γ τs[j])
    (hwf : ∀ j (hj : j < τs.length), Ty.WellFormed D Δ τs[j])
    (hmove : ∀ j (hj : j < τs.length), f_d.varIsMove j = true → τs[j].Moveable D Δ)
    (hforget : ∀ j (hj : j < τs.length), f_d.varIsForget j = true → Forgettable D Δ Γ ∅ false τs[j])
    (hcopy : ∀ j (hj : j < τs.length), f_d.varIsCopy j = true → Copyable D Δ τs[j])
    (hsy : ∀ j (hj : j < τs.length), τs[j].symbolicIds = ∅)
    (hr : Returns ι Γ F Γf F') :
    AgreeI D f_d.tyVarCtx (ι.subst (f_d.substParams αc τs)) (f_d.substParams αp (τs.map (Ty.subst s))) F' := by
  obtain ⟨-, hv⟩ := hr
  refine hA.callOf ts ms hnd hτl hlive hwf hmove hforget hcopy hsy
    (fun v hfv => frameOf_trans (view_frameOf hv) hv.level hfv)
    (fun v hdv x hx hd => hdv x (lt_of_lt_of_le hx hv.level) ((hv.old x hx).2 hd))
    (fun v hdv => hdv _ (hv.naming_lt none) ((hv.dead none).2 (.emptyDead rfl)))
    (fun α hα v hfv => ?_) (fun v hfv => models_frame hv le_rfl hfv)
  cases h : Worlds.dead v (ι.lft (some α))
  · rfl
  · exact absurd ((hfv.1 _ (hv.naming_lt _)).1 (World.dead_iff.1 h)) (hv.alive_name hα)

/-- The type arguments agree in every interface whose frames are frames of `F`. -/
theorem AgreeI.mono {D : DeclCtx} [AdtsDecls D] {Δ : TyVarCtx} {σ : Subst} (hA : AgreeI D Δ ι σ F)
    (hfr : ∀ v, FrameOf F'.base F'.level v → FrameOf F.base F.level v)
    (hdd : ∀ v : World, (∀ x < F'.level, x ∈ F'.base.dead → x ∈ v.dead) → ∀ x < F.level, x ∈ F.base.dead → x ∈ v.dead) :
    AgreeI D Δ ι σ F' :=
  ⟨hA.shape, hA.ground, fun a v h => hA.frameH a v (hfr v h), fun a ha v h => hA.forgetH a ha v (hfr v h),
    fun a ha v h => hA.move a ha v (hdd v h), hA.solid, hA.copy, hA.codes,
    hA.fin, hA.reads, fun a b hb v hv => hA.codeLive a b hb v (hfr v hv),
    fun a ha b hb v hv => hA.copyRd a ha b hb v (hfr v hv), hA.forgetNames, fun a ha => by
      obtain ⟨τ, ρ, Γa, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hA.readOk a ha
      exact ⟨τ, ρ, Γa, h₁, h₂, h₃, h₄, fun v hv => h₅ v (hfr v hv), h₆⟩⟩

/-- A frame of the bracket interface is a frame of the interface below it. -/
theorem frameOf_below {w : World} {d : Nat} {L : List Atom} (hL : ∀ b ∈ L, b ∉ w.dead) {v : World}
    (h : FrameOf (w.below d L) (d + 1) v) : FrameOf w d v := by
  have hd₁ : (w.below d L).dead = w.dead := World.below_dead hL
  refine ⟨fun x hx => by rw [h.1 x (Nat.lt_succ_of_lt hx), hd₁], fun x y hx hy hxd k => ?_⟩
  exact h.2 x y (Nat.lt_succ_of_lt hx) (Nat.lt_succ_of_lt hy) (by rw [hd₁]; exact hxd) (World.le_below k)

/-- The callee's type arguments agree in the bracket interface of a call at atoms. -/
theorem AgreeI.callAt [PLDecls D] (ts : TypeSound D) (ms : MoveSound D) (hA : AgreeI D Δ ι s F) {f_d : FunDecl}
    {αc αp : List (Option Lifetime)} {τs : List Ty} (hnd : f_d.typeVars.Nodup) (hτl : τs.length = f_d.typeVars.length)
    (hlive : ∀ j (hj : j < τs.length), Ty.LiveLifetimes Γ τs[j])
    (hwf : ∀ j (hj : j < τs.length), Ty.WellFormed D Δ τs[j])
    (hmove : ∀ j (hj : j < τs.length), f_d.varIsMove j = true → τs[j].Moveable D Δ)
    (hforget : ∀ j (hj : j < τs.length), f_d.varIsForget j = true → Forgettable D Δ Γ ∅ false τs[j])
    (hcopy : ∀ j (hj : j < τs.length), f_d.varIsCopy j = true → Copyable D Δ τs[j])
    (hsy : ∀ j (hj : j < τs.length), τs[j].symbolicIds = ∅)
    {w : World} {d : Nat} {L : List Atom} (hv : BL.View (catom ∘ ι.lft) Γ F.names F.base F.level d w)
    (hL : ∀ b ∈ L, b ∉ w.dead) :
    AgreeI D f_d.tyVarCtx (ι.subst (f_d.substParams αc τs)) (f_d.substParams αp (τs.map (Ty.subst s)))
      ⟨Γf.live, w.below d L, d + 1⟩ := by
  have hA' := AgreeI.call (F' := ⟨Γf.live, w, d⟩) (Γf := Γf) (αc := αc) (αp := αp) ts ms hA hnd hτl hlive hwf
    hmove hforget hcopy hsy ⟨rfl, hv⟩
  refine hA'.mono (fun v h => frameOf_below hL h) fun v h x hx hxd => h x (Nat.lt_succ_of_lt hx) ?_
  show x ∈ (w.below d L).dead
  rw [World.below_dead hL]; exact hxd

/-- The callee's type arguments agree in the bracket interface of a call at atoms, read through a naming `ρ'` that
    models a context `Γ'` on the frames of the bracket, its live lifetimes alive there. -/
theorem AgreeI.callAtOf [PLDecls D] (ts : TypeSound D) (ms : MoveSound D) (hA : AgreeI D Δ ι s F) {f_d : FunDecl}
    {αc αp : List (Option Lifetime)} {τs : List Ty} {ρ' : Option Lifetime → CAtom} {Γ' : LftCtx}
    (hnd : f_d.typeVars.Nodup) (hτl : τs.length = f_d.typeVars.length)
    (hlive : ∀ j (hj : j < τs.length), Ty.LiveLifetimes Γ' τs[j])
    (hwf : ∀ j (hj : j < τs.length), Ty.WellFormed D Δ τs[j])
    (hmove : ∀ j (hj : j < τs.length), f_d.varIsMove j = true → τs[j].Moveable D Δ)
    (hforget : ∀ j (hj : j < τs.length), f_d.varIsForget j = true → Forgettable D Δ Γ' ∅ false τs[j])
    (hcopy : ∀ j (hj : j < τs.length), f_d.varIsCopy j = true → Copyable D Δ τs[j])
    (hsy : ∀ j (hj : j < τs.length), τs[j].symbolicIds = ∅)
    {w : World} {d : Nat} {L : List Atom} (hv : BL.View (catom ∘ ι.lft) Γ F.names F.base F.level d w)
    (hL : ∀ b ∈ L, b ∉ w.dead) (h0 : ρ' none = ι.lft none)
    (hal : ∀ α ∈ Γ'.live, ∀ v, FrameOf (w.below d L) (d + 1) v → Worlds.dead v (ρ' (some α)) = false)
    (hmo : ∀ v, FrameOf (w.below d L) (d + 1) v → Models ρ' Γ' v) :
    AgreeI D f_d.tyVarCtx ({ ι with lft := ρ' }.subst (f_d.substParams αc τs))
      (f_d.substParams αp (τs.map (Ty.subst s))) ⟨Γf.live, w.below d L, d + 1⟩ := by
  have hA' : AgreeI D Δ { ι with lft := ρ' } s F := AgreeI.args_congr (ι₁ := ι) (ι₂ := { ι with lft := ρ' }) rfl h0.symm hA
  have hd₁ : (w.below d L).dead = w.dead := World.below_dead hL
  refine hA'.callOf (F' := ⟨Γf.live, w.below d L, d + 1⟩) ts ms hnd hτl hlive hwf hmove hforget hcopy hsy
    (fun v hfv => frameOf_trans (view_frameOf hv) hv.level (frameOf_below hL hfv))
    (fun v hdv x hx hd => hdv x (by have := hv.level; show x < d + 1; omega) (by
      show x ∈ (w.below d L).dead; rw [hd₁]; exact (hv.old x hx).2 hd))
    (fun v hdv => hdv _ (by show (ρ' none).atom < d + 1; rw [h0]; exact Nat.lt_succ_of_lt (hv.naming_lt none)) (by
      show (ρ' none).atom ∈ (w.below d L).dead; rw [hd₁, h0]; exact (hv.dead none).2 (.emptyDead rfl))) hal hmo

end Types

/-! ## The clock with the reader's token hidden -/

section Reading

open RawI

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K] [DecidableEq Loc] [DecidableEq K] [DecidableEq B]
  [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] {interpR : LCode Loc K B → tProp GF (LCode Loc K B)}
  [IslandsG GF (LCode Loc K B) interpR] {P Q J : tProp GF (LCode Loc K B)}

/-- The clock of the judgements: the reader's token `RdI` is in the registry, hidden. -/
def ClG (ι : Interp CAtom) (F : Iface) (Γ : LftCtx) (P : tProp GF (LCode Loc K B)) : IProp GF :=
  ClGo (interp := interpR) ι F Γ iprop(RdI ∗ P)

theorem clG_open : ClG (interpR := interpR) ι F Γ P ⊣⊢ ClGo ι F Γ iprop(RdI ∗ P) := .rfl

theorem clG_mono (h : P ⊢ Q) : ClG (interpR := interpR) ι F Γ P ⊢ ClG ι F Γ Q := clGo_mono (sep_mono_right h)

theorem clG_run : ClG ι F Γ (upd (interp := interpR) P) ⊢ |==> ClG ι F Γ P :=
  (clGo_mono (sep_comm.1.trans (IslandsG.upd_frame_r.trans (IslandsG.upd_mono sep_comm.1)))).trans clGo_run

theorem clG_embed : ClG (interpR := interpR) ι F Γ iprop(liftI R ∗ P) ⊣⊢ R ∗ ClG ι F Γ P :=
  ⟨(clGo_mono sep_left_comm.1).trans clGo_embed.1, clGo_embed.2.trans (clGo_mono sep_left_comm.1)⟩

theorem clG_existsU (hE : ClExists GF (LCode Loc K B) interpR) {X : Type uG} {P : X → tProp GF (LCode Loc K B)} :
    ClG (interpR := interpR) ι F Γ iprop(∃ x, P x) ⊢ ∃ x, ClG ι F Γ (P x) :=
  (clGo_mono sep_exists_left.1).trans (clGo_existsU hE)

theorem clG_exists (hE : ClExists GF (LCode Loc K B) interpR) {X : Type} {P : X → tProp GF (LCode Loc K B)} :
    ClG (interpR := interpR) ι F Γ iprop(∃ x, P x) ⊢ ∃ x, ClG ι F Γ (P x) :=
  (clGo_mono sep_exists_left.1).trans (clGo_exists hE)

private theorem clG_front {A : tProp GF (LCode Loc K B)}
    (h : ClGo (interp := interpR) ι F Γ iprop(RdI ∗ P) ⊢ ClGo ι F Γ iprop(A ∗ (RdI ∗ P))) :
    ClG (interpR := interpR) ι F Γ P ⊢ ClG ι F Γ iprop(A ∗ P) :=
  h.trans (clGo_mono sep_left_comm.1)

theorem clG_alive (hα : LftLive Γ α) :
    ClG (interpR := interpR) ι F Γ P ⊢ ClG ι F Γ iprop(Timed.alive (ι.lft (some α)).atom ∗ P) := clG_front (clGo_alive hα)

theorem clG_lives : ClG (interpR := interpR) ι F Γ P ⊢ ClG ι F Γ iprop(Lives ι Γ ∗ P) := clG_front clGo_lives

theorem clG_dead {a : Option Lifetime} (ha : LftDead Γ a) :
    ClG (interpR := interpR) ι F Γ P ⊢ ClG ι F Γ iprop(Timed.dead (ι.lft a).atom ∗ P) := clG_front (clGo_dead ha)

theorem clG_incl {b : Option Lifetime} (hα : LftLive Γ α) (hl : LftLe Γ (some α) b) :
    ClG (interpR := interpR) ι F Γ P ⊢ ClG ι F Γ iprop(Timed.incl (ι.lft (some α)).atom (ι.lft b).atom ∗ P) :=
  clG_front (clGo_incl hα hl)

theorem clG_equiv (h₁ : LftCtx.Le Γ Γ') (h₂ : LftCtx.Le Γ' Γ) : ClG (interpR := interpR) ι F Γ P ⊢ ClG ι F Γ' P :=
  clGo_equiv h₁ h₂

/-! #### A call at atoms, body-facing: the bracket `d`, the callee at atoms, the close -/

/-- Opening the bracket on the judgements' clock: the caller's stable rest `P₀` and frame `J` go with `P`
    below the bracket atom. -/
theorem clG_openBracket (hB : ClBound GF (LCode Loc K B) interpR) {P₀ : tProp GF (LCode Loc K B)}
    {L : List Atom} (hP : L = [] ∨ Stable P) (hP₀ : Stable P₀) (hJ : Adm F J)
    (hL : ∀ w hi, BL.View (catom ∘ ι.lft) Γ F.names F.base F.level hi w → ∀ b ∈ L, b ∉ w.dead) :
    ClG (interpR := interpR) ι F Γ iprop(P ∗ P₀ ∗ J) ⊢
      |==> ∃ w d, ⌜BL.View (catom ∘ ι.lft) Γ F.names F.base F.level d w ∧ (∀ b ∈ L, b < d ∧ b ∉ w.dead)⌝ ∗
        Cl (interp := interpR) (w.below d L)
          (only (fun _ e => ∀ a, e.supp (W := World) a → a < d) iprop(RdI ∗ P ∗ P₀ ∗ J)) :=
  clGo_openBracket hB (hP.imp_right fun hP => stable_sep rdI_stable (stable_sep hP (stable_sep hP₀ hJ.1))) hL

/-- The frame of a callee entered inside the bracket: below the bracket atom. -/
theorem adm_frame_bracket {w : World} {d : Nat} {X : tProp GF (LCode Loc K B)} (hX : Stable X) (n : Finset Lifetime) :
    Adm ⟨n, w, d + 1⟩ (frameI ⟨n, w, d⟩ X) :=
  ⟨stable_frameI hX, only_idem.2.trans (only_imp fun _ (e : Islands2.End (LCode Loc K B))
    (h : (∀ a, e.supp (W := World) a → a < d) ∧ ∀ t, e ≠ Islands2.End.busy t) =>
      ⟨fun a ha => Nat.lt_succ_of_lt (h.1 a ha), h.2⟩)⟩

/-- Entering the callee at atoms, body-facing: `P` is the callee's, the caller's rest is its frame, below
    the bracket atom. -/
theorem clG_enterAt {w : World} {d : Nat} {L : List Atom} {bs : Lifetime → CAtom} {P₀ : tProp GF (LCode Loc K B)}
    (hv : BL.View (catom ∘ ι.lft) Γ F.names F.base F.level d w) (hL : ∀ b ∈ L, b < d ∧ b ∉ w.dead)
    (hfr : Γf.frozen = Γf.live) (hι : ι'.lft = atNaming bs (ι.lft none) Γf.live)
    (hb : ∀ α ∈ Γf.live, (bs α).atom < d + 1 ∧ (bs α).atom ∉ (w.below d L).dead)
    (hc : ∀ c ∈ Γf.constraints, (w.below d L).le (bs c.shorter).atom (bs c.longer).atom) (hR : NoBusyT iprop(P₀ ∗ J)) :
    Cl (interp := interpR) (w.below d L)
        (only (fun _ e => ∀ a, e.supp (W := World) a → a < d) iprop(RdI ∗ P ∗ P₀ ∗ J)) ⊢
      ClG (interpR := interpR) ι' ⟨Γf.live, w.below d L, d + 1⟩ Γf
        iprop(P ∗ frameI ⟨Γf.live, w.below d L, d⟩ iprop(P₀ ∗ J)) := by
  refine (IslandsG.cl_mono ?_).trans (clGo_enterAt hv hL hfr hι hb hc)
  refine only_sep.1.trans (sep_mono only_elim (only_sep.1.trans (sep_mono only_elim ?_)))
  exact only_and_of hR

/-- Closing the bracket, body-facing: the caller's rest comes back from the callee's frame; nothing is asked of
    what the callee returns. -/
theorem clG_closeBracket {w : World} {d : Nat} {L : List Atom}
    {bs : Lifetime → CAtom} {Γ'' : LftCtx} {ι'' : Interp CAtom} {F' : Iface} {X : tProp GF (LCode Loc K B)}
    (hv : BL.View (catom ∘ ι.lft) Γ F.names F.base F.level d w) (hL : ∀ b ∈ L, b < d ∧ b ∉ w.dead)
    (hF' : F' = ⟨Γf.live, w.below d L, d + 1⟩) (hb : ∀ α ∈ Γf.live, (bs α).atom < d + 1)
    (hc : ∀ c ∈ Γf.constraints, (w.below d L).le (bs c.shorter).atom (bs c.longer).atom)
    (hle : Γ''.Le Γf) (hρ : ∀ α ∈ Γf.live, ι''.lft (some α) = bs α) :
    ClG (interpR := interpR) ι'' F' Γ'' iprop(P ∗ frameI ⟨Γf.live, w.below d L, d⟩ X) ⊢ ClG ι F Γ iprop(P ∗ X) :=
  (clG_mono (sep_mono_right frameI_elim)).trans (clGo_closeBracket hv hL hF' hb hc hle hρ)

/-- The interfaces of a call at atoms, the world, the bracket atom and `L` hidden: `F'` is the callee's,
    `F''` the frame below the bracket atom (`F''.level` is the bracket atom), `ι'` names the callee's
    lifetimes at atoms `bs` depending on the bracket atom. -/
def ReturnsAt (ι : Interp CAtom) (Γ : LftCtx) (F : Iface) (Γf : LftCtx) (ι' : Interp CAtom) (F' F'' : Iface) : Prop :=
  ∃ (w : World) (d : Nat) (L : List Atom) (bs : Lifetime → CAtom),
    BL.View (catom ∘ ι.lft) Γ F.names F.base F.level d w ∧ (∀ b ∈ L, b < d ∧ b ∉ w.dead) ∧
    F' = ⟨Γf.live, w.below d L, d + 1⟩ ∧ F'' = ⟨Γf.live, w.below d L, d⟩ ∧
    ι'.lft = atNaming bs (ι.lft none) Γf.live ∧ (∀ α ∈ Γf.live, (bs α).atom < d + 1) ∧
    ∀ c ∈ Γf.constraints, (w.below d L).le (bs c.shorter).atom (bs c.longer).atom

/-- A direct call entered through the bracket: the callee's lifetimes at the atoms of the caller's actuals. -/
theorem clG_callAtAct (hB : ClBound GF (LCode Loc K B) interpR) {act : Lifetime → Lifetime} {P₀ : tProp GF (LCode Loc K B)}
    (hfr : Γf.frozen = Γf.live) (hact : ∀ α ∈ Γf.live, act α ∈ Γ.live)
    (hc : ∀ c ∈ Γf.constraints, LftLe Γ (some (act c.shorter)) (some (act c.longer)))
    (hι : ι'.lft = atNaming (fun α => ι.lft (some (act α))) (ι.lft none) Γf.live)
    (hP₀ : Stable P₀) (hP₀n : NoBusyT P₀) (hJ : Adm F J) :
    ClG (interpR := interpR) ι F Γ iprop(P ∗ P₀ ∗ J) ⊢ |==> ∃ F' F'',
      ⌜ReturnsAt ι Γ F Γf ι' F' F'' ∧ Adm F' (frameI F'' iprop(P₀ ∗ J))⌝ ∗
        ClG ι' F' Γf iprop(P ∗ frameI F'' iprop(P₀ ∗ J)) := by
  refine (clG_openBracket hB (L := []) (.inl rfl) hP₀ hJ fun _ _ _ _ h => absurd h (List.not_mem_nil)).trans (BIUpdate.mono ?_)
  iintro ⟨%w, %d, %⟨hv, hL⟩, Hc⟩
  have hb : ∀ α ∈ Γf.live, (ι.lft (some (act α))).atom < d + 1 ∧ (ι.lft (some (act α))).atom ∉ (w.below d []).dead :=
    fun α hα => ⟨Nat.lt_succ_of_lt (hv.name_lt (hact α hα)), hv.alive_name (hact α hα)⟩
  have hc' : ∀ c ∈ Γf.constraints, (w.below d []).le (ι.lft (some (act c.shorter))).atom (ι.lft (some (act c.longer))).atom :=
    fun c hcm => hv.le_name (hact _ (Γf.liveValid _ hcm).1) (hc c hcm)
  iexists ⟨Γf.live, w.below d [], d + 1⟩, ⟨Γf.live, w.below d [], d⟩
  isplitr
  · ipureintro
    exact ⟨⟨w, d, [], fun α => ι.lft (some (act α)), hv, hL, rfl, rfl, hι, fun α hα => (hb α hα).1, hc'⟩,
      adm_frame_bracket (stable_sep hP₀ hJ.1) _⟩
  · iapply (clG_enterAt (P₀ := P₀) hv hL hfr hι hb hc' (noBusyT_sep hP₀n (adm_noBusy hJ)))
    iexact Hc

/-- Returning through the bracket: the bracket atom is left alive. -/
theorem clG_retAt {ι'' : Interp CAtom} {Γ'' : LftCtx} {F'' : Iface}
    {X : tProp GF (LCode Loc K B)} (hr : ReturnsAt ι Γ F Γf ι' F' F'')
    (hle : Γ''.Le Γf) (hρ : ∀ α ∈ Γf.live, ι''.lft (some α) = ι'.lft (some α)) :
    ClG (interpR := interpR) ι'' F' Γ'' iprop(P ∗ frameI F'' X) ⊢ ClG ι F Γ iprop(P ∗ X) := by
  obtain ⟨w, d, L, bs, hv, hL, rfl, rfl, hι, hb, hc⟩ := hr
  exact clG_closeBracket hv hL rfl hb hc hle (fun α hα => by rw [hρ α hα, hι]; exact atNaming_of hα)

/-- The clock of `main`: the registry starts with the reader's token. -/
theorem clG_start (hl : Γ.live = ∅) (hι : ∀ a, (ι.lft a).atom = 0) :
    Cl (interp := interpR) startW iprop(RdI ∗ P) ⊢ ClG (interpR := interpR) ι Iface.top Γ P :=
  clGo_start hl hι

private theorem rd_tickX {P : tProp GF (LCode Loc K B)} {A : Finset Atom}
    {Zs : List (Slot × LCode Loc K B × Finset (Islands2.End (LCode Loc K B)))} :
    RdI ∗ (evFin Zs ∗ readyX A Zs (tick (killT A) P)) ⊢ evFin Zs ∗ readyX A Zs (tick (killT A) iprop(RdI ∗ P)) :=
  sep_left_comm.1.trans <| sep_mono_right <|
    (sep_mono_left (rdI_ready.trans (only_mono (stable_tick (killT_infl _) rdI_stable)) |>.trans ready_readyX)).trans
      (only_sep.2.trans (only_mono tick_sep.2))

/-- `clG_endJ` through a log held (C26). -/
theorem clG_endJX (hno : NoOutliveFrozen Γ Α) (hJ : Adm F J)
    (Zs : List (Slot × LCode Loc K B × Finset (Islands2.End (LCode Loc K B)))) :
    ClG (interpR := interpR) ι F Γ iprop((evFin Zs ∗ readyX (ended ι Γ Α) Zs (tick (killT (ended ι Γ Α)) P)) ∗ J) ⊢
      |==> ClG ι F (Γ.kill Α) iprop(P ∗ J) :=
  (clGo_mono (sep_assoc.2.trans (sep_mono_left rd_tickX))).trans ((clGo_endJX hno hJ Zs).trans
    (BIUpdate.mono (clGo_mono sep_assoc.1)))

theorem clG_freshK (hα : α ∉ Γ) :
    ClG (interpR := interpR) ι F Γ P ⊢ |==> ∃ a, ⌜F.Keeps ι { ι with lft := Function.update ι.lft (some α) a }⌝ ∗
      ClG { ι with lft := Function.update ι.lft (some α) a } F (Γ.addLive α) P :=
  clGo_freshK hα

theorem clG_constrainS (hα : LftLive Γ α) (hβ : LftLive Γ β) (hP : Stable P) :
    ClG (interpR := interpR) ι F Γ P ⊢ |==> ClG ι F (Γ.addConstraint ⟨α, β⟩ hα hβ) P :=
  clGo_constrainS hα hβ (stable_sep rdI_stable hP)

theorem clG_enter {Γ₂ : LftCtx} (hle : Γ.Le Γ₂) (hP : Stable P) :
    ClG (interpR := interpR) ι F Γ P ⊢ |==> ClG ι F Γ₂ P :=
  clGo_enter hle (stable_sep rdI_stable hP)

theorem clG_collapseK {σ : Lifetime → Lifetime} (hmap : σ α = β) (heq : LftEq Γ (some α) (some β))
    (hfr : α ∉ Γ.frozen) (hfix : ∀ α' ≠ α, σ α' = α') :
    ClG (interpR := interpR) ι F Γ P ⊢ ⌜F.Keeps ι { ι with lft := collapseNaming α β ι.lft }⌝ ∗
      ClG { ι with lft := collapseNaming α β ι.lft } F (Γ.substLifetimes σ) P :=
  clGo_collapseK hmap heq hfr hfix

theorem clG_substK {σ : Lifetime → Lifetime} (hσ : Function.Injective σ) (hf : ∀ α ∈ Γ.frozen, σ α = α) :
    ClG (interpR := interpR) ι F Γ P ⊢ ⌜F.Keeps ι { ι with lft := substNaming σ ι.lft }⌝ ∗
      ClG { ι with lft := substNaming σ ι.lft } F (Γ.substLifetimes σ) P :=
  clGo_substK hσ hf

end Reading

section TypesR

open RawI

variable {Loc : Type} [LocGeom Loc] [DecidableEq Loc] {D : DeclCtx} [AdtsDecls D] {Δ : TyVarCtx} {s : Subst}
  [IslandsTok GF (LCode Loc BCK BC.Shape)] [IslandsIdxTok0 GF (LCode Loc BCK BC.Shape)]
  {interpL : LCode Loc BCK BC.Shape → tProp GF (LCode Loc BCK BC.Shape)}
  [IslandsG GF (LCode Loc BCK BC.Shape) interpL] {PL : tProp GF (LCode Loc BCK BC.Shape)}

theorem clG_subtype (ts : TypeSound D) (hA : AgreeI D Δ ι s F) :
    ClG (interpR := interpL) ι F Γ PL ⊢ ClG ι F Γ iprop(□ (∀ (x : Ty × Ty × Loc), ⌜Subtype D Δ Γ ∅ x.1 x.2.1 ∧ x.1.WellFormed D Δ⌝ →
      leF (shareIn ι x.1, x.2.2) (shareIn ι x.2.1, x.2.2)) ∗ PL) :=
  (clGo_subtype ts hA).trans (clGo_mono sep_left_comm.1)

theorem clG_endLft (ts : TypeSound D) (hA : AgreeI D Δ ι s F) :
    ClG (interpR := interpL) ι F Γ PL ⊢ ClG ι F Γ iprop(□ (∀ (x : Ty × Ty × Loc), ⌜Ty.EndLifetimes D Γ x.1 x.2.1 ∧ x.1.WellFormed D Δ⌝ →
      leF (shareIn ι x.1, x.2.2) (shareIn ι x.2.1, x.2.2)) ∗ PL) :=
  (clGo_endLft ts hA).trans (clGo_mono sep_left_comm.1)

theorem clG_endable (ts : TypeSound D) (hA : AgreeI D Δ ι s F) (hno : NoOutliveFrozen Γ Α) :
    ClG (interpR := interpL) ι F Γ PL ⊢ ClG ι F Γ iprop(□ (∀ (x : Ty × Loc), ⌜Ty.Endable D Δ (Γ.kill Α) x.1 ∧ x.1.WellFormed D Δ⌝ →
      settledAfter (ended ι Γ Α) (shareIn ι x.1, x.2)) ∗ PL) :=
  (clGo_endable ts hA hno).trans (clGo_mono sep_left_comm.1)

theorem clG_collapse_le {σ : Lifetime → Lifetime} (hmap : σ α = β) (heq : LftEq Γ (some α) (some β))
    (hfix : ∀ α' ≠ α, σ α' = α') :
    ClG (interpR := interpL) ι F Γ PL ⊢ ClG ι F Γ iprop(□ (∀ (x : Ty × Loc), leF (shareIn ι x.1, x.2)
      (shareIn { ι with lft := collapseNaming α β ι.lft } (x.1.substLifetimes σ), x.2)) ∗ PL) :=
  (clGo_collapse_le hmap heq hfix).trans (clGo_mono sep_left_comm.1)

theorem clG_complete (ms : MoveSound D) (hA : AgreeI D Δ ι s F) {τ : Ty} (hm : Ty.Moveable D Δ τ) :
    ClG (interpR := interpL) ι F Γ PL ⊢ ClG ι F Γ iprop(completeN (GF := GF) (Loc := Loc) (shareIn ι τ) ∗ PL) :=
  (clGo_complete ms hA hm).trans (clGo_mono sep_left_comm.1)

/-- BC's `Forgettable`, read on the clock: the share is below an empty cell of its layout. -/
theorem clG_forget (ts : TypeSound D) (hA : AgreeI D Δ ι s F) :
    ClG (interpR := interpL) ι F Γ PL ⊢ ClG ι F Γ iprop(□ (∀ (x : Ty × Loc), ⌜Forgettable D Δ Γ ∅ false x.1 ∧ x.1.WellFormed D Δ⌝ →
      leF (shareIn ι x.1, x.2) (.empty (shareIn ι x.1).layout, x.2)) ∗ PL) :=
  (clGo_leAll (R := fun x : Ty × Loc => Forgettable D Δ Γ ∅ false x.1 ∧ x.1.WellFormed D Δ)
    (r := fun x => (shareIn ι x.1, x.2)) (q := fun x => (.empty (shareIn ι x.1).layout, x.2))
    fun w _ hv x hx => ⟨rfl, ts.forget hx.1 hx.2 ι w (hA.forgetsHf (view_frameOf hv)) (hA.codes w) hv.models⟩).trans
    (clGo_mono sep_left_comm.1)

end TypesR

end BorrowCheck.BL.Clock
