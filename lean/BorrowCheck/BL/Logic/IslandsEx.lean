module

public import BorrowCheck.BL.Logic.IslandsFin
public import Iris.Algebra.Frac

@[expose] public noncomputable section

/-! L2: existential-lifetime interface of the registry (`ExCodes`, `ReadyLiveX`, `ExLaws`,
    `IslandsExTok`, `IslandsTokBind`, `KeyIn`, `KeyOIn`, `ClaimIn`, `ExInterp`, `ExBindInterp`,
    `BindsSub`, `IslandsEx`). Purely abstract over `Codes` / `IslandsG`; no state of the model
    (`ModelLd*` / `RegI*`). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.Islands2

open Islands (IWorld)

/-- An atom protected by a call-frame boundary `(d, U)`: allocated below `d` and not unprotected. -/
abbrev ProtF (d : Nat) (U : Finset Atom) (x : Atom) : Prop :=
  x < d ∧ x ∉ U

/-- L2: code-level hooks for existential-atom ownership (`exIn`), live-existential `N`-settlement
    (`settlesOnLive`), full live-existential settlement (`settlesLive`), and path-local existential
    safety (`exSafe`), polymorphic in the code type `C`. -/
class ExCodes (W C : Type) [IWorld W] [Codes W C] where
  /-- `exIn c a`: code `c` directly owns `ExAtom a` at an owned `.ex` position. -/
  exIn : C → Atom → Prop
  /-- `settlesOnLive v N c`: every real `N`-due of `c` along a path crossing no `.ex` node packing
      an atom dead at `v` settles at `v` (`Share.SettlesOnLiveH v N`). -/
  settlesOnLive : W → (Atom → Prop) → C → Prop
  /-- `settlesLive v c`: every due of `c` at `v` along a path crossing no `.ex` node packing an atom
      dead at `v` settles at `v` (`Share.SettlesLiveH v`). -/
  settlesLive : W → C → Prop
  /-- `exSafe D c e`: end `e` appears at a `Top` position of `c` along a path crossing no `.ex` node
      packing an atom in `D`. -/
  exSafe : (Atom → Prop) → C → End C → Prop

/-- `N`-settlement readiness at `(v, N)` using `ExCodes.settlesOnLive v N` (skipping `.ex` subtrees
    dead at `v`). Used by `tick_killX_ex` to discharge `KillPreX` / `kill_inv_weak`. -/
def ReadyOnLiveX {W C : Type} [IWorld W] [Codes W C] [ExCodes W C]
    (L : Slot → C → Prop) (D : Atom → Prop) (v : W) (N : Atom → Prop) : End C → Prop
  | .key s .edit c p =>
      ∃ R, Codes.unf (W := W) L D c R ∧ ExCodes.settlesOnLive v N R ∧ (N s.atom → Codes.le v R p)
  | .key s .own c p =>
      ∃ R, Codes.unf (W := W) L D c R ∧ ExCodes.settlesOnLive v N R ∧
        (N s.atom → Codes.le v R p ∧ ∀ v', IWorld.le v v' → Codes.settles v' R)
  | .key _ .inert _ _ => True
  | .show _ c => ∃ R, Codes.unf (W := W) L D c R ∧ ExCodes.settlesOnLive v N R
  | .claim _ _ => True
  | .busy s => ¬ N s.atom

theorem ReadyOnLiveX.mono {W C : Type} [IWorld W] [Codes W C] [ExCodes W C] [Laws W C]
    {L L' : Slot → C → Prop} {D D' : Atom → Prop} {v : W} {N : Atom → Prop} {e : End C}
    (hL : ∀ t c, L t c → L' t c) (hD : ∀ a, D a → D' a) (h : ReadyOnLiveX L D v N e) :
    ReadyOnLiveX L' D' v N e := by
  cases e with
  | key s m c p =>
    cases m with
    | edit =>
      obtain ⟨R, hR, hs, hle⟩ := h
      exact ⟨R, Laws.unf_mono hL hD hR, hs, hle⟩
    | inert => trivial
    | own =>
      obtain ⟨R, hR, hs, hle⟩ := h
      exact ⟨R, Laws.unf_mono hL hD hR, hs, hle⟩
  | «show» s c =>
    obtain ⟨R, hR, hs⟩ := h
    exact ⟨R, Laws.unf_mono hL hD hR, hs⟩
  | claim _ _ => trivial
  | busy _ => exact h

/-- Full live-existential settlement readiness at `(v, N)` using `ExCodes.settlesLive v` (covering
    live/dead keys, shows, and claims whose promise or logged content settles at `v`). -/
def ReadyLiveX {W C : Type} [IWorld W] [Codes W C] [ExCodes W C]
    (L : Slot → C → Prop) (D : Atom → Prop) (v : W) (N : Atom → Prop) : End C → Prop
  | .key s .edit c p =>
      ∃ R, Codes.unf (W := W) L D c R ∧ ExCodes.settlesLive v R ∧ (N s.atom → Codes.le v R p)
  | .key s .own c p =>
      ∃ R, Codes.unf (W := W) L D c R ∧ ExCodes.settlesLive v R ∧
        (N s.atom → Codes.le v R p ∧ ∀ v', IWorld.le v v' → Codes.settles v' R)
  | .key _ .inert _ _ => True
  | .show _ c => ∃ R, Codes.unf (W := W) L D c R ∧ ExCodes.settlesLive v R
  | .claim s p =>
      ExCodes.settlesLive v p ∨
      (D s.atom ∧ ∃ c' R, L s c' ∧ Codes.unf (W := W) L D c' R ∧ ExCodes.settlesLive v R)
  | .busy s => ¬ N s.atom

theorem ReadyLiveX.mono {W C : Type} [IWorld W] [Codes W C] [ExCodes W C] [Laws W C]
    {L L' : Slot → C → Prop} {D D' : Atom → Prop} {v : W} {N : Atom → Prop} {e : End C}
    (hL : ∀ t c, L t c → L' t c) (hD : ∀ a, D a → D' a) (h : ReadyLiveX L D v N e) :
    ReadyLiveX L' D' v N e := by
  cases e with
  | key s m c p =>
    cases m with
    | edit =>
      obtain ⟨R, hR, hs, hle⟩ := h
      exact ⟨R, Laws.unf_mono hL hD hR, hs, hle⟩
    | inert => trivial
    | own =>
      obtain ⟨R, hR, hs, hle⟩ := h
      exact ⟨R, Laws.unf_mono hL hD hR, hs, hle⟩
  | «show» s c =>
    obtain ⟨R, hR, hs⟩ := h
    exact ⟨R, Laws.unf_mono hL hD hR, hs⟩
  | claim s p =>
    rcases h with hp | ⟨hd, c', R, hl, hR, hs⟩
    · exact .inl hp
    · exact .inr ⟨hD _ hd, c', R, hL _ _ hl, Laws.unf_mono hL hD hR, hs⟩
  | busy _ => exact h

/-- L2: code-level laws relating `ExCodes.settlesOnLive`, `ExCodes.settlesLive`, `ExCodes.exSafe`,
    `Codes.le`, and `Codes.fits`. -/
class ExLaws (W C : Type) [IWorld W] [Codes W C] [ExCodes W C] : Prop where
  /-- Full settlement implies `N`-live-existential settlement (`Share.settlesOnLiveH_of_settlesH`). -/
  settlesOnLive_of_settles : ∀ {v : W} {N : Atom → Prop} {c : C},
    (∀ a, N a → IWorld.dead v a) → Codes.settles v c → ExCodes.settlesOnLive v N c
  /-- Funded settlement implies `N`-live-existential settlement (`Share.settlesOnLiveH_of_funded`). -/
  settlesOnLive_of_funded : ∀ {v : W} {N : Atom → Prop} {c : C},
    (∀ a, N a → IWorld.dead v a) → Codes.settlesOn v (IWorld.dead v) c → ExCodes.settlesOnLive v N c
  /-- Full live-existential settlement implies `N`-live-existential settlement (`Share.settlesOnLiveH_of_settlesLiveH`). -/
  settlesOnLive_of_settlesLive : ∀ {v : W} {N : Atom → Prop} {c : C},
    (∀ a, N a → IWorld.dead v a) → ExCodes.settlesLive v c → ExCodes.settlesOnLive v N c
  /-- `ReadyOnLiveX` descent through `Codes.fits` when no directly-owned `.ex` atom of `c` is dead at `v`. -/
  fits_readyOnLiveX : ∀ {L : Slot → C → Prop} {D : Atom → Prop} {v : W} {N : Atom → Prop}
      {c R : C} {f : Finset (End C)},
    (∀ a, N a → IWorld.dead v a) →
    (∀ b, IWorld.dead v b → ¬ ExCodes.exIn (W := W) c b) →
    Codes.fits (W := W) c f →
    Codes.unf (W := W) L D c R →
    ExCodes.settlesOnLive v N R →
    ∀ e ∈ f, ReadyOnLiveX L D v N e
  /-- Full settlement implies live-existential settlement (`Share.SettlesH.settlesLiveH`). -/
  settlesLive_of_settles : ∀ {v : W} {c : C}, Codes.settles v c → ExCodes.settlesLive v c
  /-- Antitonicity of live-existential settlement under `Codes.le` (`Share.settleLive_antitoneH`). -/
  settlesLive_antitone : ∀ {w v : W} {c c' : C},
    Codes.le w c c' → IWorld.le w v → ExCodes.settlesLive v c' → ExCodes.settlesLive v c
  /-- Pointwise assembly of `settlesLive v c`: if every atom `x` in `supp c` dead at `v` is already
      dead at some `w₀ ≤ v` where `settlesLive w₀ c` holds, then `settlesLive v c` holds. -/
  settlesLive_of_atoms : ∀ {v : W} {c : C},
    (∀ x, Codes.supp (W := W) c x → IWorld.dead v x →
      ∃ w₀, IWorld.le w₀ v ∧ IWorld.dead w₀ x ∧ ExCodes.settlesLive w₀ c) →
    ExCodes.settlesLive v c
  /-- Path-local `ReadyLiveX` descent: if `e ∈ f` is `exSafe (dead v)` in `c`, then `settlesLive v R`
      descends to `ReadyLiveX L D v N e`. -/
  fits_readyLiveX : ∀ {L : Slot → C → Prop} {D : Atom → Prop} {v : W} {N : Atom → Prop}
      {c R : C} {f : Finset (End C)},
    (∀ a, N a → IWorld.dead v a) →
    Codes.fits (W := W) c f →
    Codes.unf (W := W) L D c R →
    ExCodes.settlesLive v R →
    ∀ e ∈ f, ExCodes.exSafe (W := W) (IWorld.dead v) c e → ReadyLiveX L D v N e
  /-- Antitonicity of `exSafe` in the forbidden dead-atom predicate. -/
  exSafe_mono : ∀ {D₁ D₂ : Atom → Prop} {c : C} {e : End C},
    (∀ a, D₁ a → D₂ a) → ExCodes.exSafe (W := W) D₂ c e → ExCodes.exSafe (W := W) D₁ c e

theorem ReadyLiveX.to_readyOnLiveX {W C : Type} [IWorld W] [Codes W C] [ExCodes W C] [ExLaws W C]
    {L : Slot → C → Prop} {D : Atom → Prop} {v : W} {N : Atom → Prop} {e : End C}
    (hN : ∀ a, N a → IWorld.dead v a) (h : ReadyLiveX L D v N e) : ReadyOnLiveX L D v N e := by
  cases e with
  | key s m c p =>
    cases m with
    | edit =>
      obtain ⟨R, hR, hs, hle⟩ := h
      exact ⟨R, hR, ExLaws.settlesOnLive_of_settlesLive hN hs, hle⟩
    | inert => trivial
    | own =>
      obtain ⟨R, hR, hs, hle⟩ := h
      exact ⟨R, hR, ExLaws.settlesOnLive_of_settlesLive hN hs, hle⟩
  | «show» s c =>
    obtain ⟨R, hR, hs⟩ := h
    exact ⟨R, hR, ExLaws.settlesOnLive_of_settlesLive hN hs⟩
  | claim _ _ => trivial
  | busy _ => exact h

theorem ExLaws.settlesLive_mono_dead {W C : Type} [IWorld W] [Codes W C] [ExCodes W C] [ExLaws W C]
    {w v : W} {c : C} (hwv : IWorld.le w v) (hd : ∀ x, IWorld.dead v x → IWorld.dead w x)
    (hs : ExCodes.settlesLive w c) : ExCodes.settlesLive v c :=
  ExLaws.settlesLive_of_atoms fun x _ hdx => ⟨w, hwv, hd x hdx, hs⟩

theorem ExLaws.settlesLive_join {W C : Type} [IWorld W] [Codes W C] [ExCodes W C] [ExLaws W C]
    {w₁ w₂ v : W} {c : C} (h₁ : IWorld.le w₁ v) (h₂ : IWorld.le w₂ v)
    (hd : ∀ x, IWorld.dead v x → IWorld.dead w₁ x ∨ IWorld.dead w₂ x)
    (hs₁ : ExCodes.settlesLive w₁ c) (hs₂ : ExCodes.settlesLive w₂ c) : ExCodes.settlesLive v c :=
  ExLaws.settlesLive_of_atoms fun x _ hdx =>
    (hd x hdx).elim (fun h => ⟨w₁, h₁, h, hs₁⟩) (fun h => ⟨w₂, h₂, h, hs₂⟩)

end BorrowCheck.BL.Islands2

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Timed
open Islands (IWorld Newly)
open Islands2 (Codes ExCodes ExLaws ReadyOnLiveX ReadyLiveX ProtF)
open Islands2.Seat (SeatCodes)

/-! ## World helpers for `killT` -/

theorem killT_le_of_dead {w v : World} {x : Atom} (hle : w ≤ v) (hdx : x ∈ v.dead) :
    killT {x} w ≤ v :=
  World.kill_le_of_dead hle fun a h => by
    have ha : a = x := by simpa using h
    exact ha ▸ hdx

theorem killT_mono {w v : World} {A : Finset Atom} (hle : w ≤ v) :
    killT A w ≤ killT A v :=
  World.kill_mono hle

/-! ## Existential tokens (independent of `C` and `interp`, usable by L4 `Sem/RawI.lean`) -/

/-- Ghost tokens for existential lifetimes: splittable exclusive `ExAtom` / `ExHalf`, persistent
    `DeadEx`, fractional `HiddenTok`, persistent `StoredEx`, and exclusive `SlotBind` / `ClaimBind`. -/
class IslandsExTok (GF : BundledGFunctors) where
  /-- Exclusive (full-fraction) ownership of a live existential/local atom (zero `End` footprint). -/
  ExAtom : Atom → IProp GF
  /-- Half-fraction of `ExAtom` (lent into `ExState` across `open_frame` for directly held `.ex` values
      in caller frame `J`, returned intact by `close_frame`). -/
  ExHalf : Atom → IProp GF
  exAtom_split : ∀ a, ExAtom a ⊣⊢ ExHalf a ∗ ExHalf a
  exAtom_excl : ∀ a, ExAtom a ∗ ExAtom a ⊢ False
  exAtom_exHalf_excl : ∀ a, ExAtom a ∗ ExHalf a ⊢ False
  exAtom_affine : ∀ a, Affine (ExAtom a)
  exHalf_affine : ∀ a, Affine (ExHalf a)
  /-- Persistent witness that atom `a` has been permanently killed or retired (incompatible with
      `ExAtom a` and `ExHalf a`). -/
  DeadEx : Atom → IProp GF
  deadEx_persistent : ∀ a, Persistent (DeadEx a)
  deadEx_exAtom_excl : ∀ a, DeadEx a ∗ ExAtom a ⊢ False
  deadEx_exHalf_excl : ∀ a, DeadEx a ∗ ExHalf a ⊢ False
  /-- Fractional ownership of the currently hidden-atom set `H`. -/
  HiddenTok : Qp → Finset Atom → IProp GF
  hiddenTok_agree : ∀ q₁ q₂ H₁ H₂, HiddenTok q₁ H₁ ∗ HiddenTok q₂ H₂ ⊢ ⌜H₁ = H₂⌝
  hiddenTok_split : ∀ q₁ q₂ H, HiddenTok (q₁ + q₂) H ⊣⊢ HiddenTok q₁ H ∗ HiddenTok q₂ H
  /-- Persistent witness that `ExAtom a` was packed into an `.inert` island `s` (`Reorg.forgetMutBorrow`). -/
  StoredEx : Slot → Atom → IProp GF
  storedEx_persistent : ∀ s a, Persistent (StoredEx s a)
  /-- Exclusive existential-enclosure binding for a key/show slot (`B = ∅` outside `.ex`). -/
  SlotBind : Slot → Finset Atom → IProp GF
  slotBind_affine : ∀ s B, Affine (SlotBind s B)
  slotBind_excl : ∀ s B₁ B₂, SlotBind s B₁ ∗ SlotBind s B₂ ⊢ False
  /-- Exclusive existential-enclosure binding for a claim slot (`B = ∅` outside `.ex`). -/
  ClaimBind : Slot → Finset Atom → IProp GF
  claimBind_affine : ∀ s B, Affine (ClaimBind s B)
  claimBind_excl : ∀ s B₁ B₂, ClaimBind s B₁ ∗ ClaimBind s B₂ ⊢ False

attribute [instance] IslandsExTok.exAtom_affine IslandsExTok.exHalf_affine
  IslandsExTok.deadEx_persistent IslandsExTok.storedEx_persistent
  IslandsExTok.slotBind_affine IslandsExTok.claimBind_affine

section TokHelpers

variable {GF : BundledGFunctors} [IslandsExTok GF]

/-- Half-ownership of the hidden-atom set `H` (split between the registry and `ClGo`). -/
abbrev HiddenHalf (H : Finset Atom) : IProp GF :=
  IslandsExTok.HiddenTok (1 : Qp).half H

theorem hiddenHalf_agree {H₁ H₂ : Finset Atom} :
    HiddenHalf (GF := GF) H₁ ∗ HiddenHalf H₂ ⊢ ⌜H₁ = H₂⌝ :=
  IslandsExTok.hiddenTok_agree _ _ H₁ H₂

theorem hiddenHalf_split_quarters {H : Finset Atom} :
    HiddenHalf (GF := GF) H ⊣⊢
      IslandsExTok.HiddenTok (1 : Qp).half.half H ∗ IslandsExTok.HiddenTok (1 : Qp).half.half H := by
  have h := IslandsExTok.hiddenTok_split (GF := GF) (1 : Qp).half.half (1 : Qp).half.half H
  rwa [Qp.half_add_half] at h

/-- Persistent witness that every atom in `S` has a live `StoredEx` debt at world `w`. -/
def LiveDebts (w : World) (S : Finset Atom) : IProp GF :=
  iprop([∗list] a ∈ S.toList, ∃ s_b : Slot, ⌜s_b.atom ∉ w.dead⌝ ∧ IslandsExTok.StoredEx (GF := GF) s_b a)

instance liveDebts_persistent {w : World} {S : Finset Atom} : Persistent (LiveDebts (GF := GF) w S) := by
  unfold LiveDebts; infer_instance

end TokHelpers

/-! ## Enclosed key/claim tokens (`KeyIn`, `KeyOIn`, `ClaimIn`) and token-binding agreement -/

section EnclosedToks

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [IslandsExTok GF]

/-- Key token carrying existential-enclosure binding `B` (`KeyIn ∅ = Key` under `IslandsTokBind`). -/
def KeyIn (B : Finset Atom) (s : Slot) (m : KMode) (c p : C) : tProp GF C :=
  tokT (keyEnd s m c p) (IslandsExTok.SlotBind s B)

/-- Owner key token carrying existential-enclosure binding `B` (`KeyOIn ∅ = KeyO` under `IslandsTokBind`). -/
def KeyOIn (B : Finset Atom) (s : Slot) (c p : C) : tProp GF C :=
  tokT (.key s .own c p) (IslandsExTok.SlotBind s B)

/-- Claim token carrying existential-enclosure binding `B` (`ClaimIn ∅ = Claim` under `IslandsTokBind`). -/
def ClaimIn (B : Finset Atom) (s : Slot) (p : C) : tProp GF C :=
  tokT (.claim s p) (IslandsExTok.ClaimBind s B)

/-- Agreement between `IslandsTok` payloads and `IslandsExTok` bindings at `B = ∅`. -/
class IslandsTokBind (GF : BundledGFunctors) (C : Type) [IslandsTok GF C] [IslandsExTok GF] : Prop where
  keyR_eq : ∀ s m c p, IslandsTok.KeyR (GF := GF) (C := C) s m c p = IslandsExTok.SlotBind s ∅
  claimR_eq : ∀ s p, IslandsTok.ClaimR (GF := GF) (C := C) s p = IslandsExTok.ClaimBind s ∅

theorem keyIn_empty [IslandsTok GF C] [IslandsTokBind GF C] {s : Slot} {m : KMode} {c p : C} :
    KeyIn (GF := GF) ∅ s m c p = Key s m c p := by
  unfold KeyIn Key; rw [IslandsTokBind.keyR_eq]

theorem keyOIn_empty [IslandsTok GF C] [IslandsTokBind GF C] {s : Slot} {c p : C} :
    KeyOIn (GF := GF) ∅ s c p = KeyO s c p := by
  unfold KeyOIn KeyO; rw [IslandsTokBind.keyR_eq]

theorem claimIn_empty [IslandsTok GF C] [IslandsTokBind GF C] {s : Slot} {p : C} :
    ClaimIn (GF := GF) ∅ s p = Claim s p := by
  unfold ClaimIn Claim; rw [IslandsTokBind.claimR_eq]

end EnclosedToks

/-! ## Interpretation obligations (`ExInterp`, `ExBindInterp`, `BindsSub`) -/

/-- Soundness of `ExCodes.exIn` with respect to `interp`: every code directly owning `a` entails `ExAtom a`. -/
def ExInterp {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [ExCodes World C]
    [IslandsExTok GF] (interp : C → tProp GF C) : Prop :=
  ∀ c a, ExCodes.exIn (W := World) c a → interp c ⊢ iprop(liftI (IslandsExTok.ExAtom a) ∗ True)

/-- Soundness of `SlotBind` / `ClaimBind` inside `interp c`: every top-level key, show, and claim end
    in `interp c`'s footprint carries its `SlotBind` / `ClaimBind` with all bound atoms directly owned
    by `c` (`exIn`) and protecting all `.ex` crossings along its `Top` path (`exSafe`). -/
def ExBindInterp {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [ExCodes World C]
    [IslandsExTok GF] (interp : C → tProp GF C) : Prop :=
  ∀ c w f, interp c w f ⊢
    ([∗list] e ∈ f.toList,
      match e with
      | .key s _ _ _ | .show s _ =>
          ∃ B : Finset Atom,
            ⌜(∀ b ∈ B, ExCodes.exIn (W := World) c b) ∧
             (∀ D : Atom → Prop, (∀ b ∈ B, ¬ D b) → ExCodes.exSafe (W := World) D c e)⌝ ∗
            IslandsExTok.SlotBind s B
      | .claim s _ =>
          ∃ B : Finset Atom,
            ⌜(∀ b ∈ B, ExCodes.exIn (W := World) c b) ∧
             (∀ D : Atom → Prop, (∀ b ∈ B, ¬ D b) → ExCodes.exSafe (W := World) D c e)⌝ ∗
            IslandsExTok.ClaimBind s B
      | .busy _ => emp) ∗ True

/-- Per-end binding witness for `BindsSub`. -/
def endBindSub {GF : BundledGFunctors} {C : Type} [IslandsExTok GF]
    (H_halves : Finset Atom) : Islands2.End C → IProp GF
  | .key s _ _ _ | .show s _ => iprop(∃ B : Finset Atom, ⌜B ⊆ H_halves⌝ ∗ IslandsExTok.SlotBind s B)
  | .claim s _ => iprop(∃ B : Finset Atom, ⌜B ⊆ H_halves⌝ ∗ IslandsExTok.ClaimBind s B)
  | .busy _ => emp

/-- Caller-frame binding witness for `open_frame`: every top-level key, show, and claim end held by `P`
    carries `SlotBind` / `ClaimBind` whose atoms all lie in `H_halves`. -/
def BindsSub {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [IslandsExTok GF]
    (H_halves : Finset Atom) (P : tProp GF C) : Prop :=
  ∀ w f, P w f ⊢ ([∗list] e ∈ f.toList, endBindSub (GF := GF) H_halves e) ∗ True

section BindsSubLemmas

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [IslandsExTok GF]

private theorem bigSepL_bindsSub_mono {H₁ H₂ : Finset Atom} (hsub : H₁ ⊆ H₂) :
    ∀ (l : List (Islands2.End C)),
      ([∗list] e ∈ l, endBindSub (GF := GF) H₁ e) ⊢ ([∗list] e ∈ l, endBindSub (GF := GF) H₂ e)
  | [] => .rfl
  | e :: l =>
    (BigSepL.bigSepL_cons (Φ := fun _ x => endBindSub (GF := GF) H₁ x)).1.trans <| (sep_mono (by
      cases e with
      | key s _ _ _ => exact exists_mono fun B => sep_mono_left (pure_mono fun h => h.trans hsub)
      | «show» s _ => exact exists_mono fun B => sep_mono_left (pure_mono fun h => h.trans hsub)
      | claim s _ => exact exists_mono fun B => sep_mono_left (pure_mono fun h => h.trans hsub)
      | busy _ => exact .rfl) (bigSepL_bindsSub_mono hsub l)).trans
      (BigSepL.bigSepL_cons (Φ := fun _ x => endBindSub (GF := GF) H₂ x)).2

private theorem bigSepL_bindsSub_perm {H : Finset Atom} {l₁ l₂ : List (Islands2.End C)}
    (hp : l₁.Perm l₂) :
    ([∗list] e ∈ l₁, endBindSub (GF := GF) H e) ⊢ ([∗list] e ∈ l₂, endBindSub (GF := GF) H e) := by
  induction hp with
  | nil => exact .rfl
  | cons _ _ ih =>
    exact (BigSepL.bigSepL_cons (Φ := fun _ x => endBindSub (GF := GF) H x)).1.trans
      ((sep_mono_right ih).trans (BigSepL.bigSepL_cons (Φ := fun _ x => endBindSub (GF := GF) H x)).2)
  | swap _ _ _ =>
    exact (BigSepL.bigSepL_cons (Φ := fun _ x => endBindSub (GF := GF) H x)).1.trans <|
      (sep_mono_right (BigSepL.bigSepL_cons (Φ := fun _ x => endBindSub (GF := GF) H x)).1).trans <|
        sep_left_comm.1.trans <|
          (sep_mono_right (BigSepL.bigSepL_cons (Φ := fun _ x => endBindSub (GF := GF) H x)).2).trans
            (BigSepL.bigSepL_cons (Φ := fun _ x => endBindSub (GF := GF) H x)).2
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem bigSepL_bindsSub_append {H : Finset Atom} :
    ∀ (l₁ l₂ : List (Islands2.End C)),
      ([∗list] e ∈ l₁, endBindSub (GF := GF) H e) ∗ ([∗list] e ∈ l₂, endBindSub (GF := GF) H e) ⊢
        ([∗list] e ∈ l₁ ++ l₂, endBindSub (GF := GF) H e)
  | [], _ => emp_sep.1
  | _ :: l₁, l₂ =>
    (sep_mono_left (BigSepL.bigSepL_cons (Φ := fun _ x => endBindSub (GF := GF) H x)).1).trans <|
      sep_assoc.1.trans <|
        (sep_mono_right (bigSepL_bindsSub_append l₁ l₂)).trans
          (BigSepL.bigSepL_cons (Φ := fun _ x => endBindSub (GF := GF) H x)).2

theorem bindsSub_mono {H₁ H₂ : Finset Atom} {P : tProp GF C} (hsub : H₁ ⊆ H₂) (hP : BindsSub H₁ P) :
    BindsSub H₂ P := fun w f =>
  (hP w f).trans (sep_mono_left (bigSepL_bindsSub_mono hsub f.toList))

theorem bindsSub_emp {H : Finset Atom} : BindsSub (GF := GF) (C := C) H emp := fun _ f =>
  pure_elim_left fun hf => by
    subst hf; rw [Finset.toList_empty]
    exact emp_sep.2.trans (sep_mono_right true_intro)

theorem bindsSub_liftI {H : Finset Atom} {R : IProp GF} : BindsSub (GF := GF) (C := C) H (liftI R) := fun _ f =>
  pure_elim_left fun hf => by
    subst hf; rw [Finset.toList_empty]
    exact true_intro.trans emp_sep.2

theorem bindsSub_sep {H₁ H₂ : Finset Atom} {P Q : tProp GF C}
    (hP : BindsSub H₁ P) (hQ : BindsSub H₂ Q) : BindsSub (H₁ ∪ H₂) iprop(P ∗ Q) := fun w f =>
  Graded.sep_elim_at fun f₁ f₂ hf hd => by
    have hperm : (f₁.toList ++ f₂.toList).Perm f.toList := by
      rw [hf]
      refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).2 fun e => by
        simp [Finset.mem_union]
      exact List.nodup_append.2 ⟨Finset.nodup_toList _, Finset.nodup_toList _,
        fun e₁ he₁ e₂ he₂ heq =>
          Finset.disjoint_left.1 hd (Finset.mem_toList.1 he₁) (heq ▸ Finset.mem_toList.1 he₂)⟩
    refine (sep_mono ((hP w f₁).trans (sep_mono_left (bigSepL_bindsSub_mono (H₂ := H₁ ∪ H₂) Finset.subset_union_left _)))
      ((hQ w f₂).trans (sep_mono_left (bigSepL_bindsSub_mono (H₂ := H₁ ∪ H₂) Finset.subset_union_right _)))).trans ?_
    iintro ⟨⟨H1, -⟩, ⟨H2, -⟩⟩
    isplitl [H1 H2]
    · iapply (bigSepL_bindsSub_perm hperm)
      iapply (bigSepL_bindsSub_append f₁.toList f₂.toList)
      iframe H1 H2
    · ipureintro; trivial

end BindsSubLemmas

/-! ## Per-end ready-or-sealed footprint combinator (`readyOrSealedAt`, `readyOrSealed`) -/

section ReadyOrSealed

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [ExCodes World C]
  [IslandsTok GF C] [IslandsExTok GF]

/-- Per-end live readiness at `killT K w`: either `ReadyLiveX` holds for `e` at `(w, killT K w)`,
    or `e` carries a `SlotBind`/`ClaimBind` containing an atom dead at `killT K w`. -/
def EndReadyOrSealed (Zs : List (Slot × C × Finset (Islands2.End C))) (w : World) (K : Finset Atom)
    (e : Islands2.End C) : IProp GF :=
  match e with
  | .key s _ _ _ | .show s _ =>
      iprop(⌜ReadyLiveX (finOf Zs) (IWorld.dead w) (killT K w) (Newly w (killT K w)) e⌝ ∨
        (∃ B : Finset Atom, ⌜∃ b ∈ B, IWorld.dead (killT K w) b⌝ ∗
          IslandsExTok.SlotBind s B))
  | .claim s _ =>
      iprop(⌜ReadyLiveX (finOf Zs) (IWorld.dead w) (killT K w) (Newly w (killT K w)) e⌝ ∨
        (∃ B : Finset Atom, ⌜∃ b ∈ B, IWorld.dead (killT K w) b⌝ ∗
          IslandsExTok.ClaimBind s B))
  | .busy _ => iprop(⌜False⌝)

/-- Per-end non-busy + ready-or-sealed witness at `∅` (`w` itself) and all trigger atoms `{a}` (`a ∈ S`). -/
def endReadyOrSealedAll (Zs : List (Slot × C × Finset (Islands2.End C))) (S : Finset Atom)
    (w : World) (e : Islands2.End C) : IProp GF :=
  iprop(⌜∀ t, e ≠ Islands2.End.busy t⌝ ∧
    EndReadyOrSealed (GF := GF) Zs w ∅ e ∧
    ∀ (a : Atom), ⌜a ∈ S⌝ → EndReadyOrSealed (GF := GF) Zs w {a} e)

/-- Footprint combinator: holds `P` and non-destructively witnesses that every end `e` in `P`'s
    footprint is non-busy and satisfies `EndReadyOrSealed Zs (step w) a e` for every `a ∈ S`. -/
def readyOrSealedAt (step : World → World) (Zs : List (Slot × C × Finset (Islands2.End C)))
    (S : Finset Atom) (P : tProp GF C) : tProp GF C :=
  fun w f => iprop(P w f ∧ (([∗list] e ∈ f.toList, endReadyOrSealedAll (GF := GF) Zs S (step w) e) ∗ True))

/-- `readyOrSealedAt` at the current world (`step = id`). -/
abbrev readyOrSealed (Zs : List (Slot × C × Finset (Islands2.End C))) (S : Finset Atom)
    (P : tProp GF C) : tProp GF C :=
  readyOrSealedAt id Zs S P

theorem readyOrSealedAt_elim {step : World → World} {Zs : List (Slot × C × Finset (Islands2.End C))}
    {S : Finset Atom} {P : tProp GF C} :
    readyOrSealedAt step Zs S P ⊢@{tProp GF C} P :=
  fun _ _ => and_elim_l

theorem readyOrSealedAt_mono_S {step : World → World} {Zs : List (Slot × C × Finset (Islands2.End C))}
    {S₁ S₂ : Finset Atom} {P : tProp GF C} (hsub : S₁ ⊆ S₂) :
    readyOrSealedAt step Zs S₂ P ⊢@{tProp GF C} readyOrSealedAt step Zs S₁ P := by
  intro w f
  refine and_intro and_elim_l (and_elim_r.trans (sep_mono_left ?_))
  have go : ∀ l : List (Islands2.End C),
      ([∗list] e ∈ l, endReadyOrSealedAll (GF := GF) Zs S₂ (step w) e) ⊢
        [∗list] e ∈ l, endReadyOrSealedAll (GF := GF) Zs S₁ (step w) e := by
    intro l
    induction l with
    | nil => exact .rfl
    | cons x l ih =>
      refine (BigSepL.bigSepL_cons (Φ := fun _ e => endReadyOrSealedAll (GF := GF) Zs S₂ (step w) e)).1.trans ?_
      refine (sep_mono ?_ ih).trans
        (BigSepL.bigSepL_cons (Φ := fun _ e => endReadyOrSealedAll (GF := GF) Zs S₁ (step w) e)).2
      refine and_intro and_elim_l (and_elim_r.trans (and_intro and_elim_l (and_elim_r.trans (forall_intro fun a =>
        imp_intro ((and_mono (forall_elim a) (pure_mono fun ha => hsub ha)).trans (imp_elim .rfl))))))
  exact go f.toList

theorem readyOrSealedAt_emp {step : World → World} {Zs : List (Slot × C × Finset (Islands2.End C))}
    {S : Finset Atom} :
    (emp : tProp GF C) ⊢ readyOrSealedAt step Zs S emp := by
  intro w f
  refine and_intro .rfl ?_
  show (Graded.emp : Graded (Islands2.End C) (IProp GF)) f ⊢ _
  unfold Graded.emp
  iintro ⟨%hf, -⟩
  subst hf
  simp only [Finset.toList_empty]
  isplitl []
  · iempintro
  · ipureintro; trivial

theorem readyOrSealedAt_liftI {step : World → World} {Zs : List (Slot × C × Finset (Islands2.End C))}
    {S : Finset Atom} {R : IProp GF} :
    (liftI R : tProp GF C) ⊢ readyOrSealedAt step Zs S (liftI R) := by
  intro w f
  refine and_intro .rfl ?_
  show (Graded.embed R : Graded (Islands2.End C) (IProp GF)) f ⊢ _
  unfold Graded.embed
  iintro ⟨%hf, -⟩
  subst hf
  simp only [Finset.toList_empty]
  isplitl []
  · iempintro
  · ipureintro; trivial

theorem readyOrSealedAt_now {step : World → World} {Zs : List (Slot × C × Finset (Islands2.End C))}
    {S : Finset Atom} {φ : World → Prop} :
    (now φ : tProp GF C) ⊢ readyOrSealedAt step Zs S (now φ) := by
  intro w f
  refine and_intro .rfl ?_
  show (iprop(⌜f = ∅ ∧ φ w⌝ ∧ emp) : IProp GF) ⊢ _
  iintro ⟨⟨%hf, -⟩, -⟩
  subst hf
  simp only [Finset.toList_empty]
  isplitl []
  · iempintro
  · ipureintro; trivial

private theorem bigSepL_ros_perm {Φ : Islands2.End C → IProp GF} {l₁ l₂ : List (Islands2.End C)}
    (hp : l₁.Perm l₂) :
    ([∗list] e ∈ l₁, Φ e) ⊢ [∗list] e ∈ l₂, Φ e := by
  induction hp with
  | nil => exact .rfl
  | cons _ _ ih =>
    exact (BigSepL.bigSepL_cons (Φ := fun _ e => Φ e)).1.trans <|
      (sep_mono_right ih).trans (BigSepL.bigSepL_cons (Φ := fun _ e => Φ e)).2
  | swap x y l =>
    exact (BigSepL.bigSepL_cons (Φ := fun _ e => Φ e)).1.trans <|
      (sep_mono_right (BigSepL.bigSepL_cons (Φ := fun _ e => Φ e)).1).trans <|
      sep_left_comm.1.trans <|
      (sep_mono_right (BigSepL.bigSepL_cons (Φ := fun _ e => Φ e)).2).trans
        (BigSepL.bigSepL_cons (Φ := fun _ e => Φ e)).2
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem bigSepL_ros_append {Φ : Islands2.End C → IProp GF} :
    ∀ (l₁ l₂ : List (Islands2.End C)),
    ([∗list] e ∈ l₁, Φ e) ∗ ([∗list] e ∈ l₂, Φ e) ⊢ [∗list] e ∈ (l₁ ++ l₂), Φ e
  | [], _ => sep_elim_right
  | _ :: l₁, l₂ =>
    (sep_mono_left (BigSepL.bigSepL_cons (Φ := fun _ e => Φ e)).1).trans <|
      sep_assoc.1.trans <|
      (sep_mono_right (bigSepL_ros_append l₁ l₂)).trans
        (BigSepL.bigSepL_cons (Φ := fun _ e => Φ e)).2

theorem readyOrSealedAt_sep {step : World → World} {Zs : List (Slot × C × Finset (Islands2.End C))}
    {S : Finset Atom} {P Q : tProp GF C} :
    iprop(readyOrSealedAt step Zs S P ∗ readyOrSealedAt step Zs S Q) ⊢@{tProp GF C}
      readyOrSealedAt step Zs S iprop(P ∗ Q) := by
  intro w f
  refine Graded.sep_elim_at fun f₁ f₂ hf hd => ?_
  refine and_intro ?_ ?_
  · refine (sep_mono and_elim_l and_elim_l).trans ?_
    exact Graded.sep_intro_at hf hd
  · refine (sep_mono and_elim_r and_elim_r).trans ?_
    iintro ⟨⟨H1, -⟩, ⟨H2, -⟩⟩
    have hperm : (f₁.toList ++ f₂.toList).Perm f.toList := by
      rw [hf]
      exact (List.perm_ext_iff_of_nodup
        (List.nodup_append.2 ⟨f₁.nodup_toList, f₂.nodup_toList, fun e₁ h1 e₂ h2 he =>
          Finset.disjoint_left.1 hd (Finset.mem_toList.1 h1) (Finset.mem_toList.1 (he ▸ h2))⟩)
        (f₁ ∪ f₂).nodup_toList).2 fun e => by simp
    isplitl [H1 H2]
    · iapply (bigSepL_ros_perm hperm)
      iapply (bigSepL_ros_append f₁.toList f₂.toList)
      iframe H1 H2
    · ipureintro; trivial

theorem readyOrSealedAt_exists {α : Type*} {step : World → World}
    {Zs : List (Slot × C × Finset (Islands2.End C))} {S : Finset Atom} {P : α → tProp GF C} :
    iprop(∃ x, readyOrSealedAt step Zs S (P x)) ⊢@{tProp GF C} readyOrSealedAt step Zs S iprop(∃ x, P x) :=
  exists_elim fun x => fun w f =>
    and_intro (and_elim_l.trans (exists_intro (PROP := tProp GF C) x w f)) and_elim_r

theorem readyOrSealedAt_keyIn {step : World → World}
    {Zs : List (Slot × C × Finset (Islands2.End C))} {S B : Finset Atom}
    {s : Slot} {m : KMode} {c p : C} {F : World → World} :
    now (fun w => ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S, K = {a}) →
        ReadyLiveX (finOf Zs) (IWorld.dead (step w)) (killT K (step w))
          (Newly (step w) (killT K (step w))) (keyEnd s m c p) ∨
        ∃ b ∈ B, IWorld.dead (killT K (step w)) b) ∗
      tick F (KeyIn B s m c p) ⊢@{tProp GF C}
      readyOrSealedAt step Zs S (tick F (KeyIn B s m c p)) := by
  intro w f
  refine Graded.sep_elim_at fun f₁ f₂ hf _ => ?_
  refine and_intro ?_ ?_
  · show (iprop(⌜f₁ = ∅ ∧ _⌝ ∧ emp) ∗ (KeyIn B s m c p : tProp GF C) (F w) f₂) ⊢
      (KeyIn B s m c p : tProp GF C) (F w) f
    iintro ⟨⟨⟨%hf₁, -⟩, -⟩, Hk⟩
    subst hf₁; rw [Finset.empty_union] at hf; subst hf; iexact Hk
  · show (iprop(⌜f₁ = ∅ ∧ _⌝ ∧ emp) ∗
        (iprop(⌜f₂ = {keyEnd s m c p}⌝ ∧ IslandsExTok.SlotBind s B) : IProp GF)) ⊢ _
    iintro ⟨⟨⟨%hf₁, %hcond⟩, -⟩, ⟨%hf2, Hsb⟩⟩
    subst hf₁; rw [Finset.empty_union] at hf; subst hf; subst hf2
    simp only [Finset.toList_singleton]
    have hK : ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S, K = {a}) →
        IslandsExTok.SlotBind (GF := GF) s B ⊢ EndReadyOrSealed (GF := GF) Zs (step w) K (keyEnd s m c p) := by
      intro K hKS
      iintro Hsb
      unfold EndReadyOrSealed
      rcases hcond K hKS with hR | ⟨b, hbB, hdb⟩
      · cases m with
        | edit => simp only [keyEnd] at hR ⊢; ileft; ipureintro; exact hR
        | «show» => simp only [keyEnd] at hR ⊢; ileft; ipureintro; exact hR
      · cases m with
        | edit => simp only [keyEnd]; iright; iexists B; iframe Hsb; ipureintro; exact ⟨b, hbB, hdb⟩
        | «show» => simp only [keyEnd]; iright; iexists B; iframe Hsb; ipureintro; exact ⟨b, hbB, hdb⟩
    isplitl [Hsb]
    · iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => endReadyOrSealedAll (GF := GF) Zs S (step w) e)).2
      unfold endReadyOrSealedAll
      isplit
      · ipureintro; intro t; cases m <;> simp [keyEnd]
      · isplit
        · iapply (hK ∅ (.inl rfl)) $$ Hsb
        · iintro %a %ha
          iapply (hK {a} (.inr ⟨a, ha, rfl⟩)) $$ Hsb
    · ipureintro; trivial

theorem readyOrSealedAt_keyOIn {step : World → World}
    {Zs : List (Slot × C × Finset (Islands2.End C))} {S B : Finset Atom}
    {s : Slot} {c p : C} {F : World → World} :
    now (fun w => ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S, K = {a}) →
        ReadyLiveX (finOf Zs) (IWorld.dead (step w)) (killT K (step w))
          (Newly (step w) (killT K (step w))) (.key s .own c p) ∨
        ∃ b ∈ B, IWorld.dead (killT K (step w)) b) ∗
      tick F (KeyOIn B s c p) ⊢@{tProp GF C}
      readyOrSealedAt step Zs S (tick F (KeyOIn B s c p)) := by
  intro w f
  refine Graded.sep_elim_at fun f₁ f₂ hf _ => ?_
  refine and_intro ?_ ?_
  · show (iprop(⌜f₁ = ∅ ∧ _⌝ ∧ emp) ∗ (KeyOIn B s c p : tProp GF C) (F w) f₂) ⊢
      (KeyOIn B s c p : tProp GF C) (F w) f
    iintro ⟨⟨⟨%hf₁, -⟩, -⟩, Hk⟩
    subst hf₁; rw [Finset.empty_union] at hf; subst hf; iexact Hk
  · show (iprop(⌜f₁ = ∅ ∧ _⌝ ∧ emp) ∗
        (iprop(⌜f₂ = {.key s .own c p}⌝ ∧ IslandsExTok.SlotBind s B) : IProp GF)) ⊢ _
    iintro ⟨⟨⟨%hf₁, %hcond⟩, -⟩, ⟨%hf2, Hsb⟩⟩
    subst hf₁; rw [Finset.empty_union] at hf; subst hf; subst hf2
    simp only [Finset.toList_singleton]
    have hK : ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S, K = {a}) →
        IslandsExTok.SlotBind (GF := GF) s B ⊢ EndReadyOrSealed (GF := GF) Zs (step w) K (.key s .own c p) := by
      intro K hKS
      iintro Hsb
      unfold EndReadyOrSealed
      rcases hcond K hKS with hR | ⟨b, hbB, hdb⟩
      · ileft; ipureintro; exact hR
      · iright; iexists B; iframe Hsb; ipureintro; exact ⟨b, hbB, hdb⟩
    isplitl [Hsb]
    · iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => endReadyOrSealedAll (GF := GF) Zs S (step w) e)).2
      unfold endReadyOrSealedAll
      isplit
      · ipureintro; intro t; simp
      · isplit
        · iapply (hK ∅ (.inl rfl)) $$ Hsb
        · iintro %a %ha
          iapply (hK {a} (.inr ⟨a, ha, rfl⟩)) $$ Hsb
    · ipureintro; trivial

theorem readyOrSealedAt_claimIn {step : World → World}
    {Zs : List (Slot × C × Finset (Islands2.End C))} {S B : Finset Atom}
    {s : Slot} {p : C} {F : World → World} :
    now (fun w => ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S, K = {a}) →
        ReadyLiveX (finOf Zs) (IWorld.dead (step w)) (killT K (step w))
          (Newly (step w) (killT K (step w))) (.claim s p) ∨
        ∃ b ∈ B, IWorld.dead (killT K (step w)) b) ∗
      tick F (ClaimIn B s p) ⊢@{tProp GF C}
      readyOrSealedAt step Zs S (tick F (ClaimIn B s p)) := by
  intro w f
  refine Graded.sep_elim_at fun f₁ f₂ hf _ => ?_
  refine and_intro ?_ ?_
  · show (iprop(⌜f₁ = ∅ ∧ _⌝ ∧ emp) ∗ (ClaimIn B s p : tProp GF C) (F w) f₂) ⊢
      (ClaimIn B s p : tProp GF C) (F w) f
    iintro ⟨⟨⟨%hf₁, -⟩, -⟩, Hc⟩
    subst hf₁; rw [Finset.empty_union] at hf; subst hf; iexact Hc
  · show (iprop(⌜f₁ = ∅ ∧ _⌝ ∧ emp) ∗
        (iprop(⌜f₂ = {.claim s p}⌝ ∧ IslandsExTok.ClaimBind s B) : IProp GF)) ⊢ _
    iintro ⟨⟨⟨%hf₁, %hcond⟩, -⟩, ⟨%hf2, Hcb⟩⟩
    subst hf₁; rw [Finset.empty_union] at hf; subst hf; subst hf2
    simp only [Finset.toList_singleton]
    have hK : ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S, K = {a}) →
        IslandsExTok.ClaimBind (GF := GF) s B ⊢ EndReadyOrSealed (GF := GF) Zs (step w) K (.claim s p) := by
      intro K hKS
      iintro Hcb
      unfold EndReadyOrSealed
      rcases hcond K hKS with hR | ⟨b, hbB, hdb⟩
      · ileft; ipureintro; exact hR
      · iright; iexists B; iframe Hcb; ipureintro; exact ⟨b, hbB, hdb⟩
    isplitl [Hcb]
    · iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => endReadyOrSealedAll (GF := GF) Zs S (step w) e)).2
      unfold endReadyOrSealedAll
      isplit
      · ipureintro; intro t; simp
      · isplit
        · iapply (hK ∅ (.inl rfl)) $$ Hcb
        · iintro %a %ha
          iapply (hK {a} (.inr ⟨a, ha, rfl⟩)) $$ Hcb
    · ipureintro; trivial

end ReadyOrSealed

/-! ## Enclosed dead-end normalization (`EndBinds`, `Rebindable`, `NormSplitYEx`, `NormSplitSYEx`) -/

section NormEx

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C]

/-- Single-end existential-enclosure binding atom used by `EndBinds`. -/
def endBindAtom [IslandsExTok GF] (e : Islands2.End C) (B : Finset Atom) : IProp GF :=
  match e with
  | .key s _ _ _ | .show s _ => IslandsExTok.SlotBind s B
  | .claim s _ => IslandsExTok.ClaimBind s B
  | .busy _ => emp

/-- Pointwise existential-enclosure bindings for all ends in footprint `f`. -/
def EndBinds [IslandsExTok GF] (f : Finset (Islands2.End C))
    (mb : Islands2.End C → Finset Atom) : IProp GF :=
  iprop([∗list] e ∈ f.toList, endBindAtom (GF := GF) e (mb e))

private theorem bigSepL_endBind_perm [IslandsExTok GF] {mb : Islands2.End C → Finset Atom}
    {l₁ l₂ : List (Islands2.End C)} (hp : l₁.Perm l₂) :
    (iprop([∗list] e ∈ l₁, endBindAtom (GF := GF) e (mb e)) : IProp GF) ⊢
      [∗list] e ∈ l₂, endBindAtom (GF := GF) e (mb e) := by
  induction hp with
  | nil => exact .rfl
  | cons _ _ ih =>
    exact (BigSepL.bigSepL_cons (Φ := fun _ e => endBindAtom (GF := GF) e (mb e))).1.trans <|
      (sep_mono_right ih).trans (BigSepL.bigSepL_cons (Φ := fun _ e => endBindAtom (GF := GF) e (mb e))).2
  | swap x y l =>
    exact (BigSepL.bigSepL_cons (Φ := fun _ e => endBindAtom (GF := GF) e (mb e))).1.trans <|
      (sep_mono_right (BigSepL.bigSepL_cons (Φ := fun _ e => endBindAtom (GF := GF) e (mb e))).1).trans <|
      sep_assoc.2.trans <| (sep_mono_left sep_comm.1).trans <| sep_assoc.1.trans <|
      (sep_mono_right (BigSepL.bigSepL_cons (Φ := fun _ e => endBindAtom (GF := GF) e (mb e))).2).trans
        (BigSepL.bigSepL_cons (Φ := fun _ e => endBindAtom (GF := GF) e (mb e))).2
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem bigSepL_endBind_mono [IslandsExTok GF] {mb₁ mb₂ : Islands2.End C → Finset Atom} :
    ∀ {l : List (Islands2.End C)}, (∀ e ∈ l, mb₁ e = mb₂ e) →
      (iprop([∗list] e ∈ l, endBindAtom (GF := GF) e (mb₁ e)) : IProp GF) ⊢
        [∗list] e ∈ l, endBindAtom (GF := GF) e (mb₂ e)
  | [], _ => .rfl
  | e :: l, h =>
    (BigSepL.bigSepL_cons (Φ := fun _ x => endBindAtom (GF := GF) x (mb₁ x))).1.trans <|
      (sep_mono (by rw [h e List.mem_cons_self])
        (bigSepL_endBind_mono fun x hx => h x (List.mem_cons_of_mem _ hx))).trans
      (BigSepL.bigSepL_cons (Φ := fun _ x => endBindAtom (GF := GF) x (mb₂ x))).2

private theorem endBinds_union [IslandsExTok GF] {f₁ f₂ : Finset (Islands2.End C)} (hd : Disjoint f₁ f₂)
    {mb₁ mb₂ mb : Islands2.End C → Finset Atom}
    (h1 : ∀ e ∈ f₁, mb e = mb₁ e) (h2 : ∀ e ∈ f₂, mb e = mb₂ e) :
    EndBinds (GF := GF) (f₁ ∪ f₂) mb ⊣⊢ EndBinds (GF := GF) f₁ mb₁ ∗ EndBinds (GF := GF) f₂ mb₂ := by
  have hperm : (f₁.toList ++ f₂.toList).Perm (f₁ ∪ f₂).toList :=
    (List.perm_ext_iff_of_nodup
      (List.nodup_append.2 ⟨f₁.nodup_toList, f₂.nodup_toList, fun e₁ ha e₂ hb he =>
        Finset.disjoint_left.1 hd (Finset.mem_toList.1 ha) (Finset.mem_toList.1 (he ▸ hb))⟩)
      (f₁ ∪ f₂).nodup_toList).2 fun e => by simp
  constructor
  · exact (bigSepL_endBind_perm hperm.symm).trans <|
      (BigSepL.bigSepL_append (Φ := fun _ e => endBindAtom (GF := GF) e (mb e))).1.trans <|
      sep_mono (bigSepL_endBind_mono fun e he => h1 e (Finset.mem_toList.1 he))
        (bigSepL_endBind_mono fun e he => h2 e (Finset.mem_toList.1 he))
  · exact (sep_mono (bigSepL_endBind_mono fun e he => (h1 e (Finset.mem_toList.1 he)).symm)
        (bigSepL_endBind_mono fun e he => (h2 e (Finset.mem_toList.1 he)).symm)).trans <|
      (BigSepL.bigSepL_append (Φ := fun _ e => endBindAtom (GF := GF) e (mb e))).2.trans
        (bigSepL_endBind_perm hperm)

/-- `interp` can be rebound atomically into `interpAt B` by adding `B` to every end's binding in `f`. -/
def Rebindable [IslandsExTok GF] (interp : C → tProp GF C)
    (interpAt : Finset Atom → C → tProp GF C) : Prop :=
  (∀ c, interpAt ∅ c = interp c) ∧
  ∀ (B : Finset Atom) (c : C) (w : World) (f : Finset (Islands2.End C)),
    interp c w f ⊢
      ∃ mb : Islands2.End C → Finset Atom,
        EndBinds (GF := GF) f mb ∗ (EndBinds (GF := GF) f (fun e => B ∪ mb e) -∗ interpAt B c w f)

/-- Pointwise binding-growth property at arbitrary outer binding `B₀`, closed under structural
    composition (including nested `.ex` shifts `B ↦ B ∪ xs`) and yielding `Rebindable` at `B₀ = ∅`.
    Enables L4 (`Sem/*I`) to prove `Rebindable` without naming `World`, `Slot`, or `Islands2.End`. -/
def RebindStep [IslandsExTok GF] (P : Finset Atom → tProp GF C) : Prop :=
  ∀ (B₀ B : Finset Atom) (w : World) (f : Finset (Islands2.End C)),
    P B₀ w f ⊢
      ∃ mb : Islands2.End C → Finset Atom,
        EndBinds (GF := GF) f mb ∗ (EndBinds (GF := GF) f (fun e => B ∪ mb e) -∗ P (B ∪ B₀) w f)

theorem Rebindable.of_step [IslandsExTok GF] {interp : C → tProp GF C}
    {interpAt : Finset Atom → C → tProp GF C}
    (h0 : ∀ c, interpAt ∅ c = interp c)
    (hS : ∀ c, RebindStep (GF := GF) (fun B => interpAt B c)) :
    Rebindable interp interpAt :=
  ⟨h0, fun B c w f => by
    have h := hS c ∅ B w f
    dsimp only at h
    rwa [h0 c, Finset.union_empty] at h⟩

theorem RebindStep.congr [IslandsExTok GF] {P Q : Finset Atom → tProp GF C}
    (h1 : ∀ B, Q B ⊢ P B) (h2 : ∀ B, P B ⊢ Q B) (hP : RebindStep (GF := GF) P) :
    RebindStep (GF := GF) Q := fun B₀ B w f =>
  (h1 B₀ w f).trans <| (hP B₀ B w f).trans <|
    exists_mono fun _ => sep_mono_right (wand_mono .rfl (h2 (B ∪ B₀) w f))

theorem RebindStep.const_empty [IslandsExTok GF] {P : tProp GF C}
    (h : P ⊢ only (fun _ _ => False) P) :
    RebindStep (GF := GF) (fun _ => P) := fun _ _ w f => by
  refine (h w f).trans ?_
  unfold only Graded.only
  iintro ⟨%hf, HP⟩
  have hfe : f = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun e he => hf e he
  subst hfe
  iexists fun _ => ∅
  unfold EndBinds
  simp only [Finset.toList_empty]
  isplitl []
  · iapply (BigSepL.bigSepL_nil (Φ := fun _ e => endBindAtom (GF := GF) e ∅)).2; iempintro
  · iintro _; iexact HP

theorem RebindStep.const_emp [IslandsExTok GF] :
    RebindStep (GF := GF) (fun _ => (emp : tProp GF C)) :=
  RebindStep.const_empty fun _ _ => and_intro (and_elim_l.trans (pure_mono fun hf _ h => by simp [hf] at h)) .rfl

theorem RebindStep.const_false [IslandsExTok GF] :
    RebindStep (GF := GF) (fun _ => (iprop(False) : tProp GF C)) :=
  RebindStep.const_empty fun _ _ => false_elim

theorem RebindStep.const_liftI [IslandsExTok GF] (R : IProp GF) :
    RebindStep (GF := GF) (fun _ => (liftI R : tProp GF C)) :=
  RebindStep.const_empty fun _ _ => and_intro (and_elim_l.trans (pure_mono fun hf _ h => by simp [hf] at h)) .rfl

theorem RebindStep.const_dead [IslandsExTok GF] (a : Atom) :
    RebindStep (GF := GF) (fun _ => (dead a : tProp GF C)) :=
  RebindStep.const_empty fun _ _ => and_intro (and_elim_l.trans (pure_mono fun hf _ h => by simp [hf.1] at h)) .rfl

theorem RebindStep.const_alive [IslandsExTok GF] (a : Atom) :
    RebindStep (GF := GF) (fun _ => (alive a : tProp GF C)) :=
  RebindStep.const_empty fun _ _ => and_intro (and_elim_l.trans (pure_mono fun hf _ h => by simp [hf.1] at h)) .rfl

theorem RebindStep.const_incl [IslandsExTok GF] (a b : Atom) :
    RebindStep (GF := GF) (fun _ => (Timed.incl a b : tProp GF C)) :=
  RebindStep.const_empty fun _ _ => and_intro (and_elim_l.trans (pure_mono fun hf _ h => by simp [hf.1] at h)) .rfl

theorem RebindStep.keyIn [IslandsExTok GF] {s : Slot} {m : KMode} {c p : C} :
    RebindStep (GF := GF) (fun B => KeyIn B s m c p) := fun B₀ B _ f => by
  unfold KeyIn tokT Timed.lift Graded.tok
  iintro ⟨%hf, Hsb⟩
  subst hf
  iexists fun _ => B₀
  unfold EndBinds
  simp only [Finset.toList_singleton]
  have ha : ∀ B', endBindAtom (GF := GF) (keyEnd s m c p) B' = IslandsExTok.SlotBind s B' := fun _ => by
    cases m <;> rfl
  isplitl [Hsb]
  · iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => endBindAtom (GF := GF) e B₀)).2
    rw [ha]; iexact Hsb
  · iintro Hsb'
    isplit
    · ipureintro; trivial
    · rw [← ha]
      iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => endBindAtom (GF := GF) e (B ∪ B₀))).1
      iexact Hsb'

theorem RebindStep.keyOIn [IslandsExTok GF] {s : Slot} {c p : C} :
    RebindStep (GF := GF) (fun B => KeyOIn B s c p) := fun B₀ B _ f => by
  unfold KeyOIn tokT Timed.lift Graded.tok
  iintro ⟨%hf, Hsb⟩
  subst hf
  iexists fun _ => B₀
  unfold EndBinds
  simp only [Finset.toList_singleton]
  have ha : ∀ B', endBindAtom (GF := GF) (.key s .own c p) B' = IslandsExTok.SlotBind s B' := fun _ => rfl
  isplitl [Hsb]
  · iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => endBindAtom (GF := GF) e B₀)).2
    rw [ha]; iexact Hsb
  · iintro Hsb'
    isplit
    · ipureintro; trivial
    · rw [← ha]
      iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => endBindAtom (GF := GF) e (B ∪ B₀))).1
      iexact Hsb'

theorem RebindStep.claimIn [IslandsExTok GF] {s : Slot} {p : C} :
    RebindStep (GF := GF) (fun B => ClaimIn B s p) := fun B₀ B _ f => by
  unfold ClaimIn tokT Timed.lift Graded.tok
  iintro ⟨%hf, Hcb⟩
  subst hf
  iexists fun _ => B₀
  unfold EndBinds
  simp only [Finset.toList_singleton]
  have ha : ∀ B', endBindAtom (GF := GF) (.claim s p) B' = IslandsExTok.ClaimBind s B' := fun _ => rfl
  isplitl [Hcb]
  · iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => endBindAtom (GF := GF) e B₀)).2
    rw [ha]; iexact Hcb
  · iintro Hcb'
    isplit
    · ipureintro; trivial
    · rw [← ha]
      iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => endBindAtom (GF := GF) e (B ∪ B₀))).1
      iexact Hcb'

theorem RebindStep.sep [IslandsExTok GF] {P Q : Finset Atom → tProp GF C}
    (hP : RebindStep (GF := GF) P) (hQ : RebindStep (GF := GF) Q) :
    RebindStep (GF := GF) (fun B => iprop(P B ∗ Q B)) := fun B₀ B w f => by
  refine Graded.sep_elim_at fun f₁ f₂ hf hd => ?_
  iintro ⟨HP, HQ⟩
  icases hP B₀ B w f₁ $$ HP with ⟨%mb₁, Hb₁, Hw₁⟩
  icases hQ B₀ B w f₂ $$ HQ with ⟨%mb₂, Hb₂, Hw₂⟩
  subst hf
  let mb : Islands2.End C → Finset Atom := fun e => if e ∈ f₁ then mb₁ e else mb₂ e
  have h1 : ∀ e ∈ f₁, mb e = mb₁ e := fun e he => ite_eq_left he
  have h2 : ∀ e ∈ f₂, mb e = mb₂ e := fun e he => ite_eq_right (Finset.disjoint_right.1 hd he)
  iexists mb
  isplitl [Hb₁ Hb₂]
  · iapply (endBinds_union hd h1 h2).2
    iframe Hb₁ Hb₂
  · iintro Hb'
    icases (endBinds_union (mb₁ := fun e => B ∪ mb₁ e) (mb₂ := fun e => B ∪ mb₂ e) hd
        (fun e he => by simp [h1 e he]) (fun e he => by simp [h2 e he])).1 $$ Hb' with ⟨Hb₁', Hb₂'⟩
    ihave HP' := Hw₁ $$ Hb₁'
    ihave HQ' := Hw₂ $$ Hb₂'
    iapply (Graded.sep_union hd)
    iframe HP' HQ'

theorem RebindStep.exists [IslandsExTok GF] {α : Sort*} {P : α → Finset Atom → tProp GF C}
    (hP : ∀ x, RebindStep (GF := GF) (P x)) :
    RebindStep (GF := GF) (fun B => iprop(∃ x, P x B)) := fun B₀ B w f =>
  ((Pw.exists_at (Φ := fun x => P x B₀)).1 f).trans <| Graded.exists_at.1.trans <|
    exists_elim fun x => (hP x B₀ B w f).trans <|
      exists_mono fun _ => sep_mono_right (wand_mono .rfl
        ((exists_intro (Ψ := fun x => P x (B ∪ B₀) w f) x).trans
          (Graded.exists_at.2.trans ((Pw.exists_at (Φ := fun x => P x (B ∪ B₀))).2 f))))

theorem RebindStep.or [IslandsExTok GF] {P Q : Finset Atom → tProp GF C}
    (hP : RebindStep (GF := GF) P) (hQ : RebindStep (GF := GF) Q) :
    RebindStep (GF := GF) (fun B => iprop(P B ∨ Q B)) := fun B₀ B w f => by
  refine or_elim ?_ ?_
  · exact (hP B₀ B w f).trans (exists_mono fun _ => sep_mono_right (wand_mono .rfl or_intro_l))
  · exact (hQ B₀ B w f).trans (exists_mono fun _ => sep_mono_right (wand_mono .rfl or_intro_r))

theorem RebindStep.pure_and [IslandsExTok GF] {φ : Prop} {P : Finset Atom → tProp GF C}
    (hP : φ → RebindStep (GF := GF) P) :
    RebindStep (GF := GF) (fun B => iprop(⌜φ⌝ ∧ P B)) := fun B₀ B w f => by
  show (iprop(⌜φ⌝ ∧ P B₀ w f) : IProp GF) ⊢ _
  refine pure_elim_left fun hφ => (hP hφ B₀ B w f).trans <|
    exists_mono fun _ => sep_mono_right (wand_mono .rfl (and_intro (pure_intro hφ) .rfl))

theorem RebindStep.shift [IslandsExTok GF] (xs : Finset Atom) {P : Finset Atom → tProp GF C}
    (hP : RebindStep (GF := GF) P) :
    RebindStep (GF := GF) (fun B => P (B ∪ xs)) := fun B₀ B w f => by
  have h := hP (B₀ ∪ xs) B w f
  dsimp only
  rwa [← Finset.union_assoc] at h

theorem RebindStep.bigSepL [IslandsExTok GF] {α : Type*} {P : α → Finset Atom → tProp GF C} :
    ∀ {l : List α}, (∀ x ∈ l, RebindStep (GF := GF) (P x)) →
      RebindStep (GF := GF) (fun B => iprop([∗list] x ∈ l, P x B))
  | [], _ =>
    RebindStep.congr (fun B => (BigSepL.bigSepL_nil (Φ := fun _ y => P y B)).1)
      (fun B => (BigSepL.bigSepL_nil (Φ := fun _ y => P y B)).2) RebindStep.const_emp
  | x :: _, h =>
    RebindStep.congr (fun B => (BigSepL.bigSepL_cons (Φ := fun _ y => P y B)).1)
      (fun B => (BigSepL.bigSepL_cons (Φ := fun _ y => P y B)).2)
      (RebindStep.sep (h x List.mem_cons_self) (RebindStep.bigSepL fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- One normalization step for `normY_ex`, supporting dead `ClaimIn B` / `KeyIn B .show` under `.ex`. -/
def NormSplitYEx [IslandsTok GF C] [IslandsExTok GF]
    (interpAt : Finset Atom → C → tProp GF C) (G : World → C → Prop) : Prop :=
  ∀ c, interpAt ∅ c ⊢ iprop(∃ d, nleU d c ∗ ((now (G · d) ∗ interpAt ∅ d) ∨
    ∃ (B : Finset Atom) (t : Slot) (q : C), dead t.atom ∗
      ((ClaimIn B t q ∗ (∀ c₀ f₀, liftI (IslandsTok.FinR t c₀ f₀) ∗ leU c₀ q ∗ interpAt B c₀ -∗
          ∃ c', nleU c' d ∗ interpAt ∅ c')) ∨
       (∃ p, KeyIn B t .show q p ∗ (interpAt B q -∗ ∃ c', nleU c' d ∗ interpAt ∅ c')))))

/-- One seated normalization step for `normSY_ex`, supporting dead `ClaimIn B` / `KeyIn B .show` under `.ex`. -/
def NormSplitSYEx [IslandsTok GF C] [IslandsExTok GF] {X : Type} [SeatCodes C X]
    (interpAt : Finset Atom → C → tProp GF C) (G : World → C → Prop) (l : ℚ) : Prop :=
  ∀ c, SeatedC l (SeatCodes.seat c) c (interpAt ∅ c) ⊢ iprop(∃ d, nleU d c ∗
    ((now (G · d) ∗ SeatedC l (SeatCodes.seat d) d (interpAt ∅ d)) ∨
     ∃ (B : Finset Atom) (t : Slot) (q : C), dead t.atom ∗
       ((ClaimIn B t q ∗ (∀ (c₀ : C) (l₀ : ℚ) (p₀ : C) (f₀ : Finset (Islands2.End C)),
            liftI (IslandsTok.FinR t c₀ f₀) ∗ leU c₀ q ∗ liftI (IslandsTok.LvlR t l₀ p₀) ∗
            SeatedC l₀ (SeatCodes.seat q) c₀ (interpAt B c₀) -∗
              ∃ c', nleU c' d ∗ SeatedC l (SeatCodes.seat c') c' (interpAt ∅ c'))) ∨
        (∃ p, KeyIn B t .show q p ∗
          (∀ (l₀ : ℚ) (p₀ : C), liftI (IslandsTok.LvlR t l₀ p₀) ∗
            SeatedC l₀ (SeatCodes.seat q) q (interpAt B q) -∗
              ∃ c', nleU c' d ∗ SeatedC l (SeatCodes.seat c') c' (interpAt ∅ c'))))))

end NormEx

/-! ## Existential registry operations (`IslandsEx`) -/

/-- L2: existential-lifetime operations of the registry over `IslandsG`, sealing all L3 internals. -/
class IslandsEx (GF : BundledGFunctors) (C : Type) [DecidableEq C] [Codes World C] [ExCodes World C]
    [IslandsTok GF C] [IslandsExTok GF] [IslandsTokBind GF C]
    (interp : outParam (C → tProp GF C)) {X : outParam Type}
    [SeatCodes C X] [IslandsG GF C interp] where
  /-- Trivial edit capability (`OpenR = emp`, `OpenOk = True`): edit operations (`lend`, `take`,
      `own_mark`) require no hidden-set resource threading (guarded by `openable` + `SlotBind s ∅`). -/
  openCapTriv : IslandsG.OpenCap (interp := interp)
  openR_openCapTriv : IslandsG.OpenR (interp := interp) openCapTriv = emp
  openOk_openCapTriv : ∀ a, IslandsG.OpenOk (interp := interp) openCapTriv a
  /-- Exclusive token tracking the current call-frame boundary `(d_cur, H_cur, O_cur, U_cur, w_cur)`:
      `d_cur` is the stack level, `H_cur` the hidden set at call entry, `O_cur` the current frame's
      owned unhidden `ExAtom`s, `U_cur` the unprotected atoms `< d_cur`, and `w_cur` the call-entry world. -/
  StackTop : Nat → Finset Atom → Finset Atom → Finset Atom → World → IProp GF
  /-- Handle for a parked caller frame across a function call. -/
  FrameTk : Type
  /-- Parked caller frame: zero `End` footprint, stable, holding `J_rem` until `close_frame`. -/
  Parked : FrameTk → Nat → Finset Atom → Finset Atom → Finset Atom → World →
    Nat → Finset Atom → Finset Atom → World → Finset Atom → World → tProp GF C → tProp GF C
  parked_stable : ∀ fk d₀ H₀ O₀ U₀ w₀ d H U w_e H_halves w J,
    Stable (Parked fk d₀ H₀ O₀ U₀ w₀ d H U w_e H_halves w J)
  parked_nobusy : ∀ fk d₀ H₀ O₀ U₀ w₀ d H U w_e H_halves w J,
    Parked fk d₀ H₀ O₀ U₀ w₀ d H U w_e H_halves w J ⊢
      only (fun _ e => ∀ t, e ≠ Islands2.End.busy t) (Parked fk d₀ H₀ O₀ U₀ w₀ d H U w_e H_halves w J)
  parked_avoid : ∀ fk d₀ H₀ O₀ U₀ w₀ d H U w_e H_halves w J A,
    Parked fk d₀ H₀ O₀ U₀ w₀ d H U w_e H_halves w J ⊢
      avoid A (Parked fk d₀ H₀ O₀ U₀ w₀ d H U w_e H_halves w J)
  parked_frameI : ∀ fk d₀ H₀ O₀ U₀ w₀ d H U w_e H_halves w J L,
    Parked fk d₀ H₀ O₀ U₀ w₀ d H U w_e H_halves w J ⊢
      only (fun _ e => (∀ a, e.supp (W := World) a → a < L) ∧ ∀ t, e ≠ Islands2.End.busy t)
        (Parked fk d₀ H₀ O₀ U₀ w₀ d H U w_e H_halves w J)
  parked_bindsSub : ∀ fk d₀ H₀ O₀ U₀ w₀ d H U w_e H_halves w J H',
    BindsSub H' (Parked fk d₀ H₀ O₀ U₀ w₀ d H U w_e H_halves w J)
  parked_readyOrSealedAt : ∀ fk d₀ H₀ O₀ U₀ w₀ d H U w_e H_halves w J step Zs S F,
    tick F (Parked fk d₀ H₀ O₀ U₀ w₀ d H U w_e H_halves w J) ⊢
      readyOrSealedAt step Zs S (tick F (Parked fk d₀ H₀ O₀ U₀ w₀ d H U w_e H_halves w J))
  /-- Allocate a fresh atom together with exclusive `ExAtom a`, inserting `a` into `O_cur`. -/
  freshEx {w : World} {P : tProp GF C} {d : Nat} {H_cur O_cur U_cur : Finset Atom} {w_cur : World}
      (Y : Finset Atom) :
    Cl (interp := interp) w iprop(liftI (StackTop d H_cur O_cur U_cur w_cur) ∗ P) ⊢
      |==> ∃ a, ⌜a ∉ Y ∧ w.Fresh a ∧ a ∉ w.hid ∧ a ∉ O_cur⌝ ∗
        Cl (interp := interp) w iprop(liftI (StackTop d H_cur (insert a O_cur) U_cur w_cur) ∗
          liftI (IslandsExTok.ExAtom a) ∗ only (fun _ e => ¬ e.supp (W := World) a) P)
  /-- Allocate a fresh retired bracket/top atom directly as persistent `DeadEx a`. -/
  freshDeadEx {w : World} {P : tProp GF C} (Y : Finset Atom) :
    Cl (interp := interp) w P ⊢ |==> ∃ a, ⌜a ∉ Y ∧ w.Fresh a ∧ a ∉ w.hid⌝ ∗
      Cl (interp := interp) w iprop(liftI (IslandsExTok.DeadEx a) ∗
        only (fun _ e => ¬ e.supp (W := World) a) P)
  /-- Immediately retire a collapsed lifetime atom `a` from `O_cur` into persistent `DeadEx a`. -/
  retireEx {w : World} {P : tProp GF C} {d : Nat} {H_cur O_cur U_cur : Finset Atom} {w_cur : World}
      (a : Atom) :
    Cl (interp := interp) w iprop(liftI (StackTop d H_cur O_cur U_cur w_cur) ∗
      liftI (IslandsExTok.ExAtom a) ∗ P) ⊢
      |==> Cl (interp := interp) w iprop(liftI (StackTop d H_cur (O_cur.erase a) U_cur w_cur) ∗
        liftI (IslandsExTok.DeadEx a) ∗ P)
  /-- Unconditionally grow existential-enclosure bindings (`B ↦ B ∪ A`) on external `KeyIn` /
      `KeyOIn` / `ClaimIn` tokens (strictly strengthens `SealedEnd`, preserves `ExPure` unconditionally). -/
  keyIn_bind_add {B A : Finset Atom} {s : Slot} {m : KMode} {c p : C} :
    KeyIn B s m c p ⊢ updOf (IslandsG.U (interp := interp)) (KeyIn (B ∪ A) s m c p)
  keyOIn_bind_add {B A : Finset Atom} {s : Slot} {c p : C} :
    KeyOIn B s c p ⊢ updOf (IslandsG.U (interp := interp)) (KeyOIn (B ∪ A) s c p)
  claimIn_bind_add {B A : Finset Atom} {s : Slot} {p : C} :
    ClaimIn B s p ⊢ updOf (IslandsG.U (interp := interp)) (ClaimIn (B ∪ A) s p)
  /-- Unbind unhidden, unsealed atoms `A` from `KeyIn` / `KeyOIn` / `ClaimIn` (after `unhide`). -/
  keyIn_bind_sub {B A H : Finset Atom} {s : Slot} {m : KMode} {c p : C} :
    Disjoint A H →
    now (fun w => ∀ a ∈ A, a ∉ w.dead ∧ a ∉ w.hid) ∗ liftI (HiddenHalf H) ∗ KeyIn B s m c p ⊢
      updOf (IslandsG.U (interp := interp)) iprop(liftI (HiddenHalf H) ∗ KeyIn (B \ A) s m c p)
  keyOIn_bind_sub {B A H : Finset Atom} {s : Slot} {c p : C} :
    Disjoint A H →
    now (fun w => ∀ a ∈ A, a ∉ w.dead ∧ a ∉ w.hid) ∗ liftI (HiddenHalf H) ∗ KeyOIn B s c p ⊢
      updOf (IslandsG.U (interp := interp)) iprop(liftI (HiddenHalf H) ∗ KeyOIn (B \ A) s c p)
  claimIn_bind_sub {B A H : Finset Atom} {s : Slot} {p : C} :
    Disjoint A H →
    now (fun w => ∀ a ∈ A, a ∉ w.dead ∧ a ∉ w.hid) ∗ liftI (HiddenHalf H) ∗ ClaimIn B s p ⊢
      updOf (IslandsG.U (interp := interp)) iprop(liftI (HiddenHalf H) ∗ ClaimIn (B \ A) s p)
  /-- Enclosed drop & owner-key laws at arbitrary binding `B` (works even when `B` intersects `H ∩ w.hid`). -/
  dropX_in {B : Finset Atom} {s : Slot} {c p : C} :
    inertX s c p ∗ KeyIn B s .edit c p ⊢ updOf (IslandsG.U (interp := interp)) emp
  drop_claim_in {B : Finset Atom} {s : Slot} {p : C} :
    ClaimIn B s p ⊢ updOf (IslandsG.U (interp := interp)) emp
  drop_showX_in {B : Finset Atom} {s : Slot} {c p : C} :
    fundedOnX c ∗ KeyIn B s .show c p ⊢ updOf (IslandsG.U (interp := interp)) emp
  own_unmark_in {B : Finset Atom} {s : Slot} {c p : C} :
    alive s.atom ∗ KeyOIn B s c p ⊢ updOf (IslandsG.U (interp := interp)) (KeyIn B s .edit c p)
  own_inertX_in {B : Finset Atom} {s : Slot} {c p : C} :
    dead s.atom ∗ KeyOIn B s c p ⊢ updOf (IslandsG.U (interp := interp)) iprop(inertX s c p ∗ KeyIn B s .edit c p)
  /-- Enclosed dead-end normalization (`normY` with atomic `B`-rebinding on released footprints). -/
  normY_ex (interpAt : Finset Atom → C → tProp GF C) (hRb : Rebindable interp interpAt)
      (G : World → C → Prop) (hG : NormSplitYEx interpAt G) {c : C} :
    interp c ⊢ updOf (IslandsG.U (interp := interp)) iprop(∃ c', nleU c' c ∗ now (G · c') ∗ interp c')
  /-- Enclosed seated dead-end normalization (`normSY` with atomic `B`-rebinding on released footprints). -/
  normSY_ex (interpAt : Finset Atom → C → tProp GF C) (hRb : Rebindable interp interpAt)
      (G : World → C → Prop) {l : ℚ} (hG : NormSplitSYEx interpAt G l) {c : C} :
    SeatedC l (SeatCodes.seat c) c (interp c) ⊢
      updOf (IslandsG.U (interp := interp)) iprop(∃ c', nleU c' c ∗ now (G · c') ∗ SeatedC l (SeatCodes.seat c') c' (interp c'))
  /-- Hide freshly folded existential atoms `A` into `H` (`Reorg.fold`), updating `w ↦ w.setHid S_hid`,
      caching `(s, a)` for all `a ∈ S_hid` into pair-keyed `R`, and moving `A` out of `O_cur`. -/
  hide_fold {w : World} {P : tProp GF C}
      {d : Nat} {H_cur O_cur U_cur H A S_hid : Finset Atom} {w_cur : World}
      {Zs : List (Slot × C × Finset (Islands2.End C))} :
      Disjoint A H →
      (∀ a ∈ A, a ∉ w.dead) →
      S_hid ⊆ H ∪ A →
      (∀ a ∈ H ∪ A, a ∈ (w.setHid S_hid).hid → a ∈ S_hid) →
      (∀ a ∈ S_hid, ∀ x, ProtF d U_cur x → x ∉ w.dead → ¬ w.le x a) →
      (∀ a ∈ S_hid, ∀ z < d, z ∈ U_cur → z ∉ w.dead → w.le z a →
        ∃ x ∈ H_cur, w_cur.le z x ∧ w.le x a) →
      Cl (interp := interp) w iprop(liftI (StackTop d H_cur O_cur U_cur w_cur) ∗
        liftI (HiddenHalf H) ∗
        liftI (LiveDebts w ((H ∪ A) \ S_hid)) ∗
        evFin Zs ∗
        readyOrSealed Zs S_hid (tick (·.setHid S_hid) P)) ⊢
        |==> Cl (interp := interp) (w.setHid S_hid) iprop(
          liftI (StackTop d H_cur (O_cur \ A) U_cur w_cur) ∗
          liftI (HiddenHalf (H ∪ A)) ∗ P)
  /-- Atomically drop `s_b` (storing `C_packed` with `∀ a ∈ A, exIn C_packed a`) as `.inert`,
      mint persistent `[∗list] a ∈ A.toList, StoredEx s_b a`, and move `A` from `O_cur` to `H`
      (`Reorg.forgetMutBorrow`; `w.hid` is unchanged because `s_b.atom` is live). -/
  hide_forgetMutBorrow {w : World} {P : tProp GF C} {s_b : Slot} {C_packed p_b : C}
      {d : Nat} {H_cur O_cur U_cur H A : Finset Atom} {w_cur : World} :
      Disjoint A H →
      (∀ a ∈ A, a ∉ w.dead ∧ a ∉ w.hid) →
      (∀ a ∈ A, ExCodes.exIn (W := World) C_packed a) →
      Cl (interp := interp) w iprop(liftI (StackTop d H_cur O_cur U_cur w_cur) ∗
        liftI (HiddenHalf H) ∗
        alive s_b.atom ∗ Key s_b .edit C_packed p_b ∗ inertX s_b C_packed p_b ∗ P) ⊢
        |==> Cl (interp := interp) w iprop(liftI (StackTop d H_cur (O_cur \ A) U_cur w_cur) ∗
          liftI (HiddenHalf (H ∪ A)) ∗
          ([∗list] a ∈ A.toList, liftI (IslandsExTok.StoredEx s_b a)) ∗ P)
  /-- Unhide `A` upon extracting `[∗list] a ∈ A.toList, ExAtom a`: OUTPUTS `⌜A ⊆ H ∧ Disjoint O_cur A⌝`
      (via `dom_ex` + `exAtom_excl` + `deadEx_exAtom_excl`), moves `A` from `H` to `O_cur`, and shrinks
      `w.hid` to `w.setHid S_hid`. -/
  unhide {w : World} {P : tProp GF C} {d : Nat} {H_cur O_cur U_cur H A S_hid : Finset Atom}
      {w_cur : World} :
      S_hid ⊆ H \ A →
      (∀ a ∈ S_hid, a ∈ w.hid) →
      (∀ a ∈ H \ A, a ∈ (w.setHid S_hid).hid → a ∈ S_hid) →
      Cl (interp := interp) w iprop(liftI (StackTop d H_cur O_cur U_cur w_cur) ∗
        liftI (HiddenHalf H) ∗
        liftI (LiveDebts w ((H \ A) \ S_hid)) ∗
        ([∗list] x ∈ O_cur.toList, liftI (IslandsExTok.ExAtom x)) ∗
        ([∗list] a ∈ A.toList, liftI (IslandsExTok.ExAtom a)) ∗
        tick (·.setHid S_hid) P) ⊢
        |==> (⌜A ⊆ H ∧ Disjoint O_cur A⌝ ∗
          Cl (interp := interp) (w.setHid S_hid) iprop(
            liftI (StackTop d H_cur (O_cur ∪ A) U_cur w_cur) ∗
            liftI (HiddenHalf (H \ A)) ∗
            ([∗list] x ∈ (O_cur ∪ A).toList, liftI (IslandsExTok.ExAtom x)) ∗ P))
  /-- Soundness of `StoredEx`: holding `ExAtom a` outside the registry implies `s.atom` is already dead. -/
  storedEx_dead {w : World} {P : tProp GF C} (s : Slot) (a : Atom) :
    IslandsExTok.StoredEx s a ∗ Cl (interp := interp) w iprop(liftI (IslandsExTok.ExAtom a) ∗ P) ⊢
      ⌜IWorld.dead w s.atom⌝ ∗ Cl (interp := interp) w iprop(liftI (IslandsExTok.ExAtom a) ∗ P)
  /-- Call-entry frame parking (ZERO `ReadyLiveX`, ZERO `evFin Zs`!): parks `J_rem`, caller's `O₀`
      `ExAtom`s, and `H_halves` `ExHalf`s, automatically proving `H_halves ⊆ H`. -/
  open_frame {w : World} {P J_rem : tProp GF C}
      {d₀ : Nat} {H₀ O₀ U₀ H H_halves : Finset Atom} {w₀ : World}
      (hi : Nat) (U_next : Nat → Finset Atom) :
      (∀ d, hi ≤ d → H ⊆ U_next d ∧ ∀ x ∈ U_next d, x < d + 1) →
      (∀ d, hi ≤ d → ∀ x, ProtF d₀ U₀ x → ProtF (d + 1) (U_next d) x) →
      (∀ d, hi ≤ d → ∀ z < d₀, z ∈ U₀ → ∀ a ∈ H, z ∉ w.dead → w.le z a →
        ∃ x, (ProtF d₀ U₀ x ∨ x ∈ H₀) ∧ w₀.le z x ∧ w.le x a) →
      (∀ d, hi ≤ d → ∀ a ∈ H, a ∉ w.hid → ∃ x, ProtF (d + 1) (U_next d) x ∧ x ∉ w.dead ∧ w.le x a) →
      Stable J_rem →
      (P ⊢ only (fun _ e => ∀ t, e ≠ Islands2.End.busy t) P) →
      (J_rem ⊢ only (fun _ e => ∀ t, e ≠ Islands2.End.busy t) J_rem) →
      BindsSub H_halves J_rem →
      Cl (interp := interp) w iprop(liftI (StackTop d₀ H₀ O₀ U₀ w₀) ∗ liftI (HiddenHalf H) ∗
        ([∗list] a ∈ H_halves.toList, liftI (IslandsExTok.ExHalf a)) ∗
        ([∗list] x ∈ O₀.toList, liftI (IslandsExTok.ExAtom x)) ∗ P ∗ J_rem) ⊢
        |==> ∃ (d : Nat) (fk : FrameTk),
          ⌜hi ≤ d ∧ d₀ ≤ d ∧ (∀ a ∈ H, a < d) ∧ H_halves ⊆ H⌝ ∗
          Cl (interp := interp) w iprop(liftI (StackTop (d + 1) H ∅ (U_next d) w) ∗
            liftI (HiddenHalf H) ∗
            only (fun _ e => ∀ a, e.supp (W := World) a → a < d) P ∗
            Parked fk d₀ H₀ O₀ U₀ w₀ (d + 1) H (U_next d) w H_halves w J_rem)
  /-- Call-return frame unparking: restores `J_rem`, `H_halves` `ExHalf`s, `O₀ ∪ O_cal` `ExAtom`s,
      and `StackTop d₀ H₀ (O₀ ∪ O_cal) U₀ w₀`, outputting `⌜Disjoint O₀ O_cal⌝`. -/
  close_frame {w w' : World} {P J_rem : tProp GF C} {fk : FrameTk}
      {d₀ d : Nat} {H₀ O₀ U₀ H O_cal U H_halves : Finset Atom} {w₀ w_e : World} :
      w ≤ w' →
      Stable J_rem →
      Cl (interp := interp) w' iprop(liftI (StackTop d H O_cal U w_e) ∗
        ([∗list] x ∈ O_cal.toList, liftI (IslandsExTok.ExAtom x)) ∗ P ∗
        Parked fk d₀ H₀ O₀ U₀ w₀ d H U w_e H_halves w J_rem) ⊢
        |==> (⌜Disjoint O₀ O_cal⌝ ∗
          Cl (interp := interp) w' iprop(liftI (StackTop d₀ H₀ (O₀ ∪ O_cal) U₀ w₀) ∗
            ([∗list] a ∈ H_halves.toList, liftI (IslandsExTok.ExHalf a)) ∗
            ([∗list] x ∈ (O₀ ∪ O_cal).toList, liftI (IslandsExTok.ExAtom x)) ∗ P ∗ J_rem))
  /-- Kill `A` across parked caller frames, updating `w ↦ (killT A w).setHid S_hid'`, moving `A_new`
      from `O_cur` into persistent `DeadEx` (`D_dead ∪ A_new`), and caching newly-ready `(s, a)` for
      `a ∈ S_hid'` into pair-keyed `R`. -/
  tick_killX_ex {w : World} {P : tProp GF C} {d_cur : Nat}
      {H_cur O_cur U_cur H : Finset Atom} {w_cur : World}
      (A A_new D_dead S_hid' : Finset Atom) (Zs : List (Slot × C × Finset (Islands2.End C))) :
      (∀ z, Newly w (killT A w) z →
        z ∉ H ∧ (z ∈ A_new ∨ z ∈ D_dead) ∧ ¬ ProtF d_cur U_cur z ∧
        (z < d_cur → ∃ a ∈ H_cur, Newly w (killT A w) a ∧ w_cur.le z a)) →
      (∀ b, IWorld.dead w b → b ∈ D_dead) →
      S_hid' ⊆ H →
      (∀ a ∈ H, a ∈ w.hid → a ∈ S_hid') →
      (∀ a ∈ H, a ∈ ((killT A w).setHid S_hid').hid → a ∈ S_hid') →
      (∀ a ∈ S_hid', ∀ x, ProtF d_cur U_cur x → x ∉ (killT A w).dead → ¬ (killT A w).le x a) →
      (∀ a ∈ S_hid', ∀ z < d_cur, z ∈ U_cur → z ∉ (killT A w).dead → (killT A w).le z a →
        ∃ x ∈ H_cur, w_cur.le z x ∧ (killT A w).le x a) →
      Cl (interp := interp) w iprop(liftI (StackTop d_cur H_cur O_cur U_cur w_cur) ∗
        liftI (HiddenHalf H) ∗
        liftI (LiveDebts (killT A w) (H \ S_hid')) ∗
        ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
        ([∗list] a ∈ A_new.toList, liftI (IslandsExTok.ExAtom a)) ∗
        evFin Zs ∗
        only (fun v e => ReadyOnLiveX (finOf Zs) (IWorld.dead v) (killT A v) (Newly v (killT A v)) e)
          (readyOrSealedAt (killT A) Zs S_hid' (tick (fun v => (killT A v).setHid S_hid') P))) ⊢
        |==> Cl (interp := interp) ((killT A w).setHid S_hid') iprop(
          liftI (StackTop d_cur H_cur (O_cur \ A_new) U_cur w_cur) ∗
          liftI (HiddenHalf H) ∗
          ([∗list] b ∈ (D_dead ∪ A_new).toList, liftI (IslandsExTok.DeadEx b)) ∗ P)

end BorrowCheck.BL.IslandsI
