module

public import BorrowCheck.BL.Logic.WorldI

@[expose] public section

/-! L2: what the registry's interface is stated over — the ends, the interface of codes (`Codes`, `Laws`) and
    readiness. No state of the model. -/

namespace BorrowCheck.BL.Islands2

open Islands (IWorld)
open Islands.IWorld (dead)

inductive Mode where
  | edit
  | inert
  | own
deriving DecidableEq

/-- Ends: a key (edit or inert, with its promise), a show key (no promise), a claim, an island out. -/
inductive End (C : Type) where
  | key (s : Slot) (m : Mode) (c p : C)
  | show (s : Slot) (c : C)
  | claim (s : Slot) (p : C)
  | busy (s : Slot)
deriving DecidableEq

class Codes (W C : Type) [IWorld W] where
  le : W → C → C → Prop
  ler : W → C → C → Prop
  settles : W → C → Prop
  settlesOn : W → (Atom → Prop) → C → Prop
  fits : C → Finset (End C) → Prop
  /-- `supp c a`: the death of `a` alone matters to `c`. -/
  supp : C → Atom → Prop
  /-- Reader-equivalent codes: the same content up to show-lender nodes (by default, equal codes). -/
  req : C → C → Prop := fun c c' => c = c'
  /-- `unf L D c R`: `R` is `c` with the claims of ended, logged islands replaced by what they left (by default nothing is replaced). -/
  unf : (Slot → C → Prop) → (Atom → Prop) → C → C → Prop := fun _ _ c R => R = c

/-- The slot an end is about. -/
def End.slot {C : Type} : End C → Slot
  | .key s .. | .show s _ | .claim s _ | .busy s => s

variable {W C : Type} [IWorld W] [Codes W C]

open Codes (le ler settles settlesOn fits)

/-- Ready to end now: a borrow settles its content and, once dead, has it below its promise; a loan's
    promise settles (BC's `Endable-MutLoan` recurses into the lent type); a shown content settles. -/
def Ready (v : W) : End C → Prop
  | .key s .edit c p => settles v c ∧ (dead v s.atom → le v c p)
  | .show _ c => settles v c
  | .claim _ p => settles v p
  | .key _ .inert _ _ => True
  | .key s .own c p => settles v c ∧ (dead v s.atom → le v c p ∧ ∀ v', IWorld.le v v' → settles v' c)
  | .busy _ => False

/-- The guard of `kill`: only what newly becomes due, for the atoms `N` that die now. -/
def ReadyNew (v : W) (N : Atom → Prop) : End C → Prop
  | .key s .edit c p => settlesOn v N c ∧ (N s.atom → le v c p)
  | .show _ c => settlesOn v N c
  | .claim _ _ => True
  | .key _ .inert _ _ => True
  | .key s .own c p => settlesOn v N c ∧ (N s.atom → le v c p ∧ ∀ v', IWorld.le v v' → settles v' c)
  | .busy s => ¬ N s.atom

/-- `c` is below `τ` once the claims of ended, logged islands are replaced. -/
def Sat (L : Slot → C → Prop) (D : Atom → Prop) (w : W) (c τ : C) : Prop := ∃ R, Codes.unf (W := W) L D c R ∧ le w R τ

/-- `ReadyNew` with edit and own keys and show ends read through an unfolding. -/
def ReadyNewX (L : Slot → C → Prop) (D : Atom → Prop) (v : W) (N : Atom → Prop) : End C → Prop
  | .key s .edit c p => ∃ R, Codes.unf (W := W) L D c R ∧ settlesOn v N R ∧ (N s.atom → le v R p)
  | .key s .own c p => ∃ R, Codes.unf (W := W) L D c R ∧ settlesOn v N R ∧
      (N s.atom → le v R p ∧ ∀ v', IWorld.le v v' → settles v' R)
  | .show _ c => ∃ R, Codes.unf (W := W) L D c R ∧ settlesOn v N R
  | e => ReadyNew v N e

/-- `Ready` with edit and own keys and show ends read through an unfolding. -/
def ReadyX (L : Slot → C → Prop) (D : Atom → Prop) (v : W) : End C → Prop
  | .key s .edit c p => ∃ R, Codes.unf (W := W) L D c R ∧ settles v R ∧ (dead v s.atom → le v R p)
  | .key s .own c p => ∃ R, Codes.unf (W := W) L D c R ∧ settles v R ∧
      (dead v s.atom → le v R p ∧ ∀ v', IWorld.le v v' → settles v' R)
  | .show _ c => ∃ R, Codes.unf (W := W) L D c R ∧ settles v R
  | e => Ready v e

def InertX (L : Slot → C → Prop) (D : Atom → Prop) (w : W) (s : Slot) (c p : C) : Prop :=
  ∀ v, IWorld.le w v → ReadyX L D v (.key s .edit c p)

def FundedOnX (L : Slot → C → Prop) (D : Atom → Prop) (w : W) (c : C) : Prop :=
  ∀ v, IWorld.le w v → ∃ R, Codes.unf (W := W) L D c R ∧ settlesOn v (fun a => dead v a) R

/-- The atoms an end mentions: its slot's and those of its codes. -/
def End.supp : End C → Atom → Prop
  | .key s _ c p, a => a = s.atom ∨ Codes.supp (W := W) c a ∨ Codes.supp (W := W) p a
  | .show s c, a => a = s.atom ∨ Codes.supp (W := W) c a
  | .claim s p, a => a = s.atom ∨ Codes.supp (W := W) p a
  | .busy s, a => a = s.atom

/-- The laws of codes. Settlement is not a transfer along the order (false on the real codes, `Sem/IslandsReal`);
    it is read at a kill only (`settlesOn`, `fits_readyOnX`). -/
class Laws (W C : Type) [IWorld W] [Codes W C] : Prop where
  le_refl : ∀ (w : W) (c : C), le w c c
  le_trans : ∀ {w : W} {a b c : C}, le w a b → le w b c → le w a c
  le_mono : ∀ {w v : W} {c c' : C}, IWorld.le w v → le w c c' → le v c c'
  ler_trans : ∀ {w : W} {a b c : C}, ler w a b → ler w b c → ler w a c
  ler_mono : ∀ {w v : W} {c c' : C}, IWorld.le w v → ler w c c' → ler v c c'
  ler_of_le : ∀ {w : W} {c c' : C}, le w c c' → ler w c c'
  settle_antitone : ∀ {w v : W} {c c' : C}, le w c c' → IWorld.le w v → settles v c' → settles v c
  settlesOn_of_settles : ∀ {v : W} {N : Atom → Prop} {c : C}, (∀ a, N a → dead v a) → settles v c →
    settlesOn v N c
  settlesOn_mono : ∀ {v : W} {N N' : Atom → Prop} {c : C}, (∀ a, N a → N' a) → settlesOn v N' c →
    settlesOn v N c
  fits_nobusy : ∀ {c : C} {f} (s : Slot), fits (W := W) c f → End.busy s ∉ f
  settlesOn_supp : ∀ {v : W} {N : Atom → Prop} {c : C}, (∀ a, N a → ¬ Codes.supp (W := W) c a) → settlesOn v N c
  supp_finite : ∀ c : C, ∃ S : Finset Atom, ∀ a, Codes.supp (W := W) c a → a ∈ S
  req_refl : ∀ c : C, Codes.req (W := W) c c := by intro c; exact rfl
  req_symm : ∀ {c c' : C}, Codes.req (W := W) c c' → Codes.req (W := W) c' c := by
    intro c c' h; exact Eq.symm h
  req_trans : ∀ {a b c : C}, Codes.req (W := W) a b → Codes.req (W := W) b c → Codes.req (W := W) a c := by
    intro a b c h k; exact Eq.trans h k
  req_ler' : ∀ {w : W} {c c' : C}, Codes.req (W := W) c c' → c = c' ∨ ler w c c' := by
    intro w c c' h; exact Or.inl h
  unf_refl : ∀ (L : Slot → C → Prop) (D : Atom → Prop) (c : C), Codes.unf (W := W) L D c c := by
    intro L D c; exact rfl
  unf_mono : ∀ {L L' : Slot → C → Prop} {D D' : Atom → Prop} {c R : C}, (∀ t c, L t c → L' t c) →
      (∀ a, D a → D' a) → Codes.unf (W := W) L D c R → Codes.unf (W := W) L' D' c R := by
    intro L L' D D' c R _ _ h; exact h
  unf_fin : ∀ {L : Slot → C → Prop} {D : Atom → Prop} {c R : C}, Codes.unf (W := W) L D c R →
      ∃ Ds : List Atom, (∀ a ∈ Ds, D a) ∧ Codes.unf (W := W) L (· ∈ Ds) c R := by
    intro L D c R h; exact ⟨[], And.intro (fun a ha => nomatch ha) h⟩
  fits_readyOnX : ∀ {L : Slot → C → Prop} {D : Atom → Prop} {v : W} {N : Atom → Prop} {c R : C} {f},
    (∀ a, N a → dead v a) → fits (W := W) c f → Codes.unf (W := W) L D c R → settlesOn v N R →
    ∀ e ∈ f, ReadyNewX L D v N e

variable [Laws W C]

theorem Laws.req_ler {w : W} {c c' : C} (h : Codes.req (W := W) c c') : ler w c c' := by
  rcases Laws.req_ler' (w := w) h with rfl | h
  · exact Laws.ler_of_le (Laws.le_refl w c)
  · exact h

/-- An end that mentions no dying atom is ready for their death. -/
theorem readyNew_of_supp {v : W} {N : Atom → Prop} {e : End C} (h : ∀ a, N a → ¬ e.supp (W := W) a) :
    ReadyNew v N e := by
  rcases e with ⟨s, m, c, p⟩ | ⟨s, c⟩ | ⟨s, p⟩ | s
  · cases m
    · exact ⟨Laws.settlesOn_supp fun a ha hc => h a ha (.inr (.inl hc)), fun ha => absurd (.inl rfl) (h _ ha)⟩
    · trivial
    · exact ⟨Laws.settlesOn_supp fun a ha hc => h a ha (.inr (.inl hc)), fun ha => absurd (.inl rfl) (h _ ha)⟩
  · exact Laws.settlesOn_supp fun a ha hc => h a ha (.inr hc)
  · trivial
  · exact fun ha => h _ ha rfl

theorem Sat.mono {L L' : Slot → C → Prop} {D D' : Atom → Prop} {w v : W} {c τ : C}
    (hL : ∀ t c, L t c → L' t c) (hD : ∀ a, D a → D' a) (hv : IWorld.le w v) (h : Sat L D w c τ) :
    Sat L' D' v c τ :=
  let ⟨R, hR, hle⟩ := h; ⟨R, Laws.unf_mono hL hD hR, Laws.le_mono hv hle⟩

theorem ReadyNew.toX {L : Slot → C → Prop} {D : Atom → Prop} {v : W} {N : Atom → Prop} {e : End C}
    (h : ReadyNew v N e) : ReadyNewX L D v N e := by
  rcases e with ⟨s, m, c, p⟩ | ⟨s, c⟩ | ⟨s, p⟩ | s
  · cases m
    · exact ⟨c, Laws.unf_refl L D c, h⟩
    · exact h
    · exact ⟨c, Laws.unf_refl L D c, h⟩
  · exact ⟨c, Laws.unf_refl L D c, h⟩
  · exact h
  · exact h

theorem Ready.toX {L : Slot → C → Prop} {D : Atom → Prop} {v : W} {e : End C} (h : Ready v e) :
    ReadyX L D v e := by
  rcases e with ⟨s, m, c, p⟩ | ⟨s, c⟩ | ⟨s, p⟩ | s
  · cases m
    · exact ⟨c, Laws.unf_refl L D c, h⟩
    · exact h
    · exact ⟨c, Laws.unf_refl L D c, h⟩
  · exact ⟨c, Laws.unf_refl L D c, h⟩
  · exact h
  · exact h

theorem ReadyNewX.mono {L L' : Slot → C → Prop} {D D' : Atom → Prop} {v : W} {N : Atom → Prop} {e : End C}
    (hL : ∀ t c, L t c → L' t c) (hD : ∀ a, D a → D' a) (h : ReadyNewX L D v N e) : ReadyNewX L' D' v N e := by
  rcases e with ⟨s, m, c, p⟩ | ⟨s, c⟩ | ⟨s, p⟩ | s
  · cases m
    · obtain ⟨R, hR, h⟩ := h; exact ⟨R, Laws.unf_mono hL hD hR, h⟩
    · exact h
    · obtain ⟨R, hR, h⟩ := h; exact ⟨R, Laws.unf_mono hL hD hR, h⟩
  · obtain ⟨R, hR, h⟩ := h; exact ⟨R, Laws.unf_mono hL hD hR, h⟩
  · exact h
  · exact h

theorem ReadyX.mono {L L' : Slot → C → Prop} {D D' : Atom → Prop} {v : W} {e : End C}
    (hL : ∀ t c, L t c → L' t c) (hD : ∀ a, D a → D' a) (h : ReadyX L D v e) : ReadyX L' D' v e := by
  rcases e with ⟨s, m, c, p⟩ | ⟨s, c⟩ | ⟨s, p⟩ | s
  · cases m
    · obtain ⟨R, hR, h⟩ := h; exact ⟨R, Laws.unf_mono hL hD hR, h⟩
    · exact h
    · obtain ⟨R, hR, h⟩ := h; exact ⟨R, Laws.unf_mono hL hD hR, h⟩
  · obtain ⟨R, hR, h⟩ := h; exact ⟨R, Laws.unf_mono hL hD hR, h⟩
  · exact h
  · exact h

theorem InertX.mono {L L' : Slot → C → Prop} {D D' : Atom → Prop} {w w' : W} {s : Slot} {c p : C}
    (hL : ∀ t c, L t c → L' t c) (hD : ∀ a, D a → D' a) (hw : IWorld.le w w') (h : InertX L D w s c p) :
    InertX L' D' w' s c p :=
  fun v hv => (h v (IWorld.le_trans hw hv)).mono hL hD

theorem FundedOnX.mono {L L' : Slot → C → Prop} {D D' : Atom → Prop} {w w' : W} {c : C}
    (hL : ∀ t c, L t c → L' t c) (hD : ∀ a, D a → D' a) (hw : IWorld.le w w') (h : FundedOnX L D w c) :
    FundedOnX L' D' w' c :=
  fun v hv => let ⟨R, hR, h⟩ := h v (IWorld.le_trans hw hv); ⟨R, Laws.unf_mono hL hD hR, h⟩

omit [Laws W C] in
theorem fits_readyOnX_of_unf_eq
    (hU : ∀ (L : Slot → C → Prop) (D : Atom → Prop) (c R : C), Codes.unf (W := W) L D c R ↔ R = c)
    (h : ∀ {v : W} {N : Atom → Prop} {c : C} {f}, (∀ a, N a → dead v a) → fits (W := W) c f →
      settlesOn v N c → ∀ e ∈ f, ReadyNew v N e)
    {L : Slot → C → Prop} {D : Atom → Prop} {v : W} {N : Atom → Prop} {c R : C} {f : Finset (End C)}
    (hN : ∀ a, N a → dead v a) (hf : fits (W := W) c f) (hR : Codes.unf (W := W) L D c R)
    (hs : settlesOn v N R) : ∀ e ∈ f, ReadyNewX L D v N e := by
  obtain rfl := (hU L D c R).1 hR
  intro e he
  have hr := h hN hf hs e he
  rcases e with ⟨s, m, c', p⟩ | ⟨s, c'⟩ | ⟨s, p⟩ | s
  · cases m
    · exact ⟨c', (hU L D c' c').2 rfl, hr⟩
    · exact hr
    · exact ⟨c', (hU L D c' c').2 rfl, hr⟩
  · exact ⟨c', (hU L D c' c').2 rfl, hr⟩
  · exact hr
  · exact hr

end BorrowCheck.BL.Islands2
