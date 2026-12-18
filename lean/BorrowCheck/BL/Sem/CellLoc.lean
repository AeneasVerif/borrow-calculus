module

public import BorrowCheck.BL.Sem.ValueI
public import BorrowCheck.BL.Logic.IslandsLens
public import BorrowCheck.BL.Logic.IslandsIdx

@[expose] public noncomputable section

/-! L4, located: the reader's token `RdI`, the cells of a content (expose / put back), observations of the state, and
    reading a fact at the present world. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open Islands2 (Codes Laws)

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

variable {σ σ' τ ρ ρ' C P : Share CAtom K B} {a : Atom} {ℓ ℓ' : Loc} {b : B} {L : Layout B}
  {Bk : tProp GF (LCode Loc K B)} {θ : IslandsG.Tk (interp := interpI (GF := GF) (Loc := Loc) (K := K) (B := B))}

theorem rdI_stable : Stable (RdI (GF := GF) (Loc := Loc) (K := K) (B := B)) := by
  unfold RdI; exact stable_exists fun n => IslandsIdxTok0.rdI_stable n

theorem rdI_ready {A : Finset Atom} : RdI ⊢@{T} ready A RdI := by
  unfold RdI
  exact exists_elim fun n => (IslandsIdxTok0.rdI_ready n).trans
    (only_mono (exists_intro (Ψ := fun n => IslandsIdxTok0.RdI (GF := GF) (C := LCode Loc K B) n) n))

theorem rawI_pin {x : Nat} : rawI (GF := GF) (.pin x σ) ℓ = iprop(⌜Mem.addr GF ℓ = x⌝ ∧ rawI σ ℓ) := by rw [rawI]

theorem rawI_pin_acc {x : Nat} : rawI (.pin x σ) ℓ ⊢@{T} iprop(rawI σ ℓ ∗ (rawI σ ℓ -∗ rawI (.pin x σ) ℓ)) := by
  rw [rawI_pin]
  iintro ⟨%hx, HR⟩
  iframe HR
  iintro HR
  isplit; ipureintro; exact hx; iexact HR

theorem rawI_con_expose {σs : List (Share CAtom K B)} {n : Nat} :
    rawI (.variant b [(n, σs)]) ℓ ⊢@{T} iprop(liftI (Mem.cnode ℓ b n σs.length) ∗
      (liftI (Mem.cnode ℓ b n σs.length) -∗ rawI (.variant b [(n, σs)]) ℓ)) := by
  rw [rawI, rawAltsI]
  iintro ⟨Hn, HRs⟩
  iframe Hn
  iintro Hn
  iframe Hn HRs

theorem rawI_ptr_cell {x : Nat} {σ₂ : Share CAtom K B} (hx : Mem.addr GF ℓ' = x) :
    rawI (.ptr b (.pin x σ₂)) ℓ ⊢@{T} iprop(liftI (Mem.ptr ℓ b ℓ' σ₂.layout) ∗ (rawI (.pin x σ₂) ℓ' ∗
      (rawI (.pin x σ₂) ℓ' -∗ liftI (Mem.ptr ℓ b ℓ' σ₂.layout) -∗ rawI (.ptr b (.pin x σ₂)) ℓ))) := by
  rw [rawI_ptr]
  simp only [rawI_pin, Share.layout_pin]
  iintro ⟨%ℓ'', Hp, Htk, %hq, %hx', HR⟩
  have e : ℓ'' = ℓ' := Mem.addr_inj (hx'.trans hx.symm)
  subst e
  iframe Hp
  isplitl [HR]
  · isplit; ipureintro; exact hx'; iexact HR
  iintro ⟨-, HR⟩ Hp
  iexists ℓ''
  iframe Hp Htk
  isplit; ipureintro; exact ⟨by simp only [Share.pinOf]; rw [hx'], hq.2⟩
  isplit; ipureintro; exact hx'; iexact HR

theorem node_len {n m : Nat} (h : n = m) : liftI (Mem.node ℓ n) ⊢@{T} liftI (Mem.node ℓ m) := by rw [h]
theorem cnode_len {c n m : Nat} (h : n = m) :
    liftI (Mem.cnode ℓ b c n) ⊢@{T} liftI (Mem.cnode ℓ b c m) := by rw [h]
theorem ptr_lay {ℓ' : Loc} {L L' : Layout B} (h : L = L') :
    liftI (Mem.ptr ℓ b ℓ' L) ⊢@{T} liftI (Mem.ptr ℓ b ℓ' L') := by rw [h]

theorem obs_pt {S : Mem.St GF} {v : Val} :
    liftI (Mem.state S) ∗ liftI (Mem.pt ℓ v) ⊢@{T} ⌜Mem.reads S ℓ v⌝ :=
  liftI_sep.2.trans ((liftI_mono Mem.pt_reads).trans liftI_pure)

theorem obs_node {S : Mem.St GF} {n : Nat} :
    liftI (Mem.state S) ∗ liftI (Mem.node ℓ n) ⊢@{T} ⌜∃ vs, vs.length = n ∧ Mem.reads S ℓ (Mem.tup GF vs)⌝ :=
  liftI_sep.2.trans ((liftI_mono Mem.node_reads).trans liftI_pure)

theorem obs_cnode {S : Mem.St GF} {n m : Nat} :
    liftI (Mem.state S) ∗ liftI (Mem.cnode ℓ b n m) ⊢@{T}
      ⌜∃ v vs, vs.length = m ∧ Mem.IsCon (GF := GF) (Loc := Loc) v b n vs ∧ Mem.reads S ℓ v⌝ :=
  liftI_sep.2.trans ((liftI_mono Mem.cnode_reads).trans liftI_pure)

theorem obs_keep {A : IProp GF} {S : Mem.St GF} {φ : Prop}
    (h : liftI (Mem.state S) ∗ liftI A ⊢@{T} ⌜φ⌝) :
    liftI (Mem.state S) ∗ liftI A ⊢@{T} ⌜φ⌝ ∧ (liftI (Mem.state S) ∗ liftI A) := and_intro h .rfl

/-- The fields observed one by one in the same state, the head observed: the whole tuple is observed. -/

theorem obs_and {A : IProp GF} {S : Mem.St GF} {φ : Prop} (h : liftI (Mem.state S) ∗ liftI A ⊢@{T} ⌜φ⌝) :
    liftI (Mem.state S) ∗ liftI A ⊢@{T} ⌜φ⌝ ∧ (liftI (Mem.state S) ∗ liftI A) :=
  and_intro h .rfl

theorem now_tag {ν : World → Prop} : now ν ⊢@{T} ∃ w, ⌜ν w⌝ ∧ now (· = w) :=
  (now_mono (μ := fun v => ∃ w, ν w ∧ v = w) fun v h => ⟨v, h, rfl⟩).trans <| now_exists.1.trans <|
    exists_mono fun w => (now_mono (μ := fun v => ν w ∧ v = w) fun _ h => h).trans <|
      now_and.1.trans (and_mono (now_elim fun _ h => h) .rfl)

theorem now_at {w : World} {ν : World → Prop} : now (· = w) ∗ now ν ⊢@{T} ⌜ν w⌝ :=
  now_sep_now.trans (now_elim fun _ ⟨e, h⟩ => e ▸ h)

theorem fact_at {w : World} {ν : World → Prop} : now (· = w) ∗ fact ν ⊢@{T} ⌜ν w⌝ :=
  (sep_mono_right fact_elim).trans now_at

theorem alive_at {w : World} (h : a ∉ w.dead) : now (· = w) ⊢@{T} alive a := now_mono fun _ e => e ▸ h

theorem leF_atw {w : World} {c c' : LCode Loc K B} : now (· = w) ∗ leF c c' ⊢@{T} ⌜Codes.le w c c'⌝ := fact_at

theorem lerF_atw {w : World} {c c' : LCode Loc K B} : now (· = w) ∗ lerF c c' ⊢@{T} ⌜Codes.ler w c c'⌝ := fact_at

theorem whnf_atw {w : World} : now (· = w) ∗ whnfN σ ⊢@{T} ⌜σ.Whnf (Worlds.dead w)⌝ := now_at

end BorrowCheck.BL.RawI
