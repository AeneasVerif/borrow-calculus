module

public import BorrowCheck.BL.Sem.LookHeadLoc
public import BorrowCheck.BL.Sem.RevealPureLoc
public import BorrowCheck.BL.Sem.LookTwoPureLoc
public import BorrowCheck.BL.Sem.CertRefreshLoc
public import BorrowCheck.BL.Sem.ShrNarrowLoc

@[expose] public noncomputable section

/-! L4, located: REVEAL (L5), its END case (`complete-proof-final.md` §1.9): (REFRESH) at `RdI n`, TRANSPORT, one look
    along `ss` recording `EndsAt`, the tag from row (h), READS-REACH. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI (LCode LeafI interpI ReadsPLG)
open Islands2 (Codes)
open Worlds (dead dead_mono)

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]

local notation "T" => tProp GF (LCode Loc K B)

theorem KeyOk.keyRP {c : Share CAtom K B × Loc} {ss : List SStepG} (h : KeyOk ss) : KeyRP c ss :=
  fun l r e => .inl (h l r e)

/-- `CertAt⁺ ⊢ CertAt`: a tolerant path is a path. -/
theorem certAtG_plain {interp : LCode Loc K B → T} [IslandsG GF (LCode Loc K B) interp]
    [IslandsIdxTok GF (LCode Loc K B) interp] {n? : Option Nat} {u : Finset Atom} {ℓ : Loc} {r : Share CAtom K B} :
    CertAtG (interp := interp) true n? u ℓ r ⊢ CertAtG (interp := interp) false n? u ℓ r := by
  unfold CertAtG
  iintro ⟨%r₀, %m, %q, %f, %Zs, %Ds, %d₀, %⟨hn, hR⟩, Hr, Hc, Hl⟩
  iexists r₀, m, q, f, Zs, Ds, d₀
  isplit
  · ipureintro; exact ⟨hn, ReadsP.reads hR⟩
  · isplitl [Hr]; iexact Hr; isplitl [Hc]; iexact Hc; iexact Hl

theorem nowTagR {ν : World → Prop} : now ν ⊢@{T} ∃ w, ⌜ν w⌝ ∧ now (· = w) :=
  (now_mono (μ := fun v => ∃ w, ν w ∧ v = w) fun v h => ⟨v, h, rfl⟩).trans <| now_exists.1.trans <|
    exists_mono fun w => (now_mono (μ := fun v => ν w ∧ v = w) fun _ h => h).trans <|
      now_and.1.trans (and_mono (now_elim fun _ h => h) .rfl)

theorem nowAtR {w : World} {ν : World → Prop} : now (· = w) ∗ now ν ⊢@{T} ⌜ν w⌝ :=
  (RawI.now_sep_now (GF := GF) (Loc := Loc) (K := K) (B := B)).trans (now_elim fun _ ⟨e, h⟩ => e ▸ h)

theorem factAtR {w : World} {ν : World → Prop} : now (· = w) ∗ fact ν ⊢@{T} ⌜ν w⌝ :=
  (sep_mono_right fact_elim).trans ((log_now_sep_now (GF := GF) (C := LCode Loc K B)).trans (now_elim fun _ ⟨e, h⟩ => e ▸ h))

section Reveal

variable [IslandsG GF (LCode Loc K B) interpI] [SeatReads GF (LCode Loc K B) Loc interpI]
  [IslandsIdxTok GF (LCode Loc K B) interpI] [IslandsIdx GF (LCode Loc K B) interpI]
  [IslandsFin GF (LCode Loc K B) interpI]

attribute [local instance] IslandsIdxTok.fzN_persistent IslandsIdxTok.root_persistent IslandsG.fin_persistent

variable {n : Nat} {w : World} {S : Mem.St GF}

theorem LookInv.end_cellV {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}
    {z old : Share CAtom K B} {ℓz : Loc} {v : Val} {b : B} {alts : List (Nat × List (Share CAtom K B))}
    (ho : old.hdR (dead w) = .variant b alts) (hz : LookInv L D w (z, ℓz) old) (he : LookEndV (GF := GF) S v (z, ℓz)) :
    ∃ (b' : B) (m : Nat) (σs : List (Share CAtom K B)) (vs : List Val), z = .variant b' [(m, σs)] ∧
      Mem.reads S ℓz v ∧ Mem.IsCon (GF := GF) (Loc := Loc) v b' m vs ∧ vs.length = σs.length := by
  rcases he with h | ⟨b', y, X, ℓ', L', e, hr⟩
  · exact h
  · obtain ⟨_, _, _, _, _, e', -⟩ := LookInv.end_cell ho hz (.inr ⟨b', y, X, v, ℓ', L', e, hr⟩)
    simp only at e; rw [e] at e'; cases e'

/-- REVEAL⁺, the END case of L2 (`ss` with `⌊ss⌋ = p` ending at a cell): (REFRESH) gives `ρ°`, `r₁`; TRANSPORT the
    invariant at `ρ°`; the look from `ρ°` gives `W°` with its record `EndsAt`, the tag at the cell (row (h)), and the
    reads of the path (L3). No order on `W°`. -/
theorem reveal_end [RdrSwitch GF Loc Val K B interpI] [IslandsIdxHead GF (LCode Loc K B) interpI]
    {ρ U old : Share CAtom K B} {ℓ : Loc} {ss : List SStepG} {a : Atom} {Zs₀ : SLog Loc K B} {Ds₀ : List Atom}
    (hko : KeyOk ss) (hG : GetAtG old U ss) (hl : LiveP w U ss)
    (hE : EndOk w old) (hc : old.IsCell) (hnd : old.TagsNodup)
    (hLI : LookInv (finOf Zs₀) (· ∈ Ds₀) w (ρ, ℓ) U) :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗ aliveD {a} ∗
      CertAtR (interp := interpI) {a} ℓ ρ ∗ evLog (GF := GF) Zs₀ Ds₀ ⊢
    upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ liftI (Mem.state S) ∗
      ∃ (ρo Wo r₁ U' : Share CAtom K B) (k : Nat) (Zs' : SLog Loc K B) (Ds' : List Atom) (ℓk : Loc) (v : Val)
        (b' : B) (vs : List Val),
        ⌜U.NarrowAt (SStepG.flatL ss) k U' ∧ RawI.Reach S ℓ (SStepG.flatL ss) ℓk ∧ Mem.reads S ℓk v ∧ Mem.IsCon (GF := GF) (Loc := Loc) v b' k vs ∧
          ResC w (finOf Zs') (· ∈ Ds') (ρ, ℓ) r₁ ∧ r₁.er = ρo.er ∧ ResC w (finOf Zs') (· ∈ Ds') (ρo, ℓ) Wo ∧
          LookInv (finOf Zs') (· ∈ Ds') w (ρo, ℓ) U ∧
          EndsAt (fun e : CAtom => e.atom ∈ Ds') (LinkW w) Wo U (SStepG.flatL ss) k ∧ (∀ e ∈ Ds', e ∈ w.dead) ∧
          (∀ t c, finOf Zs₀ t c → finOf Zs' t c) ∧ (∀ e ∈ Ds₀, e ∈ Ds') ∧
          (∀ t c₁ c₂, finOf Zs' t c₁ → finOf Zs' t c₂ → c₁ = c₂)⌝ ∧
        (CertAtRN (interp := interpI) n {a} ℓ ρo ∗ evLog (GF := GF) Zs' Ds')) := by
  obtain ⟨⟨b, alts, ho⟩, hh⟩ | ⟨b, T₀, a₀, L₀, -, -, rfl⟩ := hE
  rotate_left
  · exact hc.elim
  iintro ⟨HR, #Hw, HS, #Ha, #Hc, #Hl0⟩
  have hr := refresh (GF := GF) (Loc := Loc) (K := K) (B := B) (interp := interpI) (n := n) (Kc := .rdI n) (u := {a}) (ℓ := ℓ) (r := ρ) ⟨rfl, rfl⟩
  simp only [Cap.tok] at hr
  imod hr $$ [HR] with ⟨HR, %r', %r₁, %Zs, %Ds, %her, #Hc', #Hl1, #Hf⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; iexact Hc
  ihave %hR1 := (factAtR (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w)) $$ [Hw Hf]
  · isplitl []; iexact Hw; iexact Hf
  ihave #Hl := (evLog_app (GF := GF) (C := LCode Loc K B)) $$ [Hl0 Hl1]
  · isplitl []; iexact Hl0; iexact Hl1
  imod (evLog_fun (GF := GF) (interp := interpI) (C := LCode Loc K B)) $$ Hl with #Hfu
  ihave %hfun := (now_elim (ι := Islands2.End (LCode Loc K B)) (PROP := IProp GF) fun _ h => h) $$ Hfu
  ihave %hD := (hD_of (GF := GF) (w := w) (Zs := Zs₀ ++ Zs) (Ds := Ds₀ ++ Ds)) $$ [Hw Hl]
  · isplitl []; iexact Hw; iexact Hl
  have hZ1 : ∀ t c, finOf Zs₀ t c → finOf (Zs₀ ++ Zs) t c := fun t c h => by rw [finOf_app]; exact .inl h
  have hD1 : ∀ e, e ∈ Ds₀ → e ∈ Ds₀ ++ Ds := fun e h => List.mem_append_left _ h
  have hI : LookInv (finOf (Zs₀ ++ Zs)) (· ∈ Ds₀ ++ Ds) w (r', ℓ) U :=
    LookInv.transport (fun a h => hD a h) hfun
      (ResC.mono le_rfl (fun t c h => by rw [finOf_app]; exact .inr h) (fun e h => List.mem_append_right _ h) hR1)
      her (hLI.mono hZ1 hD1)
  ihave #HcT := (certAtG_plain (GF := GF) (Loc := Loc) (K := K) (B := B) (interp := interpI) (n? := some n) (u := {a}) (ℓ := ℓ) (r := r')) $$ Hc'
  have hZ2 : ∀ t c, finOf (Zs₀ ++ Zs) t c → finOf (Zs₀ ++ Zs) t c := fun _ _ h => h
  have hD2 : ∀ e, e ∈ Ds₀ ++ Ds → e ∈ Ds₀ ++ Ds := fun _ h => h
  ihave Hg := (look_goR (n := n) (w := w) (S := S) (ss.length + 1) ss (Nat.lt_succ_self _) (finOf (Zs₀ ++ Zs))
    (· ∈ Ds₀ ++ Ds) r' ℓ U old {a} (Zs₀ ++ Zs) (Ds₀ ++ Ds) hG hl (.inl ⟨⟨b, alts, ho⟩, hh⟩) hko.keyRP hI
    (fun _ _ h => h) (fun _ h => h)) $$ [HR HS]
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Ha
    isplitl []; iexact HcT; iexact Hl
  imod Hg with ⟨HR, HS, %Zs', %Ds', %v, %ce, %u', %⟨hd, hrd, hZf, hDf⟩, #Hl', -⟩
  have hZ : ∀ t c, finOf (Zs₀ ++ Zs) t c → finOf Zs' t c := fun t c h => hZf t c (hZ2 t c h)
  have hDD : ∀ e, e ∈ Ds₀ ++ Ds → e ∈ Ds' := fun e h => hDf e (hD2 e h)
  imod (evLog_fun (GF := GF) (interp := interpI) (C := LCode Loc K B)) $$ Hl' with #Hf'
  ihave %hfun' := (now_elim (ι := Islands2.End (LCode Loc K B)) (PROP := IProp GF) fun _ h => h) $$ Hf'
  ihave %hD' := (hD_of (GF := GF) (w := w) (Zs := Zs') (Ds := Ds')) $$ [Hw Hl']
  · isplitl []; iexact Hw; iexact Hl'
  obtain ⟨W, z, ℓz, hW, hK, hz, he, hA⟩ := LookDom.look_ends (fun a h => hD' a h) hfun'
    (fun c h => by rcases h.2 with ⟨_, _, _, _, e, _⟩ | ⟨_, _, _, _, _, e, _⟩ <;> rw [e] <;> rfl)
    hd hG hh hc hnd (hI.mono hZ hDD)
  obtain ⟨b', m, σs, vs, rfl, -, h2, -⟩ := LookInv.end_cellV ho hz he.2
  obtain ⟨U', hNA⟩ := hG.narrowAt (LookInv.hasTag ho hc hz)
  obtain ⟨ℓk, hreach, hv⟩ := hrd.reach
  imodintro
  isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
  iexists r', W, r₁, U', m, Zs', Ds', ℓk, v, b', vs
  isplit
  rotate_left
  · isplitl []; iexact Hc'; iexact Hl'
  ipureintro
  exact ⟨hNA, hreach, hv, h2, ResC.mono le_rfl (fun t c h => hZ t c (by rw [finOf_app]; exact .inr h))
    (fun e h => hDD e (List.mem_append_right _ h)) hR1, her, hW, hI.mono hZ hDD, hA b' m σs rfl,
    fun e h => hD' e h, fun t c h => hZ t c (hZ1 t c h), fun e h => hDD e (hD1 e h), hfun'⟩

theorem noOpenR {s : SubStep} (h1 : s ≠ .content) (h2 : s ≠ .cont) : NoOpen [s] := fun x hx => by
  simp only [List.mem_singleton] at hx; subst hx; exact ⟨h1, h2⟩

theorem cert_unpinTo : ∀ {σ X : Share CAtom K B} {u : Finset Atom} {ℓ : Loc}, σ.unpin = X →
    CertAtTN (interp := interpI) n u ℓ σ ⊢@{T} CertAtTN (interp := interpI) n u ℓ X
  | .pin y σ', X, u, ℓ, h => (cert_part0 (interp := interpI) (tol := false) (n? := some n) (u := u) (ℓ := ℓ)
      (ℓ' := ℓ) (r := .pin y σ') (r' := σ') (D := fun _ => False) (π := [.pin]) (Sub.pin .here)
      (noOpenR (by intro h; cases h) (by intro h; cases h))).trans (cert_unpinTo (σ := σ') (X := X) h)
  | .val _, _, _, _, h | .empty _, _, _, _, h | .tuple _, _, _, _, h | .variant _ _, _, _, _, h
  | .ptr _ _, _, _, _, h | .none _, _, _, _, h | .life _ _ _, _, _, _, h | .nom _ _ _ _, _, _, _, h
  | .fn _ _ _, _, _, _, h | .ex _ _, _, _, _, h => by dsimp only [Share.unpin] at h; subst h; exact .rfl

/-- NEST's step after level 1: from the certificate of the pinned pointer where the look stopped, the pointee is a
    read node of a live atom; (NAV-R) and I-11 give the certificate of its stored annotation at the pointee, and the
    way back to `RdI n` closes the island. -/
theorem nest_step [RdrSwitch GF Loc Val K B interpI] {Y Tr : Share CAtom K B} {b : B} {y : Nat} {a : CAtom}
    {L₀ : Layout B} {ℓz ℓ' : Loc} {u : Finset Atom} {Zs : SLog Loc K B} {Ds : List Atom}
    (hy : LocGeom.addr ℓ' = y) (hb : Leaf.isRef (K := K) b = true) (ha : dead w a = false)
    (hz : LookInv (finOf Zs) (· ∈ Ds) w (.ptr b (.pin y Y), ℓz) (.ptr b (.life (.read Tr) a (.none L₀)))) :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗ aliveD u ∗
      CertAtTN (interp := interpI) n u ℓz (.ptr b (.pin y Y)) ∗ evLog (GF := GF) Zs Ds ⊢
    upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ liftI (Mem.state S) ∗
      ∃ (ρ ρ_c : Share CAtom K B) (a₀ : CAtom) (L₁ : Layout B) (Zs₁ : SLog Loc K B) (Ds₁ : List Atom),
        ⌜Y.unpin = .life (.read ρ) a₀ (.none L₁) ∧ (ρ_c = ρ ∨ Res (finOf Zs₁) (· ∈ Ds₁) (ρ_c, ℓ') ρ) ∧
          dead w a₀ = false ∧
          LookInv (finOf Zs) (· ∈ Ds) w (.life (.read ρ) a₀ (.none L₁), ℓ') (.life (.read Tr) a (.none L₀))⌝ ∧
        (CertAtR (interp := interpI) {a₀.atom} ℓ' ρ_c ∗ evLog (GF := GF) Zs₁ Ds₁)) := by
  iintro ⟨HR, #Hw, HS, #Ha, #Hc, #Hl⟩
  ihave %hD := (hD_of (GF := GF) (w := w) (Zs := Zs) (Ds := Ds)) $$ [Hw Hl]
  · isplitl []; iexact Hw; iexact Hl
  imod (nav_ptr_read (n := n) (w := w) (S := S) (GF := GF) (u := u) (b := b) (y := y) (X := Y) (ℓ := ℓz)) $$
    [HR HS] with ⟨%hpr, HR, -, HS⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; isplitl []; iexact Hc; isplitl []; iexact Hw; iexact HS
  obtain ⟨-, -, -, -, -, -, -, hrp⟩ := hpr
  have hhol : (Share.life (.read Tr) a (.none L₀)).hollow (dead w) = false := by simp [Share.hollow, ha]
  have hI' := (LookInv.ptr_live hy hhol hz).2
  obtain ⟨ρ, a₀, L₁, hY⟩ := LookInv.rd_pointee (fun a h => hD a h) ha (hrp hb) hI'
  have hrd : LookInv (finOf Zs) (· ∈ Ds) w (.life (.read ρ) a₀ (.none L₁), ℓ') (.life (.read Tr) a (.none L₀)) :=
    hY ▸ LookInv.unpin hI'
  have ha₀ := (LookInv.rd ha hrd).1
  have h0 : CertAtTN (interp := interpI) n u ℓz (.ptr b (.pin y Y)) ⊢@{T}
      CertAtTN (interp := interpI) n u ℓ' (.life (.read ρ) a₀ (.none L₁)) :=
    (cert_part0 (tol := false) (D := fun _ => False) (π := [.deref]) (Sub.deref hy .here)
      (noOpenR (by intro h; cases h) (by intro h; cases h))).trans (cert_unpinTo hY)
  ihave #Hc' := h0 $$ Hc
  imod (nav (n := n) (GF := GF) (u := u) (ℓ := ℓ') (r := .life (.read ρ) a₀ (.none L₁))) $$ [HR]
    with ⟨%g, %r_c, %Zs₁, %Ds₁, %⟨hr, hn⟩, #Hl₁, HSt, HW⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; iexact Hc'
  ihave ⟨%ρ_c, %⟨-, hρ⟩, Hor, HSt⟩ := (row_readR (GF := GF) (Val := Val) (g := g) hr hn) $$ HSt
  ihave HU := HW $$ HSt
  imod HU
  have hal : now (· = w) ⊢@{T} alive a₀.atom :=
    now_mono fun _ e h => by rw [e] at h; rw [World.dead_iff.2 h] at ha₀; cases ha₀
  ihave #Hal := hal $$ Hw
  icases Hor with (Hd | #Hc₀)
  · have hdf : dead a₀.atom ∗ alive a₀.atom ⊢@{T} ⌜False⌝ := dead_alive.trans false_elim
    ihave %hf := hdf $$ [Hd Hal]
    · isplitl [Hd]; iexact Hd; iexact Hal
    exact hf.elim
  imodintro
  isplitl [HU]; iexact HU; isplitl [HS]; iexact HS
  iexists ρ, ρ_c, a₀, L₁, Zs₁, Ds₁
  isplit
  · ipureintro; exact ⟨hY, hρ, ha₀, hrd⟩
  · isplitl []; iexact Hc₀; iexact Hl₁

end Reveal

end BorrowCheck.BL.ResCore
