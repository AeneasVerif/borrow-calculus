module

public import BorrowCheck.BL.Sem.SeenIRXLoc
public import BorrowCheck.BL.Sem.MemSub
public import BorrowCheck.BL.Sem.ValueI
public import BorrowCheck.BL.Sem.CellLoc
public import BorrowCheck.BL.Sem.ReaderPureLoc

@[expose] public noncomputable section

/-! L4, located: the twin of `SeenI`'s `seen_val`, share half (B9-VAL, `readnode-r10.md` §3.6) over the new reader. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]

local notation "T" => tProp GF (LCode Loc K B)

section Pure

variable {w : World} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}

theorem res_leaf_eq {r_c z : Share CAtom K B} {ℓ : Loc}
    (hz : (∃ k, z = .val k) ∨ (∃ L₀, z = .empty L₀) ∨ ∃ m ats b, z = .fn m ats b)
    (h : Res L D (r_c, ℓ) z) (hn : NoClaimTop r_c z) : r_c = z := by
  rcases hz with ⟨k, rfl⟩ | ⟨L₀, rfl⟩ | ⟨m, ats, b, rfl⟩ <;> cases h <;> first | rfl | cases hn _ _ rfl

/-- SHAPE at a copyable leaf bound: the realised node is a leaf, read below the bound. -/
theorem LookInv.shape_copyLeaf (hD : ∀ a, D a → a ∈ w.dead) {z σc : Share CAtom K B} {ℓ : Loc}
    (hc : (∃ k, σc = .val k) ∨ ∃ m ats b, σc = .fn m ats b) (hok : NodeOk w z) (hT : ¬ Transp w z)
    (h : LookInv L D w (z, ℓ) σc) :
    w ⊩ z ≤ʳ σc ∧ ((∃ k, z = .val k) ∨ (∃ L₀, z = .empty L₀) ∨ ∃ m ats b, z = .fn m ats b) := by
  obtain ⟨R, hR, hle⟩ := h
  have m := leR_iff.1 hle w le_rfl
  match z, hok, hT, hR with
  | .val k, _, _, hR => cases hR; exact ⟨hle, .inl ⟨k, rfl⟩⟩
  | .empty L₀, _, _, hR => cases hR; exact ⟨hle, .inr (.inl ⟨L₀, rfl⟩)⟩
  | .fn n ats b, _, _, hR => cases hR; exact ⟨hle, .inr (.inr ⟨n, ats, b, rfl⟩)⟩
  | .none L₀, _, _, hR =>
    cases hR; exfalso
    rcases hc with ⟨k, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [Share.hdR, Head.MatchR, Head.MatchS, Head.hollow] at m
  | .tuple σs, _, _, hR =>
    obtain ⟨ρs, rfl, -⟩ := ResF.inv_tuple hR
    exfalso
    rcases hc with ⟨k, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [Share.hdR, Head.MatchR, Head.MatchS, Head.hollow] at m
  | .variant b alts, ⟨n, σs, e⟩, _, hR =>
    subst e
    obtain ⟨ρs, rfl, -⟩ := ResF.inv_con hR
    exfalso
    rcases hc with ⟨k, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [Share.hdR, Head.MatchR, Head.MatchS, Head.hollow] at m
  | .ex ats τ, ⟨b, n, σs, e⟩, _, hR =>
    subst e
    obtain ⟨ρs, rfl, -⟩ := ResF.inv_exCon hR
    exfalso
    rcases hc with ⟨k, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [Share.hdR, Head.ofEx, Head.MatchR, Head.MatchS, Head.hollow] at m
  | .ptr b τ, ⟨y, X, e⟩, _, hR =>
    subst e
    exfalso
    rcases ResF.inv_ptr hR with rfl | ⟨y', X', ℓ', ρ, e, -, rfl, -⟩ <;>
    rcases hc with ⟨k, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [Share.hdR, Head.MatchR, Head.MatchS, Head.hollow] at m
  | .pin .., _, hT, _ => exact absurd trivial hT
  | .life .show .., _, hT, _ => exact absurd trivial hT
  | .life .none t P, _, hT, hR =>
    have ht : Worlds.dead w t = false := Bool.eq_false_iff.2 fun h => hT h
    exfalso
    rcases ResF.inv_none hR with rfl | ⟨_, hd, _⟩
    · rw [Share.hdR_life (by simp)] at m
      rcases hc with ⟨k, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [ht, Share.hdR, Head.MatchR, Head.MatchS, Head.hollow] at m
    · rw [dead_of_D hD hd] at ht; cases ht
  | .life (.edit C P) e κ, hok, hT, hR =>
    have he : Worlds.dead w e = false := Bool.eq_false_iff.2 fun h => hT h
    have hκ : κ.hollow (Worlds.dead w) = true := hok he
    exfalso
    rcases ResF.inv_edit hR with rfl | ⟨R_C, rfl, -⟩ | ⟨_, _, rfl, hd, -⟩
    · rw [Share.hdR_life (by simp)] at m
      rcases hc with ⟨k, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [he, hκ, Share.hdR, Head.MatchR, Head.MatchS, Head.hollow] at m
    · rw [Share.hdR_life (by simp)] at m
      rcases hc with ⟨k, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [he, hκ, Share.hdR, Head.MatchR, Head.MatchS, Head.hollow] at m
    · rw [dead_of_D hD hd] at he; cases he
  | .life (.read T₀) a κ, ⟨L₀, e⟩, _, hR =>
    subst e
    exfalso
    rcases ResF.inv_read hR with rfl | ⟨T', _, _, e, rfl, -⟩ <;>
    · rw [Share.hdR_life (by simp)] at m
      cases ha : Worlds.dead w a <;>
      rcases hc with ⟨k, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [ha, Share.hdR, Head.MatchR, Head.MatchS, Head.hollow] at m
  | .nom .., hok, _, _ => exact hok.elim

/-- LOOK-INV at a stored read node, the annotation's resolution read below the bound's. -/
theorem LookInv.rdLe {ρ T₀ : Share CAtom K B} {a a' : Slot} {L₀ L₁ : Layout B} {ℓ : Loc}
    (h : LookInv L D w (.life (.read ρ) a (.none L₀), ℓ) (.life (.read T₀) a' (.none L₁))) :
    ∃ ρ', Res L D (ρ, ℓ) ρ' ∧ w ⊩ .life (.read ρ') a (.none L₀) ≤ʳ .life (.read T₀) a' (.none L₁) := by
  obtain ⟨R, hR, hle⟩ := h
  rcases ResF.inv_read hR with rfl | ⟨ρ', L₂, _, e, rfl, h'⟩
  · exact ⟨ρ, .keep, hle⟩
  · cases e; exact ⟨ρ', h', hle⟩

end Pure

section Val

variable [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]
  [SeatReads GF (LCode Loc K B) Loc interpI] [IslandsIdxTok GF (LCode Loc K B) interpI]
  [IslandsIdx GF (LCode Loc K B) interpI] [IslandsFin GF (LCode Loc K B) interpI]
  [RdrSwitch GF Loc Val K B interpI] [MemSub GF Loc Val B]

attribute [local instance] IslandsIdxTok.fzN_persistent IslandsIdxTok.root_persistent IslandsG.fin_persistent

variable {u : Finset Atom}

theorem leS_atR {w : World} {σ τ : Share CAtom K B} (h : w ⊩ σ ≤ₕ τ) : now (· = w) ⊢@{T} leS σ τ :=
  (now_mono (μ := fun v : World => v ⊩ σ ≤ₕ τ) fun v (e : v = w) => e ▸ h).trans (fact_of_stable fun _ _ hv h => leHf_mono h hv)

theorem strip_exposeR {g : Finset (Islands2.End (LCode Loc K B))} {A : IProp GF} {P : T}
    (h : P ⊢ iprop(liftI A ∗ (liftI A -∗ P))) : stripAt g P ⊢@{T} liftI A ∗ (liftI A -∗ stripAt g P) := by
  iintro H
  ihave H := (stripAt_mono (f := g) h) $$ H
  ihave ⟨HA, HW⟩ := (IslandsI.stripAt_cell (GF := GF) (C := LCode Loc K B) (f := g) (A := A)
    (R := iprop(liftI A -∗ P))).1 $$ H
  iframe HA
  iintro HA
  ihave H := (IslandsI.stripAt_cell (GF := GF) (C := LCode Loc K B) (f := g) (A := A)
    (R := iprop(liftI A -∗ P))).2 $$ [HA HW]
  · isplitl [HA]; iexact HA; iexact HW
  iapply (stripAt_mono (f := g) (wand_elim_right (P := liftI A) (Q := P)))
  iexact H

theorem rawI_leaf_exp {σ : Share CAtom K B} {A : IProp GF} {ℓ : Loc} (h : rawI σ ℓ = liftI A) :
    rawI σ ℓ ⊢@{T} iprop(liftI A ∗ (liftI A -∗ rawI σ ℓ)) := by
  rw [h]; iintro H; iframe H; iintro H; iexact H

/-- `valG` at index `n`. -/
def valGR (S : Mem.St GF) (σc : Share CAtom K B) (ℓ : Loc) (n : Nat) : T :=
  upd (interp := interpI) iprop(∃ v, ⌜Mem.reads S ℓ v⌝ ∧
    (liftI (Mem.state S) ∗ ownVI σc v ∗ IslandsIdxTok.RdI (GF := GF) (interp := interpI) n))

/-- B9-VAL's leaf row: (NAV) at the realised leaf, the cell read under its strip. -/
theorem valR_leaf [IslandsIdxHead GF (LCode Loc K B) interpI]
    {S : Mem.St GF} {σc : Share CAtom K B} {ℓ : Loc} {n : Nat} (hT : σc.Dup)
    (hc : (∃ k, σc = .val k) ∨ ∃ m ats b, σc = .fn m ats b) :
    liftI (Mem.state S) ∗ aliveD u ∗ RawI.shrD (GF := GF) σc u ℓ ∗
      IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ⊢@{T} valGR S σc ℓ n := by
  unfold valGR
  iintro ⟨Hs, #Ha, #HD, HR⟩
  imod (shrD_head (GF := GF) (Loc := Loc) (Val := Val) (K := K) (B := B) (n := n) (U := σc) (u := u) (u' := u) (ℓ := ℓ)
    (fun _ _ => by rcases hc with ⟨k, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [Share.hdR, Head.hollow])) $$ [Ha HR HD]
    with ⟨HR, %w, %Zs, %Ds, %z, %⟨hT', hok, hI, hD, -⟩, #Hw, -, #Hc⟩
  · isplitl []; iexact Ha; isplitl []; iexact Ha; isplitl [HR]; iexact HR; iexact HD
  obtain ⟨hb, hz⟩ := LookInv.shape_copyLeaf (fun a h => hD a h) hc hok hT' hI
  ihave #HcT := (certAtG_plain (GF := GF) (Loc := Loc) (K := K) (B := B) (interp := interpI) (n? := some n) (u := u)
    (ℓ := ℓ) (r := z)) $$ Hc
  imod (nav (GF := GF) (n := n) (u := u) (ℓ := ℓ) (r := z)) $$ [HR Ha HcT]
    with ⟨%g, %r_c, %Zs₀, %Ds₀, %⟨hr, hn⟩, -, HQ, HB⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; iexact HcT
  obtain rfl := res_leaf_eq hz hr hn
  rcases hz with ⟨k, rfl⟩ | ⟨L, rfl⟩ | ⟨fm, ats, b, rfl⟩
  · ihave #Hle := (leS_atR (GF := GF) (Loc := Loc) (leR_leaf_copy (.inl ⟨k, rfl⟩) hT hb)) $$ Hw
    ihave ⟨HA, HQ⟩ := (strip_exposeR (g := g) (rawI_leaf_exp (σ := .val k) (ℓ := ℓ) (by rw [rawI]))) $$ HQ
    ihave ⟨%v, Hp, Hi⟩ := (leafI_split (GF := GF) (Loc := Loc) (K := K) (B := B)) $$ HA
    have := LeafI.interp_persistent (GF := GF) (Loc := Loc) (K := K) (B := B) k v
    icases Hi with #Hi
    ihave ⟨%hr, Hs, Hp⟩ := obs_and (K := K) (B := B) (obs_pt (K := K) (B := B) (ℓ := ℓ) (S := S) (v := v)) $$ [Hs Hp]
    · iframe Hs Hp
    ihave HQ := HQ $$ [Hp]
    · ihave H := putW (GF := GF) (.val k) ℓ v $$ [Hp]
      · iframe Hp; rw [valI]; iexact Hi
      rw [rawI]; iexact H
    imod HB $$ HQ with HR
    imodintro
    iexists v
    isplit; ipureintro; exact hr
    iframe Hs HR
    iapply (ownVI_intro (GF := GF) (Loc := Loc) (K := K) (B := B)); isplitl []; iexact Hle
    rw [valI]; iexact Hi
  · ihave #Hle := (leS_atR (GF := GF) (Loc := Loc) (leR_leaf_copy (.inr ⟨L, rfl⟩) hT hb)) $$ Hw
    ihave ⟨HA, HQ⟩ := (strip_exposeR (g := g) (rawI_leaf_exp (σ := .empty L) (ℓ := ℓ) (by rw [rawI]))) $$ HQ
    ihave ⟨%v, Hp, #Hi⟩ := (cell_split (GF := GF) (Loc := Loc) (K := K) (B := B)) $$ HA
    ihave ⟨%hr, Hs, Hp⟩ := obs_and (K := K) (B := B) (obs_pt (K := K) (B := B) (ℓ := ℓ) (S := S) (v := v)) $$ [Hs Hp]
    · iframe Hs Hp
    ihave HQ := HQ $$ [Hp]
    · ihave H := putW (GF := GF) (K := K) (.empty L) ℓ v $$ [Hp]
      · iframe Hp; rw [valI]; iexact Hi
      rw [rawI]; iexact H
    imod HB $$ HQ with HR
    imodintro
    iexists v
    isplit; ipureintro; exact hr
    iframe Hs HR
    iapply (ownVI_intro (GF := GF) (Loc := Loc) (K := K) (B := B)); isplitl []; iexact Hle
    rw [valI]; iexact Hi
  · cases fm with
    | ty t =>
      have hF : stripAt g (rawI (GF := GF) (Share.fn (.ty t) ats b : Share CAtom K B) ℓ) ⊢@{T} False := by
        rw [rawI]; exact IslandsI.stripAt_false (GF := GF) (C := LCode Loc K B)
      ihave HF := hF $$ HQ
      iexfalso; iexact HF
    | decl k =>
    ihave #Hle := (leS_atR (GF := GF) (Loc := Loc) (leR_fn_copy hT hb)) $$ Hw
    ihave ⟨HA, HQ⟩ := (strip_exposeR (g := g) (rawI_leaf_exp (σ := .fn (.decl k) ats b) (ℓ := ℓ) (by rw [rawI]))) $$ HQ
    ihave ⟨%v, Hp, Hi⟩ := (fnCellI_split (GF := GF) (Loc := Loc) (K := K) (B := B)) $$ HA
    have := LeafI.fnInterp_persistent (GF := GF) (Loc := Loc) (K := K) (B := B) k b v
    icases Hi with #Hi
    ihave ⟨%hr, Hs, Hp⟩ := obs_and (K := K) (B := B) (obs_pt (K := K) (B := B) (ℓ := ℓ) (S := S) (v := v)) $$ [Hs Hp]
    · iframe Hs Hp
    ihave HQ := HQ $$ [Hp]
    · ihave H := putW (GF := GF) (.fn (.decl k) ats b) ℓ v $$ [Hp]
      · iframe Hp; rw [valI]; iexact Hi
      rw [rawI]; iexact H
    imod HB $$ HQ with HR
    imodintro
    iexists v
    isplit; ipureintro; exact hr
    iframe Hs HR
    iapply (ownVI_intro (GF := GF) (Loc := Loc) (K := K) (B := B)); isplitl []; iexact Hle
    rw [valI]; iexact Hi

/-- `ValIH` at index `n`. -/
def ValIHR (S : Mem.St GF) (u : Finset Atom) (n m : Nat) : Prop :=
  ∀ (σc : Share CAtom K B) (ℓ : Loc), σc.Dup → (∀ v, Mem.reads S ℓ v → MemSub.vsize (GF := GF) v < m) →
    liftI (Mem.state S) ∗ copyLiveN σc ∗ aliveD u ∗ RawI.shrD (GF := GF) σc u ℓ ∗
      IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ⊢@{T} valGR S σc ℓ n

theorem valsR_go {S : Mem.St GF} {n m : Nat} (IH : ValIHR (K := K) S u n m) {X : T} [Persistent X] [Affine X] :
    ∀ (τs : List (Share CAtom K B)) (vs : List Val) (f : Nat → Loc),
    τs.length = vs.length → (∀ τ ∈ τs, τ.Dup) → (∀ j (hj : j < vs.length), Mem.reads S (f j) vs[j]) →
    (∀ v ∈ vs, MemSub.vsize (GF := GF) v < m) →
    (∀ j τ, τs[j]? = some τ → X ⊢@{T} copyLiveN τ ∗ RawI.shrD (GF := GF) τ u (f j)) →
    liftI (Mem.state S) ∗ X ∗ aliveD u ∗ IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ⊢@{T}
      upd (interp := interpI) iprop(liftI (Mem.state S) ∗ ownVsI τs vs ∗
        IslandsIdxTok.RdI (GF := GF) (interp := interpI) n)
  | [], [], _, _, _, _, _, _ => by
    iintro ⟨Hs, -, -, HR⟩
    imodintro
    iframe Hs HR
    iexists []
    isplitl []
    · iapply (leS_refl (GF := GF) (Loc := Loc) (K := K) (B := B)); iempintro
    · iapply (valsI_nil (GF := GF) (Loc := Loc) (K := K) (B := B)); iempintro
  | τ :: τs, v :: vs, f, hl, hc, hr, hv, hX => by
    have hr0 : Mem.reads S (f 0) v := hr 0 (by simp)
    iintro ⟨Hs, #HX, #Hu, HR⟩
    ihave ⟨#HL, #HS⟩ := (hX 0 τ rfl) $$ HX
    have hIH := IH τ (f 0) (hc τ List.mem_cons_self) (fun v' h' => by
      rw [Mem.reads_det h' hr0]; exact hv v List.mem_cons_self)
    unfold valGR at hIH
    imod hIH $$ [Hs HL Hu HS HR] with ⟨%v', %hr', Hs, HV, HR⟩
    · iframe Hs HL Hu HS HR
    obtain rfl : v' = v := Mem.reads_det hr' hr0
    imod (valsR_go IH τs vs (fun j => f (j + 1)) (by simpa using hl) (fun τ' h => hc τ' (List.mem_cons_of_mem _ h))
      (fun j hj => hr (j + 1) (by simp; omega)) (fun v'' h => hv v'' (List.mem_cons_of_mem _ h))
      (fun j τ' h => hX (j + 1) τ' (by simpa using h))) $$ [Hs HX Hu HR] with ⟨Hs, HVs, HR⟩
    · iframe Hs HX Hu HR
    imodintro
    iframe Hs HR
    iapply (ownVsI_of_cons (GF := GF) (Loc := Loc) (K := K) (B := B)); iframe HV HVs
  | [], _ :: _, _, hl, _, _, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _, _, _ => by simp at hl

/-- B9-VAL's tuple row: the node cell read under the strip, the fields by the induction, each field's share by
    LOOK-INV at the part. -/
theorem valR_tuple [IslandsIdxHead GF (LCode Loc K B) interpI]
    {S : Mem.St GF} {τs : List (Share CAtom K B)} {ℓ : Loc} {n m : Nat}
    (hT : ∀ τ ∈ τs, τ.Dup) (hm : ∀ v, Mem.reads S ℓ v → MemSub.vsize (GF := GF) v < m)
    (ih : ∀ m' < m, ValIHR (K := K) S u n m') :
    liftI (Mem.state S) ∗ copyLiveN (.tuple τs) ∗ aliveD u ∗ RawI.shrD (GF := GF) (.tuple τs) u ℓ ∗
      IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ⊢@{T} valGR S (.tuple τs) ℓ n := by
  unfold valGR
  iintro ⟨Hs, #HL, #Ha, #HD, HR⟩
  imod (shrD_head (GF := GF) (Loc := Loc) (Val := Val) (K := K) (B := B) (n := n) (U := .tuple τs) (u := u) (u' := u) (ℓ := ℓ)
    (fun _ _ => by simp [Share.hdR, Head.hollow])) $$ [Ha HR HD]
    with ⟨HR, %w, %Zs, %Ds, %z, %⟨hT', hok, hI, hD, -⟩, #Hw, #Hl, #Hc⟩
  · isplitl []; iexact Ha; isplitl []; iexact Ha; isplitl [HR]; iexact HR; iexact HD
  rcases LookInv.shape_tuple (fun a h => hD a h) hok hI with h | ⟨σs, rfl⟩
  · exact absurd h hT'
  obtain ⟨hlen, hf⟩ := LookInv.tuple hI
  ihave #HcT := (certAtG_plain (GF := GF) (Loc := Loc) (K := K) (B := B) (interp := interpI) (n? := some n) (u := u)
    (ℓ := ℓ) (r := .tuple σs)) $$ Hc
  imod (nav (GF := GF) (n := n) (u := u) (ℓ := ℓ) (r := .tuple σs)) $$ [HR Ha HcT]
    with ⟨%g, %r_c, %Zs₀, %Ds₀, %⟨hr, hn⟩, -, HQ, HB⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; iexact HcT
  ihave ⟨%ρs_c, %-, Hn, Hb⟩ := (row_tuple (GF := GF) hr hn) $$ HQ
  ihave ⟨%hn', Hs, Hn⟩ := obs_and (K := K) (B := B)
    (obs_node (K := K) (B := B) (ℓ := ℓ) (S := S) (n := σs.length)) $$ [Hs Hn]
  · iframe Hs Hn
  ihave HQ := Hb $$ Hn
  imod HB $$ HQ with HR
  obtain ⟨vs, hvl, hrd⟩ := hn'
  have hX : ∀ j τ, τs[j]? = some τ → iprop(copyLiveN (.tuple τs) ∗ now (· = w) ∗ aliveD u ∗
      evLog (GF := GF) Zs Ds ∗ CertAtRN (interp := interpI) n u ℓ (.tuple σs)) ⊢@{T}
      copyLiveN τ ∗ RawI.shrD (GF := GF) τ u (Mem.field GF ℓ j) := fun j τ hτ => by
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hτ
    have hj' : j < σs.length := hlen ▸ hj
    have h0 : CertAtRN (interp := interpI) n u ℓ (.tuple σs) ⊢@{T}
        CertAtRN (interp := interpI) n u (LocGeom.field ℓ j) σs[j] :=
      cert_part0 (tol := true) (D := fun _ => False) (π := [.fld j]) (SubP.fld hj' .here)
        (noOpenR (by intro h; cases h) (by intro h; cases h))
    iintro ⟨#HL, #Hw, #Ha, #Hl, #Hc⟩
    isplitl []
    · iapply (copyLive_mono (GF := GF) (Loc := Loc) (σ := .tuple τs) (τ := τs[j])
        fun b h => .tuple (List.getElem_mem hj) h); iexact HL
    ihave #Hc' := h0 $$ Hc
    iapply (shrD_of_lookInv (n := n) (u := u) (hf j hj' hj))
    isplitl []; iexact Hw; isplitl []; iexact Ha; isplitl []; iexact Hl; iexact Hc'
  imod (valsR_go (X := iprop(copyLiveN (.tuple τs) ∗ now (· = w) ∗ aliveD u ∗
      evLog (GF := GF) Zs Ds ∗ CertAtRN (interp := interpI) n u ℓ (.tuple σs))) (ih _ (hm _ hrd))
    τs vs (Mem.field GF ℓ) (by omega) hT (fun j hj => Mem.reads_field (GF := GF) hj hrd)
    (fun v hv => MemSub.vsize_tup hv) hX) $$ [Hs HR] with ⟨Hs, HV, HR⟩
  · iframe Hs HR; iframe HL Hw Ha Hl Hc
  icases HV with ⟨%ρs', Hr, HVs⟩
  imodintro
  iexists Mem.tup GF vs
  isplit; ipureintro; exact hrd
  iframe Hs HR
  iapply (ownVI_mk (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := .tuple ρs')); isplitl [Hr]
  · iapply (satV_tuple (GF := GF) (Loc := Loc) (K := K) (B := B)); iexact Hr
  iapply (valI_tuple_intro (GF := GF) (Loc := Loc) (K := K) (B := B) (σs := ρs') rfl); iexact HVs

/-- B9-VAL's variant row: the tag cell read under the strip, the fields of the alternative by the induction. -/
theorem valR_variant [IslandsIdxHead GF (LCode Loc K B) interpI]
    {S : Mem.St GF} {b : B} {alts : List (Nat × List (Share CAtom K B))} {ℓ : Loc}
    {n m : Nat} (hT : ∀ a ∈ alts, ∀ τ ∈ a.2, τ.Dup) (hm : ∀ v, Mem.reads S ℓ v → MemSub.vsize (GF := GF) v < m)
    (ih : ∀ m' < m, ValIHR (K := K) S u n m') :
    liftI (Mem.state S) ∗ copyLiveN (.variant b alts) ∗ aliveD u ∗ RawI.shrD (GF := GF) (.variant b alts) u ℓ ∗
      IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ⊢@{T} valGR S (.variant b alts) ℓ n := by
  unfold valGR
  iintro ⟨Hs, #HL, #Ha, #HD, HR⟩
  imod (shrD_head (GF := GF) (Loc := Loc) (Val := Val) (K := K) (B := B) (n := n) (U := .variant b alts) (u := u) (u' := u) (ℓ := ℓ)
    (fun _ _ => by cases alts <;> simp [Share.hdR, Head.hollow])) $$ [Ha HR HD]
    with ⟨HR, %w, %Zs, %Ds, %z, %⟨hT', hok, hI, hD, -⟩, #Hw, #Hl, #Hc⟩
  · isplitl []; iexact Ha; isplitl []; iexact Ha; isplitl [HR]; iexact HR; iexact HD
  rcases (em (alts = [])) with rfl | hne
  · exact (LookInv.variant_nil (fun a h => hD a h) hok hT' hI).elim
  rcases LookInv.shape_variantL (fun a h => hD a h) hne hok hI with h | ⟨k, ρs, rfl⟩
  · exact absurd h hT'
  obtain ⟨-, τs, hmem, hlen, hf⟩ := LookInv.con hI
  ihave #HcT := (certAtG_plain (GF := GF) (Loc := Loc) (K := K) (B := B) (interp := interpI) (n? := some n) (u := u)
    (ℓ := ℓ) (r := .variant b [(k, ρs)])) $$ Hc
  imod (nav (GF := GF) (n := n) (u := u) (ℓ := ℓ) (r := .variant b [(k, ρs)])) $$ [HR Ha HcT]
    with ⟨%g, %r_c, %Zs₀, %Ds₀, %⟨hr, hn⟩, -, HQ, HB⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; iexact HcT
  ihave ⟨%k', %σs', %⟨hrc, -⟩, Hn, Hb⟩ := (row_variant (GF := GF) hr hn) $$ HQ
  subst hrc
  obtain ⟨ρs', he, hl', -⟩ := ResF.inv_con hr
  simp only [Share.variant.injEq, List.cons.injEq, Prod.mk.injEq, _root_.and_true, _root_.true_and] at he
  obtain ⟨rfl, rfl⟩ := he
  ihave ⟨%hn', Hs, Hn⟩ := obs_and (K := K) (B := B)
    (obs_cnode (K := K) (B := B) (ℓ := ℓ) (S := S) (b := b) (n := k) (m := σs'.length)) $$ [Hs Hn]
  · iframe Hs Hn
  ihave HQ := Hb $$ Hn
  imod HB $$ HQ with HR
  obtain ⟨v, vs, hvl, hcon, hrd⟩ := hn'
  have hX : ∀ j τ, τs[j]? = some τ → iprop(copyLiveN (.variant b alts) ∗ now (· = w) ∗ aliveD u ∗
      evLog (GF := GF) Zs Ds ∗ CertAtRN (interp := interpI) n u ℓ (.variant b [(k, ρs)])) ⊢@{T}
      copyLiveN τ ∗ RawI.shrD (GF := GF) τ u (Mem.cfield GF ℓ k j) := fun j τ hτ => by
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hτ
    have hj' : j < ρs.length := hlen ▸ hj
    have h0 : CertAtRN (interp := interpI) n u ℓ (.variant b [(k, ρs)]) ⊢@{T}
        CertAtRN (interp := interpI) n u (LocGeom.cfield ℓ k j) ρs[j] :=
      cert_part0 (tol := true) (D := fun _ => False) (π := [.cfld j]) (SubP.cfld hj' .here)
        (noOpenR (by intro h; cases h) (by intro h; cases h))
    iintro ⟨#HL, #Hw, #Ha, #Hl, #Hc⟩
    isplitl []
    · iapply (copyLive_mono (GF := GF) (Loc := Loc) (σ := .variant b alts) (τ := τs[j])
        fun _ h => .variant hmem (List.getElem_mem hj) h); iexact HL
    ihave #Hc' := h0 $$ Hc
    iapply (shrD_of_lookInv (n := n) (u := u) (hf j hj' hj))
    isplitl []; iexact Hw; isplitl []; iexact Ha; isplitl []; iexact Hl; iexact Hc'
  imod (valsR_go (X := iprop(copyLiveN (.variant b alts) ∗ now (· = w) ∗ aliveD u ∗
      evLog (GF := GF) Zs Ds ∗ CertAtRN (interp := interpI) n u ℓ (.variant b [(k, ρs)]))) (ih _ (hm _ hrd))
    τs vs (Mem.cfield GF ℓ k) (by omega) (hT _ hmem)
    (fun j hj => Mem.reads_cfield (GF := GF) hj hcon hrd) (fun v' hv => MemSub.vsize_con hcon hv) hX)
    $$ [Hs HR] with ⟨Hs, HV, HR⟩
  · iframe Hs HR; iframe HL Hw Ha Hl Hc
  icases HV with ⟨%ρs'', Hr, HVs⟩
  imodintro
  iexists v
  isplit; ipureintro; exact hrd
  iframe Hs HR
  iapply (ownVI_mk (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := .variant b [(k, ρs'')])); isplitl [Hr]
  · iapply (satV_con (GF := GF) (Loc := Loc) (K := K) (B := B) (b := b) (n := k) (τs := τs)
      (σs := ρs'') hmem); iexact Hr
  iapply (valI_con_intro (GF := GF) (Loc := Loc) (K := K) (B := B) (σs := ρs'') hcon); iexact HVs

theorem ptr_joinR {ℓ ℓ' : Loc} {b : B} {L : Layout B} {v : Val} :
    liftI (Mem.pt ℓ v) ∗ liftI iprop(⌜Mem.IsPtr (GF := GF) v b ℓ' L⌝ ∗ Mem.laid ℓ' L) ⊢@{T} liftI (Mem.ptr ℓ b ℓ' L) := by
  unfold Mem.ptr
  exact liftI_sep.2.trans (liftI_mono (exists_intro (Ψ := fun v' => iprop(Mem.pt ℓ v' ∗
    (⌜Mem.IsPtr (GF := GF) v' b ℓ' L⌝ ∗ Mem.laid ℓ' L))) v))

/-- B9-VAL's `&` row: (NAV-P) to the pointee, the pointer cell read under the strip, (NAV-R) + I-11 at the stored
    read node, its annotation moved by `cert_res` to the resolution LOOK-INV reads below the bound; the value is typed
    at that resolution. -/
theorem valR_ref [IslandsIdxHead GF (LCode Loc K B) interpI]
    {S : Mem.St GF} {b : B} {U : Share CAtom K B} {a : CAtom} {L : Layout B}
    {ℓ : Loc} {n : Nat} (hk : Leaf.isRef (K := K) b = true) :
    liftI (Mem.state S) ∗ copyLiveN (.ptr b (.life (.read U) a (.none L))) ∗ aliveD u ∗
      RawI.shrD (GF := GF) (.ptr b (.life (.read U) a (.none L))) u ℓ ∗
      IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ⊢@{T} valGR S (.ptr b (.life (.read U) a (.none L))) ℓ n := by
  have hdm : ∀ w : World, a.atom ∉ w.dead → Worlds.dead w a = false := fun w h =>
    Bool.eq_false_iff.2 fun hd => h (World.dead_iff.1 hd)
  unfold valGR
  iintro ⟨Hs, #HL, #Ha, #HD, HR⟩
  ihave #Hm := (copyLive_alive (GF := GF) (Loc := Loc) (σ := .ptr b (.life (.read U) a (.none L))) .rd) $$ HL
  ihave #Hm' := (alive_aliveDR (GF := GF) (Loc := Loc) (K := K) (B := B) (a := a.atom)) $$ Hm
  imod (shrD_head (GF := GF) (Loc := Loc) (Val := Val) (K := K) (B := B) (n := n) (U := .ptr b (.life (.read U) a (.none L))) (u := u) (u' := {a.atom}) (ℓ := ℓ)
    (fun w h => by simp [Share.hdR, Head.hollow, Share.hollow, hdm w (h a.atom (Finset.mem_singleton_self _))]))
    $$ [Hm' Ha HR HD] with ⟨HR, %w, %Zs, %Ds, %z, %⟨hT, hok, hI, hD, -⟩, #Hw, #Hl, #Hc⟩
  · isplitl []; iexact Hm'; isplitl []; iexact Ha; isplitl [HR]; iexact HR; iexact HD
  have hal : now (· = w) ∗ alive a.atom ⊢@{T} ⌜a.atom ∉ w.dead⌝ := nowAtR
  ihave %hmw := hal $$ [Hw Hm]
  · isplitl []; iexact Hw; iexact Hm
  have ha' := hdm w hmw
  have hτ : (Share.life (.read U) a (.none L) : Share CAtom K B).hollow (Worlds.dead w) = false := by
    simp [Share.hollow, ha']
  have hh : (Share.ptr b (.life (.read U) a (.none L)) : Share CAtom K B).hollow (Worlds.dead w) = false := by
    simp [Share.hollow, ha']
  rcases LookInv.shape_ptr (fun a h => hD a h) hok hh hI with h | ⟨y, X, rfl⟩
  · exact absurd h hT
  ihave #HcT := (certAtG_plain (GF := GF) (Loc := Loc) (K := K) (B := B) (interp := interpI) (n? := some n) (u := u)
    (ℓ := ℓ) (r := .ptr b (.pin y X))) $$ Hc
  imod (nav (GF := GF) (n := n) (u := u) (ℓ := ℓ) (r := .ptr b (.pin y X))) $$ [HR Ha HcT]
    with ⟨%g, %r_c, %Zs₀, %Ds₀, %⟨hr, hn⟩, #Hl₀, HS, HW⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; iexact HcT
  obtain ⟨X_c, rfl, -⟩ := ResF.head_ptr hr hn
  have hrp : stripAt g (RawI.rawI (GF := GF) (.ptr b (.pin y X_c)) ℓ) ⊢@{T}
      ⌜Leaf.isRef (K := K) b = true → (Share.pin y X_c).RefPointee = true⌝ ∧
        stripAt g (RawI.rawI (GF := GF) (.ptr b (.pin y X_c)) ℓ) :=
    (stripAt_mono (and_intro RawI.rawI_ptr_refPointee .rfl)).trans stripAt_pure_and.1
  ihave ⟨%hp, HS⟩ := hrp $$ HS
  ihave ⟨%X_c', %ℓ', %⟨he, hlX, hy⟩, Hp, Hb⟩ := (row_ptr (GF := GF) hr hn) $$ HS
  simp only [Share.ptr.injEq, Share.pin.injEq, _root_.true_and] at he
  subst he
  obtain ⟨ρ, e', hρ⟩ := ResF.inv_ptrAt hy hr
  simp only [Share.ptr.injEq, Share.pin.injEq, _root_.true_and] at e'
  subst e'
  have hXrp : X.RefPointee = true := ResF.refPointee hρ (by simpa [Share.RefPointee] using hp hk)
  have hIX := (LookInv.ptr_live hy hτ hI).2
  obtain ⟨ρ₁, a₀, L₁, hY⟩ := LookInv.rd_pointee (fun a h => hD a h) ha' hXrp hIX
  have hrd : LookInv (finOf Zs) (· ∈ Ds) w (.life (.read ρ₁) a₀ (.none L₁), ℓ') (.life (.read U) a (.none L)) :=
    hY ▸ LookInv.unpin hIX
  have ha₀ := (LookInv.rd ha' hrd).1
  have h0 : CertAtTN (interp := interpI) n u ℓ (.ptr b (.pin y X)) ⊢@{T}
      CertAtTN (interp := interpI) n u ℓ' (.life (.read ρ₁) a₀ (.none L₁)) :=
    (cert_part0 (tol := false) (D := fun _ => False) (π := [.deref]) (Sub.deref hy .here)
      (noOpenR (by intro h; cases h) (by intro h; cases h))).trans (cert_unpinTo hY)
  ihave #Hc' := h0 $$ HcT
  have hL : (Share.pin y X_c).layout = L := by
    obtain ⟨R, hR, hle⟩ := hIX
    rw [Share.layout_pin]
    exact (ResF.layout hρ).trans ((ResF.layout hR).trans (layout_eq_of_leR hle))
  have hal₀ : now (· = w) ⊢@{T} alive a₀.atom :=
    now_mono fun _ e h => by rw [e] at h; rw [World.dead_iff.2 h] at ha₀; cases ha₀
  have hal₀' : now (· = w) ⊢@{T} aliveD {a₀.atom} :=
    now_mono fun _ e x hx h => by
      rw [Finset.mem_singleton] at hx; subst hx; rw [e] at h; rw [World.dead_iff.2 h] at ha₀; cases ha₀
  ihave #Hal₀ := hal₀ $$ Hw
  ihave #Ha₀ := hal₀' $$ Hw
  rw [hL]
  ihave ⟨%v, Hp, #Hi⟩ := (ptr_split (GF := GF) (Loc := Loc) (K := K) (B := B)) $$ Hp
  ihave ⟨%hrv, Hs, Hp⟩ := obs_and (K := K) (B := B) (obs_pt (K := K) (B := B) (ℓ := ℓ) (S := S) (v := v)) $$ [Hs Hp]
  · iframe Hs Hp
  ihave Hp := (ptr_joinR (GF := GF) (Loc := Loc) (K := K) (B := B) (ℓ := ℓ) (ℓ' := ℓ') (b := b) (L := L) (v := v))
    $$ [Hp]
  · iframe Hp Hi
  ihave HS := Hb $$ Hp
  imod HW $$ HS with HR
  imod (nav (n := n) (GF := GF) (u := u) (ℓ := ℓ') (r := .life (.read ρ₁) a₀ (.none L₁))) $$ [HR]
    with ⟨%g₁, %r₁, %Zs₁, %Ds₁, %⟨hr₁, hn₁⟩, #Hl₁, HSt, HW₁⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; iexact Hc'
  ihave ⟨%ρ_c, %⟨-, hρc⟩, Hor, HSt⟩ := (row_readR (GF := GF) (Val := Val) (g := g₁) hr₁ hn₁) $$ HSt
  imod HW₁ $$ HSt with HR
  icases Hor with (Hd | #Hc₀)
  · have hdf : dead a₀.atom ∗ alive a₀.atom ⊢@{T} ⌜False⌝ := dead_alive.trans false_elim
    ihave %hf := hdf $$ [Hd Hal₀]
    · isplitl [Hd]; iexact Hd; iexact Hal₀
    exact hf.elim
  have hZ2 : ∀ t c, finOf Zs t c → finOf (Zs ++ Zs₁) t c := fun t c h => by rw [finOf_app]; exact .inl h
  have hD2 : ∀ e, e ∈ Ds → e ∈ Ds ++ Ds₁ := fun e h => List.mem_append_left _ h
  have hZ3 : ∀ t c, finOf Zs₁ t c → finOf (Zs ++ Zs₁) t c := fun t c h => by rw [finOf_app]; exact .inr h
  have hD3 : ∀ e, e ∈ Ds₁ → e ∈ Ds ++ Ds₁ := fun e h => List.mem_append_right _ h
  ihave #Hl2 := (evLog_app (GF := GF) (C := LCode Loc K B)) $$ [Hl Hl₁]
  · isplitl []; iexact Hl; iexact Hl₁
  obtain ⟨ρ', hρ', hle'⟩ := LookInv.rdLe hrd
  have hc1 : aliveD {a₀.atom} ∗ evLog (GF := GF) (Zs ++ Zs₁) (Ds ++ Ds₁) ∗
      CertAtR (interp := interpI) {a₀.atom} ℓ' ρ_c ⊢@{T} CertAtR (interp := interpI) {a₀.atom} ℓ' ρ₁ := by
    rcases hρc with rfl | hρc
    · exact sep_elim_right.trans sep_elim_right
    · exact cert_res (interp := interpI) (n? := none) (hρc.mono hZ3 hD3)
  ihave #Hc1 := hc1 $$ [Ha₀ Hl2 Hc₀]
  · isplitl []; iexact Ha₀; isplitl []; iexact Hl2; iexact Hc₀
  ihave #Hc2 := (cert_res (interp := interpI) (n? := none) (u := {a₀.atom}) (hρ'.mono hZ2 hD2)) $$ [Ha₀ Hl2 Hc1]
  · isplitl []; iexact Ha₀; isplitl []; iexact Hl2; iexact Hc1
  have hL1 : L₁ = L := by simpa [Share.layout] using layout_eq_of_leR hle'
  subst hL1
  ihave #Hle := (leS_atR (GF := GF) (Loc := Loc) (rd_le (k := b) hmw hle')) $$ Hw
  imodintro
  iexists v
  isplit; ipureintro; exact hrv
  iframe Hs HR
  iapply (ownVI_intro (GF := GF) (Loc := Loc) (K := K) (B := B)
    (σ := .ptr b (.pin (Mem.addr GF ℓ') (.life (.read ρ') a₀ (.none L₁)))))
  isplitl []
  · iapply (leS_ptr_pin_l (GF := GF) (Loc := Loc) (b := b) (x := Mem.addr GF ℓ')
      (τ := .life (.read ρ') a₀ (.none L₁)) rfl)
    iexact Hle
  iapply (valI_ptr_intro (GF := GF) (Loc := Loc) (K := K) (B := B)
    (σ := .pin (Mem.addr GF ℓ') (.life (.read ρ') a₀ (.none L₁))) (v := v) (b := b) (ℓ' := ℓ') (L := L₁)
    (by simp [Share.layout]) rfl fun _ => rfl)
  isplitl []; iexact Hi
  isplitl []; iapply (boxTok_ref (GF := GF) (Loc := Loc) (K := K) (B := B) (ℓ' := ℓ') hk); iempintro
  rw [rawI_pin, RawI.rawI_read, RdrSwitch.hC (GF := GF) (Val := Val) (interp := interpI)]
  isplit; ipureintro; rfl
  iright; iexact Hc2

/-- B9-VAL's nom row: the share moved to the unfolding. -/
theorem valR_nom [IslandsIdxHead GF (LCode Loc K B) interpI]
    {S : Mem.St GF} {b : B} {kc : K} {ats : List CAtom}
    {σs : List (Share CAtom K B)} {ℓ : Loc} {n m : Nat}
    (hz : NomAlt.allZero (Leaf.unfoldEx b kc ats σs) = true)
    (hT : ∀ a ∈ Leaf.unfold b kc ats σs, ∀ τ ∈ a.2, τ.Dup)
    (hm : ∀ v, Mem.reads S ℓ v → MemSub.vsize (GF := GF) v < m) (ih : ∀ m' < m, ValIHR (K := K) S u n m') :
    liftI (Mem.state S) ∗ copyLiveN (.nom b kc ats σs) ∗ aliveD u ∗ RawI.shrD (GF := GF) (.nom b kc ats σs) u ℓ ∗
      IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ⊢@{T} valGR S (.nom b kc ats σs) ℓ n := by
  have hle : emp ⊢@{T} lerF (((.nom b kc ats σs : Share CAtom K B), ℓ) : LCode Loc K B)
      (.variant b (Leaf.unfold b kc ats σs), ℓ) := by
    unfold lerF
    exact (now_intro (ν := fun w => Islands2.Codes.ler w (((.nom b kc ats σs : Share CAtom K B), ℓ) : LCode Loc K B)
      (.variant b (Leaf.unfold b kc ats σs), ℓ)) fun _ => ⟨rfl, leR_of_le (nom_le_unfold hz)⟩).trans
      (fact_of_stable fun _ _ hv h => ⟨h.1, leR_mono h.2 hv⟩)
  have hV := valR_variant (u := u) (S := S) (b := b) (alts := Leaf.unfold b kc ats σs) (ℓ := ℓ) (n := n) hT hm ih
  unfold valGR at hV ⊢
  iintro ⟨Hs, #HL, #Hu, #HS, HR⟩
  ihave #Hle := hle $$ []
  · iempintro
  ihave #HS' := (shrD_leR (GF := GF) (σ := .nom b kc ats σs) (τ := .variant b (Leaf.unfold b kc ats σs)) (u := u)
    (ℓ := ℓ)) $$ [Hle HS]
  · iframe Hle HS
  ihave #HL' := (copyLive_mono (GF := GF) (Loc := Loc) (σ := .nom b kc ats σs)
    (τ := .variant b (Leaf.unfold b kc ats σs)) fun _ h => by cases h with | variant h1 h2 h3 => exact .nom h1 h2 h3)
    $$ HL
  imod hV $$ [Hs HR] with ⟨%v, %hr, Hs, HV, HR⟩
  · iframe Hs HR; iframe HL' Hu HS'
  imodintro
  iexists v
  isplit; ipureintro; exact hr
  iframe Hs HR
  iapply (ownVI_le (GF := GF) (Loc := Loc) (K := K) (B := B) (τ := .variant b (Leaf.unfold b kc ats σs)))
  isplitl [HV]; iexact HV
  iapply (leS_of_all (GF := GF) (Loc := Loc) (K := K) (B := B) fun _ => unfold_leHf_nom hz); iempintro

/-- B9-VAL's show row: the look continues at the content. -/
theorem valR_show {S : Mem.St GF} {a : CAtom} {σ' : Share CAtom K B} {ℓ : Loc} {n : Nat}
    (ih : liftI (Mem.state S) ∗ copyLiveN σ' ∗ aliveD u ∗ RawI.shrD (GF := GF) σ' u ℓ ∗
      IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ⊢@{T} valGR S σ' ℓ n) :
    liftI (Mem.state S) ∗ copyLiveN (.life .show a σ') ∗ aliveD u ∗ RawI.shrD (GF := GF) (.life .show a σ') u ℓ ∗
      IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ⊢@{T} valGR S (.life .show a σ') ℓ n := by
  unfold valGR at ih ⊢
  iintro ⟨Hs, #HL, #Hu, #HS, HR⟩
  ihave #HS' := (shrD_showR (GF := GF) (σ := σ') (u := u) (ℓ := ℓ) (m := a)) $$ HS
  ihave #HL' := (copyLive_mono (GF := GF) (Loc := Loc) (σ := .life .show a σ') (τ := σ') fun _ h => .show h) $$ HL
  imod ih $$ [Hs HR] with ⟨%v, %hr, Hs, HV, HR⟩
  · iframe Hs HR; iframe HL' Hu HS'
  imodintro
  iexists v
  isplit; ipureintro; exact hr
  iframe Hs HR
  iapply (ownVI_le (GF := GF) (Loc := Loc) (K := K) (B := B) (τ := σ'))
  isplitl [HV]; iexact HV
  iapply (leS_of_all (GF := GF) (Loc := Loc) (K := K) (B := B) fun v => leHf_show_of_le (leHf_refl v σ')); iempintro

/-- B9-VAL by strong induction on the size of the value read, then on the copyable bound. -/
theorem valR_core [IslandsIdxHead GF (LCode Loc K B) interpI]
    (S : Mem.St GF) (u : Finset Atom) (n : Nat) :
    ∀ m, ValIHR (K := K) S u n m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro σc ℓ hT hm
  revert ℓ
  refine Share.Dup.show_rec (P := fun σc => ∀ ℓ, (∀ v, Mem.reads S ℓ v → MemSub.vsize (GF := GF) v < m) →
    liftI (Mem.state S) ∗ copyLiveN σc ∗ aliveD u ∗ RawI.shrD (GF := GF) σc u ℓ ∗
      IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ⊢@{T} valGR S σc ℓ n)
    (fun σc hT hs ℓ hm => ?_) (fun _ _ _ ihs ℓ hm => valR_show (ihs ℓ hm)) σc hT
  cases hs with
  | val k => exact (sep_mono_right sep_elim_right).trans (valR_leaf hT (.inl ⟨k, rfl⟩))
  | fn n' ats b => exact (sep_mono_right sep_elim_right).trans (valR_leaf hT (.inr ⟨n', ats, b, rfl⟩))
  | tuple hs => exact valR_tuple hs hm ih
  | variant hs => exact valR_variant hs hm ih
  | rd hk => exact valR_ref hk
  | nom hz hs => exact valR_nom hz hs hm ih

/-- The twin of `zS_val` (`SeenZValLoc:472`): the value of a place seen through a share. -/
theorem zSR_valR [IslandsIdxHead GF (LCode Loc K B) interpI]
    {Bk : T} {σ σc : Share CAtom K B} {ℓ : Loc} {S : Mem.St GF} (hc : σc.Dup) :
    liftI (Mem.state S) ∗ lerF ((σ, ℓ) : LCode Loc K B) (σc, ℓ) ∗ copyLiveN σc ∗ zSR Bk u σ ℓ ⊢@{T}
      upd (interp := interpI) iprop(∃ v, ⌜Mem.reads S ℓ v⌝ ∧ (liftI (Mem.state S) ∗ ownVI σc v ∗ zSR Bk u σ ℓ)) := by
  obtain ⟨m, hm⟩ : ∃ m, ∀ v, Mem.reads S ℓ v → MemSub.vsize (GF := GF) v < m := by
    by_cases h : ∃ v, Mem.reads S ℓ v
    · obtain ⟨v, hv⟩ := h
      exact ⟨MemSub.vsize (GF := GF) v + 1, fun v' h' => by rw [Mem.reads_det h' hv]; omega⟩
    · exact ⟨0, fun v h' => (h ⟨v, h'⟩).elim⟩
  unfold zSR
  iintro ⟨Hs, #Hle, #HL, HZ⟩
  imod HZ with ⟨#Hu, #HS, ⟨%n, HR⟩, HW⟩
  ihave #HS' := (shrD_leR (GF := GF) (σ := σ) (τ := σc) (u := u) (ℓ := ℓ)) $$ [Hle HS]
  · iframe Hle HS
  have hV := valR_core S u n m σc ℓ hc hm
  unfold valGR at hV
  imod hV $$ [Hs HR] with ⟨%v, %hr, Hs, HV, HR⟩
  · iframe Hs HR; iframe HL Hu HS'
  imodintro
  iexists v
  isplit; ipureintro; exact hr
  iframe Hs HV
  imodintro
  iframe Hu HS HW
  iexists n; iexact HR

end Val

end BorrowCheck.BL.ResCore
