module

public import BorrowCheck.BL.Sem.SeenIRValLoc

@[expose] public noncomputable section

/-! L4, located: the twin of `SeenI`'s `seen_val` over the new reader: the owner half restated from
    `SeenZAllValLoc` (`ownRR_open` for `ownR_openU`, `RdN` for `RdI`), the share half by `zSR_valR`. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)]
  [IslandsExTok GF] [IslandsTokBind GF (LCode Loc K B)] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]
  [IslandsEx GF (LCode Loc K B) interpI]
  [SeatReads GF (LCode Loc K B) Loc interpI] [IslandsIdxTok GF (LCode Loc K B) interpI]
  [IslandsIdx GF (LCode Loc K B) interpI] [IslandsFin GF (LCode Loc K B) interpI] [IslandsIdxW GF (LCode Loc K B) interpI]
  [RdrSwitch GF Loc Val K B interpI] [MemSub GF Loc Val B]

local notation "T" => tProp GF (LCode Loc K B)
local notation "RdNx" => RdN (GF := GF) (Loc := Loc) (K := K) (B := B)

attribute [local instance] IslandsIdxTok.fzN_persistent IslandsIdxTok.root_persistent IslandsG.fin_persistent

instance rawI_read_persistentR {ρ : Share CAtom K B} {b : CAtom} {L : Layout B} {x : Loc} :
    Persistent (rawI (GF := GF) (.life (.read ρ) b (.none L)) x) := by
  rw [rawI_read, RdrSwitch.hC (GF := GF) (Val := Val) (interp := interpI)]; infer_instance

instance rawI_read_affineR {ρ : Share CAtom K B} {b : CAtom} {L : Layout B} {x : Loc} :
    Affine (rawI (GF := GF) (.life (.read ρ) b (.none L)) x) := by
  rw [rawI_read, RdrSwitch.hC (GF := GF) (Val := Val) (interp := interpI)]; infer_instance

theorem ownRR_openU {Bk : T} {σ : Share CAtom K B} {ℓ : Loc} : ownRR Bk σ ℓ ⊢@{T} upd (interp := interpI)
    iprop((∃ a, zSR Bk {a} σ ℓ) ∨
      (∃ (w : World) (σ₀ r : Share CAtom K B) (g : Option ℚ) (Zs : SLog Loc K B) (Ds : List Atom),
        ⌜ResCore.StopZ w r ∧ w ⊩ r ≤ʳ σ ∧ Res (finOf Zs) (· ∈ Ds) (σ₀, ℓ) r ∧ NoClaimTop σ₀ r ∧ ∀ m ∈ Ds, m ∈ w.dead⌝ ∧
        (now (· = w) ∗ evLog Zs Ds ∗ RdNx ∗ rawO g σ₀ ℓ ∗ (RdNx ∗ ownO g r ℓ -∗ upd (interp := interpI) Bk))) ∨
      (∃ w : World, ⌜σ.hollow (Worlds.dead w) = true⌝ ∧ (now (· = w) ∗ True))) := by
  have h := ownRR_open (GF := GF) (Val := Val) (Bk := Bk) (σ := σ) (ℓ := ℓ); unfold OpenOR at h; exact h

/-- The goal of a copy in owner mode: a value read at `ℓ`, a fresh value at `σc`, the token and the place back. -/
def ovalGR (S : Mem.St GF) (σc τ : Share CAtom K B) (ℓ : Loc) : T :=
  upd iprop(∃ v, ⌜Mem.reads S ℓ v⌝ ∧ (liftI (Mem.state S) ∗ ownVI σc v ∗ RdNx ∗ ownI τ ℓ))

/-- The goal of a copy at a stopping node the owner holds under the guard `g`. -/
def ovalOR (S : Mem.St GF) (σc : Share CAtom K B) (g : Option ℚ) (τ : Share CAtom K B) (ℓ : Loc) : T :=
  upd iprop(∃ v, ⌜Mem.reads S ℓ v⌝ ∧ (liftI (Mem.state S) ∗ ownVI σc v ∗ RdNx ∗ ownO g τ ℓ))

/-- The copy of an owned place whose values are smaller than `m`. -/
def OValIHR (S : Mem.St GF) (m : Nat) : Prop :=
  ∀ (σc σ : Share CAtom K B) (Bk : T) (ℓ : Loc), σc.Dup → (∀ v, Mem.reads S ℓ v → MemSub.vsize (GF := GF) v < m) →
    liftI (Mem.state S) ∗ lerF ((σ, ℓ) : LCode Loc K B) (σc, ℓ) ∗ copyLiveN σc ∗ ownRR Bk σ ℓ ⊢@{T}
      upd iprop(∃ v, ⌜Mem.reads S ℓ v⌝ ∧ (liftI (Mem.state S) ∗ ownVI σc v ∗ seenR Bk σ ℓ))

theorem lerF_reflR {ρ : Share CAtom K B} {x : Loc} : emp ⊢@{T} lerF ((ρ, x) : LCode Loc K B) (ρ, x) :=
  lerF_allR fun w => leR_refl w ρ

theorem oval_unR {S : Mem.St GF} {m : Nat} (IH : OValIHR (K := K) S m) {σc ρ : Share CAtom K B} {x : Loc}
    (hT : σc.Dup) (hn : ∀ v, Mem.reads S x v → MemSub.vsize (GF := GF) v < m) :
    liftI (Mem.state S) ∗ copyLiveN σc ∗ lerF ((ρ, x) : LCode Loc K B) (σc, x) ∗ RdNx ∗ ownI ρ x ⊢@{T}
      ovalGR S σc ρ x := by
  have h := IH σc ρ iprop(RdNx ∗ ownI ρ x) x hT hn
  unfold ovalGR
  iintro ⟨Hs, #HL, #Hb, HR, HO⟩
  ihave HO := (ownRR_mk (GF := GF) (Bk := iprop(RdNx ∗ ownI ρ x)) (σ := ρ) (ℓ := x) (ρ := ρ) (g := none)) $$ [HR HO]
  · isplitl []
    · iapply (lerF_reflR (GF := GF) (ρ := ρ) (x := x)); iempintro
    isplitl [HR]; iexact HR
    rw [ownO_none]
    isplitl [HO]; iexact HO
    iintro HO; imodintro; iexact HO
  imod h $$ [Hs HO] with ⟨%v, %hr, Hs, HV, HZ⟩
  · isplitl [Hs]; iexact Hs; isplitl []; iexact Hb; isplitl []; iexact HL; iexact HO
  imod (seen_endR (GF := GF) (Bk := iprop(RdNx ∗ ownI ρ x)) (σ := ρ) (ℓ := x)) $$ HZ with ⟨HR, HO⟩
  imodintro
  iexists v
  isplit; ipureintro; exact hr
  iframe Hs HV HR HO

theorem ownsI_tupleOR {g : Option ℚ} {σs : List (Share CAtom K B)} {τ : Share CAtom K B} {ℓ : Loc} :
    leF ((.tuple σs, ℓ) : LCode Loc K B) (τ, ℓ) ∗ liftI (Mem.node ℓ σs.length) ∗ ownsI σs (Mem.field GF ℓ) ⊢@{T}
      ownO g τ ℓ := by
  iintro ⟨#Hle, Hn, HO⟩
  iapply (ownO_sub (GF := GF) (g := g) (τ := .tuple σs) (τ' := τ) (ℓ := ℓ)); isplitl []; iexact Hle
  icases HO with ⟨%σs', Ht, HR⟩
  ihave ⟨%hl, Ht⟩ := bigSepL2_len $$ Ht
  iapply (ownO_cellS (GF := GF) (g := g) (σ := .tuple σs') (τ := .tuple σs) (ℓ := ℓ) (.tuple _))
  isplitl [Ht]
  · iapply (satF_tuple (GF := GF) (σs := σs') (τs := σs) (ℓ := ℓ)); iexact Ht
  · iapply (rawI_tuple_intro (GF := GF) (σs := σs') (ℓ := ℓ) hl); iframe Hn HR

theorem con_ownsOR {g : Option ℚ} {b : B} {alts : List (Nat × List (Share CAtom K B))} {n : Nat}
    {τs : List (Share CAtom K B)} {τ : Share CAtom K B} {ℓ : Loc} (hm : (n, τs) ∈ alts) :
    leF ((.variant b alts, ℓ) : LCode Loc K B) (τ, ℓ) ∗ liftI (Mem.cnode ℓ b n τs.length) ∗
      ownsI τs (Mem.cfield GF ℓ n) ⊢@{T} ownO g τ ℓ := by
  iintro ⟨#Hle, Hn, HO⟩
  iapply (ownO_sub (GF := GF) (g := g) (τ := .variant b alts) (τ' := τ) (ℓ := ℓ)); isplitl []; iexact Hle
  icases HO with ⟨%σs, Ht, HF⟩
  ihave ⟨%hl, Ht⟩ := bigSepL2_len $$ Ht
  iapply (ownO_cellS (GF := GF) (g := g) (σ := .variant b [(n, σs)]) (τ := .variant b alts) (ℓ := ℓ) (.variant _ _ _))
  isplitl [Ht]
  · iapply (satF_con (GF := GF) (b := b) (ℓ := ℓ) hm); iexact Ht
  · iapply (rawI_con_intro (GF := GF) (σs := σs) (ℓ := ℓ) (b := b) (n := n)); rw [hl]; isplitl [Hn]; iexact Hn; iexact HF

theorem ownsI_of_unfR {σs ρs : List (Share CAtom K B)} {f : Nat → Loc} {Zs : SLog Loc K B} {Ds : List Atom}
    (hl : ρs.length = σs.length)
    (hs : ∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length),
      Islands2.Codes.unf (W := World) (finOf Zs) (· ∈ Ds) ((σs[i], f i) : LCode Loc K B) (ρs[i], f i)) :
    evLog (GF := GF) Zs Ds ∗ rawsI σs f 0 ⊢@{T} ownsI ρs f := by
  unfold ownsI
  iintro ⟨#HE, HR⟩
  iexists σs
  isplitl []
  · iapply (satFs_of_unf (GF := GF) (τs := ρs) hl hs)
    isplitl []; iexact HE
    iapply ((leF_tuple_fields (GF := GF) (σs := ρs) (τs := ρs) (ℓ := f 0) f).1)
    iapply (leF_refl (GF := GF) (c := ((Share.tuple ρs, f 0) : LCode Loc K B))); iempintro
  · iexact HR

/-- The fields of an owned node, one after the other. -/
theorem ovals_goR {S : Mem.St GF} {m : Nat} (IH : OValIHR (K := K) S m) {X : T} [Persistent X] [Affine X]
    (ρsA : List (Share CAtom K B)) (f : Nat → Loc) :
    ∀ (τs : List (Share CAtom K B)) (vs : List Val) (k : Nat),
    τs.length = vs.length → (∀ τ ∈ τs, τ.Dup) →
    (∀ j (hj : j < vs.length), Mem.reads S (f (k + j)) vs[j]) → (∀ v ∈ vs, MemSub.vsize (GF := GF) v < m) →
    (∀ j τ, τs[j]? = some τ → ∃ ρ, ρsA[k + j]? = some ρ ∧
      (X ⊢@{T} copyLiveN τ ∗ lerF ((ρ, f (k + j)) : LCode Loc K B) (τ, f (k + j)))) →
    liftI (Mem.state S) ∗ X ∗ RdNx ∗ ownsI ρsA f ⊢@{T}
      upd iprop(liftI (Mem.state S) ∗ ownVsI τs vs ∗ RdNx ∗ ownsI ρsA f)
  | [], [], _, _, _, _, _, _ => by
    iintro ⟨Hs, -, HR, HO⟩
    imodintro
    iframe Hs HR HO
    iexists []
    isplitl []
    · iapply (leS_refl (GF := GF) (Loc := Loc) (K := K) (B := B)); iempintro
    · iapply (valsI_nil (GF := GF) (Loc := Loc) (K := K) (B := B)); iempintro
  | τ :: τs, v :: vs, k, hl, hc, hr, hv, hX => by
    obtain ⟨ρ, hρ, hXρ⟩ := hX 0 τ rfl
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hρ
    have hr0 : Mem.reads S (f (k + 0)) v := hr 0 (by simp)
    iintro ⟨Hs, #HX, HR, HO⟩
    ihave ⟨#HL, #Hb⟩ := hXρ $$ HX
    ihave ⟨HF, HB⟩ := (focus_field (GF := GF) (τs := ρsA) (f := f) (i := k + 0) hk) $$ HO
    have hIH := oval_unR IH (σc := τ) (ρ := ρsA[k + 0]) (x := f (k + 0)) (hc τ List.mem_cons_self)
      (fun v' h' => by rw [Mem.reads_det h' hr0]; exact hv v List.mem_cons_self)
    unfold ovalGR at hIH
    imod hIH $$ [Hs HR HF] with ⟨%v', %hr', Hs, HV, HR, HF⟩
    · iframe Hs HL Hb HR HF
    obtain rfl : v' = v := Mem.reads_det hr' hr0
    ihave HO := HB $$ %(ρsA[k + 0]) HF
    rw [List.set_getElem_self] at *
    imod (ovals_goR IH ρsA f τs vs (k + 1) (by simpa using hl) (fun τ' h => hc τ' (List.mem_cons_of_mem _ h))
      (fun j hj => by rw [show k + 1 + j = k + (j + 1) by omega]; exact hr (j + 1) (by simp; omega))
      (fun v'' h => hv v'' (List.mem_cons_of_mem _ h))
      (fun j τ' h => by rw [show k + 1 + j = k + (j + 1) by omega]; exact hX (j + 1) τ' (by simpa using h)))
      $$ [Hs HX HR HO] with ⟨Hs, HVs, HR, HO⟩
    · iframe Hs HX HR HO
    imodintro
    iframe Hs HR HO
    iapply (ownVsI_of_cons (GF := GF) (Loc := Loc) (K := K) (B := B)); iframe HV HVs
  | [], _ :: _, _, hl, _, _, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _, _, _ => by simp at hl

/-- A value, a cell or a function owned at the focus. -/
theorem oval_leafR {S : Mem.St GF} {σc τ : Share CAtom K B} {ℓ : Loc} {g : Option ℚ} (hT : σc.Dup)
    (hc : (∃ k, σc = .val k) ∨ ∃ n ats b, σc = .fn n ats b) (w : World) (σ₀ : Share CAtom K B)
    (hst : ResCore.StopZ w σ₀) (hb : w ⊩ σ₀ ≤ʳ σc) :
    liftI (Mem.state S) ∗ copyLiveN σc ∗ RdNx ∗ now (· = w) ∗ leF (σ₀, ℓ) (τ, ℓ) ∗ rawI σ₀ ℓ ⊢@{T}
      ovalOR S σc g τ ℓ := by
  unfold ovalOR
  have hσ₀ := shape_leaf hc hst hb
  iintro ⟨Hs, -, HR, #Hw, #Hle, HX⟩
  rcases hσ₀ with ⟨k, rfl⟩ | ⟨L, rfl⟩ | ⟨k, ats, b, rfl⟩
  · ihave #Hl := (leS_atR (GF := GF) (Loc := Loc) (leR_leaf_copy (.inl ⟨k, rfl⟩) hT hb)) $$ Hw
    ihave ⟨HA, HQ⟩ := (rawI_leaf_exp (GF := GF) (σ := .val k) (ℓ := ℓ) (by rw [rawI])) $$ HX
    ihave ⟨%v, Hp, Hi⟩ := (leafI_split (GF := GF) (Loc := Loc) (K := K) (B := B)) $$ HA
    have := LeafI.interp_persistent (GF := GF) (Loc := Loc) (K := K) (B := B) k v
    icases Hi with #Hi
    ihave ⟨%hr, Hs, Hp⟩ := obs_and (K := K) (B := B) (obs_pt (K := K) (B := B) (ℓ := ℓ) (S := S) (v := v)) $$ [Hs Hp]
    · iframe Hs Hp
    ihave HQ := HQ $$ [Hp]
    · ihave H := putW (GF := GF) (.val k) ℓ v $$ [Hp]
      · iframe Hp; rw [valI]; iexact Hi
      rw [rawI]; iexact H
    imodintro
    iexists v
    isplit; ipureintro; exact hr
    iframe Hs HR
    isplitl []
    · iapply (ownVI_intro (GF := GF) (Loc := Loc) (K := K) (B := B)); isplitl []; iexact Hl
      rw [valI]; iexact Hi
    · iapply (ownO_cell (GF := GF) (g := g) (σ := .val k) (τ := τ) (ℓ := ℓ) (.val k)); iframe Hle HQ
  · ihave #Hl := (leS_atR (GF := GF) (Loc := Loc) (leR_leaf_copy (.inr ⟨L, rfl⟩) hT hb)) $$ Hw
    ihave ⟨HA, HQ⟩ := (rawI_leaf_exp (GF := GF) (σ := (.empty L : Share CAtom K B)) (A := Mem.cell ℓ L) (ℓ := ℓ) (by rw [rawI])) $$ HX
    ihave ⟨%v, Hp, #Hi⟩ := (cell_split (GF := GF) (Loc := Loc) (K := K) (B := B)) $$ HA
    ihave ⟨%hr, Hs, Hp⟩ := obs_and (K := K) (B := B) (obs_pt (K := K) (B := B) (ℓ := ℓ) (S := S) (v := v)) $$ [Hs Hp]
    · iframe Hs Hp
    ihave HQ := HQ $$ [Hp]
    · ihave H := putW (GF := GF) (K := K) (.empty L) ℓ v $$ [Hp]
      · iframe Hp; rw [valI]; iexact Hi
      rw [rawI]; iexact H
    imodintro
    iexists v
    isplit; ipureintro; exact hr
    iframe Hs HR
    isplitl []
    · iapply (ownVI_intro (GF := GF) (Loc := Loc) (K := K) (B := B)); isplitl []; iexact Hl
      rw [valI]; iexact Hi
    · iapply (ownO_cell (GF := GF) (g := g) (σ := (.empty L : Share CAtom K B)) (τ := τ) (ℓ := ℓ) (.empty L))
      iframe Hle HQ
  · ihave #Hl := (leS_atR (GF := GF) (Loc := Loc) (leR_fn_copy hT hb)) $$ Hw
    ihave ⟨HA, HQ⟩ := (rawI_leaf_exp (GF := GF) (σ := .fn (.decl k) ats b) (ℓ := ℓ) (by rw [rawI])) $$ HX
    ihave ⟨%v, Hp, Hi⟩ := (fnCellI_split (GF := GF) (Loc := Loc) (K := K) (B := B)) $$ HA
    have := LeafI.fnInterp_persistent (GF := GF) (Loc := Loc) (K := K) (B := B) k b v
    icases Hi with #Hi
    ihave ⟨%hr, Hs, Hp⟩ := obs_and (K := K) (B := B) (obs_pt (K := K) (B := B) (ℓ := ℓ) (S := S) (v := v)) $$ [Hs Hp]
    · iframe Hs Hp
    ihave HQ := HQ $$ [Hp]
    · ihave H := putW (GF := GF) (.fn (.decl k) ats b) ℓ v $$ [Hp]
      · iframe Hp; rw [valI]; iexact Hi
      rw [rawI]; iexact H
    imodintro
    iexists v
    isplit; ipureintro; exact hr
    iframe Hs HR
    isplitl []
    · iapply (ownVI_intro (GF := GF) (Loc := Loc) (K := K) (B := B)); isplitl []; iexact Hl
      rw [valI]; iexact Hi
    · iapply (ownO_cell (GF := GF) (g := g) (σ := .fn (.decl k) ats b) (τ := τ) (ℓ := ℓ) (.fn k ats b))
      iframe Hle HQ

theorem oval_leafU {S : Mem.St GF} {σc : Share CAtom K B} {ℓ : Loc} {g : Option ℚ} (hT : σc.Dup)
    (hc : (∃ k, σc = .val k) ∨ ∃ n ats b, σc = .fn n ats b) (w : World) (σ₀ r : Share CAtom K B) (Zs : SLog Loc K B)
    (Ds : List Atom) (hst : ResCore.StopZ w r) (hb : w ⊩ r ≤ʳ σc) (hres : Res (finOf Zs) (· ∈ Ds) (σ₀, ℓ) r)
    (hnc : NoClaimTop σ₀ r) :
    liftI (Mem.state S) ∗ copyLiveN σc ∗ RdNx ∗ now (· = w) ∗ evLog Zs Ds ∗ rawI σ₀ ℓ ⊢@{T} ovalOR S σc g r ℓ := by
  have e : σ₀ = r := by
    rcases shape_leaf hc hst hb with ⟨k, rfl⟩ | ⟨L, rfl⟩ | ⟨k, ats, b, rfl⟩ <;>
      (cases hres <;> first | rfl | cases hnc _ _ rfl)
  subst e
  iintro ⟨Hs, HL, HR, #Hw, -, HX⟩
  iapply (oval_leafR (S := S) (g := g) (τ := σ₀) hT hc w σ₀ hst hb)
  iframe Hs HL HR Hw HX
  iapply (leF_refl (GF := GF) (c := ((σ₀, ℓ) : LCode Loc K B))); iempintro

/-- A tuple owned at the focus: the head read, the fields copied. -/
theorem oval_tupleR {S : Mem.St GF} {τs : List (Share CAtom K B)} {ℓ : Loc} {n : Nat}
    {g : Option ℚ} (hT : ∀ σ ∈ τs, σ.Dup)
    (hn : ∀ v, Mem.reads S ℓ v → MemSub.vsize (GF := GF) v < n) (ih : ∀ m < n, OValIHR (K := K) S m)
    (w : World) (σ₀ r : Share CAtom K B) (Zs : SLog Loc K B) (Ds : List Atom) (hst : ResCore.StopZ w r)
    (hb : w ⊩ r ≤ʳ .tuple τs) (hres : Res (finOf Zs) (· ∈ Ds) (σ₀, ℓ) r) (hnc : NoClaimTop σ₀ r) :
    liftI (Mem.state S) ∗ copyLiveN (.tuple τs) ∗ RdNx ∗ now (· = w) ∗ evLog Zs Ds ∗ rawI σ₀ ℓ ⊢@{T}
      ovalOR S (.tuple τs) g r ℓ := by
  unfold ovalOR
  obtain ⟨σs, rfl, hf⟩ := stop_tuple hst hb
  obtain ⟨σs₀, rfl, hl₀, hc₀⟩ := res_tuple_of hres hnc
  have hlen := hf.length_eq
  ihave #Hle := (leF_refl (GF := GF) (c := ((Share.tuple σs, ℓ) : LCode Loc K B))) $$ []
  · iempintro
  iintro ⟨Hs, #HL, HR, #Hw, #HE, HX⟩
  rw [rawI_tuple]
  ihave ⟨Hn, HRs⟩ := HX
  ihave Hn := (node_len (GF := GF) (Loc := Loc) (K := K) (B := B) (ℓ := ℓ) hl₀.symm) $$ Hn
  ihave HO := (ownsI_of_unfR (GF := GF) (f := Mem.field GF ℓ) hl₀ fun i h₁ h₂ => ⟨rfl, hc₀ i h₁ h₂⟩) $$ [HRs]
  · isplitl []; iexact HE; iexact HRs
  ihave ⟨%hn', Hs, Hn⟩ := obs_and (K := K) (B := B)
    (obs_node (K := K) (B := B) (ℓ := ℓ) (S := S) (n := σs.length)) $$ [Hs Hn]
  · iframe Hs Hn
  obtain ⟨vs, hvl, hrd⟩ := hn'
  have hX : ∀ j τ', τs[j]? = some τ' → ∃ ρ, σs[0 + j]? = some ρ ∧
      (iprop(copyLiveN (.tuple τs) ∗ now (· = w)) ⊢@{T}
        copyLiveN τ' ∗ lerF ((ρ, Mem.field GF ℓ (0 + j)) : LCode Loc K B) (τ', Mem.field GF ℓ (0 + j))) :=
    fun j τ' hτ => by
      obtain ⟨ρ, hρ, hle⟩ := list_forall₂_get? hf hτ
      refine ⟨ρ, by simpa using hρ, ?_⟩
      iintro ⟨#HL, #Hw⟩
      isplitl []
      · iapply (copyLive_mono (GF := GF) (Loc := Loc) (σ := .tuple τs) (τ := τ')
          fun b h => .tuple (List.mem_of_getElem? hτ) h); iexact HL
      · iapply (lerF_atZ (GF := GF) (Loc := Loc) hle); iexact Hw
  imod (ovals_goR (X := iprop(copyLiveN (.tuple τs) ∗ now (· = w))) (ih _ (hn _ hrd)) σs (Mem.field GF ℓ)
    τs vs 0 (by omega) (fun τ' h => hT τ' h)
    (fun j hj => by rw [Nat.zero_add]; exact Mem.reads_field (GF := GF) hj hrd)
    (fun v hv => MemSub.vsize_tup hv) hX) $$ [Hs HR HO] with ⟨Hs, HV, HR, HO⟩
  · iframe Hs HR HO; iframe HL Hw
  icases HV with ⟨%ρs', Hr, HVs⟩
  imodintro
  iexists Mem.tup GF vs
  isplit; ipureintro; exact hrd
  iframe Hs HR
  isplitl [Hr HVs]
  · iapply (ownVI_mk (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := .tuple ρs')); isplitl [Hr]
    · iapply (satV_tuple (GF := GF) (Loc := Loc) (K := K) (B := B)); iexact Hr
    iapply (valI_tuple_intro (GF := GF) (Loc := Loc) (K := K) (B := B) (σs := ρs') rfl); iexact HVs
  · iapply (ownsI_tupleOR (GF := GF) (g := g) (σs := σs) (τ := .tuple σs) (ℓ := ℓ)); iframe Hle Hn HO

/-- A variant owned at the focus: the tag read, the fields of the alternative copied. -/
theorem oval_variantR {S : Mem.St GF} {b : B} {alts : List (Nat × List (Share CAtom K B))}
    {ℓ : Loc} {n : Nat} {g : Option ℚ} (hT : ∀ a ∈ alts, ∀ σ ∈ a.2, σ.Dup)
    (hn : ∀ v, Mem.reads S ℓ v → MemSub.vsize (GF := GF) v < n) (ih : ∀ m < n, OValIHR (K := K) S m)
    (w : World) (σ₀ r : Share CAtom K B) (Zs : SLog Loc K B) (Ds : List Atom) (hst : ResCore.StopZ w r)
    (hb : w ⊩ r ≤ʳ .variant b alts) (hres : Res (finOf Zs) (· ∈ Ds) (σ₀, ℓ) r) (hnc : NoClaimTop σ₀ r) :
    liftI (Mem.state S) ∗ copyLiveN (.variant b alts) ∗ RdNx ∗ now (· = w) ∗ evLog Zs Ds ∗ rawI σ₀ ℓ ⊢@{T}
      ovalOR S (.variant b alts) g r ℓ := by
  unfold ovalOR
  obtain ⟨n', σs, τs, rfl, hm, hf⟩ := stop_variant hst hb
  obtain ⟨σs₀, rfl, hl₀, hc₀⟩ := res_con_of hres hnc
  ihave #Hle := (leF_refl (GF := GF) (c := ((Share.variant b [(n', σs)], ℓ) : LCode Loc K B))) $$ []
  · iempintro
  iintro ⟨Hs, #HL, HR, #Hw, #HE, HX⟩
  ihave ⟨Hn, HRs⟩ := (rawI_con_split (GF := GF) (b := b) (n := n') (σs := σs₀) (ℓ := ℓ)) $$ HX
  ihave Hn := (cnode_len (GF := GF) (Loc := Loc) (K := K) (B := B) (ℓ := ℓ) (b := b) hl₀.symm) $$ Hn
  ihave HO := (ownsI_of_unfR (GF := GF) (f := Mem.cfield GF ℓ n') hl₀ fun i h₁ h₂ => ⟨rfl, hc₀ i h₁ h₂⟩) $$ [HRs]
  · isplitl []; iexact HE; iexact HRs
  ihave ⟨%hn', Hs, Hn⟩ := obs_and (K := K) (B := B)
    (obs_cnode (K := K) (B := B) (ℓ := ℓ) (S := S) (b := b) (n := n') (m := σs.length)) $$ [Hs Hn]
  · iframe Hs Hn
  obtain ⟨v, vs, hvl, hcon, hrd⟩ := hn'
  have hX : ∀ j τ', τs[j]? = some τ' → ∃ ρ, σs[0 + j]? = some ρ ∧
      (iprop(copyLiveN (.variant b alts) ∗ now (· = w)) ⊢@{T}
        copyLiveN τ' ∗ lerF ((ρ, Mem.cfield GF ℓ n' (0 + j)) : LCode Loc K B) (τ', Mem.cfield GF ℓ n' (0 + j))) :=
    fun j τ' hτ => by
      obtain ⟨ρ, hρ, hle⟩ := list_forall₂_get? hf hτ
      refine ⟨ρ, by simpa using hρ, ?_⟩
      iintro ⟨#HL, #Hw⟩
      isplitl []
      · iapply (copyLive_mono (GF := GF) (Loc := Loc) (σ := .variant b alts) (τ := τ')
          fun _ h => .variant hm (List.mem_of_getElem? hτ) h); iexact HL
      · iapply (lerF_atZ (GF := GF) (Loc := Loc) hle); iexact Hw
  imod (ovals_goR (X := iprop(copyLiveN (.variant b alts) ∗ now (· = w))) (ih _ (hn _ hrd)) σs (Mem.cfield GF ℓ n')
    τs vs 0 (by have := hf.length_eq; omega)
    (fun τ' h => hT _ hm τ' h)
    (fun j hj => by rw [Nat.zero_add]; exact Mem.reads_cfield (GF := GF) hj hcon hrd)
    (fun v' hv => MemSub.vsize_con hcon hv) hX) $$ [Hs HR HO] with ⟨Hs, HV, HR, HO⟩
  · iframe Hs HR HO; iframe HL Hw
  icases HV with ⟨%ρs', Hr, HVs⟩
  imodintro
  iexists v
  isplit; ipureintro; exact hrd
  iframe Hs HR
  isplitl [Hr HVs]
  · iapply (ownVI_mk (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := .variant b [(n', ρs')])); isplitl [Hr]
    · iapply (satV_con (GF := GF) (Loc := Loc) (K := K) (B := B) (b := b) (n := n') (τs := τs)
        (σs := ρs') hm); iexact Hr
    iapply (valI_con_intro (GF := GF) (Loc := Loc) (K := K) (B := B) (σs := ρs') hcon); iexact HVs
  · iapply (con_ownsOR (GF := GF) (g := g) (b := b) (alts := [(n', σs)]) (n := n') (τs := σs)
      (τ := .variant b [(n', σs)]) (ℓ := ℓ) (List.mem_singleton_self _))
    iframe Hle Hn HO

theorem copy_not_hollowR {w : World} {σc : Share CAtom K B} (hT : σc.Dup) (hl : ∀ b, σc.CopyRd b → b.atom ∉ w.dead) :
    σc.hollow (Worlds.dead w) = false := by
  revert hl
  refine Share.Dup.show_rec (P := fun σc => (∀ b, σc.CopyRd b → b.atom ∉ w.dead) → σc.hollow (Worlds.dead w) = false)
    (fun σc _ hs hl => ?_) (fun _ _ _ ih hl => by simpa [Share.hollow] using ih fun b h => hl b (.show h)) σc hT
  cases hs with
  | rd hk => simp [Share.hollow, hk, dead_false (hl _ .rd)]
  | _ => simp [Share.hollow]

/-- The reader leaf stored at a reference pointee below a live stored shared reference: read in place, moved to
    its unfolding. -/
theorem own_readLeafR {V X X' : Share CAtom K B} {b : CAtom} {L : Layout B} {x : Loc} {w : World}
    {Zs : SLog Loc K B} {Ds : List Atom} (hr : X.RefPointee = true) (hres : Res (finOf Zs) (· ∈ Ds) (X, x) X')
    (hbl : b.atom ∉ w.dead) (hX : w ⊩ X' ≤ʳ .life (.read V) b (.none L)) :
    alive b.atom ∗ now (· = w) ∗ evLog Zs Ds ∗ rawI X x ⊢@{T} ∃ (ρ : Share CAtom K B) (b' : CAtom),
      lerF ((.life (.read ρ) b' (.none L), x) : LCode Loc K B) (.life (.read V) b (.none L), x) ∗
        rawI (.life (.read ρ) b' (.none L)) x ∗ ownP true X' x := by
  iintro ⟨#Ha, #Hw, #HE, HX⟩
  have hr' : X'.RefPointee = true := ResF.refPointee hres hr
  have hb : w ⊩ X'.unpin ≤ʳ .life (.read V) b (.none L) := leR_trans (leR_of_le (unpin_le X')) hX
  obtain ⟨ρ', b', he⟩ := stop_readR hbl (stop_unpin_refPointee hr') hb
  rw [he] at hb
  have hu₀ := res_unpin_ref hres hr
  have hu := hu₀
  rw [he] at hu
  obtain ⟨ρ, he₁, hρ⟩ := ResF.head_read hu (noClaimTop_ref hr)
  have hρ' : Res (finOf Zs) (· ∈ Ds) (ρ, x) ρ' := hρ.elim (fun e => e ▸ .keep) id
  have hS : rawI (GF := GF) X.unpin x ⊢@{T} rawI (.life (.read ρ) b' (.none L)) x := by rw [he₁]
  ihave HU := rawI_unpin (GF := GF) (σ := X) (ℓ := x) $$ HX
  ihave #HS := hS $$ HU
  ihave #HL := (lerF_atZ (GF := GF) (x := x) hb) $$ Hw
  ihave #HS' := (rawI_read_resR (GF := GF) (Val := Val) (U := V) (a := b) (a' := b') (L := L) hρ') $$ [HS]
  · isplitl []; iexact Ha; isplitl []; iexact HE; isplitl []; iexact HL; iexact HS
  iexists ρ', b'
  iframe HL HS'
  unfold ownP
  iexists X.unpin
  isplit; ipureintro; exact fun _ => (Share.refPointee_unpin X).symm.trans hr
  isplitl []
  · iapply (satF_mono (GF := GF) (p := ((X'.unpin, x) : LCode Loc K B)))
    isplitl []
    · iapply (RawI.satF_of_unf (GF := GF) (σ := X.unpin) (r := X'.unpin) (ℓ := x) ⟨rfl, hu₀⟩); iexact HE
    iapply (leF_unpin (GF := GF) (σ := X') (ℓ := x)); iempintro
  iexact HU

/-- A stored shared reference owned at the focus: the pointer, and the reader leaf at its target. -/
theorem oval_refR {S : Mem.St GF} {k : B} {V : Share CAtom K B} {b : CAtom} {L : Layout B} {ℓ : Loc}
    {g : Option ℚ} (hk : Leaf.isRef (K := K) k = true) (w : World) (σ₀ r : Share CAtom K B) (Zs : SLog Loc K B)
    (Ds : List Atom) (hst : ResCore.StopZ w r) (hb : w ⊩ r ≤ʳ .ptr k (.life (.read V) b (.none L)))
    (hres : Res (finOf Zs) (· ∈ Ds) (σ₀, ℓ) r) (hnc : NoClaimTop σ₀ r) :
    liftI (Mem.state S) ∗ copyLiveN (.ptr k (.life (.read V) b (.none L))) ∗ RdNx ∗ now (· = w) ∗
      evLog Zs Ds ∗ rawI σ₀ ℓ ⊢@{T} ovalOR S (.ptr k (.life (.read V) b (.none L))) g r ℓ := by
  unfold ovalOR
  iintro ⟨Hs, #HL, HR, #Hw, #HE, HX⟩
  ihave #Ha := (copyLive_alive (GF := GF) (Loc := Loc) (σ := .ptr k (.life (.read V) b (.none L))) .rd) $$ HL
  ihave %hbl := (now_at (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w) (ν := fun v : World => b.atom ∉ v.dead))
    $$ [Hw Ha]
  · isplitl []; iexact Hw; unfold alive; iexact Ha
  obtain ⟨X, rfl, hX, hlay⟩ := stop_ptr (.inr (ref_hollow hbl)) hst hb
  obtain ⟨X₁, rfl⟩ := ResF.head_ptrG hres hnc
  have hlayX : X.layout = L := by simpa [Share.layout] using hlay
  rw [rawI_ptr]
  icases HX with ⟨%ℓ', Hp, Htk, %hpin, HY⟩
  obtain ⟨X'', e, hX₁, hpX⟩ := ResF.ptr_child (ℓ' := ℓ') hpin.1 hres
  cases e
  have hlay' : X₁.layout = L := (ResF.layout hX₁).trans hlayX
  ihave ⟨%ρ, %b', #Hle', #HRd, HY⟩ := (own_readLeafR (GF := GF) (V := V) (X := X₁) (X' := X) (b := b) (L := L)
    (x := ℓ') (hpin.2 hk) hX₁ hbl hX) $$ [HY]
  · iframe Ha Hw HE HY
  ihave Hc := (ptr_lay (GF := GF) (Loc := Loc) (K := K) (B := B) (b := k) (ℓ := ℓ) (ℓ' := ℓ') hlay') $$ Hp
  ihave ⟨%v, Hp, #Hi⟩ := (ptr_split (GF := GF) (Loc := Loc) (K := K) (B := B)) $$ Hc
  ihave ⟨%hr, Hs, Hp⟩ := obs_and (K := K) (B := B) (obs_pt (K := K) (B := B) (ℓ := ℓ) (S := S) (v := v)) $$ [Hs Hp]
  · iframe Hs Hp
  ihave Hc := (ptr_joinR (GF := GF) (Loc := Loc) (K := K) (B := B) (ℓ := ℓ) (ℓ' := ℓ') (b := k) (L := L) (v := v))
    $$ [Hp]
  · iframe Hp Hi
  ihave #Hl := (leS_rd (GF := GF) (k := k) (ρ := ρ) (V := V) (b := b) (b' := b') (L := L) (x := ℓ')) $$ [Ha Hle']
  · iframe Ha Hle'
  imodintro
  iexists v
  isplit; ipureintro; exact hr
  iframe Hs HR
  isplitl []
  · iapply (ownVI_intro (GF := GF) (Loc := Loc) (K := K) (B := B)
      (σ := .ptr k (.pin (Mem.addr GF ℓ') (.life (.read ρ) b' (.none L)))))
    isplitl []
    · iapply (leS_ptr_pin_l (GF := GF) (Loc := Loc) (b := k) (x := Mem.addr GF ℓ') (τ := .life (.read ρ) b' (.none L))
        rfl)
      iexact Hl
    iapply (valI_ptr_intro (GF := GF) (Loc := Loc) (K := K) (B := B)
      (σ := .pin (Mem.addr GF ℓ') (.life (.read ρ) b' (.none L))) (v := v) (b := k) (ℓ' := ℓ') (L := L)
      (by simp [Share.layout]) rfl fun _ => rfl)
    isplitl []; iexact Hi
    isplitl []; iapply (boxTok_ref (GF := GF) (Loc := Loc) (K := K) (B := B) (ℓ' := ℓ') hk); iempintro
    rw [rawI_pin]; isplit; ipureintro; rfl
    iexact HRd
  · iapply (ptr_closeO (GF := GF) (g := g) (σ' := X) (b := k) (ℓ := ℓ) (ℓ' := ℓ')
      (fun x h => Option.some.inj (hpin.1.symm.trans (hpX.symm.trans h))))
    isplitl [Hc]
    · iapply (ptr_lay (GF := GF) (Loc := Loc) (K := K) (B := B) hlayX.symm); iexact Hc
    iframe Htk
    iapply (ownP_weaken (GF := GF) (τ := X) (ℓ := ℓ')); iexact HY

theorem seenR_val_zSR [IslandsIdxHead GF (LCode Loc K B) interpI]
    {Bk : T} {u : Finset Atom} {σ σc : Share CAtom K B} {ℓ : Loc} {S : Mem.St GF} (hc : σc.Dup) :
    liftI (Mem.state S) ∗ lerF ((σ, ℓ) : LCode Loc K B) (σc, ℓ) ∗ copyLiveN σc ∗ zSR Bk u σ ℓ ⊢@{T}
      upd iprop(∃ v, ⌜Mem.reads S ℓ v⌝ ∧ (liftI (Mem.state S) ∗ ownVI σc v ∗ seenR Bk σ ℓ)) :=
  (zSR_valR hc).trans (IslandsG.upd_mono (exists_mono fun _ => and_mono .rfl (sep_mono_right (sep_mono_right seenR_zS))))

/-- The copy of an owned place by one opening: a share through `zSR_valR`, a stopping node by its handler. -/
theorem oval_mainR [IslandsIdxHead GF (LCode Loc K B) interpI]
    {S : Mem.St GF} {σc σ : Share CAtom K B} {Bk : T} {ℓ : Loc} (hT : σc.Dup)
    (hstop : ∀ (w : World) (σ₀ r : Share CAtom K B) (g : Option ℚ) (Zs : SLog Loc K B) (Ds : List Atom),
      ResCore.StopZ w r → w ⊩ r ≤ʳ σc → Res (finOf Zs) (· ∈ Ds) (σ₀, ℓ) r → NoClaimTop σ₀ r →
      liftI (Mem.state S) ∗ copyLiveN σc ∗ RdNx ∗ now (· = w) ∗ evLog Zs Ds ∗ rawI σ₀ ℓ ⊢@{T}
        ovalOR S σc g r ℓ) :
    liftI (Mem.state S) ∗ lerF ((σ, ℓ) : LCode Loc K B) (σc, ℓ) ∗ copyLiveN σc ∗ ownRR Bk σ ℓ ⊢@{T}
      upd iprop(∃ v, ⌜Mem.reads S ℓ v⌝ ∧ (liftI (Mem.state S) ∗ ownVI σc v ∗ seenR Bk σ ℓ)) := by
  iintro ⟨Hs, #Hb, #HL, HO⟩
  imod (ownRR_openU (GF := GF) (Bk := Bk) (σ := σ) (ℓ := ℓ)) $$ HO with
    (⟨%a, HZ⟩ | ⟨%w, %σ₀, %r, %g, %Zs, %Ds, %⟨hst, hb, hres, hnc, -⟩, #Hw, #HE, HR, HX, HW⟩ | ⟨%w, %hh, #Hw, H⟩)
  · iapply (seenR_val_zSR (GF := GF) (Bk := Bk) (u := {a}) (σ := σ) (σc := σc) (ℓ := ℓ) (S := S) hT)
    iframe Hs Hb HL HZ
  · ihave %hb' := (lerF_atw (GF := GF) (w := w) (c := ((σ, ℓ) : LCode Loc K B)) (c' := (σc, ℓ))) $$ [Hw Hb]
    · iframe Hw Hb
    ihave HX := (rawO_rawI (GF := GF) (g := g) (σ := σ₀) (ℓ := ℓ)) $$ HX
    have h := hstop w σ₀ r g Zs Ds hst (leR_trans hb hb'.2) hres hnc
    unfold ovalOR at h
    imod h $$ [Hs HR HX] with ⟨%v, %hr, Hs, HV, HR, HO⟩
    · isplitl [Hs]; iexact Hs; isplitl []; iexact HL; isplitl [HR]; iexact HR; isplitl []; iexact Hw
      isplitl []; iexact HE
      iexact HX
    ihave #Hlr := (lerF_atZ (GF := GF) (σ := r) (τ := σ) (x := ℓ) hb) $$ Hw
    imodintro
    iexists v
    isplit; ipureintro; exact hr
    iframe Hs HV
    iapply (seenR_ownR (GF := GF) (Bk := Bk) (σ := σ) (ℓ := ℓ))
    iapply (ownRR_mk (GF := GF) (ρ := r) (g := g))
    iframe Hlr HR HO HW
  · ihave %hb' := (lerF_atw (GF := GF) (w := w) (c := ((σ, ℓ) : LCode Loc K B)) (c' := (σc, ℓ))) $$ [Hw Hb]
    · iframe Hw Hb
    ihave %hl := (now_at (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w)
      (ν := fun v : World => ∀ b, σc.CopyRd b → b.atom ∉ v.dead)) $$ [Hw HL]
    · isplitl []; iexact Hw; unfold copyLiveN; iexact HL
    exfalso
    have h1 := hollow_of_leR hb'.2 hh
    rw [copy_not_hollowR hT hl] at h1
    cases h1

/-- A lender's `show` in the bound, owner mode: the copy at its content, the value read one at the lender. -/
theorem oval_showR {S : Mem.St GF} {a : CAtom} {σ' σ : Share CAtom K B} {Bk : T} {ℓ : Loc}
    (ih : liftI (Mem.state S) ∗ lerF ((σ, ℓ) : LCode Loc K B) (σ', ℓ) ∗ copyLiveN σ' ∗ ownRR Bk σ ℓ ⊢@{T}
      upd iprop(∃ v, ⌜Mem.reads S ℓ v⌝ ∧ (liftI (Mem.state S) ∗ ownVI σ' v ∗ seenR Bk σ ℓ))) :
    liftI (Mem.state S) ∗ lerF ((σ, ℓ) : LCode Loc K B) (.life .show a σ', ℓ) ∗ copyLiveN (.life .show a σ') ∗
      ownRR Bk σ ℓ ⊢@{T}
      upd iprop(∃ v, ⌜Mem.reads S ℓ v⌝ ∧ (liftI (Mem.state S) ∗ ownVI (.life .show a σ') v ∗ seenR Bk σ ℓ)) := by
  iintro ⟨Hs, #Hb, #HL, HO⟩
  ihave #Hle := (lerF_allR (GF := GF) (σ := .life .show a σ') (τ := σ') (x := ℓ) fun _ => show_leR) $$ []
  · iempintro
  ihave #Hb' := (lerF_trans (GF := GF) (c := ((σ, ℓ) : LCode Loc K B)) (c' := (.life .show a σ', ℓ))
    (c'' := (σ', ℓ))) $$ [Hb Hle]
  · iframe Hb Hle
  ihave #HL' := (copyLive_mono (GF := GF) (Loc := Loc) (σ := .life .show a σ') (τ := σ') fun _ h => .show h) $$ HL
  imod ih $$ [Hs HO] with ⟨%v, %hr, Hs, HV, HZ⟩
  · iframe Hs HL' Hb' HO
  imodintro
  iexists v
  isplit; ipureintro; exact hr
  iframe Hs HZ
  iapply (ownVI_le (GF := GF) (Loc := Loc) (K := K) (B := B) (τ := σ'))
  isplitl [HV]; iexact HV
  iapply (leS_of_all (GF := GF) (Loc := Loc) (K := K) (B := B) fun v => leHf_show_of_le (leHf_refl v σ')); iempintro

theorem oval_coreR [IslandsIdxHead GF (LCode Loc K B) interpI]
    (S : Mem.St GF) : ∀ n, OValIHR (K := K) S n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro σc σ Bk ℓ hT hn
  revert σ Bk ℓ
  refine Share.Dup.show_rec (P := fun σc => ∀ (σ : Share CAtom K B) (Bk : T) (ℓ : Loc),
    (∀ v, Mem.reads S ℓ v → MemSub.vsize (GF := GF) v < n) →
    liftI (Mem.state S) ∗ lerF ((σ, ℓ) : LCode Loc K B) (σc, ℓ) ∗ copyLiveN σc ∗ ownRR Bk σ ℓ ⊢@{T}
      upd iprop(∃ v, ⌜Mem.reads S ℓ v⌝ ∧ (liftI (Mem.state S) ∗ ownVI σc v ∗ seenR Bk σ ℓ)))
    (fun σc hT hs σ Bk ℓ hn => ?_) (fun _ _ _ ihs σ Bk ℓ hn => oval_showR (ihs σ Bk ℓ hn)) σc hT
  cases hs with
  | val k => exact oval_mainR hT fun w σ₀ r g Zs Ds => oval_leafU (g := g) hT (.inl ⟨k, rfl⟩) w σ₀ r Zs Ds
  | fn n' ats b =>
    exact oval_mainR hT fun w σ₀ r g Zs Ds => oval_leafU (g := g) hT (.inr ⟨n', ats, b, rfl⟩) w σ₀ r Zs Ds
  | tuple hs => exact oval_mainR hT fun w σ₀ r g Zs Ds => oval_tupleR (g := g) hs hn ih w σ₀ r Zs Ds
  | variant hs => exact oval_mainR hT fun w σ₀ r g Zs Ds => oval_variantR (g := g) hs hn ih w σ₀ r Zs Ds
  | rd hk => exact oval_mainR hT fun w σ₀ r g Zs Ds => oval_refR (g := g) hk w σ₀ r Zs Ds
  | @nom b kc ats σs hz hs =>
    have hT' : (Share.variant b (Leaf.unfold b kc ats σs)).Dup := Share.Dup.variant hs
    have hV := oval_mainR (σ := σ) (Bk := Bk) (ℓ := ℓ) hT' fun w σ₀ r g Zs Ds =>
      oval_variantR (g := g) hs hn ih w σ₀ r Zs Ds
    iintro ⟨Hs, #Hb, #HL, HO⟩
    ihave #Hle := (lerF_allR (GF := GF) (σ := .nom b kc ats σs) (τ := .variant b (Leaf.unfold b kc ats σs)) (x := ℓ)
      fun _ => nom_leR_unfold hz) $$ []
    · iempintro
    ihave #Hb' := (lerF_trans (GF := GF) (c := ((σ, ℓ) : LCode Loc K B)) (c' := (.nom b kc ats σs, ℓ))
      (c'' := (.variant b (Leaf.unfold b kc ats σs), ℓ))) $$ [Hb Hle]
    · iframe Hb Hle
    ihave #HL' := (copyLive_mono (GF := GF) (Loc := Loc) (σ := .nom b kc ats σs)
      (τ := .variant b (Leaf.unfold b kc ats σs)) fun _ h => by cases h with | variant h1 h2 h3 => exact .nom h1 h2 h3)
      $$ HL
    imod hV $$ [Hs HO] with ⟨%v, %hr, Hs, HV, HZ⟩
    · iframe Hs HL' Hb' HO
    imodintro
    iexists v
    isplit; ipureintro; exact hr
    iframe Hs HZ
    iapply (ownVI_le (GF := GF) (Loc := Loc) (K := K) (B := B) (τ := .variant b (Leaf.unfold b kc ats σs)))
    isplitl [HV]; iexact HV
    iapply (leS_of_all (GF := GF) (Loc := Loc) (K := K) (B := B) fun _ => unfold_leHf_nom hz); iempintro

/-- THE VALUE OF A PLACE SEEN (BC's `Op-Copy`) at the reader's order, in both modes: an observation of the program
    state at the place, a FRESH value at `σc`, the place still seen. -/
theorem seen_valR [IslandsIdxHead GF (LCode Loc K B) interpI]
    {Bk : T} {σ σc : Share CAtom K B} {ℓ : Loc} {S : Mem.St GF} (hc : σc.Dup) :
    liftI (Mem.state S) ∗ lerF ((σ, ℓ) : LCode Loc K B) (σc, ℓ) ∗ copyLiveN σc ∗ seenR Bk σ ℓ ⊢@{T}
      upd iprop(∃ v, ⌜Mem.reads S ℓ v⌝ ∧ (liftI (Mem.state S) ∗ ownVI σc v ∗ seenR Bk σ ℓ)) := by
  obtain ⟨n, hn⟩ : ∃ n, ∀ v, Mem.reads S ℓ v → MemSub.vsize (GF := GF) v < n := by
    by_cases h : ∃ v, Mem.reads S ℓ v
    · obtain ⟨v, hv⟩ := h
      exact ⟨MemSub.vsize (GF := GF) v + 1, fun v' h' => by rw [Mem.reads_det h' hv]; omega⟩
    · exact ⟨0, fun v h' => (h ⟨v, h'⟩).elim⟩
  refine sep_assoc.2.trans (sep_assoc.2.trans (seenR_elim ?_ fun u => ?_))
  · exact sep_assoc.1.trans (sep_assoc.1.trans (oval_coreR (K := K) S n σc σ Bk ℓ hc hn))
  · exact sep_assoc.1.trans (sep_assoc.1.trans (seenR_val_zSR hc))

end BorrowCheck.BL.ResCore
