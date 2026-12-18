module

public import BorrowCheck.BL.Sem.SeenIROwnLoc

@[expose] public noncomputable section

/-! L4, located: the crossing laws of `SeenIR` (twins of `SeenI`'s `seen_edit_x`, `seen_shr_x`, `seen_ref`). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]

local notation "T" => tProp GF (LCode Loc K B)

section Pure

/-- `SeenZAccLoc:55`. -/
theorem stop_unpin_refPointee {w : World} {σ : Share CAtom K B} (h : σ.RefPointee = true) : StopZ w σ.unpin := by
  rcases Share.refPointee_unpin_cases σ h with ⟨_, _, _, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, e⟩ <;> rw [e] <;>
    simp [StopZ, Share.hollow]

theorem res_unpin_ref {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop} {X X' : Share CAtom K B}
    {ℓ : Loc} (h : Res L D (X, ℓ) X') (hp : X.RefPointee = true) : Res L D (X.unpin, ℓ) X'.unpin :=
  ResF.unpin (d := fun _ => true) (fun _ _ => rfl) h (by
    dsimp only; unfold Share.LoanTop
    rcases Share.refPointee_unpin_cases X hp with ⟨_, _, _, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, e⟩ <;> simp [e])

theorem noClaimTop_ref {X r : Share CAtom K B} (hp : X.RefPointee = true) : NoClaimTop X.unpin r := by
  intro t P e
  rcases Share.refPointee_unpin_cases X hp with ⟨_, _, _, _, e'⟩ | ⟨_, _, _, e'⟩ | ⟨_, e'⟩ <;> rw [e'] at e <;> cases e

/-- `SeenZCrossLoc:102`. -/
theorem editN_hollowR {w : World} {C P : Share CAtom K B} {m : CAtom} {L : Layout B} (hm : m.atom ∉ w.dead) :
    (Share.life (.edit C P) m (.none L) : Share CAtom K B).hollow (Worlds.dead w) = false := by
  simp [Share.hollow, dead_false hm]

/-- `SeenZCrossLoc:83`. -/
theorem stop_readR {w : World} {σ₁ V : Share CAtom K B} {b : CAtom} {L : Layout B} (hb : b.atom ∉ w.dead)
    (hst : StopZ w σ₁) (h : w ⊩ σ₁ ≤ʳ .life (.read V) b (.none L)) :
    ∃ (ρ : Share CAtom K B) (b' : CAtom), σ₁ = .life (.read ρ) b' (.none L) := by
  have hd : (Share.life (.read V) b (.none L) : Share CAtom K B).hdR (Worlds.dead w) = .read V L := by
    simp [Share.hdR, dead_false hb]
  have m' := leR_iff.1 h w le_rfl
  rw [hd] at m'
  rcases stop_hdR hst with ⟨L', h⟩ | ⟨V', a, L', rfl, -, h⟩ | ⟨C₀, P₀, e, κ, rfl, he, h⟩ | ⟨k, rfl⟩ | ⟨L', rfl⟩ |
    ⟨σs, rfl⟩ | ⟨b', n, σs, rfl⟩ | ⟨b', X, rfl⟩ | ⟨L', rfl⟩ | ⟨k, ats, b', rfl⟩ | ⟨ats, b', n, σs, rfl⟩
  all_goals try (rw [h] at m')
  all_goals try (simp [Share.hdR, Head.ofEx, Head.MatchR, Head.MatchS, Head.hollow] at m'; done)
  simp only [Head.MatchR, Head.MatchS, Head.hollow, Bool.false_eq_true, false_and, false_or] at m'
  obtain ⟨rfl, -⟩ := m'
  exact ⟨V', a, rfl⟩

/-- `SeenZCrossLoc:98`. -/
theorem refN_hollowR {w : World} {V : Share CAtom K B} {b : CAtom} {L : Layout B} (hb : b.atom ∉ w.dead) :
    (Share.life (.read V) b (.none L) : Share CAtom K B).hollow (Worlds.dead w) = false := by
  simp [Share.hollow, dead_false hb]

theorem LookInv.monoW {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop} {w v : World}
    {c : Share CAtom K B × Loc} {U : Share CAtom K B} (h : LookInv L D w c U) (hv : w ≤ v) : LookInv L D v c U :=
  let ⟨R, hR, hle⟩ := h
  ⟨R, hR, leR_mono hle hv⟩

end Pure

section Ptr

variable [IslandsTokBind GF (LCode Loc K B)] [IslandsG GF (LCode Loc K B) interpI]
  [IslandsO GF (LCode Loc K B) interpI] [IslandsEx GF (LCode Loc K B) interpI]
  [SeatReads GF (LCode Loc K B) Loc interpI] [IslandsIdxTok GF (LCode Loc K B) interpI]
  [IslandsIdx GF (LCode Loc K B) interpI] [IslandsFin GF (LCode Loc K B) interpI]
  [IslandsIdxW GF (LCode Loc K B) interpI] [RdrSwitch GF Loc Val K B interpI]

attribute [local instance] IslandsIdxTok.fzN_persistent IslandsIdxTok.root_persistent IslandsG.fin_persistent

variable {u : Finset Atom} {ℓ : Loc} {b : B}

/-- The twin of `PtV` (`SeenZAllCellLoc:156`) over `RdN`. -/
def PtVR (Bk : T) (b : B) (τ : Share CAtom K B) (ℓ' : Loc) : T :=
  iprop(∃ (X₁ X₁' : Share CAtom K B) (w : World) (Zs : SLog Loc K B) (Ds : List Atom),
    ⌜w ⊩ X₁' ≤ʳ τ ∧ Res (finOf Zs) (· ∈ Ds) (X₁, ℓ') X₁' ∧ (Leaf.isRef (K := K) b = true → X₁.RefPointee = true) ∧
      ∀ m ∈ Ds, m ∈ w.dead⌝ ∧
    (now (· = w) ∗ evLog Zs Ds ∗ RdN (GF := GF) (Loc := Loc) (K := K) (B := B) ∗ rawI X₁ ℓ' ∗
      (RdN (GF := GF) (Loc := Loc) (K := K) (B := B) ∗ ownP (Leaf.isRef (K := K) b) X₁' ℓ' -∗
        upd (interp := interpI) Bk)))

theorem ptV_ownRR {Bk : T} {τ : Share CAtom K B} {ℓ' : Loc} (hk : Leaf.isRef (K := K) b = false) :
    PtVR Bk b τ ℓ' ⊢@{T} ownRR Bk τ ℓ' := by
  unfold PtVR
  iintro ⟨%X₁, %X₁', %w, %Zs, %Ds, %⟨hX, hres, -, -⟩, #Hw, #HE, HR, HY, HW⟩
  ihave #HL := (lerF_atZ (GF := GF) (σ := X₁') (τ := τ) (x := ℓ') hX) $$ Hw
  iapply (ownRR_mk (GF := GF) (ρ := X₁') (g := none))
  isplitl []; iexact HL
  isplitl [HR]; iexact HR
  rw [ownO_none]
  isplitl [HY]
  · iapply (RawI.ownI_of_rawI_unf (GF := GF) (σ := X₁) (r := X₁') (ℓ := ℓ') ⟨rfl, hres⟩)
    isplitl []; iexact HE; iexact HY
  iintro ⟨HR, HO⟩
  iapply HW
  isplitl [HR]; iexact HR
  rw [hk]
  iapply (ownP_false (GF := GF) (τ := X₁') (ℓ := ℓ')); iexact HO

/-- The twin of `ownR_ptr` (`SeenZAllCellLoc:183`). -/
theorem ownRR_ptrR {X : T} [Persistent X] [Affine X] {Bk : T} {τ : Share CAtom K B}
    (hn : ∀ w : World, X ∗ now (· = w) ⊢@{T} ⌜Leaf.isRef (K := K) b = false ∨ τ.hollow (Worlds.dead w) = false⌝) :
    X ∗ ownRR Bk (.ptr b τ) ℓ ⊢@{T} upd (interp := interpI) iprop((∃ a, zSR Bk {a} (.ptr b τ) ℓ) ∨
      ∃ ℓ', liftI (Mem.ptr ℓ b ℓ' τ.layout) ∗ (liftI (Mem.ptr ℓ b ℓ' τ.layout) -∗ PtVR Bk b τ ℓ')) := by
  iintro ⟨#HXp, HO⟩
  imod (ownRR_open (Val := Val) (Bk := Bk) (σ := .ptr b τ) (ℓ := ℓ)) $$ HO with HO
  unfold OpenOR
  icases HO with (⟨%a, HZ⟩ | ⟨%w, %σ₀, %r, %g, %Zs, %Ds, %⟨hst, hb, hres, hnc, hDs⟩, #Hw, #HE, HR, HX, HW⟩ |
    ⟨%w, %hh, #Hw, H⟩)
  · imodintro; ileft; iexists a; iexact HZ
  · ihave %hn' := (hn w) $$ [HXp Hw]
    · iframe HXp Hw
    obtain ⟨X', rfl, hX, hlay⟩ := stop_ptr hn' hst hb
    obtain ⟨X₁, rfl⟩ := ResF.head_ptrG hres hnc
    ihave HX := (rawO_rawI (GF := GF) (g := g) (σ := .ptr b X₁) (ℓ := ℓ)) $$ HX
    rw [rawI_ptr]
    icases HX with ⟨%ℓ', Hp, Htk, %hpin, HY⟩
    obtain ⟨X'', e, hX₁, hpX⟩ := ResF.ptr_child (ℓ' := ℓ') hpin.1 hres
    cases e
    have hlay₁ : X₁.layout = τ.layout := (ResF.layout hX₁).trans hlay
    imodintro
    iright
    iexists ℓ'
    isplitl [Hp]
    · iapply (ptr_lay (GF := GF) (Loc := Loc) (K := K) (B := B) hlay₁); iexact Hp
    iintro Hp
    unfold PtVR
    iexists X₁, X', w, Zs, Ds
    isplit; ipureintro; exact ⟨hX, hX₁, hpin.2, hDs⟩
    iframe Hw HE
    isplitl [HR]; iexact HR
    isplitl [HY]; iexact HY
    iintro ⟨HR, HO⟩
    iapply HW
    isplitl [HR]; iexact HR
    iapply (ptr_closeO (GF := GF) (g := g) (σ' := X') (b := b) (ℓ := ℓ) (ℓ' := ℓ')
      (fun x h => Option.some.inj (hpin.1.symm.trans (hpX.symm.trans h))))
    isplitl [Hp]
    · iapply (ptr_lay (GF := GF) (Loc := Loc) (K := K) (B := B) hlay.symm); iexact Hp
    iframe Htk HO
  · ihave %hn' := (hn w) $$ [HXp Hw]
    · iframe HXp Hw
    exfalso
    rcases hn' with hk | hk <;> simp [Share.hollow, hk] at hh

theorem ownRR_edit_xR [IslandsIdxHead GF (LCode Loc K B) interpI] [IslandsOpenTriv GF (LCode Loc K B) interpI]
    {Bk : T} {C P : Share CAtom K B} {a : CAtom} {L : Layout B} :
    openable a.atom ∗ ownRR Bk (.ptr b (.life (.edit C P) a (.none L))) ℓ ⊢@{T} upd (interp := interpI)
      iprop(∃ ℓ', liftI (Mem.ptr ℓ b ℓ' L) ∗ (liftI (Mem.ptr ℓ b ℓ' L) -∗ upd (interp := interpI) (seenR Bk C ℓ'))) := by
  have eL : (Share.life (.edit C P) a (.none L) : Share CAtom K B).layout = L := by simp [Share.layout]
  have hz : ∀ u, openable a.atom ∗ zSR Bk u (.ptr b (.life (.edit C P) a (.none L))) ℓ ⊢@{T} upd (interp := interpI)
      iprop(∃ ℓ', liftI (Mem.ptr ℓ b ℓ' L) ∗ (liftI (Mem.ptr ℓ b ℓ' L) -∗ upd (interp := interpI) (seenR Bk C ℓ'))) :=
    fun u => (zSR_cellExR (u := u) (u' := insert a.atom u) (Y := openable a.atom)
      (X := fun ℓ' => liftI (Mem.ptr ℓ b ℓ' L)) (τ := fun _ => C) (ℓ' := id)
      ((sep_mono_left openable_alive).trans alive_aliveD_insert)
      (fun n => (sep_mono_left openable_alive).trans (shrD_editR (Val := Val) (n := n)))).trans
      (IslandsG.upd_mono (exists_mono fun _ => sep_mono_right (wand_mono_right IslandsG.upd_intro)))
  have hn : ∀ w : World, openable a.atom ∗ now (· = w) ⊢@{T}
      ⌜Leaf.isRef (K := K) b = false ∨ (Share.life (.edit C P) a (.none L) : Share CAtom K B).hollow
        (Worlds.dead w) = false⌝ := fun w => by
    iintro ⟨#Ha, #Hw⟩
    ihave %⟨hm, -⟩ := (now_at (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w)
        (ν := fun v : World => a.atom ∉ v.dead ∧ a.atom ∉ v.hid)) $$ [Hw Ha]
    · isplitl []; iexact Hw; unfold openable; iexact Ha
    ipureintro; exact .inr (editN_hollowR hm)
  have hp := ownRR_ptrR (Val := Val) (Bk := Bk) (b := b) (τ := .life (.edit C P) a (.none L)) (ℓ := ℓ)
    (X := openable a.atom) hn
  rw [eL] at hp
  iintro ⟨#Ha, HO⟩
  imod hp $$ [HO] with (⟨%a', HZ⟩ | ⟨%ℓ', Hp, HW⟩)
  · isplitl []; iexact Ha; iexact HO
  · iapply (hz {a'}); iframe Ha HZ
  · imodintro
    iexists ℓ'
    iframe Hp
    iintro Hp
    ihave HO := HW $$ Hp
    by_cases hk : Leaf.isRef (K := K) b = true
    · unfold PtVR
      icases HO with ⟨%X₁, %X₁', %w, %Zs, %Ds, %⟨hX, hres, hr, hDs⟩, #Hw, #HE, HR, HY, HW⟩
      ihave %⟨hm, hmh⟩ := (now_at (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w)
          (ν := fun v : World => a.atom ∉ v.dead ∧ a.atom ∉ v.hid)) $$ [Hw Ha]
      · isplitl []; iexact Hw; unfold openable; iexact Ha
      have hr' : X₁'.RefPointee = true := ResF.refPointee hres (hr hk)
      have hb : w ⊩ X₁'.unpin ≤ʳ .life (.edit C P) a (.none L) := leR_trans (leR_of_le (unpin_le X₁')) hX
      obtain ⟨C₀, P₀, e, κ, he, hea, hC, hdom⟩ := stop_edit hm (stop_unpin_refPointee hr') hb
      have heh : e.atom ∉ w.hid := not_hid_of_dead_imp hm hmh hdom
      obtain ⟨L', rfl⟩ := Share.refPointee_edit_cont hr' he
      have hu := res_unpin_ref hres (hr hk)
      rw [he] at hu
      obtain ⟨C₁, he₁, hC₁⟩ := ResF.head_edit hu (noClaimTop_ref (hr hk)) (fun h => hea (hDs _ h))
      ihave #He := (openable_at (GF := GF) (Loc := Loc) (K := K) (B := B) hea heh) $$ Hw
      have hY : rawI (GF := GF) X₁.unpin ℓ' ⊢@{T} rawO none (.life (.edit C₁ P₀) e (.none L')) ℓ' := by
        rw [he₁, rawO_none]
      have hU : (emp : T) ⊢ leF ((Share.life (.edit C₀ P₀) e (.none L')), ℓ') (X₁', ℓ') := by
        rw [← he]; exact leF_unpin
      ihave HY := rawI_unpin (GF := GF) (σ := X₁) (ℓ := ℓ') $$ HY
      ihave HY := hY $$ HY
      imod (edit_openR (GF := GF) (g := none) (C₀ := C₁) (P₀ := P₀) (κ := .none L') (e := e) (ℓ := ℓ')) $$ [HY]
        with ⟨%l, HG, HB⟩
      · isplitl []; iexact He; iexact HY
      ihave #HL := (lerF_atZ (GF := GF) (σ := C₀) (τ := C) (x := ℓ') hC) $$ Hw
      ihave #HU := hU $$ []
      · iempintro
      imodintro
      iapply (seenR_ownR (GF := GF) (Bk := Bk) (σ := C) (ℓ := ℓ'))
      iapply (ownRR_mk (GF := GF) (ρ := C₀) (g := some l))
      isplitl []; iexact HL
      isplitl [HR]; iexact HR
      rw [ownO_some]
      isplitl [HG]
      · iapply (RawI.ownG_of_guardR_unf (GF := GF) (σ := C₁) (r := C₀) (ℓ := ℓ') (l := l) ⟨rfl, hC₁⟩)
        isplitl []; iexact HE; iexact HG
      iintro ⟨HR, HO⟩
      unfold ownG
      icases HO with ⟨%σ', Hσ', HG'⟩
      ihave HK := HB $$ %σ' HG'
      imod HK
      iapply HW
      isplitl [HR]; iexact HR
      unfold ownP
      iexists .life (.edit σ' P₀) e (.none L')
      isplit; ipureintro; exact fun _ => rfl
      isplitl [Hσ']
      · iapply (satF_mono (GF := GF) (p := ((Share.life (.edit C₀ P₀) e (.none L')), ℓ')))
        isplitl [Hσ']
        · iapply (satF_edit_content (GF := GF) (σ := σ') (C := C₀) (P := P₀) (a := e) (τ := .none L') (ℓ := ℓ'))
          iexact Hσ'
        iexact HU
      rw [rawO_none] at *; iexact HK
    · ihave HO := (ptV_ownRR (Val := Val) (Bk := Bk) (ℓ' := ℓ') (by simpa using hk)) $$ HO
      iapply (ownRR_ownerR (Val := Val) (Bk := Bk) (a := a) (C := C) (P := P) (σ := .none L) (ℓ := ℓ'))
      iframe Ha HO

/-- The twin of `seen_edit_x` (`SeenI:80`); no premise beyond its own. -/
theorem seen_edit_xR [IslandsIdxHead GF (LCode Loc K B) interpI] [IslandsOpenTriv GF (LCode Loc K B) interpI]
    {Bk : T} {C P : Share CAtom K B} {a : CAtom} {L : Layout B} :
    openable a.atom ∗ seenR Bk (.ptr b (.life (.edit C P) a (.none L))) ℓ ⊢@{T} upd (interp := interpI)
      iprop(∃ ℓ', liftI (Mem.ptr ℓ b ℓ' L) ∗ (liftI (Mem.ptr ℓ b ℓ' L) -∗ upd (interp := interpI) (seenR Bk C ℓ'))) :=
  seenR_elim (ownRR_edit_xR (Val := Val)) fun u =>
    (zSR_cellExR (u := u) (u' := insert a.atom u) (Y := openable a.atom)
      (X := fun ℓ' => liftI (Mem.ptr ℓ b ℓ' L)) (τ := fun _ => C) (ℓ' := id)
      ((sep_mono_left openable_alive).trans alive_aliveD_insert)
      (fun n => (sep_mono_left openable_alive).trans (shrD_editR (Val := Val) (n := n)))).trans
      (IslandsG.upd_mono (exists_mono fun _ => sep_mono_right (wand_mono_right IslandsG.upd_intro)))


/-- `ShrZLawsLoc:203`. -/
theorem lerD_introR {u : Finset Atom} {ρ U : Share CAtom K B} (h : ∀ w : World, w ⊩ ρ ≤ʳ U) :
    (emp : T) ⊢ lerD u ρ U := by
  unfold lerD; exact hence_emp.trans (hence_mono (now_intro fun w _ => h w))

/-- `ReadNodeLoc:55` (RD-1). -/
theorem rawI_read_shrZR {ρ : Share CAtom K B} {a : CAtom} {L : Layout B} {ℓ : Loc} :
    rawI (.life (.read ρ) a (.none L)) ℓ ⊢@{T} shrZ ρ a.atom ℓ := by
  rw [rawI_read]; unfold shrZ shrD
  iintro (Hd | HC)
  · ileft; iexact Hd
  · iright; iexists ρ; isplitl [HC]; iexact HC
    iapply (lerD_introR (GF := GF) (Loc := Loc) (u := {a.atom}) fun w => leR_refl w ρ); iempintro

/-- `SeenZRefLoc:29`, the covering by `shrD_coversR`. -/
theorem shrZ_rd_subR {ρ U : Share CAtom K B} {a a' : CAtom} {L : Layout B} {ℓ : Loc} :
    lerF ((.life (.read ρ) a' (.none L) : Share CAtom K B), ℓ) (.life (.read U) a (.none L), ℓ) ∗ shrZ ρ a'.atom ℓ ⊢@{T}
      shrZ U a.atom ℓ := by
  have key : ∀ w : World, Islands2.Codes.ler w ((.life (.read ρ) a' (.none L) : Share CAtom K B), ℓ)
      (.life (.read U) a (.none L), ℓ) → a.atom ∉ w.dead → a'.atom ∉ w.dead ∧ w ⊩ ρ ≤ʳ U := fun w h ha => by
    obtain ⟨U'', a'', e, ha', hU⟩ := flatX_leR_read (σ := (.life (.read ρ) a' (.none L) : Share CAtom K B))
      .rd (fun _ _ h => by cases h) (fun h => by cases h) ha h.2
    cases e; exact ⟨ha', hU⟩
  have hd : lerF ((.life (.read ρ) a' (.none L) : Share CAtom K B), ℓ) (.life (.read U) a (.none L), ℓ) ∗ †a'.atom ⊢@{T}
      †a.atom :=
    (sep_mono_left fact_elim).trans <| now_sep_now.trans <| now_mono fun w h => by
      by_contra ha
      exact (key w h.1 ha).1 h.2
  have hc : lerF ((.life (.read ρ) a' (.none L) : Share CAtom K B), ℓ) (.life (.read U) a (.none L), ℓ) ⊢@{T}
      coversF {a.atom} {a'.atom} := by
    unfold lerF coversF
    exact fact_mono fun w h hu b hb => by
      rw [Finset.mem_singleton] at hb; subst hb
      exact (key w h (hu a.atom (Finset.mem_singleton_self _))).1
  have hl : ∀ r, lerF ((.life (.read ρ) a' (.none L) : Share CAtom K B), ℓ) (.life (.read U) a (.none L), ℓ) ∗
      lerD {a.atom} r ρ ⊢@{T} lerD {a.atom} r U := fun r => by
    unfold lerF lerD
    exact fact_sep_fact.trans (fact_mono fun w ⟨h₁, h₂⟩ hu => by
      have k := key w h₁ (hu a.atom (Finset.mem_singleton_self _))
      exact leR_trans (h₂ hu) k.2)
  have hu : shrD (GF := GF) ρ {a.atom} ℓ ⊢@{T} ∃ r, CertAt {a.atom} ℓ r ∗ lerD {a.atom} r ρ := by
    unfold shrD; exact .rfl
  unfold shrZ
  iintro ⟨#Hle, (#Hd | #HS)⟩
  · ileft; iapply hd; isplitl [] <;> iassumption
  · iright
    ihave #HS' := (shrD_coversR (Val := Val) (U := ρ) (u := {a'.atom}) (u' := {a.atom}) (ℓ := ℓ)) $$ [Hle HS]
    · isplitl []
      · iapply hc; iexact Hle
      · iexact HS
    ihave ⟨%r, #HC, #HL⟩ := hu $$ HS'
    unfold shrD
    iexists r
    isplitl []; iexact HC
    iapply (hl r); isplitl [] <;> iassumption

theorem lerF_read_covers {ρ U : Share CAtom K B} {a a' : CAtom} {L : Layout B} {ℓ : Loc} :
    lerF ((.life (.read ρ) a' (.none L) : Share CAtom K B), ℓ) (.life (.read U) a (.none L), ℓ) ⊢@{T}
      coversF {a.atom} {a'.atom} := by
  unfold lerF coversF
  refine fact_mono fun w h hu b hb => ?_
  rw [Finset.mem_singleton] at hb; subst hb
  obtain ⟨U'', a'', e, ha', -⟩ := flatX_leR_read (σ := (.life (.read ρ) a' (.none L) : Share CAtom K B))
    .rd (fun _ _ h => by cases h) (fun h => by cases h) (hu a.atom (Finset.mem_singleton_self _)) h.2
  cases e; exact ha'

theorem certAt_res {u : Finset Atom} {ℓ : Loc} {r r' : Share CAtom K B} {Zs : SLog Loc K B} {Ds : List Atom}
    (hRes : Res (finOf Zs) (· ∈ Ds) (r, ℓ) r') :
    aliveD u ∗ evLog (GF := GF) Zs Ds ∗ CertAt (Val := Val) u ℓ r ⊢@{T} CertAt (Val := Val) u ℓ r' := by
  unfold CertAt; exact cert0_res (interp := interpI) hRes

/-- A reader's node holds its certificate AT its stored code `ρ`, so it follows `ρ`'s unfolding through a held log. -/
theorem rawI_read_resR {ρ ρ' U : Share CAtom K B} {a a' : CAtom} {L : Layout B} {ℓ : Loc} {Zs : SLog Loc K B}
    {Ds : List Atom} (hρ : Res (finOf Zs) (· ∈ Ds) (ρ, ℓ) ρ') :
    alive a.atom ∗ evLog (GF := GF) Zs Ds ∗
      lerF ((.life (.read ρ') a' (.none L) : Share CAtom K B), ℓ) (.life (.read U) a (.none L), ℓ) ∗
      rawI (.life (.read ρ) a' (.none L)) ℓ ⊢@{T} rawI (.life (.read ρ') a' (.none L)) ℓ := by
  rw [rawI_read, rawI_read]
  iintro ⟨#Ha, #Hl, #Hle, (#Hd | #Hc)⟩
  · ileft; iexact Hd
  · iright
    ihave #Hv := (aliveD_covers (GF := GF) (C := LCode Loc K B) (u := {a.atom}) (d := {a'.atom})) $$ [Ha Hle]
    · isplitl []
      · iapply (alive_aliveDR (GF := GF) (Loc := Loc) (K := K) (B := B) (a := a.atom)); iexact Ha
      · iapply (lerF_read_covers (GF := GF) (ρ := ρ') (U := U) (a := a) (a' := a') (L := L) (ℓ := ℓ))
        iexact Hle
    iapply (certAt_res (GF := GF) (Val := Val) (u := {a'.atom}) (ℓ := ℓ) hρ)
    isplitl []; iexact Hv; isplitl []; iexact Hl; iexact Hc

/-- `rawI_read_resR` with the reader at the unfolding below the type: the type's share. -/
theorem rawI_read_unfR {ρ ρ' U : Share CAtom K B} {a a' : CAtom} {L : Layout B} {ℓ : Loc} {Zs : SLog Loc K B}
    {Ds : List Atom} (hρ : Res (finOf Zs) (· ∈ Ds) (ρ, ℓ) ρ') :
    alive a.atom ∗ evLog (GF := GF) Zs Ds ∗
      lerF ((.life (.read ρ') a' (.none L) : Share CAtom K B), ℓ) (.life (.read U) a (.none L), ℓ) ∗
      rawI (.life (.read ρ) a' (.none L)) ℓ ⊢@{T} shrZ U a.atom ℓ := by
  have hX := rawI_read_resR (GF := GF) (Val := Val) (U := U) (a := a) (a' := a') (L := L) hρ
  iintro ⟨#Ha, #Hl, #Hle, HR⟩
  ihave HX := hX $$ [HR]
  · isplitl []; iexact Ha; isplitl []; iexact Hl; isplitl []; iexact Hle; iexact HR
  ihave HS := (rawI_read_shrZR (GF := GF) (Val := Val) (ρ := ρ') (a := a') (L := L) (ℓ := ℓ)) $$ HX
  iapply (shrZ_rd_subR (Val := Val) (ρ := ρ') (U := U) (a := a) (a' := a') (L := L) (ℓ := ℓ))
  isplitl []; iexact Hle; iexact HS

/-- The twin of `own_rdP` (`SeenZRefLoc:125`) over `RdN`. -/
theorem own_rdPR {Bk : T} {r : Bool} {U σ₁ σ₁' : Share CAtom K B} {a : CAtom} {L : Layout B} {ℓ : Loc}
    {Zs : SLog Loc K B} {Ds : List Atom} (hr : σ₁.RefPointee = true) (hres : Res (finOf Zs) (· ∈ Ds) (σ₁, ℓ) σ₁') :
    alive a.atom ∗ evLog Zs Ds ∗ lerF ((σ₁', ℓ) : LCode Loc K B) (.life (.read U) a (.none L), ℓ) ∗
      RdN (GF := GF) (Loc := Loc) (K := K) (B := B) ∗ rawI σ₁ ℓ ∗
      (RdN (GF := GF) (Loc := Loc) (K := K) (B := B) ∗ ownP r σ₁' ℓ -∗ upd (interp := interpI) Bk) ⊢@{T}
      upd (interp := interpI) iprop(shrZ U a.atom ℓ ∗ RdN (GF := GF) (Loc := Loc) (K := K) (B := B) ∗
        (RdN (GF := GF) (Loc := Loc) (K := K) (B := B) -∗ upd (interp := interpI) Bk)) := by
  iintro ⟨#Ha, #HE, #Hσ, HRd, HR, HW⟩
  have htag : alive a.atom ⊢@{T} ∃ w, ⌜a.atom ∉ w.dead⌝ ∧ now (· = w) := by unfold alive; exact now_tag
  ihave ⟨%w, %ha, #Hw⟩ := htag $$ Ha
  ihave #Hu := leF_unpin (GF := GF) (σ := σ₁') (ℓ := ℓ) $$ []
  · iempintro
  ihave %hle := lerF_atw (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w) (c := (σ₁', ℓ))
    (c' := (.life (.read U) a (.none L), ℓ)) $$ [Hw Hσ]
  · isplitl []; iexact Hw; iexact Hσ
  have hr' : σ₁'.RefPointee = true := ResF.refPointee hres hr
  have hb : w ⊩ σ₁'.unpin ≤ʳ .life (.read U) a (.none L) := leR_trans (leR_of_le (unpin_le σ₁')) hle.2
  obtain ⟨ρ', b', he⟩ := stop_readR ha (stop_unpin_refPointee hr') hb
  rw [he] at hb
  have hu₀ := res_unpin_ref hres hr
  have hu := hu₀
  rw [he] at hu
  obtain ⟨ρ, he₁, hρ⟩ := ResF.head_read hu (noClaimTop_ref hr)
  have hρ' : Res (finOf Zs) (· ∈ Ds) (ρ, ℓ) ρ' := hρ.elim (fun e => e ▸ .keep) id
  have hX : rawI (GF := GF) σ₁.unpin ℓ ⊢@{T} rawI (.life (.read ρ) b' (.none L)) ℓ := by rw [he₁]
  ihave HR := rawI_unpin (GF := GF) (σ := σ₁) (ℓ := ℓ) $$ HR
  have hP : rawI (GF := GF) (.life (.read ρ) b' (.none L)) ℓ ⊢@{T} □ rawI (.life (.read ρ) b' (.none L)) ℓ := by
    rw [rawI_read]; iintro #H; imodintro; iexact H
  ihave #HX := (hX.trans hP) $$ HR
  ihave #HL := (lerF_atZ (GF := GF) (x := ℓ) hb) $$ Hw
  imodintro
  isplitl []
  · iapply (rawI_read_unfR (GF := GF) (Val := Val) (U := U) (a := a) (a' := b') (L := L) (ℓ := ℓ) hρ')
    isplitl []; iexact Ha; isplitl []; iexact HE; isplitl []; iexact HL; iexact HX
  iframe HRd
  iintro HRd
  iapply HW
  iframe HRd
  unfold ownP
  iexists σ₁.unpin
  isplit; ipureintro; exact fun _ => (Share.refPointee_unpin σ₁).symm.trans hr
  isplitl []
  · iapply (satF_mono (GF := GF) (p := ((σ₁'.unpin, ℓ) : LCode Loc K B)))
    isplitl []
    · iapply (RawI.satF_of_unf (GF := GF) (σ := σ₁.unpin) (r := σ₁'.unpin) (ℓ := ℓ) ⟨rfl, hu₀⟩); iexact HE
    iexact Hu
  iexact HR

theorem ownRR_shr_xR {Bk : T} {U : Share CAtom K B} {a : CAtom} {L : Layout B}
    (hk : Leaf.isRef (K := K) b = true) : alive a.atom ∗ ownRR Bk (.ptr b (.life (.read U) a (.none L))) ℓ ⊢@{T}
    upd (interp := interpI) iprop((∃ a', zSR Bk {a'} (.ptr b (.life (.read U) a (.none L))) ℓ) ∨
      ∃ ℓ', liftI (Mem.ptr ℓ b ℓ' L) ∗
        (liftI (Mem.ptr ℓ b ℓ' L) -∗ upd (interp := interpI) iprop(shrZ U a.atom ℓ' ∗
          RdN (GF := GF) (Loc := Loc) (K := K) (B := B) ∗
          (RdN (GF := GF) (Loc := Loc) (K := K) (B := B) -∗ upd (interp := interpI) Bk)))) := by
  have hn : ∀ w : World, alive a.atom ∗ now (· = w) ⊢@{T}
      ⌜Leaf.isRef (K := K) b = false ∨ (Share.life (.read U) a (.none L) : Share CAtom K B).hollow
        (Worlds.dead w) = false⌝ := fun w => by
    iintro ⟨#Ha, #Hw⟩
    ihave %hm := (now_at (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w) (ν := fun v : World => a.atom ∉ v.dead))
      $$ [Hw Ha]
    · isplitl []; iexact Hw; unfold alive; iexact Ha
    ipureintro; exact .inr (refN_hollowR hm)
  have hp := ownRR_ptrR (Val := Val) (Bk := Bk) (b := b) (τ := .life (.read U) a (.none L)) (ℓ := ℓ)
    (X := alive a.atom) hn
  rw [show (Share.life (.read U) a (.none L) : Share CAtom K B).layout = L by simp [Share.layout]] at hp
  iintro ⟨#Ha, HO⟩
  imod hp $$ [HO] with (⟨%a', HZ⟩ | ⟨%ℓ', Hp, HW⟩)
  · isplitl []; iexact Ha; iexact HO
  · imodintro; ileft; iexists a'; iexact HZ
  · imodintro
    iright
    iexists ℓ'
    iframe Hp
    iintro Hp
    ihave HO := HW $$ Hp
    unfold PtVR
    icases HO with ⟨%X₁, %X₁', %w, %Zs, %Ds, %⟨hX, hres, hr, -⟩, #Hw, #HE, HR, HY, HW⟩
    ihave #HL := (lerF_atZ (GF := GF) (σ := X₁') (τ := .life (.read U) a (.none L)) (x := ℓ') hX) $$ Hw
    iapply (own_rdPR (Val := Val) (Bk := Bk) (U := U) (a := a) (L := L) (ℓ := ℓ') (hr hk) hres)
    iframe Ha HE HL HR HY HW

/-- SHR-STEP's row through a stored shared reference: (NAV-P) to the pointee, a read node by `RefPointee`
    (`LookInv.rd_pointee`); its certificate by `deref` and `unpin`; (NAV-R) + I-11 (`row_readR`) at the read node; the
    stored annotation certified until its own atom, read below `U` (`LookInv.rd`), covered by `a`. -/
theorem shrD_readR [IslandsIdxHead GF (LCode Loc K B) interpI]
    {n : Nat} {U : Share CAtom K B} {a : CAtom} {L : Layout B}
    (hk : Leaf.isRef (K := K) b = true) :
    alive a.atom ∗ aliveD u ∗ IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
      RawI.shrD (GF := GF) (.ptr b (.life (.read U) a (.none L))) u ℓ ⊢@{T}
    upd (interp := interpI) iprop(∃ ℓ', liftI (Mem.ptr ℓ b ℓ' L) ∗ (liftI (Mem.ptr ℓ b ℓ' L) -∗
      upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
        RawI.shrD (GF := GF) U {a.atom} ℓ'))) := by
  have hdm : ∀ w : World, a.atom ∉ w.dead → Worlds.dead w a = false := fun w h =>
    Bool.eq_false_iff.2 fun hd => h (World.dead_iff.1 hd)
  iintro ⟨#Hm, #Ha, HR, #HD⟩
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
  have hcv : now (· = w) ⊢@{T} coversF (GF := GF) (C := LCode Loc K B) {a.atom} {a₀.atom} := by
    unfold coversF
    refine (now_mono fun _ e' => e' ▸ le_rfl).trans ((fact_of_stable (ν := fun v : World => w ≤ v)
      fun _ _ h₁ h₂ => _root_.le_trans h₂ h₁).trans (fact_mono fun v hv hu x hx => ?_))
    rw [Finset.mem_singleton.1 hx]
    have hav : Worlds.dead v a = false := hdm v (hu a.atom (Finset.mem_singleton_self _))
    have h₀ := (LookInv.rd hav (hrd.monoW hv)).1
    intro hd
    rw [World.dead_iff.2 hd] at h₀
    cases h₀
  have hal₀ : now (· = w) ⊢@{T} alive a₀.atom :=
    now_mono fun _ e h => by rw [e] at h; rw [World.dead_iff.2 h] at ha₀; cases ha₀
  have hal₀' : now (· = w) ⊢@{T} aliveD {a₀.atom} :=
    now_mono fun _ e x hx h => by
      rw [Finset.mem_singleton] at hx; subst hx; rw [e] at h; rw [World.dead_iff.2 h] at ha₀; cases ha₀
  ihave #Hcv := hcv $$ Hw
  ihave #Hal₀ := hal₀ $$ Hw
  ihave #Ha₀ := hal₀' $$ Hw
  rw [hL]
  imodintro
  iexists ℓ'
  iframe Hp
  iintro Hp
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
  have hTI : LookInv (finOf (Zs ++ Zs₁)) (· ∈ Ds ++ Ds₁) w (ρ_c, ℓ') U := by
    have h0 := ((LookInv.rd ha' hrd).2).mono hZ2 hD2
    rcases hρc with rfl | hρc
    · exact h0
    · exact LookInv.of_res (c := (ρ_c, ℓ')) (hρc.mono hZ3 hD3) h0
  ihave #Hl2 := (evLog_app (GF := GF) (C := LCode Loc K B)) $$ [Hl Hl₁]
  · isplitl []; iexact Hl; iexact Hl₁
  obtain ⟨R, hR, hle⟩ := hTI
  have hfact : now (· = w) ⊢@{T} lerR (GF := GF) (Loc := Loc) {a₀.atom} R U := by
    unfold lerR
    exact (now_mono fun _ e => e ▸ le_rfl).trans ((fact_of_stable (ν := fun v : World => w ≤ v)
      fun _ _ h₁ h₂ => _root_.le_trans h₂ h₁).trans (fact_mono fun v hv _ => leR_mono hle hv))
  ihave #Hc1 := (cert_res (interp := interpI) (n? := none) (u := {a₀.atom}) hR) $$ [Ha₀ Hl2 Hc₀]
  · isplitl []; iexact Ha₀; isplitl []; iexact Hl2; iexact Hc₀
  have hsw : shrDR (interp := interpI) none U {a₀.atom} ℓ' ⊢@{T} RawI.shrD (GF := GF) U {a₀.atom} ℓ' := by
    rw [shrD_switch (Val := Val)]
  ihave #HS1 := hsw $$ []
  · unfold shrDR
    iexists R
    isplitl []; iexact Hc1
    iapply hfact; iexact Hw
  ihave #HS2 := (shrD_coversR (Val := Val) (GF := GF) (U := U) (u := {a₀.atom}) (u' := {a.atom}) (ℓ := ℓ')) $$ [Hcv HS1]
  · isplitl []; iexact Hcv; iexact HS1
  imodintro
  isplitl [HR]; iexact HR; iexact HS2

theorem zSR_refR [IslandsIdxHead GF (LCode Loc K B) interpI]
    {Bk : T} {U : Share CAtom K B} {a : CAtom} {L : Layout B}
    (hk : Leaf.isRef (K := K) b = true) :
    alive a.atom ∗ zSR Bk u (.ptr b (.life (.read U) a (.none L))) ℓ ⊢@{T} upd (interp := interpI)
      iprop(∃ ℓ', liftI (Mem.ptr ℓ b ℓ' L) ∗ (liftI (Mem.ptr ℓ b ℓ' L) -∗
        upd (interp := interpI) iprop(shrZ U a.atom ℓ' ∗ Bk))) := by
  unfold zSR
  refine sep_comm.1.trans (IslandsG.upd_frame_r.trans ((IslandsG.upd_mono (interp := interpI) ?_).trans
    IslandsG.upd_trans))
  iintro ⟨⟨#Hu, #HD, ⟨%n, HR⟩, HW⟩, #Ha⟩
  imod (shrD_readR (GF := GF) (Val := Val) (n := n) (U := U) (a := a) (L := L) (u := u) (ℓ := ℓ) hk) $$ [HR]
    with ⟨%ℓ', Hp, HB⟩
  · isplitl []; iexact Ha; isplitl []; iexact Hu; isplitl [HR]; iexact HR; iexact HD
  imodintro
  iexists ℓ'
  isplitl [Hp]; iexact Hp
  iintro Hp
  imod HB $$ Hp with ⟨HR, #HS⟩
  imod HW $$ [HR] with HBk
  · iexists n; iexact HR
  imodintro
  isplitl []
  · unfold shrZ; iright; iexact HS
  iexact HBk

/-- The twin of `seen_shr_x` (`SeenI:84`); no premise beyond its own. -/
theorem seen_shr_xR [IslandsIdxHead GF (LCode Loc K B) interpI]
    {Bk : T} {U : Share CAtom K B} {a : CAtom} {L : Layout B}
    (hk : Leaf.isRef (K := K) b = true) :
    alive a.atom ∗ seenR Bk (.ptr b (.life (.read U) a (.none L))) ℓ ⊢@{T} upd (interp := interpI)
      iprop(∃ ℓ', liftI (Mem.ptr ℓ b ℓ' L) ∗ (liftI (Mem.ptr ℓ b ℓ' L) -∗ upd (interp := interpI) (seenR Bk U ℓ'))) := by
  have hz : ∀ u, alive a.atom ∗ zSR Bk u (.ptr b (.life (.read U) a (.none L))) ℓ ⊢@{T} upd (interp := interpI)
      iprop(∃ ℓ', liftI (Mem.ptr ℓ b ℓ' L) ∗ (liftI (Mem.ptr ℓ b ℓ' L) -∗ upd (interp := interpI) (seenR Bk U ℓ'))) :=
    fun u => (zSR_cellExR (u := u) (u' := {a.atom}) (Y := alive a.atom)
      (X := fun ℓ' => liftI (Mem.ptr ℓ b ℓ' L)) (τ := fun _ => U) (ℓ' := id)
      (sep_elim_left.trans (alive_aliveDR (GF := GF) (Loc := Loc) (K := K) (B := B) (a := a.atom)))
      (fun n => shrD_readR (GF := GF) (Val := Val) (n := n) hk)).trans
      (IslandsG.upd_mono (exists_mono fun _ => sep_mono_right (wand_mono_right IslandsG.upd_intro)))
  refine seenR_elim ?_ hz
  iintro ⟨#Ha, HO⟩
  imod (ownRR_shr_xR (Val := Val) (Bk := Bk) (b := b) (U := U) (a := a) (L := L) (ℓ := ℓ) hk) $$ [Ha HO] with
    (⟨%a', HZ⟩ | ⟨%ℓ', Hp, HW⟩)
  · iframe Ha HO
  · iapply (hz {a'}); iframe Ha HZ
  · imodintro
    iexists ℓ'
    iframe Hp
    iintro Hp
    imod HW $$ Hp with ⟨#HS, HR, HB⟩
    imodintro
    iapply (seenR_zS (GF := GF) (Bk := Bk) (u := {a.atom}) (σ := U) (ℓ := ℓ'))
    iapply (zSR_start (Bk := Bk) (u := {a.atom}) (σ := U) (ℓ := ℓ'))
    isplitl []
    · iapply (alive_aliveDR (GF := GF) (Loc := Loc) (K := K) (B := B) (a := a.atom)); iexact Ha
    isplitl []
    · iapply (shrZ_enterR (GF := GF) (U := U) (a := a.atom) (ℓ := ℓ')); isplitl [] <;> iassumption
    iframe HR HB

/-- The twin of `seen_ref` (`SeenI:89`); no premise beyond its own. -/
theorem seen_refR [IslandsIdxHead GF (LCode Loc K B) interpI]
    {Bk : T} {U : Share CAtom K B} {a : CAtom} {L : Layout B}
    (hk : Leaf.isRef (K := K) b = true) :
    alive a.atom ∗ seenR Bk (.ptr b (.life (.read U) a (.none L))) ℓ ⊢@{T} upd (interp := interpI)
      iprop(∃ ℓ', liftI (Mem.ptr ℓ b ℓ' L) ∗ (liftI (Mem.ptr ℓ b ℓ' L) -∗
        upd (interp := interpI) iprop(shrZ U a.atom ℓ' ∗ Bk))) := by
  refine seenR_elim ?_ fun u => zSR_refR (GF := GF) (Val := Val) (u := u) hk
  iintro ⟨#Ha, HO⟩
  imod (ownRR_shr_xR (Val := Val) (Bk := Bk) (b := b) (U := U) (a := a) (L := L) (ℓ := ℓ) hk) $$ [Ha HO] with
    (⟨%a', HZ⟩ | ⟨%ℓ', Hp, HW⟩)
  · iframe Ha HO
  · iapply (zSR_refR (GF := GF) (Val := Val) (u := {a'}) hk); iframe Ha HZ
  · imodintro
    iexists ℓ'
    iframe Hp
    iintro Hp
    imod HW $$ Hp with ⟨#HS, HR, HB⟩
    imod HB $$ HR with HB
    imodintro
    iframe HS HB


/-- SHAPE at the empty variant: no realised node the look stops at is read below `variant b []`. -/
theorem LookInv.variant_nil {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop} {w : World}
    (hD : ∀ a, D a → a ∈ w.dead) {σ : Share CAtom K B} (hok : NodeOk w σ) (hT : ¬ Transp w σ)
    (h : LookInv L D w (σ, ℓ) (.variant b [])) : False := by
  have h' := h
  obtain ⟨R, hR, hle⟩ := h
  have m := leR_iff.1 hle w le_rfl
  simp only [Share.hdR] at m
  have hk : ∃ L₁, (Head.absurd (Layout.base b) : Head CAtom K B) = .absurd L₁ := ⟨_, rfl⟩
  rcases res_hdR_cases hD hok hT hR with ⟨_, _, -, e⟩ | ⟨b', n', σs, _, rfl, -⟩ | ⟨_, _, _, _, -, e⟩ |
    ⟨_, _, _, _, _, _, -, -, -, e⟩ | hi
  · rw [e] at m; rcases m with ⟨m, -⟩ | m <;> simp [Head.hollow, Head.MatchS] at m
  · obtain ⟨-, τs, hmem, -⟩ := LookInv.con h'
    cases hmem
  all_goals first
    | (rw [e] at m; rcases m with ⟨m, -⟩ | m <;> simp [Head.hollow, Head.MatchS] at m)
    | exact (inert_not_matchL hi rfl (.inr (.inr (.inr (.inr hk)))) m).elim

theorem shrD_voidR [IslandsIdxHead GF (LCode Loc K B) interpI]
    {n : Nat} :
    aliveD u ∗ IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
      RawI.shrD (GF := GF) (.variant b ([] : List (Nat × List (Share CAtom K B)))) u ℓ ⊢@{T}
    upd (interp := interpI) (iprop(False) : T) := by
  iintro ⟨#Ha, HR, #HD⟩
  imod (shrD_head (GF := GF) (Loc := Loc) (Val := Val) (K := K) (B := B) (n := n) (U := .variant b []) (u := u) (u' := u) (ℓ := ℓ)
    (fun _ _ => by simp [Share.hdR, Head.hollow])) $$ [Ha HR HD]
    with ⟨HR, %w, %Zs, %Ds, %z, %⟨hT, hok, hI, hD, -⟩, #Hw, #Hl, #Hc⟩
  · isplitl []; iexact Ha; isplitl []; iexact Ha; isplitl [HR]; iexact HR; iexact HD
  exact (LookInv.variant_nil (fun a h => hD a h) hok hT hI).elim

theorem zSR_voidR [IslandsIdxHead GF (LCode Loc K B) interpI]
    {Bk : T} :
    zSR Bk u (.variant b ([] : List (Nat × List (Share CAtom K B)))) ℓ ⊢@{T} upd (interp := interpI) (iprop(False) : T) := by
  unfold zSR
  refine (IslandsG.upd_mono (interp := interpI) ?_).trans IslandsG.upd_trans
  iintro ⟨#Ha, #HD, ⟨%n, HR⟩, HW⟩
  imod (shrD_voidR (GF := GF) (Loc := Loc) (Val := Val) (K := K) (B := B) (n := n) (b := b) (u := u) (ℓ := ℓ)) $$ [HR] with HF
  · isplitl []; iexact Ha; isplitl [HR]; iexact HR; iexact HD
  icases HF with %hf
  exact hf.elim

theorem ownRR_voidR [IslandsIdxHead GF (LCode Loc K B) interpI]
    {Bk : T} :
    ownRR Bk (.variant b ([] : List (Nat × List (Share CAtom K B)))) ℓ ⊢@{T} upd (interp := interpI) (iprop(False) : T) := by
  refine (ownRR_open (Val := Val)).trans ((IslandsG.upd_mono (interp := interpI) ?_).trans IslandsG.upd_trans)
  unfold OpenOR
  iintro (⟨%a, HZ⟩ | ⟨%w, %σ₀, %r, %g, %Zs, %Ds, %⟨hst, hb, -⟩, #Hw, #HE, HR, HX, HW⟩ | ⟨%w, %hh, H⟩)
  · iapply (zSR_voidR (GF := GF) (Val := Val) (Bk := Bk) (u := {a}) (b := b) (ℓ := ℓ)); iexact HZ
  · obtain ⟨n, σs, τs, -, hm, -⟩ := stop_variant hst hb
    cases hm
  · simp [Share.hollow] at hh

/-- The twin of `seen_void` (`SeenI:62`); no premise beyond its own. -/
theorem seen_voidR [IslandsIdxHead GF (LCode Loc K B) interpI]
    {Bk : T} :
    seenR Bk (.variant b ([] : List (Nat × List (Share CAtom K B)))) ℓ ⊢@{T} upd (interp := interpI) (iprop(False) : T) :=
  seenR_elim' (ownRR_voidR (Val := Val)) fun _ => zSR_voidR (GF := GF) (Val := Val)

/-- The twin of `seen_tag` (`SeenI:57`) at every list of alternatives; no premise beyond its own. -/
theorem seen_tagAllR [IslandsIdxHead GF (LCode Loc K B) interpI]
    {Bk : T} {alts : List (Nat × List (Share CAtom K B))} :
    seenR Bk (.variant b alts) ℓ ⊢@{T} upd (interp := interpI) iprop(∃ n τs, ⌜(n, τs) ∈ alts⌝ ∧
      (liftI (Mem.cnode ℓ b n τs.length) ∗ (liftI (Mem.cnode ℓ b n τs.length) -∗ seenR Bk (.variant b alts) ℓ))) := by
  cases alts with
  | nil => exact (seen_voidR (Val := Val)).trans (IslandsG.upd_mono false_elim)
  | cons a₀ alts' => exact seen_tagR (Val := Val) (List.cons_ne_nil _ _)

end Ptr

end BorrowCheck.BL.ResCore
