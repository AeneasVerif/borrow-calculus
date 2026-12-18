module

public import BorrowCheck.BL.Logic.ModelLdRdCap
public import BorrowCheck.BL.Logic.ModelLdBaseHead

@[expose] public section

/-! I-18 on the lodger's registry `RegLR`: the head chase. Along the ended claims and the show keys at the head (a
    predicate `A` on the content: the reader's `atHead`, the structural `headE`) the levels of `InvSeat2` increase
    strictly, so the chain ends at an island normal at its head; each island on the way is certified at the same index
    and deadline by `issueChild` (`LInvV.issue_claim` / `issue_show`, THEOREM N), each claim link's order read in the
    log (`fin_all`). The capability's stack is never read: `LInvV.cur` gives every current certificate a stored or read
    island, whatever is checked out. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)
open Seat (LiveD SeatCodes InvSeat2 HS LJ)

namespace Lodger

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C]

/-- `t` holds the ended claim or the show key at the head `A` of the content of `s`. -/
def SuccA (A : C → End C → Prop) (st : St W C) (t s : Slot) : Prop :=
  ∃ i c f e, st.get s = some i ∧ HS i c f ∧ e ∈ f ∧ A c e ∧ ((∃ p, e = .claim t p ∧ dead st.w t.atom) ∨ ∃ d, e = .show t d)

/-- A link of the chase at the head `A`, the order through the log `L`. -/
def LinkA (A : C → End C → Prop) (L : Slot → C → Prop) (w : W) (z z' : Slot × C × Finset (End C)) : Prop :=
  ∃ e ∈ z.2.2, A z.2.1 e ∧
    ((∃ p, e = .claim z'.1 p ∧ dead w z'.1.atom ∧ Sat L (dead w ·) w z'.2.1 p) ∨ (∃ k, e = .show z'.1 k ∧ z'.2.1 = k))

/-- No ended claim and no show key at the head `A`. -/
def NormA (A : C → End C → Prop) (w : W) (c : C) (f : Finset (End C)) : Prop :=
  ∀ e ∈ f, A c e → (∀ y p, e = .claim y p → ¬ dead w y.atom) ∧ ∀ y d, e ≠ .show y d

theorem LinkA.mono [Laws W C] {A : C → End C → Prop} {L L' : Slot → C → Prop} (hL : ∀ t c, L t c → L' t c) {w : W}
    {z z' : Slot × C × Finset (End C)} (h : LinkA A L w z z') : LinkA A L' w z z' :=
  let ⟨e, he, ha, h⟩ := h
  ⟨e, he, ha, h.imp (fun ⟨p, h1, h2, R, hR, hle⟩ => ⟨p, h1, h2, R, Laws.unf_mono hL (fun _ h => h) hR, hle⟩) id⟩

theorem getLast?_cons_ne' {α : Type} {a : α} {L : List α} (h : L ≠ []) : (a :: L).getLast? = L.getLast? := by
  cases L with
  | nil => exact absurd rfl h
  | cons b L => simp [List.getLast?_cons_cons]

variable {GF : BundledGFunctors} [RegG GF W C] [RegLG GF C] [Liens W C] [Laws W C] [LienLaws W C]

/-- The chase on the lodger's state: every link is an `issueChild` (and, across a claim, its final certificate). -/
theorem chase_issueLR (A : C → End C → Prop) {st : St W C} (hwf : WellFounded (SuccA A st)) {d : Finset Atom}
    (hl : LiveD d st.w) (t : Slot) :
    ∀ (ls : LSt W C) (c : C) (f : Finset (End C)) (Z : NMap (Ct C)) (J : NMap (Slot × C × Finset (End C))),
      ls.st = st → LInvV ls → ls.I = IssI Z → ls.F = IssF J →
      ⊢ ghost_map_auth (RegLG.γI GF) (DFrac.own 1) Z -∗ ghost_map_auth (RegG.γF GF) (DFrac.own 1) J -∗
        FzRN (GF := GF) ls.ep t d c f -∗
        |==> ∃ (I' : Set (Ct C)) (F' : Set (Slot × C × Finset (End C))) (Z' : NMap (Ct C))
          (J' : NMap (Slot × C × Finset (End C))) (Lc : List (Slot × C × Finset (End C))),
          ⌜LInvV { ls with I := I', F := F' } ∧ I' = IssI Z' ∧ F' = IssF J' ∧ ls.F ⊆ F' ∧
            Lc.head? = some (t, c, f) ∧ List.IsChain (LinkA A (LJ F') st.w) Lc ∧
            ∀ z, Lc.getLast? = some z → NormA A st.w z.2.1 z.2.2⌝ ∗
          ghost_map_auth (RegLG.γI GF) (DFrac.own 1) Z' ∗ ghost_map_auth (RegG.γF GF) (DFrac.own 1) J' ∗
          [∗list] z ∈ Lc, FzRN (GF := GF) ls.ep z.1 d z.2.1 z.2.2 := by
  induction t using hwf.induction with
  | _ t ih =>
  intro ls c f Z J hst hL hI hF
  subst hst
  iintro HZ HJ #Hs
  icases ct_lookup $$ HZ Hs with ⟨%hm, HZ⟩
  obtain ⟨fl, hm⟩ := hm
  have hz : ls.Cur ⟨ls.ep, t, d, c, f, fl⟩ := ⟨by rw [hI]; exact hm, rfl, hl⟩
  by_cases hn : NormA A ls.st.w c f
  · imodintro
    iexists ls.I, ls.F, Z, J, [(t, c, f)]
    iframe HZ HJ
    isplitl []
    · ipureintro; exact ⟨hL, hI, hF, subset_rfl, rfl, by simp, fun z hz => by cases hz; exact hn⟩
    iframe Hs
    iempintro
  obtain ⟨i, hi, hHS, -⟩ := hL.cur hz
  have hn' : ∃ e ∈ f, A c e ∧ ((∃ y p, e = .claim y p ∧ dead ls.st.w y.atom) ∨ ∃ y k, e = .show y k) := by
    unfold NormA at hn
    push Not at hn
    obtain ⟨e, he, hat, hx⟩ := hn
    refine ⟨e, he, hat, ?_⟩
    by_cases hc : ∀ y p, e = .claim y p → ¬ dead ls.st.w y.atom
    · obtain ⟨y, k, hk⟩ := hx hc
      exact .inr ⟨y, k, hk⟩
    · push Not at hc
      obtain ⟨y, p, rfl, hd⟩ := hc
      exact .inl ⟨y, p, rfl, hd⟩
  obtain ⟨e, he, hat, (⟨y, p, rfl, hd⟩ | ⟨y, k, rfl⟩)⟩ := hn'
  · obtain ⟨ct, ft, hsat, hst1, hst2⟩ := hL.issue_claim hz he hd
    have hL1 := theorem_N (theorem_N hL hst1) hst2
    have hsucc : SuccA A ls.st y t := ⟨i, c, f, _, hi, hHS, he, hat, .inl ⟨p, rfl, hd⟩⟩
    imod (ct_issueN (GF := GF) ls.ep y d ct ft .child) $$ HZ with ⟨%Z₁, %hZ₁, HZ, #Hc⟩
    imod (fin_issue' (GF := GF) (W := W) (y, ct, ft)) $$ HJ with ⟨%J₁, %hJ₁, HJ, -⟩
    imod (ih y hsucc { ls with I := insert ⟨ls.ep, y, d, ct, ft, .child⟩ ls.I, F := insert (y, ct, ft) ls.F }
      ct ft Z₁ J₁ rfl hL1 (by rw [hZ₁, hI]) (by rw [hJ₁, hF])) $$ HZ HJ Hc with
      ⟨%I', %F', %Z', %J', %L, %⟨hL', hI', hF', hsub, hh, hch, hlast⟩, HZ, HJ, HL⟩
    imodintro
    iexists I', F', Z', J', (t, c, f) :: L
    obtain ⟨L', rfl⟩ : ∃ L', L = (y, ct, ft) :: L' := by
      cases L with
      | nil => cases hh
      | cons z L' => cases hh; exact ⟨L', rfl⟩
    iframe HZ HJ
    isplitl []
    · ipureintro
      refine ⟨hL', hI', hF', fun x hx => hsub (Set.mem_insert_of_mem _ hx), rfl,
        List.IsChain.cons_cons ⟨_, he, hat, .inl ⟨p, rfl, hd, ?_⟩⟩ hch, fun z hz => hlast z ?_⟩
      · obtain ⟨R, hR, hle⟩ := hsat
        exact ⟨R, Laws.unf_mono (fun _ _ ⟨g, hg⟩ => ⟨g, hsub (Set.mem_insert_of_mem _ hg)⟩) (fun _ h => h) hR, hle⟩
      · rwa [getLast?_cons_ne' (List.cons_ne_nil _ _)] at hz
    iframe Hs
    iexact HL
  · obtain ⟨ft, hst⟩ := hL.issue_show hz he
    have hL1 := theorem_N hL hst
    have hsucc : SuccA A ls.st y t := ⟨i, c, f, _, hi, hHS, he, hat, .inr ⟨k, rfl⟩⟩
    imod (ct_issueN (GF := GF) ls.ep y d k ft .child) $$ HZ with ⟨%Z₁, %hZ₁, HZ, #Hc⟩
    imod (ih y hsucc { ls with I := insert ⟨ls.ep, y, d, k, ft, .child⟩ ls.I }
      k ft Z₁ J rfl hL1 (by rw [hZ₁, hI]) hF) $$ HZ HJ Hc with
      ⟨%I', %F', %Z', %J', %L, %⟨hL', hI', hF', hsub, hh, hch, hlast⟩, HZ, HJ, HL⟩
    imodintro
    iexists I', F', Z', J', (t, c, f) :: L
    obtain ⟨L', rfl⟩ : ∃ L', L = (y, k, ft) :: L' := by
      cases L with
      | nil => cases hh
      | cons z L' => cases hh; exact ⟨L', rfl⟩
    iframe HZ HJ
    isplitl []
    · ipureintro
      refine ⟨hL', hI', hF', hsub, rfl, List.IsChain.cons_cons ⟨_, he, hat, .inr ⟨k, rfl, rfl⟩⟩ hch,
        fun z hz => hlast z ?_⟩
      rwa [getLast?_cons_ne' (List.cons_ne_nil _ _)] at hz
    iframe Hs
    iexact HL

section Law

variable {X : Type} [SeatCodes C X] [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)]
  [RegXExtra GF W C]

local instance regXSeatLdH : RegX GF W C := regXSeat

theorem x_seat_keep {P_O : Finset (End C)} {st : St W C} :
    RegX.XP (GF := GF) P_O st ⊢ ⌜∃ lvl : Slot → ℚ, InvSeat2 lvl st⌝ ∗ RegX.XP (GF := GF) P_O st := by
  rw [regXSeat_XP, regXSeat_X]
  iintro ⟨⟨%m, H, %⟨hI, hD⟩, #HL⟩, HE⟩
  isplitl []
  · ipureintro; exact ⟨_, hI⟩
  · iframe HE
    iexists m
    iframe H HL
    ipureintro; exact ⟨hI, hD⟩

variable (interp : C → W → LPropI GF C)

/-- `regLR_ghostC` with the seats' invariant of the state. -/
theorem regLR_ghostCS {w : W} {O : Finset (End C)} {kx n : Nat} {S : List Slot} {P Q : IProp GF} (hk : kx ≤ 1)
    (h : ∀ (ls : LSt W C) (Z : NMap (Ct C)) (J : NMap (Slot × C × Finset (End C))),
      ls.st.w = w → O ⊆ ls.st.O → LInvV ls → ls.I = IssI Z → ls.F = IssF J → ls.ep = n → ls.opn = capStk kx S →
      (∃ lvl : Slot → ℚ, InvSeat2 lvl ls.st) →
      ⊢ ghost_map_auth (RegLG.γI GF) (DFrac.own 1) Z -∗ ghost_map_auth (RegG.γF GF) (DFrac.own 1) J -∗ P -∗
        |==> ∃ (I' : Set (Ct C)) (F' : Set (Slot × C × Finset (End C))) (Z' : NMap (Ct C))
          (J' : NMap (Slot × C × Finset (End C))),
          ⌜LInvV { ls with I := I', F := F' } ∧ I' = IssI Z' ∧ F' = IssF J'⌝ ∗
          ghost_map_auth (RegLG.γI GF) (DFrac.own 1) Z' ∗ ghost_map_auth (RegG.γF GF) (DFrac.own 1) J' ∗ Q) :
    ⊢ RegLR interp w O -∗ iprop(CapE (GF := GF) (C := C) kx n S ∗ P) -∗
      |==> (RegLR interp w O ∗ iprop(CapE (GF := GF) (C := C) kx n S ∗ Q)) := by
  unfold RegLR
  iintro ⟨%ls, %P_O, %H, %V, %Z, %J, %E, %hh, HH, HV, HZ, HJ, HE, HG, Hc, HX⟩ ⟨HK, HP⟩
  obtain ⟨hw, hO, hdP, hL, hA, hI, hF, hE0, hE1⟩ := hh
  icases (gate_opn hk hE0 hE1) $$ HE HG HK with ⟨%hc, HE, HG, HK⟩
  icases x_seat_keep $$ HX with ⟨%hS, HX⟩
  imod (h ls Z J hw (hO ▸ Finset.subset_union_left) hL hI hF hc.1 hc.2 hS) $$ HZ HJ HP with ⟨%I', %F', %Z', %J', %hh', HZ, HJ, HQ⟩
  obtain ⟨hL', hI', hF'⟩ := hh'
  have hGL : GateLR (GF := GF) ls ⊢ GateLR { ls with I := I', F := F' } := .rfl
  icases hGL $$ HG with HG
  imodintro
  iframe HQ HK
  iexists { ls with I := I', F := F' }, P_O, H, V, Z', J', E
  iframe HH HV HZ HJ HE HG Hc HX
  ipureintro
  exact ⟨hw, hO, hdP, hL', hA, hI', hF', hE0, hE1⟩

/-- I-18 on `RegLR`: the head chase at the head `A`, whose successors the seats' levels make well founded. -/
theorem fz_chase_lawLR (A : W → C → End C → Prop)
    (hA : ∀ (lvl : Slot → ℚ) (st : St W C), InvSeat2 lvl st → WellFounded (SuccA (A st.w) st))
    {w : W} {kx n : Nat} {S : List Slot} {t : Slot} {d : Finset Atom} {c : C} {f : Finset (End C)}
    (hk : kx ≤ 1) (hl : LiveD d w) :
    (embed iprop(CapE (GF := GF) (C := C) kx n S ∗ FzRN (GF := GF) n t d c f) : LPropI GF C) ⊢
      updLR interp w (embed iprop(CapE (GF := GF) (C := C) kx n S ∗
        ∃ (Lc Zs : List (Slot × C × Finset (End C))),
          ⌜Lc.head? = some (t, c, f) ∧ List.IsChain (LinkA (A w) (fun t c => ∃ f, (t, c, f) ∈ Zs) w) Lc ∧
            ∀ z, Lc.getLast? = some z → NormA (A w) w z.2.1 z.2.2⌝ ∧
          (([∗list] z ∈ Zs, FinM (GF := GF) (W := W) z.1 z.2.1 z.2.2) ∗
            [∗list] z ∈ Lc, FzRN (GF := GF) n z.1 d z.2.1 z.2.2))) :=
  updLR_embed interp fun _ => regLR_ghostCS interp hk fun ls Z J hw _ hL hI hF hep _ hS => by
    subst hw hep
    obtain ⟨lvl, hS⟩ := hS
    iintro HZ HJ #Hs
    imod (chase_issueLR (GF := GF) (A ls.st.w) (hA lvl ls.st hS) hl t ls c f Z J rfl hL hI hF) $$ HZ HJ Hs with
      ⟨%I', %F', %Z', %J', %Lc, %⟨hL', hI', hF', -, hh, hch, hlast⟩, HZ, HJ, HL⟩
    imod (fin_all (GF := GF) (W := W) (J := J')) $$ HJ with ⟨%J₂, %Zs, %hJ2, HJ, HF⟩
    obtain ⟨hJ2, hZs⟩ := hJ2
    imodintro
    iexists I', F', Z', J₂
    iframe HZ HJ
    isplitl []
    · ipureintro; exact ⟨hL', hI', by rw [hJ2, hF']⟩
    · iexists Lc, Zs
      isplit
      · ipureintro
        exact ⟨hh, hch.imp fun _ _ h => h.mono fun _ _ ⟨g, hg⟩ => ⟨g, (hZs _).2 (by rw [← hF']; exact hg)⟩, hlast⟩
      · isplitl [HF]
        · iexact HF
        · iexact HL

end Law

end Lodger

end BorrowCheck.BL.Islands2
