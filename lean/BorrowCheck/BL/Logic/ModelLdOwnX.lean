module

public import BorrowCheck.BL.Logic.ModelLdOwnSeat
public import BorrowCheck.BL.Logic.ModelLdBrkIn

@[expose] public noncomputable section

/-! The owner's laws of `RegLR` in the X-form: the guards of `retag` (edit → inert), `dropShow` and `kill` read
    through the log in hand (`finOf Zs`, put inside the registry's log by `fin_lookup_listL`); `own_dead` gives an
    unfolding through the whole log (`fin_all`). -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (le settles)

namespace Lodger

section Gen

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C]
  [RegLG GF C] [Liens W C] [Laws W C] [LienLaws W C] (interp : C → W → LPropI GF C)

theorem lg_of_fin {ls : LSt W C} {J : NMap (Slot × C × Finset (End C))} {Zs : List (Slot × C × Finset (End C))}
    (hF : ls.F = IssF J) (hZs : ∀ t c, IslandsI.finOf Zs t c → Seat.LJ (IssF J) t c) :
    ∀ t c, IslandsI.finOf Zs t c → ls.Lg t c := fun t c h => by
  show Seat.LJ ls.F t c
  rw [hF]; exact hZs t c h

/-- An own key on a dead atom: its code unfolds, through log entries and deaths now in hand, to a code that settles
    and is below the promise in every future. -/
theorem own_dead_lawLRX {w : W} {s : Slot} {c p : C} {R0 : IProp GF} (hd : dead w s.atom) :
    (tok (End.key s .own c p) R0 : LPropI GF C) ⊢
      updLR interp w (tok (End.key s .own c p) iprop(R0 ∗
        ∃ a : C × List (Slot × C × Finset (End C)) × List Atom,
          ⌜Codes.unf (W := W) (IslandsI.finOf a.2.1) (· ∈ a.2.2) c a.1 ∧ (∀ m ∈ a.2.2, dead w m) ∧
            ∀ v, IWorld.le w v → settles v a.1 ∧ le v a.1 p⌝ ∧ evFinL (GF := GF) (W := W) a.2.1)) :=
  updLR_tok interp fun _ he => regLR_ghost interp fun ls Z J E hw hO hL hI hF _ _ => by
    subst hw
    obtain ⟨i, hi, hkd, hke, -⟩ := hL.inv.part.key_agree s .own c p (.inl (hO he))
    have hk' : i.kind = .key .own ∧ i.code = c ∧ i.prom = p := by
      unfold Isl.keyEnd at hke
      rcases hkk : i.kind with (_ | _ | _) | _ <;> rw [hkk] at hke <;> simp_all
    obtain ⟨hk0, rfl, rfl⟩ := hk'
    obtain ⟨R, hR, hset⟩ := hL.base.inv.part.ownDead s i hi hk0 hkd hd
    obtain ⟨Ds, hDs, hR'⟩ := Laws.unf_fin hR
    iintro HZ HJ HE HR0
    imod (fin_all (GF := GF) (W := W) (J := J)) $$ HJ with ⟨%J2, %Zs, %hJ2, HJ, HL⟩
    obtain ⟨hJ2, hZs⟩ := hJ2
    have hmono : ∀ t c', ls.Lg t c' → IslandsI.finOf Zs t c' := fun t c' ⟨f, hf⟩ => ⟨f, (hZs _).2 (hF ▸ hf)⟩
    imodintro
    iexists ls.I, ls.F, Z, J2
    iframe HZ HJ HE HR0
    isplitl []
    · ipureintro; exact ⟨hL, hI, by rw [hJ2, hF]⟩
    · iexists (R, Zs, Ds)
      isplit
      · ipureintro; exact ⟨Laws.unf_mono hmono (fun _ h => h) hR', hDs, hset⟩
      · unfold evFinL; iexact HL

/-- `edit → inert` with the guard read through the log in hand. -/
theorem retag_inert_lawLRX {w : W} {s : Slot} {c p : C} {Zs : List (Slot × C × Finset (End C))} {Ds : List Atom}
    (hc : InertX (IslandsI.finOf Zs) (· ∈ Ds) w s c p) (hD : ∀ m ∈ Ds, dead w m)
    (hX : ∀ (P_O : Finset (End C)) (ls : LSt W C) (i : Isl C), LInvV ls → ls.st.RetagPreX ls.Lg s i .inert →
      i.keyEnd s ∉ P_O → P_O ⊆ ls.st.O →
      RegX.XP (GF := GF) P_O ls.st ⊢ |==> RegX.XP P_O (ls.st.retag s i .inert)) :
    (tok (End.key s .edit c p) (evFinL (GF := GF) (W := W) Zs) : LPropI GF C) ⊢
      updLR interp w (tok (End.key s .inert c p) emp) :=
  updLR_step interp fun o g P_O ls H V J hd hPOo hw hO hL hA hF => by
    subst hw
    rw [tok_at]
    iintro HH HV HJ Hc HX ⟨%hg, HZs⟩
    subst hg
    icases (fin_lookup_listL (J := J) (Zs := Zs)) $$ HJ HZs with ⟨%hZs, HJ⟩
    have hP := hL.inv.part
    have hkO : End.key s .edit c p ∈ ls.st.O := by rw [hO]; simp
    have hko : End.key s .edit c p ∉ o := Finset.disjoint_singleton_right.1 hd
    obtain ⟨i, hi0, hkd, he, hop⟩ := hP.key_agree s .edit c p (.inl hkO)
    have hi : ls.st.get s = some i := hi0
    have hk' : i.kind = .key .edit ∧ i.code = c ∧ i.prom = p := by
      unfold Isl.keyEnd at he
      rcases hk : i.kind with (_ | _ | _) | _ <;> rw [hk] at he <;> simp_all
    obtain ⟨hk0, hkc, hkp⟩ := hk'
    have hpre1 : ls.st.RetagPreX ls.Lg s i .inert := by
      refine ⟨hi, he ▸ hkO, ?_⟩
      show match i.kind, Mode.inert with
        | .key .edit, .inert => InertX ls.Lg (dead ls.st.w) ls.st.w s i.code i.prom
        | .key .inert, .edit => True
        | .key .edit, .own => ¬ dead ls.st.w s.atom
        | .key .own, .edit => True
        | _, _ => False
      rw [hk0, hkc, hkp]; exact hc.mono (lg_of_fin hF hZs) hD (IWorld.le_refl _)
    set st1 := ls.st.retag s i .inert
    set i1 : Isl C := { i with kind := .key .inert }
    have htab1 : st1.tab = (ls.st.set s i1).tab := rfl
    have hget : ∀ t, st1.get t = if t = s then some i1 else ls.st.get t := fun t => St.get_upd hi htab1 t
    have hnl : End.key s .inert c p ∉ ls.st.O := fun h' => by
      obtain ⟨h1, -⟩ := hP.keyEnd_eq hi0 (.inl h') rfl
      rw [he] at h1; cases h1
    have hO1 : st1.O = o ∪ {End.key s .inert c p} := by
      show ls.st.O.erase (i.keyEnd s) ∪ {.key s .inert i.code i.prom} = _
      rw [he, hkc, hkp, hO]
      ext e
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro (⟨hne', h | h⟩ | h)
        · exact .inl h
        · exact absurd h hne'
        · exact .inr h
      · rintro (h | h)
        · exact .inl ⟨fun e' => hko (e' ▸ h), .inl h⟩
        · exact .inr h
    have hA' : Agree st1 H V := ⟨fun t r q hq => by
      obtain ⟨j, hj, h⟩ := hA.hole t r q hq
      by_cases ht : t = s
      · subst ht; rw [hi] at hj; cases hj
        rcases h.2.2 with ⟨-, -, h4⟩ | h4
        · exact absurd h4 hop
        · exact ⟨i1, by rw [hget, ite_eq_left rfl], h.1, h.2.1, .inr h4⟩
      · exact ⟨j, by rw [hget, ite_eq_right ht]; exact hj, h⟩, hA.view⟩
    have hcont : contents interp ls.st.w st1 = contents interp ls.st.w ls.st := by
      refine contents_congr (by rw [htab1, St.set_fst]) fun t => ?_
      rw [hget]
      by_cases ht : t = s
      · rw [ite_eq_left ht, ht, hi]; rfl
      · rw [ite_eq_right ht]
    imod (hX P_O ls i hL hpre1 (he ▸ fun h => hko (hPOo h)) (hO ▸ Finset.Subset.trans hPOo Finset.subset_union_left)) $$ HX with HX
    imodintro
    iexists st1, H, V, {End.key s .inert c p}
    rw [hcont]
    iframe HH HV HJ Hc HX
    isplitl []
    · ipureintro
      exact ⟨.retag _ _ _ hpre1, rfl, hO1,
        Finset.disjoint_singleton_right.2 fun h' => hnl (by rw [hO]; exact Finset.mem_union_left _ h'), rfl, hA'⟩
    · rw [tok_at]
      isplitr
      · ipureintro; rfl
      · iempintro

theorem drop_lawLRX {w : W} {s : Slot} {c p : C} {Zs : List (Slot × C × Finset (End C))} {Ds : List Atom}
    (hc : InertX (IslandsI.finOf Zs) (· ∈ Ds) w s c p) (hD : ∀ m ∈ Ds, dead w m)
    (hXr : ∀ (P_O : Finset (End C)) (ls : LSt W C) (i : Isl C), LInvV ls → ls.st.RetagPreX ls.Lg s i .inert →
      i.keyEnd s ∉ P_O → P_O ⊆ ls.st.O →
      RegX.XP (GF := GF) P_O ls.st ⊢ |==> RegX.XP P_O (ls.st.retag s i .inert))
    (hXd : ∀ (P_O : Finset (End C)) (ls : LSt W C) (i : Isl C), LInvV ls → ls.st.DropPre s i →
      i.keyEnd s ∉ P_O → P_O ⊆ ls.st.O →
      RegX.XP (GF := GF) P_O ls.st ⊢ |==> RegX.XP P_O (ls.st.drop s i)) :
    (tok (End.key s .edit c p) (evFinL (GF := GF) (W := W) Zs) : LPropI GF C) ⊢ updLR interp w emp :=
  (retag_inert_lawLRX interp hc hD hXr).trans <| (UpdG_mono (drop_inert_lawLR interp hXd)).trans UpdG_trans

/-- `dropShow` with the guard read through the log in hand. -/
theorem drop_show_lawLRX {w : W} {s : Slot} {c : C} {Zs : List (Slot × C × Finset (End C))} {Ds : List Atom}
    (hc : FundedOnX (IslandsI.finOf Zs) (· ∈ Ds) w c) (hD : ∀ m ∈ Ds, dead w m)
    (hX : ∀ (P_O : Finset (End C)) (ls : LSt W C) (i : Isl C), LInvV ls → ls.st.DropShowPreX ls.Lg s i →
      End.show s i.code ∉ P_O → P_O ⊆ ls.st.O →
      RegX.XP (GF := GF) P_O ls.st ⊢ |==> RegX.XP P_O (ls.st.dropShow s i)) :
    (tok (End.show s c) (evFinL (GF := GF) (W := W) Zs) : LPropI GF C) ⊢ updLR interp w emp :=
  updLR_step interp fun o g P_O ls H V J hd hPOo hw hO hL hA hF => by
    subst hw
    rw [tok_at]
    iintro HH HV HJ Hc HX ⟨%hg, HZs⟩
    subst hg
    icases (fin_lookup_listL (J := J) (Zs := Zs)) $$ HJ HZs with ⟨%hZs, HJ⟩
    have hP := hL.inv.part
    have hkO : End.show s c ∈ ls.st.O := by rw [hO]; simp
    have hko : End.show s c ∉ o := Finset.disjoint_singleton_right.1 hd
    obtain ⟨i, hi0, -, he, hop⟩ := hP.show_agree s c (.inl hkO)
    have hi : ls.st.get s = some i := hi0
    have hk' : i.kind = .show ∧ i.code = c := by
      unfold Isl.keyEnd at he
      rcases hk : i.kind with (_ | _ | _) | _ <;> rw [hk] at he <;> simp_all
    obtain ⟨hk0, hkc⟩ := hk'
    have hpre : ls.st.DropShowPreX ls.Lg s i :=
      ⟨hi, hk0, by rw [hkc]; exact hkO, by rw [hkc]; exact hc.mono (lg_of_fin hF hZs) hD (IWorld.le_refl _)⟩
    set i1 : Isl C := { i with keyed := false }
    have htab1 : (ls.st.dropShow s i).tab = (ls.st.set s i1).tab := rfl
    have hget : ∀ t, (ls.st.dropShow s i).get t = if t = s then some i1 else ls.st.get t :=
      fun t => St.get_upd hi htab1 t
    have hO1 : (ls.st.dropShow s i).O = o ∪ ∅ := by
      show ls.st.O.erase (.show s i.code) = _
      rw [hkc, hO, Finset.union_empty]
      ext e; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h | h⟩
        · exact h
        · exact absurd h h1
      · intro h; exact ⟨fun e' => hko (e' ▸ h), .inl h⟩
    have hcont : contents interp ls.st.w (ls.st.dropShow s i) = contents interp ls.st.w ls.st := by
      refine contents_congr (by rw [htab1, St.set_fst]) fun t => ?_
      rw [hget]
      by_cases ht : t = s
      · rw [ite_eq_left ht, ht, hi]; rfl
      · rw [ite_eq_right ht]
    imod (hX P_O ls i hL hpre (hkc ▸ fun h => hko (hPOo h)) (hO ▸ Finset.Subset.trans hPOo Finset.subset_union_left)) $$ HX with HX
    imodintro
    iexists ls.st.dropShow s i, H, V, ∅
    rw [hcont]
    iframe HH HV HJ Hc HX
    isplitl []
    · ipureintro
      exact ⟨.dropShow _ _ hpre, rfl, hO1, Finset.disjoint_empty_right o, rfl,
        unkey_agree hA hi hop hget rfl rfl rfl rfl rfl⟩
    · rw [emp_at]
      isplit
      · ipureintro; rfl
      · iempintro

variable {interp}

/-- `kill` with the guard read through the log in hand, supporting parked ends `P_O` and kill capability `K`. -/
theorem regLR_killX (R : IReq interp) {w : W} {O : Finset (End C)} {A : Finset Atom}
    {Zs : List (Slot × C × Finset (End C))} {K : IProp GF}
    (hK : ∀ e ∈ O, ReadyNewX (IslandsI.finOf Zs) (dead w ·) (IWorld.kill w A.toList)
      (Islands.Newly w (IWorld.kill w A.toList)) e)
    (hX : ∀ (P_O : Finset (End C)) (ls : LSt W C) (J : NMap (Slot × C × Finset (End C))),
      ls.st.w = w → ls.st.O = O ∪ P_O → Disjoint O P_O → LInvV ls → ls.F = IssF J →
      ghost_map_auth (RegG.γF GF) (DFrac.own 1) J ∗ RegX.XP (GF := GF) P_O ls.st ∗ K ⊢
        |==> (⌜∀ s i, ls.st.get s = some i → i.stage ≠ .gone → i.stage ≠ .opened → i.keyed = true →
            Islands.Newly ls.st.w (IWorld.kill ls.st.w A.toList) s.atom →
            (∀ e ∈ ls.st.O \ P_O, ReadyNewX ls.Lg (dead ls.st.w) (IWorld.kill ls.st.w A.toList)
              (Islands.Newly ls.st.w (IWorld.kill ls.st.w A.toList)) e) →
            (i.kind = .key .edit → Sat ls.Lg (dead ls.st.w) (IWorld.kill ls.st.w A.toList) i.code i.prom) ∧
            (i.kind = .key .own → ∃ R, Codes.unf (W := W) ls.Lg (dead ls.st.w) i.code R ∧
              Codes.le (IWorld.kill ls.st.w A.toList) R i.prom ∧
              ∀ v', IWorld.le (IWorld.kill ls.st.w A.toList) v' → Codes.settles v' R)⌝ ∗
          ghost_map_auth (RegG.γF GF) (DFrac.own 1) J ∗ RegX.XP P_O (ls.st.kill A) ∗ K)) :
    RegLR interp w O ∗ evFinL (GF := GF) (W := W) Zs ∗ K ⊢
      |==> (RegLR interp (IWorld.kill w A.toList) O ∗ K) := by
  unfold RegLR
  iintro ⟨⟨%ls, %P_O, %H, %V, %Z, %J, %E, %hh, HH, HV, HZ, HJ, HE, HGR, Hc, HX⟩, HZs, HK⟩
  obtain ⟨hw, hO, hdP, hL, hA, hI, hF, hE, hE1⟩ := hh
  icases (fin_lookup_listL (J := J) (Zs := Zs)) $$ HJ HZs with ⟨%hZs, HJ⟩
  subst hw
  have hnb_ent : RegX.XP (GF := GF) P_O ls.st ⊢
      iprop(⌜∀ e ∈ P_O, ∀ t, e ≠ End.busy t⌝ ∧ RegX.XP P_O ls.st) :=
    and_intro (RegX.xp_nobusy (GF := GF) P_O ls.st) .rfl
  icases hnb_ent $$ HX with ⟨%hnb, HX⟩
  imod (hX P_O ls J rfl hO hdP hL hF) $$ [HJ HX HK] with ⟨%hsl, HJ, HX, HK⟩
  · iframe
  have hbusy : ∀ s, End.busy s ∈ ls.st.O → ¬ Islands.Newly ls.st.w (IWorld.kill ls.st.w A.toList) s.atom := by
    intro s hs
    rw [hO] at hs
    rcases Finset.mem_union.1 hs with h1 | h2
    · exact hK _ h1
    · exact absurd rfl (hnb _ h2 s)
  have hK' : ∀ e ∈ ls.st.O \ P_O, ReadyNewX ls.Lg (dead ls.st.w) (IWorld.kill ls.st.w A.toList)
      (Islands.Newly ls.st.w (IWorld.kill ls.st.w A.toList)) e := by
    intro e he
    have heO : e ∈ O := by
      have ⟨h1, h2⟩ := Finset.mem_sdiff.1 he
      rw [hO] at h1
      exact (Finset.mem_union.1 h1).resolve_right h2
    exact (hK e heO).mono (lg_of_fin hF hZs) (fun _ h => h)
  have hL' : LInvV (ls.withSt (ls.st.kill A)) :=
    theorem_N_kill_weak hL hbusy fun s i hi hg hop hkd hN => hsl s i hi hg hop hkd hN hK'
  set v := IWorld.kill ls.st.w A.toList
  have hwv : IWorld.le ls.st.w v := IWorld.le_kill _ _
  set st' : St W C := ls.st.kill A
  have hc := contents_mono (interp := interp) (w := ls.st.w) (v := v) (st := ls.st) (st' := st') rfl
    fun _ _ _ _ _ _ => R.mono hwv
  have hG : GateLR (GF := GF) ls ⊢ GateLR (ls.withSt st') := .rfl
  have hx : RegX.XP (GF := GF) P_O (ls.st.kill A) ⊢ RegX.XP P_O (ls.withSt st').st := .rfl
  icases hG $$ HGR with HGR
  icases hx $$ HX with HX
  ihave Hc := hc $$ Hc
  have hc2 : contents interp v st' ⊢ contents interp v (ls.withSt st').st := .rfl
  icases hc2 $$ Hc with Hc
  imodintro
  iframe HK
  iexists ls.withSt st', P_O, H, V, Z, J, E
  iframe HH HV HZ HJ HE HGR Hc HX
  ipureintro
  refine ⟨rfl, hO, hdP, hL', ⟨fun s r p hp => ?_, hA.view⟩, hI, hF, hE, hE1⟩
  obtain ⟨i, hi, h1, h2, h4⟩ := hA.hole s r p hp
  exact ⟨i, hi, h1, h2, h4.imp_right fun ⟨a, k, b⟩ => ⟨a, k, IWorld.le_trans b hwv⟩⟩

end Gen

section SeatS

open Seat SeatCodes

variable {W C X : Type} [IWorld W] [Codes W C] [DecidableEq C] [SeatCodes C X] [DecidableEq X]
  [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)] [Laws W C] [Liens W C] {GF : BundledGFunctors} [RegG GF W C]
  [RegXExtra GF W C] [RegLG GF C] [LienLaws W C]

local instance regXSeatOwnX : RegX GF W C := regXSeat

variable (interp : C → W → LPropI GF C)

theorem own_dead_lawLRXS {w : W} {s : Slot} {c p : C} {R0 : IProp GF} (hd : dead w s.atom) :
    (tok (End.key s .own c p) R0 : LPropI GF C) ⊢
      updLR interp w (tok (End.key s .own c p) iprop(R0 ∗
        ∃ a : C × List (Slot × C × Finset (End C)) × List Atom,
          ⌜Codes.unf (W := W) (IslandsI.finOf a.2.1) (· ∈ a.2.2) c a.1 ∧ (∀ m ∈ a.2.2, dead w m) ∧
            ∀ v, IWorld.le w v → settles v a.1 ∧ le v a.1 p⌝ ∧ evFinL (GF := GF) (W := W) a.2.1)) :=
  own_dead_lawLRX interp hd

theorem drop_lawLRXS {w : W} {s : Slot} {c p : C} {Zs : List (Slot × C × Finset (End C))} {Ds : List Atom}
    (hc : InertX (IslandsI.finOf Zs) (· ∈ Ds) w s c p) (hD : ∀ m ∈ Ds, dead w m) :
    (tok (End.key s .edit c p) (evFinL (GF := GF) (W := W) Zs) : LPropI GF C) ⊢ updLR interp w emp :=
  drop_lawLRX interp hc hD (fun _ _ _ hL hp hne hPO => seat_retagP hL (.inl rfl) hp hne hPO)
    fun _ _ _ hL hp hne hPO => seat_dropP hL hp hne hPO

theorem drop_show_lawLRXS {w : W} {s : Slot} {c : C} {Zs : List (Slot × C × Finset (End C))} {Ds : List Atom}
    (hc : FundedOnX (IslandsI.finOf Zs) (· ∈ Ds) w c) (hD : ∀ m ∈ Ds, dead w m) :
    (tok (End.show s c) (evFinL (GF := GF) (W := W) Zs) : LPropI GF C) ⊢ updLR interp w emp :=
  drop_show_lawLRX interp hc hD fun _ _ _ hL hp hne hPO => seat_dropShowP hL hp hne hPO

variable {interp}

theorem regLR_killXS (R : IReq interp) {w : W} {O : Finset (End C)} {A : Finset Atom}
    {Zs : List (Slot × C × Finset (End C))} {κ : RegXExtra.KillCap (GF := GF) (W := W) (C := C)}
    (hκ : RegXExtra.KillOk (GF := GF) (W := W) (C := C) κ w A)
    (hK : ∀ e ∈ O, ReadyNewX (IslandsI.finOf Zs) (dead w ·) (IWorld.kill w A.toList)
      (Islands.Newly w (IWorld.kill w A.toList)) e) :
    RegLR interp w O ∗ evFinL (GF := GF) (W := W) Zs ∗ RegXExtra.KillR (GF := GF) (W := W) (C := C) κ ⊢
      |==> (RegLR interp (IWorld.kill w A.toList) O ∗ RegXExtra.KillR (GF := GF) (W := W) (C := C) κ) :=
  regLR_killX R hK fun P_O ls J hw hO _ hL hF => by
    rw [regXSeat_XP, regXSeat_XP]
    iintro ⟨HJ, ⟨HX, HE⟩, HK⟩
    imod (seatX_world (v := IWorld.kill ls.st.w A.toList)) $$ HX with HX
    have h1 : RegXExtra.EP (GF := GF) P_O ls.nv.st = RegXExtra.EP P_O ls.st := RegXExtra.ep_views _ _ _
    have h2 : RegXExtra.EP (GF := GF) P_O (ls.nv.st.kill A) = RegXExtra.EP P_O (ls.st.kill A) :=
      RegXExtra.ep_views P_O (ls.st.kill A) []
    have hIL : InvLog ls.nv.st (fun t c => ∃ f, (t, c, f) ∈ IssF J) := by
      have h := hL.base.inv
      have hLg : ls.nv.Lg = fun t c => ∃ f, (t, c, f) ∈ IssF J := by
        funext t c; show Seat.LJ ls.F t c = _; rw [hF]; rfl
      rwa [hLg] at h
    rw [← h1]
    imod (RegXExtra.ep_kill (hw ▸ hκ) hIL hL.base.exactAll (hO ▸ Finset.subset_union_right)) $$ [HJ HE HK] with
      ⟨%hsl, HJ, HE, HK⟩
    · iframe
    rw [h2]
    imodintro
    have hstK : ({ ls.st with w := IWorld.kill ls.st.w A.toList } : St W C) = ls.st.kill A := rfl
    rw [hstK]
    iframe HJ HX HE HK
    ipureintro
    intro s i hi hg hop hkd hN hO'
    have hLg : ls.Lg = fun t c => ∃ f, (t, c, f) ∈ IssF J := by
      funext t c; show Seat.LJ ls.F t c = _; rw [hF]; rfl
    rw [hLg] at hO' ⊢
    exact hsl s i hi hg hop hkd hN hO'

end SeatS

end Lodger

end BorrowCheck.BL.Islands2
