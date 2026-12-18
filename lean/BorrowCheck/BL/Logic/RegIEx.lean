module

public import BorrowCheck.BL.Logic.RegIExBase
public import BorrowCheck.BL.Logic.ModelLdInst
public import BorrowCheck.BL.Logic.ModelLdHeadInst
public import BorrowCheck.BL.Logic.ModelLdDead
public import BorrowCheck.BL.Logic.ModelLdTLNLA
public import BorrowCheck.BL.Logic.ModelLdTLNUA
public import BorrowCheck.BL.Logic.ModelLdAlloc

@[expose] public noncomputable section

/-! L3: realization of `IslandsEx` and `IslandsTokBind` over `ClLR` with `regXExtraEx`
    (`islandsExModelLR`), plus initialization `clEx_initRdI` from `InitLR ∗ InitEx`. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Iris.Std Timed
open Islands (IWorld Newly)
open Islands.IWorld (dead)
open Islands2 (Codes Laws ExCodes ExLaws ReadyOnLiveX ReadyLiveX ProtF Pin RegG IReq NMap St Isl End
  Stage Kind Mode ExEntry FrameRec RegExG InitEx StackTopEx ExHalves ExOwned DeadExs ExState ExPure
  MStOk FrameOk StackOk StoredInv HSlotOk ReadyEntry ReadySetInv needReadyB needReadyB_iff framesO
  mem_framesO framesOwned mem_framesOwned KeyInStar KeyInEndsIn SealedEnd sealedEnd_mono_world
  sealedEnd_le_set sealedEnd_congr AccEndFrom AccEnd accEndFrom_not_sealed accEndFrom_mono_root
  accEndFrom_union_elim accEndFrom_framesO_elim KAccFrom kAccFrom_to_accEndFrom kAccFrom_not_sealed
  kAccFrom_le_set kAccFrom_world accEndFrom_split_kAccFrom BindNested bindNested_exSafe
  bindNested_keyIn_exIn fresh_mod4_0 fresh_mod4_1 readyLiveX_of_accEndFrom key_in_P_O_or_ready_live
  readySetInv_lookup readySetInv_world frameOk_world fin_lookup_list_ex extract_readyOrSealed
  regXSeat regXExtraEx regXSeat_XP instIslandsExTokEx storeBindReq_of_exBindInterp lookup_ne_none_mem
  deadSat)
open Islands2.Lodger (RegLR RegLG LSt LInvV Liens LienLaws GateLR theorem_N theorem_N_kill_weak evFinL
  seatX_world)
open Islands2.Seat (SeatCodes)

section ExModel

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [ExCodes World C]
  [RegG GF World C] [RegLG GF C] [Liens World C] [Laws World C] [LienLaws World C]
  [ExLaws World C] [RegExG GF C]
  {X : Type} [SeatCodes C X] [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)]

local instance regXExtraExI : Islands2.RegXExtra GF World C := regXExtraEx
local instance regXSeatExI : Islands2.RegX GF World C := regXSeat
local instance islandsExTokExI : IslandsExTok GF := instIslandsExTokEx (C := C)

/-- `IslandsTokBind` for `tokModelLR` + `regXExtraEx`: `KeyR = SlotBind s ∅`, `ClaimR = ClaimBind s ∅`. -/
theorem instIslandsTokBindEx :
    letI : Islands2.RegXExtra GF World C := regXExtraEx
    letI : IslandsExTok GF := instIslandsExTokEx (C := C)
    IslandsTokBind GF C :=
  letI : Islands2.RegXExtra GF World C := regXExtraEx
  letI : IslandsExTok GF := instIslandsExTokEx (C := C)
  ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩

local instance islandsTokBindExI : IslandsTokBind GF C := instIslandsTokBindEx

/-! ## Pure & BI helpers -/

private theorem mem_of_lookup_some {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {a : α} {b : β}, l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by cases h
  | (k, v) :: l, a, b, h => by
    simp only [List.lookup_cons] at h
    by_cases hk : a == k
    · rw [hk] at h; cases h; rw [beq_iff_eq.1 hk]; exact List.mem_cons_self
    · rw [Bool.eq_false_iff.2 hk] at h; exact List.mem_cons_of_mem _ (mem_of_lookup_some h)

private theorem le_foldr_max : ∀ (l : List Nat) (a : Nat), a ∈ l → a ≤ l.foldr max 0
  | [], _, h => by cases h
  | x :: l, a, h => by
    rcases List.mem_cons.1 h with rfl | h'
    · simp
    · exact le_trans (le_foldr_max l a h') (by simp)

private theorem sep_elim_at_r {α : Type} [DecidableEq α] {A : IProp GF} {P Q : Graded α (IProp GF)}
    {R : IProp GF} {f : Finset α}
    (h : ∀ f₁ f₂, f = f₁ ∪ f₂ → Disjoint f₁ f₂ → A ∗ P f₁ ∗ Q f₂ ⊢ R) :
    A ∗ (Graded.sep P Q) f ⊢ R :=
  sep_comm.1.trans (wand_elim (Graded.sep_elim_at fun f₁ f₂ hf hd =>
    wand_intro (sep_comm.1.trans (h f₁ f₂ hf hd))))

private theorem clLR_embed_list {interp : C → tProp GF C} {α : Type} {Φ : α → IProp GF}
    {l : List α} {w : World} {P : tProp GF C} :
    ([∗list] x ∈ l, Φ x) ∗ ClLR interp w P ⊢ ClLR interp w iprop(([∗list] x ∈ l, liftI (Φ x)) ∗ P) :=
  clLR_embed.2.trans (clLR_mono (sep_mono_left liftI_bigSepLR.1))

private theorem bigSepL_perm {α : Type} {Φ : α → IProp GF} {l₁ l₂ : List α} (hp : l₁.Perm l₂) :
    ([∗list] x ∈ l₁, Φ x) ⊢ [∗list] x ∈ l₂, Φ x := by
  induction hp with
  | nil => exact .rfl
  | cons _ _ ih =>
    exact (BigSepL.bigSepL_cons (Φ := fun _ x => Φ x)).1.trans <|
      (sep_mono_right ih).trans (BigSepL.bigSepL_cons (Φ := fun _ x => Φ x)).2
  | swap _ _ _ =>
    exact (BigSepL.bigSepL_cons (Φ := fun _ x => Φ x)).1.trans <|
      (sep_mono_right (BigSepL.bigSepL_cons (Φ := fun _ x => Φ x)).1).trans <|
      sep_left_comm.1.trans <|
      (sep_mono_right (BigSepL.bigSepL_cons (Φ := fun _ x => Φ x)).2).trans
        (BigSepL.bigSepL_cons (Φ := fun _ x => Φ x)).2
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem bigSepL_append {α : Type} {Φ : α → IProp GF} :
    ∀ (l₁ l₂ : List α), ([∗list] x ∈ l₁, Φ x) ∗ ([∗list] x ∈ l₂, Φ x) ⊢ [∗list] x ∈ (l₁ ++ l₂), Φ x
  | [], _ => sep_elim_right
  | _ :: l₁, l₂ =>
    (sep_mono_left (BigSepL.bigSepL_cons (Φ := fun _ x => Φ x)).1).trans <|
      sep_assoc.1.trans <|
      (sep_mono_right (bigSepL_append l₁ l₂)).trans
        (BigSepL.bigSepL_cons (Φ := fun _ x => Φ x)).2

private theorem bigSepL_union_disj {α : Type} [DecidableEq α] {Φ : α → IProp GF}
    {S₁ S₂ : Finset α} (hd : Disjoint S₁ S₂) :
    ([∗list] x ∈ S₁.toList, Φ x) ∗ ([∗list] x ∈ S₂.toList, Φ x) ⊢
      [∗list] x ∈ (S₁ ∪ S₂).toList, Φ x := by
  have hperm : (S₁.toList ++ S₂.toList).Perm (S₁ ∪ S₂).toList :=
    (List.perm_ext_iff_of_nodup
      (List.nodup_append.2 ⟨S₁.nodup_toList, S₂.nodup_toList, fun x hx y hy hxy =>
        Finset.disjoint_left.1 hd (Finset.mem_toList.1 hx) (Finset.mem_toList.1 (hxy ▸ hy))⟩)
      (S₁ ∪ S₂).nodup_toList).2 fun x => by simp
  exact (bigSepL_append S₁.toList S₂.toList).trans (bigSepL_perm hperm)

private theorem bigSepL_mem_extract {α : Type} {Φ : α → IProp GF} {x : α} :
    ∀ {l : List α}, x ∈ l → ([∗list] y ∈ l, Φ y) ⊢ Φ x ∗ True
  | [], h => by cases h
  | y :: l, h => by
    rcases List.mem_cons.1 h with rfl | h'
    · exact (BigSepL.bigSepL_cons (Φ := fun _ z => Φ z)).1.trans (sep_mono_right true_intro)
    · exact (BigSepL.bigSepL_cons (Φ := fun _ z => Φ z)).1.trans <|
        (sep_mono true_intro (bigSepL_mem_extract h')).trans <|
          sep_comm.1.trans (sep_assoc.1.trans (sep_mono_right true_intro))

private theorem exAtom_to_dead_list :
    ∀ (l : List Atom) (M_ex : NMap Bool),
      ghost_map_auth (RegExG.γ_ex GF (C := C)) (DFrac.own 1) M_ex ∗
      ([∗list] a ∈ l, IslandsExTok.ExAtom (GF := GF) a) ⊢
        |==> ∃ (M_ex' : NMap Bool),
          ⌜∀ x, get? M_ex' x ≠ none → get? M_ex x ≠ none ∨ x ∈ l⌝ ∗
          ghost_map_auth (RegExG.γ_ex GF (C := C)) (DFrac.own 1) M_ex' ∗
          ([∗list] a ∈ l, IslandsExTok.DeadEx (GF := GF) a)
  | [], M_ex => by
    iintro ⟨Hex, -⟩
    imodintro
    iexists M_ex
    iframe Hex
    isplitl []
    · ipureintro; intro _ h; exact .inl h
    · iempintro
  | a :: l, M_ex => by
    iintro ⟨Hex, Hlist⟩
    icases (BigSepL.bigSepL_cons (Φ := fun _ b => IslandsExTok.ExAtom (GF := GF) b)).1 $$ Hlist with ⟨Ha, Hrest⟩
    have ha_un : IslandsExTok.ExAtom (GF := GF) a ⊢
        ghost_map_elem (H := NMap) (RegExG.γ_ex GF (C := C)) (DFrac.own 1) a false := .rfl
    icases ha_un $$ Ha with Ha
    imod (ghost_map_update (GF := GF) (K := Atom) (V := Bool) (H := NMap) true) $$ Hex Ha with ⟨Hex, Ha⟩
    imod (ghost_map_elem_persist (GF := GF) (K := Atom) (V := Bool) (H := NMap)
      (RegExG.γ_ex GF (C := C)) a (DFrac.own 1) true) $$ Ha with #Hd
    imod (exAtom_to_dead_list l (insert M_ex a true)) $$ [Hex Hrest] with ⟨%M_ex', %hdom, Hex, #Hrest_d⟩
    · iframe Hex Hrest
    imodintro
    iexists M_ex'
    iframe Hex
    isplitl []
    · ipureintro
      intro x hx
      rcases hdom x hx with h1 | h2
      · rw [LawfulPartialMap.get?_insert] at h1
        by_cases hax : a = x
        · subst hax; exact .inr List.mem_cons_self
        · rw [ite_eq_right hax] at h1; exact .inl h1
      · exact .inr (List.mem_cons_of_mem _ h2)
    · iapply (BigSepL.bigSepL_cons (Φ := fun _ b => IslandsExTok.DeadEx (GF := GF) b)).2
      isplitr
      · iexact Hd
      · iexact Hrest_d

private theorem deadEx_union_list {D₁ D₂ : Finset Atom} :
    ∀ (l : List Atom), (∀ b ∈ l, b ∈ D₁ ∨ b ∈ D₂) →
      ([∗list] b ∈ D₁.toList, IslandsExTok.DeadEx (GF := GF) b) ∗
      ([∗list] b ∈ D₂.toList, IslandsExTok.DeadEx (GF := GF) b) ⊢
        [∗list] b ∈ l, IslandsExTok.DeadEx (GF := GF) b
  | [], _ => Affine.affine
  | b :: l, hmem => by
    iintro ⟨#H1, #H2⟩
    iapply (BigSepL.bigSepL_cons (Φ := fun _ c => IslandsExTok.DeadEx (GF := GF) c)).2
    isplitr
    · rcases hmem b List.mem_cons_self with h1 | h2
      · iapply (Islands2.bigSepL_persistent_of_mem (Finset.mem_toList.2 h1)); iexact H1
      · iapply (Islands2.bigSepL_persistent_of_mem (Finset.mem_toList.2 h2)); iexact H2
    · iapply (deadEx_union_list l fun c hc => hmem c (List.mem_cons_of_mem _ hc)) $$ [H1 H2]
      iframe H1 H2

private theorem deadExs_insert {D_pers : Finset Atom} {a : Atom} :
    DeadExs (GF := GF) (C := C) D_pers ∗ IslandsExTok.DeadEx (GF := GF) a ⊢
      DeadExs (GF := GF) (C := C) (insert a D_pers) := by
  unfold DeadExs
  iintro ⟨#HD, #Ha⟩
  have h1 : ([∗list] b ∈ ({a} : Finset Atom).toList, IslandsExTok.DeadEx (GF := GF) b) ⊢
      [∗list] b ∈ ({a} : Finset Atom).toList,
        ghost_map_elem (H := NMap) (RegExG.γ_ex GF (C := C)) DFrac.discard b true := .rfl
  have h2 : IslandsExTok.DeadEx (GF := GF) a ⊢
      [∗list] b ∈ ({a} : Finset Atom).toList, IslandsExTok.DeadEx (GF := GF) b := by
    rw [Finset.toList_singleton]
    exact (BigSepL.bigSepL_singleton (Φ := fun _ b => IslandsExTok.DeadEx (GF := GF) b)).2
  ihave #HaL := h2 $$ Ha
  iapply (deadEx_union_list (D₁ := D_pers) (D₂ := {a}) (insert a D_pers).toList fun b hb => by
    rcases Finset.mem_insert.1 (Finset.mem_toList.1 hb) with rfl | h'
    · exact .inr (Finset.mem_singleton_self _)
    · exact .inl h') $$ [HD HaL]
  iframe HD HaL

private theorem readySetInv_union_list {st : St World C} {R₁ R₂ : Finset (Slot × Atom)} :
    ∀ (l : List (Slot × Atom)), (∀ p ∈ l, p ∈ R₁ ∨ p ∈ R₂) →
      ([∗list] p ∈ R₁.toList, ReadyEntry (GF := GF) st p) ∗
      ([∗list] p ∈ R₂.toList, ReadyEntry (GF := GF) st p) ⊢
        [∗list] p ∈ l, ReadyEntry (GF := GF) st p
  | [], _ => Affine.affine
  | p :: l, hmem => by
    iintro ⟨#H1, #H2⟩
    iapply (BigSepL.bigSepL_cons (Φ := fun _ t => ReadyEntry (GF := GF) st t)).2
    isplitr
    · rcases hmem p List.mem_cons_self with h1 | h2
      · iapply (Islands2.bigSepL_persistent_of_mem (Finset.mem_toList.2 h1)); iexact H1
      · iapply (Islands2.bigSepL_persistent_of_mem (Finset.mem_toList.2 h2)); iexact H2
    · iapply (readySetInv_union_list l fun t ht => hmem t (List.mem_cons_of_mem _ ht)) $$ [H1 H2]
      iframe H1 H2

private theorem readySetInv_union {st : St World C} {R₁ R₂ : Finset (Slot × Atom)} :
    ReadySetInv (GF := GF) st R₁ ∗ ReadySetInv (GF := GF) st R₂ ⊢
      ReadySetInv (GF := GF) st (R₁ ∪ R₂) :=
  readySetInv_union_list (R₁ ∪ R₂).toList fun _ hp => Finset.mem_union.1 (Finset.mem_toList.1 hp)

private theorem readySetInv_of_list {st : St World C} {P : IProp GF} [Persistent P] :
    ∀ (l : List (Slot × Atom)), (∀ p ∈ l, P ⊢ ReadyEntry (GF := GF) st p) →
      P ⊢ [∗list] p ∈ l, ReadyEntry (GF := GF) st p
  | [], _ => Affine.affine
  | p :: l, h => by
    iintro #HP
    iapply (BigSepL.bigSepL_cons (Φ := fun _ t => ReadyEntry (GF := GF) st t)).2
    isplitr
    · iapply (h p List.mem_cons_self); iexact HP
    · iapply (readySetInv_of_list l fun t ht => h t (List.mem_cons_of_mem _ ht)); iexact HP

private theorem ep_eq_exState {P_O : Finset (End C)} {st : St World C} :
    @Islands2.RegXExtra.EP GF World C _ _ _ _ inferInstance regXExtraExI P_O st =
      ExState (GF := GF) P_O st := rfl

private theorem insert_stored_list {st : St World C} {d_top : Nat}
    {H_top O_cur U_top : Finset Atom} {w_top : World} {Fs : List (FrameRec C)} {s_b : Slot} :
    ∀ (l : List Atom) (M_st : NMap (ExEntry C)),
      MStOk st M_st d_top H_top O_cur U_top w_top Fs →
      (∀ a ∈ l, StoredInv st s_b a) →
      ghost_map_auth (RegExG.γ_st GF (C := C)) (DFrac.own 1) M_st ⊢
        |==> ∃ (M_st' : NMap (ExEntry C)),
          ⌜MStOk st M_st' d_top H_top O_cur U_top w_top Fs ∧
            (∀ k s a, get? M_st (4 * k) = some (.stored s a) → get? M_st' (4 * k) = some (.stored s a)) ∧
            (∀ a ∈ l, ∃ k, get? M_st' (4 * k) = some (.stored s_b a)) ∧
            (∀ t, get? M_st' (4 * t + 2) = get? M_st (4 * t + 2) ∧
                  get? M_st' (4 * t + 3) = get? M_st (4 * t + 3))⌝ ∗
          ghost_map_auth (RegExG.γ_st GF (C := C)) (DFrac.own 1) M_st' ∗
          [∗list] a ∈ l, IslandsExTok.StoredEx (GF := GF) s_b a
  | [], M_st, hM, _ => by
    iintro Hst
    imodintro
    iexists M_st
    iframe Hst
    isplitl []
    · ipureintro; exact ⟨hM, fun _ _ _ h => h, fun _ h => (by cases h), fun _ => ⟨rfl, rfl⟩⟩
    · iempintro
  | a :: l, M_st, hM, hS => by
    iintro Hst
    obtain ⟨k, hk⟩ := fresh_mod4_0 M_st
    imod (ghost_map_insert_persist (GF := GF) (K := Nat) (V := ExEntry C) (H := NMap)
      (4 * k) (ExEntry.stored s_b a) hk) $$ Hst with ⟨Hst, #He⟩
    set M1 := insert M_st (4 * k) (ExEntry.stored s_b a)
    have hM1 : MStOk st M1 d_top H_top O_cur U_top w_top Fs := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hM.top
      · intro k' s' a' hm
        rw [LawfulPartialMap.get?_insert] at hm
        by_cases hkk : 4 * k = 4 * k'
        · rw [ite_eq_left hkk] at hm; cases hm; exact hS a List.mem_cons_self
        · rw [ite_eq_right hkk] at hm; exact hM.stored k' s' a' hm
      · intro fr hfr
        rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hM.frames_in fr hfr
      · intro k' d₀ H₀ O₀ U₀ w₀ d H U w_e O H_hv hm
        rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)] at hm
        exact hM.frames_out k' d₀ H₀ O₀ U₀ w₀ d H U w_e O H_hv hm
      · intro t ht
        obtain ⟨B, hB⟩ := hM.slot_dom t ht
        exact ⟨B, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hB⟩
      · intro t ht
        obtain ⟨h2, h3⟩ := hM.slot_none t ht
        exact ⟨by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact h2,
          by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact h3⟩
    imod (insert_stored_list l M1 hM1 fun b hb => hS b (List.mem_cons_of_mem _ hb)) $$ Hst with
      ⟨%M_st', %hrec, Hst, Hrest⟩
    obtain ⟨hM', hmono, hnew, hbind_eq⟩ := hrec
    imodintro
    iexists M_st'
    iframe Hst
    isplitl []
    · ipureintro
      refine ⟨hM', fun k' s' a' hm => hmono k' s' a' (by
          rw [LawfulPartialMap.get?_insert]
          by_cases hkk : 4 * k = 4 * k'
          · rw [← hkk, hk] at hm; cases hm
          · rw [ite_eq_right hkk]; exact hm),
        fun b hb => by
          rcases List.mem_cons.1 hb with rfl | hb'
          · exact ⟨k, hmono k s_b b (by rw [LawfulPartialMap.get?_insert, ite_eq_left rfl])⟩
          · exact hnew b hb',
        fun t => ⟨by rw [(hbind_eq t).1, LawfulPartialMap.get?_insert, ite_eq_right (by omega)],
          by rw [(hbind_eq t).2, LawfulPartialMap.get?_insert, ite_eq_right (by omega)]⟩⟩
    · iapply (BigSepL.bigSepL_cons (Φ := fun _ b => IslandsExTok.StoredEx (GF := GF) s_b b)).2
      iframe Hrest
      have hEx : ghost_map_elem (H := NMap) (RegExG.γ_st GF (C := C)) DFrac.discard (4 * k)
          (ExEntry.stored (C := C) s_b a) ⊢ IslandsExTok.StoredEx (GF := GF) s_b a :=
        exists_intro (Ψ := fun k : Nat => ghost_map_elem (H := NMap) (RegExG.γ_st GF (C := C))
          DFrac.discard (4 * k) (ExEntry.stored (C := C) s_b a)) k
      iapply hEx $$ He

open Classical in
/-- Extract `∀ a ∈ S, ∃ s_b k, s_b.atom ∉ w.dead ∧ get? M_st (4 * k) = some (.stored s_b a)` from
    `Hst` and persistent `LiveDebts w S` without consuming `Hst`. -/
private theorem extract_liveDebts {M_st : NMap (ExEntry C)} {w : World} {S : Finset Atom} :
    ghost_map_auth (RegExG.γ_st GF (C := C)) (DFrac.own 1) M_st ∗ LiveDebts (GF := GF) w S ⊢
      ⌜∀ a ∈ S, ∃ s_b : Slot, s_b.atom ∉ w.dead ∧ ∃ k : Nat, get? M_st (4 * k) = some (.stored s_b a)⌝ ∗
      ghost_map_auth (RegExG.γ_st GF (C := C)) (DFrac.own 1) M_st := by
  let Φ : Prop := ∀ a ∈ S, ∃ s_b : Slot, s_b.atom ∉ w.dead ∧ ∃ k : Nat, get? M_st (4 * k) = some (.stored s_b a)
  by_cases h : Φ
  · iintro ⟨Hst, -⟩; iframe Hst; ipureintro; exact h
  · dsimp only [Φ] at h
    push Not at h
    obtain ⟨a, haS, hbad⟩ := h
    have hF : ghost_map_auth (RegExG.γ_st GF (C := C)) (DFrac.own 1) M_st ∗ LiveDebts (GF := GF) w S ⊢ iprop(False) := by
      unfold LiveDebts
      iintro ⟨Hst, #HL⟩
      ihave #Ha := (Islands2.bigSepL_persistent_of_mem (Finset.mem_toList.2 haS)) $$ HL
      icases Ha with ⟨%s_b, %hnd, #Hst_ex⟩
      have hst_un : IslandsExTok.StoredEx (GF := GF) s_b a ⊢
          iprop(∃ k : Nat, ghost_map_elem (H := NMap) (RegExG.γ_st GF (C := C)) DFrac.discard (4 * k)
            (ExEntry.stored (C := C) s_b a)) := .rfl
      icases hst_un $$ Hst_ex with ⟨%k, #Hk⟩
      icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst Hk with %hm
      exact False.elim (hbad s_b hnd k hm)
    exact hF.trans false_elim

open Classical in
/-- Extract `BindsSub` binding containment from `Hst` and `J_rem w O_J` without consuming either. -/
private theorem extract_bindsSub {M_st : NMap (ExEntry C)} {H_halves : Finset Atom}
    {J_rem : tProp GF C} {w : World} {O_J : Finset (End C)} (hB : BindsSub H_halves J_rem) :
    ghost_map_auth (RegExG.γ_st GF (C := C)) (DFrac.own 1) M_st ∗ J_rem w O_J ⊢
      ⌜∀ e ∈ O_J, match e with
        | .key r _ _ _ | .show r _ =>
            ∃ B : Finset Atom, get? M_st (4 * r.nat + 2) = some (.slotBind B) ∧ B ⊆ H_halves
        | .claim r _ =>
            ∃ B : Finset Atom, get? M_st (4 * r.nat + 3) = some (.claimBind B) ∧ B ⊆ H_halves
        | .busy _ => True⌝ ∗
      (ghost_map_auth (RegExG.γ_st GF (C := C)) (DFrac.own 1) M_st ∗ J_rem w O_J) := by
  let Φ : Prop := ∀ e ∈ O_J, match e with
    | .key r _ _ _ | .show r _ =>
        ∃ B : Finset Atom, get? M_st (4 * r.nat + 2) = some (.slotBind B) ∧ B ⊆ H_halves
    | .claim r _ =>
        ∃ B : Finset Atom, get? M_st (4 * r.nat + 3) = some (.claimBind B) ∧ B ⊆ H_halves
    | .busy _ => True
  by_cases h : Φ
  · iintro ⟨Hst, HJ⟩; iframe Hst HJ; ipureintro; exact h
  · dsimp only [Φ] at h
    push Not at h
    obtain ⟨e, he, hbad⟩ := h
    have hF : ghost_map_auth (RegExG.γ_st GF (C := C)) (DFrac.own 1) M_st ∗ J_rem w O_J ⊢ iprop(False) := by
      refine (sep_mono_right (hB w O_J)).trans ?_
      iintro ⟨Hst, Hlist, -⟩
      icases (bigSepL_mem_extract (Finset.mem_toList.2 he)) $$ Hlist with ⟨He, -⟩
      cases e with
      | key r m c' p' =>
        have h1 : endBindSub (GF := GF) H_halves (.key r m c' p') ⊢
            iprop(∃ B : Finset Atom, ⌜B ⊆ H_halves⌝ ∗
              ghost_map_elem (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1) (4 * r.nat + 2)
                (ExEntry.slotBind (C := C) B)) := .rfl
        icases h1 $$ He with ⟨%B, %hsub, HB⟩
        icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst HB with %hget
        exact False.elim (hbad ⟨B, hget, hsub⟩)
      | «show» r c' =>
        have h1 : endBindSub (GF := GF) H_halves (.show r c') ⊢
            iprop(∃ B : Finset Atom, ⌜B ⊆ H_halves⌝ ∗
              ghost_map_elem (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1) (4 * r.nat + 2)
                (ExEntry.slotBind (C := C) B)) := .rfl
        icases h1 $$ He with ⟨%B, %hsub, HB⟩
        icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst HB with %hget
        exact False.elim (hbad ⟨B, hget, hsub⟩)
      | claim r p' =>
        have h1 : endBindSub (GF := GF) H_halves (.claim r p') ⊢
            iprop(∃ B : Finset Atom, ⌜B ⊆ H_halves⌝ ∗
              ghost_map_elem (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1) (4 * r.nat + 3)
                (ExEntry.claimBind (C := C) B)) := .rfl
        icases h1 $$ He with ⟨%B, %hsub, HB⟩
        icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst HB with %hget
        exact False.elim (hbad ⟨B, hget, hsub⟩)
      | busy _ => exact False.elim (hbad trivial)
    exact hF.trans false_elim

/-- Transfer `LInvV` across `w ↦ w.setHid S` (`w ≤ w'`, same `.dead` and `.le`). -/
private theorem lInvV_setHid {ls : LSt World C} (hL : LInvV ls) (S : Finset Atom) :
    LInvV (ls.withSt { ls.st with w := ls.st.w.setHid S }) := by
  set w' := ls.st.w.setHid S
  have hwv : IWorld.le ls.st.w w' := ls.st.w.le_setHid S
  have hD : ∀ a, dead ls.st.w a → dead w' a := fun _ h => h
  have hD_iff : ∀ a, dead w' a ↔ dead ls.st.w a := fun _ => Iff.rfl
  have hB := hL.base
  have hnv : (ls.withSt { ls.st with w := w' }).nv = ls.nv.withSt { ls.nv.st with w := w' } := rfl
  refine ⟨?_, fun s q hq => hL.views s q hq⟩
  rw [hnv]
  have hP := hB.inv.part
  have hInv' : Islands2.InvLog { ls.nv.st with w := w' } ls.nv.Lg := by
    refine ⟨{ hP with
      inert := fun s i hi hm => (hP.inert s i hi hm).mono (fun _ _ h => h) hD hwv
      unkeyed := fun s i hi hk => (hP.unkeyed s i hi hk).imp id
        (Or.imp id fun ⟨a, b, h⟩ => ⟨a, b, h.mono (fun _ _ h => h) hD hwv⟩)
      views := fun s q hq => hP.views s q hq
      out_alive := fun s i hi ho hd => hP.out_alive s i hi ho ((hD_iff _).1 hd)
      ownDead := fun s i hi hm hk hd => by
        obtain ⟨R, hR, h⟩ := hP.ownDead s i hi hm hk ((hD_iff _).1 hd)
        exact ⟨R, hR, fun v' hv' => h v' (IWorld.le_trans hwv hv')⟩ },
      fun s i c f hi hs => ⟨Laws.le_mono hwv (hB.inv.bound s i c f hi hs).1, (hB.inv.bound s i c f hi hs).2⟩,
      hB.inv.wf,
      fun s i hi hpl hd hk => (hB.inv.deadCode s i hi hpl ((hD_iff _).1 hd) hk).mono (fun _ _ h => h) hD hwv,
      hB.inv.live,
      hB.inv.rd.transfer rfl (fun y _ j hj => ⟨j, hj, rfl, rfl, hD_iff y.atom, fun _ => ⟨rfl, rfl⟩⟩)
        (fun s i hi hk hg => hB.inv.rd.shown s i hi hk hg),
      fun s i hi hg hk => (hB.inv.gone s i hi hg hk).mono (fun _ _ h => h) hD hwv,
      hB.inv.exact⟩
  refine ⟨hInv', hB.exactAll, hB.log,
    fun t c f hm i hi hk => (hB.finSat t c f hm i hi hk).mono (fun _ _ x => x) hD hwv,
    hB.clProm, hB.root,
    fun z hz hn hl => (hB.z1 z hz hn hl).imp fun i ⟨hi, hhs, hlk⟩ =>
      ⟨hi, hhs, by
        have hlk_c : ∀ {t B}, Islands2.Seat.Locked ls.nv.st t B →
            Islands2.Seat.Locked { ls.nv.st with w := w' } t B := by
          intro t B h
          induction h with
          | root hi hk hc => exact .root hi hk hc
          | key _ hi hc hj hk he ih => exact .key ih hi hc hj hk he
          | shown _ hi hc hj hk he ih => exact .shown ih hi hc hj hk he
          | claim _ hi hc he hd ih => exact .claim ih hi hc he hd
        exact hlk_c hlk⟩,
    hB.idx, hB.issTab, hB.cap⟩

private theorem le_killT (K : Finset Atom) (w : World) : w ≤ killT K w :=
  IWorld.le_kill (W := World) w K.toList

private theorem killT_empty_le (w : World) : killT ∅ w ≤ w := by
  refine ⟨fun _ _ h => h, fun x ⟨c, hc, hxc⟩ => ?_⟩
  rcases hc with hc | hc
  · exact w.dead_down hxc hc
  · simp at hc

private theorem killT_le_of_le_atom {w v : World} {a₀ a : Atom} (hwv : w ≤ v) (hle : v.le a₀ a) :
    killT {a₀} w ≤ killT {a} v :=
  killT_le_of_dead (le_trans hwv (le_killT {a} v)) ⟨a, .inr (by simp), hle⟩

private theorem killT_empty_le_any {w v : World} {K : Finset Atom} (hwv : w ≤ v) :
    killT ∅ w ≤ killT K v :=
  le_trans (killT_empty_le w) (le_trans hwv (le_killT K v))

/-- Key pure lemma: if a claim `u` is reached by `KAccFrom fr.O fr.w_e st M_st K (.claim u iu.prom)`
    and `u.atom ∈ fr.w_e.hid`, `¬ dead fr.w_e u.atom`, `¬ SealedEnd st M_st {u.atom} (.claim u iu.prom)`,
    then `ExCodes.settlesLive (killT K st.w) iu.prom` holds (assembling `K = ∅` for old deaths,
    `dead_factor` for intermediate deaths, and `StackOk.factor_alive` for newly-dying atoms in `K`). -/
private theorem settlesLive_of_kAcc_claim {st : St World C} {R : Finset (Slot × Atom)}
    {M_st : NMap (ExEntry C)} {fr : FrameRec C} {u : Slot} {iu : Isl C} {K : Finset Atom}
    (hF : FrameOk st R M_st fr.d fr.H fr.U fr.w_e fr.H_halves fr.O)
    (hw_fr : fr.w_e ≤ st.w)
    (hdead_fac : ∀ z < fr.d, z ∉ fr.w_e.dead → z ∈ st.w.dead →
      ∃ a₁ ∈ fr.H, a₁ ∈ fr.w_e.hid ∧ a₁ ∈ st.w.dead ∧ fr.w_e.le z a₁)
    (hfac_alive : ∀ z < fr.d, z ∉ st.w.dead → dead (killT K st.w) z →
      ∃ a₀ ∈ fr.H, a₀ ∈ fr.w_e.hid ∧ fr.w_e.le z a₀ ∧ dead (killT K st.w) a₀)
    (hu : st.get u = some iu) (hnd_wk : ¬ dead fr.w_e u.atom) (hu_hid : u.atom ∈ fr.w_e.hid)
    (hu_ns : ¬ SealedEnd st M_st {u.atom} (.claim u iu.prom))
    (hkacc : KAccFrom fr.O fr.w_e st M_st K (.claim u iu.prom)) :
    ExCodes.settlesLive (killT K st.w) iu.prom := by
  refine ExLaws.settlesLive_of_atoms fun x hsupp hdx => ?_
  have hx_lt : x < fr.d := hF.2.2.2.2.2 (.claim u iu.prom) ⟨K, hkacc⟩ x (.inr hsupp)
  by_cases hdx_st : x ∈ st.w.dead
  · by_cases hdx_fr : x ∈ fr.w_e.dead
    · have hk0 : KAccFrom fr.O fr.w_e st M_st ∅ (.claim u iu.prom) :=
        kAccFrom_le_set (killT_empty_le_any le_rfl) hkacc
      exact ⟨killT ∅ fr.w_e, killT_empty_le_any hw_fr,
        IWorld.dead_mono (IWorld.le_kill _ _) hdx_fr,
        hF.2.2.2.2.1 u iu hu hnd_wk hu_hid hu_ns ∅ (.inl rfl) hk0⟩
    · obtain ⟨a₁, ha₁H, ha₁h, ha₁d, hle₁⟩ := hdead_fac x hx_lt hdx_fr hdx_st
      have hle_st : killT {a₁} st.w ≤ killT K st.w :=
        killT_le_of_dead (le_killT K st.w) ((le_killT K st.w).2 ha₁d)
      have hk1 : KAccFrom fr.O fr.w_e st M_st {a₁} (.claim u iu.prom) := kAccFrom_le_set hle_st hkacc
      exact ⟨killT {a₁} fr.w_e,
        killT_le_of_dead (le_trans hw_fr (le_killT K st.w)) ((le_killT K st.w).2 ha₁d),
        ⟨a₁, .inr (by simp), hle₁⟩,
        hF.2.2.2.2.1 u iu hu hnd_wk hu_hid hu_ns {a₁} (.inr ⟨a₁, ha₁H, ha₁h, rfl⟩) hk1⟩
  · obtain ⟨a₀, ha₀H, ha₀h, hle₀, hda₀⟩ := hfac_alive x hx_lt hdx_st hdx
    have hle_st : killT {a₀} st.w ≤ killT K st.w := killT_le_of_dead (le_killT K st.w) hda₀
    have hk0 : KAccFrom fr.O fr.w_e st M_st {a₀} (.claim u iu.prom) := kAccFrom_le_set hle_st hkacc
    exact ⟨killT {a₀} fr.w_e,
      killT_le_of_dead (le_trans hw_fr (le_killT K st.w)) hda₀,
      ⟨a₀, .inr (by simp), hle₀⟩,
      hF.2.2.2.2.1 u iu hu hnd_wk hu_hid hu_ns {a₀} (.inr ⟨a₀, ha₀H, ha₀h, rfl⟩) hk0⟩

/-- Pure descent across a newly-dead claim `u₀` inside a parked frame `fr`: produces `ReadyLiveX`
    at `(st.w, killT K st.w)` for every `e` reached by `AccEndFrom iu₀.fp st M_st K e`. -/
private theorem readyLiveX_of_newly_dead_claim {ls : LSt World C} {R : Finset (Slot × Atom)}
    {M_st : NMap (ExEntry C)} {fr : FrameRec C} {u₀ : Slot} {iu₀ : Isl C} {K : Finset Atom}
    (hL : LInvV ls) (hB : BindNested ls.nv.st M_st)
    (hF : FrameOk ls.nv.st R M_st fr.d fr.H fr.U fr.w_e fr.H_halves fr.O)
    (hw_fr : fr.w_e ≤ ls.nv.st.w)
    (hdead_fac : ∀ z < fr.d, z ∉ fr.w_e.dead → z ∈ ls.nv.st.w.dead →
      ∃ a₁ ∈ fr.H, a₁ ∈ fr.w_e.hid ∧ a₁ ∈ ls.nv.st.w.dead ∧ fr.w_e.le z a₁)
    (hfac_alive : ∀ z < fr.d, z ∉ ls.nv.st.w.dead → dead (killT K ls.nv.st.w) z →
      ∃ a₀ ∈ fr.H, a₀ ∈ fr.w_e.hid ∧ fr.w_e.le z a₀ ∧ dead (killT K ls.nv.st.w) a₀)
    (hu₀ : ls.nv.st.get u₀ = some iu₀) (hks₀ : iu₀.kind ≠ .show)
    (hnd_wk : ¬ dead fr.w_e u₀.atom) (hd_st : dead ls.nv.st.w u₀.atom)
    (hkacc : KAccFrom fr.O fr.w_e ls.nv.st M_st K (.claim u₀ iu₀.prom))
    {e : End C} (hacc : AccEndFrom iu₀.fp ls.nv.st M_st K e) :
    ReadyLiveX ls.nv.Lg (dead ls.nv.st.w) (killT K ls.nv.st.w)
      (Newly ls.nv.st.w (killT K ls.nv.st.w)) e := by
  have hu_lt : u₀.atom < fr.d := hF.2.2.2.2.2 (.claim u₀ iu₀.prom) ⟨K, hkacc⟩ u₀.atom (.inl rfl)
  obtain ⟨a_u, _, ha_uh, _, hle_u⟩ := hdead_fac u₀.atom hu_lt hnd_wk hd_st
  have hu_hid : u₀.atom ∈ fr.w_e.hid := fr.w_e.hid_down hle_u ha_uh
  have hu_ns : ¬ SealedEnd ls.nv.st M_st {u₀.atom} (.claim u₀ iu₀.prom) := fun hs =>
    kAccFrom_not_sealed hkacc
      (sealedEnd_le_set (killT_le_of_dead (le_killT K ls.nv.st.w) ((le_killT K ls.nv.st.w).2 hd_st)) hs)
  have hprom_sl : ExCodes.settlesLive (killT K ls.nv.st.w) iu₀.prom :=
    settlesLive_of_kAcc_claim hF hw_fr hdead_fac hfac_alive hu₀ hnd_wk hu_hid hu_ns hkacc
  have hlog_u : ∀ u iu c f c', ls.nv.st.get u = some iu → Islands2.Seat.HS iu c f → ls.nv.Lg u c' → c' = c := by
    intro u iu c f c' hu hHS ⟨f', hf'⟩
    obtain ⟨j, hj, hgone | ⟨_, hHS'⟩⟩ := hL.base.log.2 u c' f' hf'
    · rw [hu] at hj; cases hj; rcases hHS with h | h <;> rw [hgone] at h <;> cases h
    · rw [hu] at hj; cases hj; exact (Islands2.Seat.HS.unique hHS' hHS).1.symm
  refine readyLiveX_of_accEndFrom hL.base.inv hL.base.exactAll hB hlog_u (fun e₀ he₀ hns₀ => ?_) hacc
  obtain ⟨c₀, f₀, hHS₀, hf₀⟩ := Isl.fp_mem he₀
  have hb := hL.base.inv.bound u₀ iu₀ c₀ f₀ hu₀ hHS₀
  have hc_eq := hL.base.exactAll u₀ iu₀ c₀ f₀ hu₀ hHS₀
  rw [hc_eq] at hb hHS₀
  obtain ⟨R₀, hR₀, hle₀⟩ := deadSat hL.base.inv hL.base.exactAll hu₀ hHS₀ hd_st hks₀
  have hR₀_sl : ExCodes.settlesLive (killT K ls.nv.st.w) R₀ :=
    ExLaws.settlesLive_antitone hle₀ (IWorld.le_kill _ _) hprom_sl
  have hsafe := bindNested_exSafe hB hu₀ hHS₀ hf₀ hns₀ (fun s heq => Laws.fits_nobusy s hb.2 (heq ▸ hf₀))
  exact ExLaws.fits_readyLiveX (fun _ h => h.1) hb.2 hR₀ hR₀_sl e₀ hf₀ hsafe

/-! ## Parked caller frames -/

/-- Parked caller frame: zero `End` footprint, world-independent (`liftI`), carrying the frame's
    mod-4-1 token in `γ_st` together with the frozen caller proposition `J_rem w O_J`. -/
def ParkedEx (fk : Nat) (d₀ : Nat) (H₀ O₀ U₀ : Finset Atom) (w₀ : World)
    (d : Nat) (H U : Finset Atom) (w_e : World) (H_halves : Finset Atom)
    (w : World) (J_rem : tProp GF C) : tProp GF C :=
  liftI iprop(∃ (O_J : Finset (End C)),
    ghost_map_elem (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1)
      (4 * (fk + 1) + 1) (ExEntry.frame d₀ H₀ O₀ U₀ w₀ d H U w_e O_J H_halves) ∗ J_rem w O_J)

/-! ## `IslandsEx` operations on `ClLR` -/

variable {interp : C → tProp GF C}

theorem freshEx_clLR {w : World} {P : tProp GF C} {d : Nat} {H_cur O_cur U_cur : Finset Atom}
    {w_cur : World} (Y : Finset Atom) :
    ClLR interp w iprop(liftI (StackTopEx (GF := GF) (C := C) d H_cur O_cur U_cur w_cur) ∗ P) ⊢
      |==> ∃ a, ⌜a ∉ Y ∧ w.Fresh a ∧ a ∉ w.hid ∧ a ∉ O_cur⌝ ∗
        ClLR interp w iprop(liftI (StackTopEx (GF := GF) (C := C) d H_cur (insert a O_cur) U_cur w_cur) ∗
          liftI (IslandsExTok.ExAtom a) ∗ only (fun _ e => ¬ e.supp (W := World) a) P) := by
  refine clLR_embed.1.trans ?_
  unfold ClLR
  iintro ⟨Htop, %hs, %O, HR, HP⟩
  unfold RegLR
  icases HR with ⟨%ls, %P_O, %H_m, %V_m, %Z_m, %J_m, %E_m, %hh, HHm, HVm, HZm, HJm, HEm, HGR, Hc, HX⟩
  obtain ⟨hw, hO, hdP, hL, hA, hI, hF, hE0, hE1⟩ := hh
  subst hw
  rw [regXSeat_XP, ep_eq_exState]
  unfold ExState
  icases HX with ⟨HX_seat, %M_ex, %H_reg, %R, %M_st, %d_top, %H_top, %O_top, %U_top, %w_top, %D_pers, %Fs,
    %hp, Hex, HH_reg, Hst, HHv, HOw, #HDp, #HR⟩
  have htop_un : StackTopEx (GF := GF) (C := C) d H_cur O_cur U_cur w_cur ⊢
      ghost_map_elem (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1) 1
        (ExEntry.top (C := C) d H_cur O_cur U_cur w_cur) := .rfl
  icases htop_un $$ Htop with Htop
  icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst Htop with %htop_eq
  rw [hp.mst.top] at htop_eq
  have hteq : d = d_top ∧ H_cur = H_top ∧ O_cur = O_top ∧ U_cur = U_top ∧ w_cur = w_top := by
    have h := Option.some.inj htop_eq; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hteq
  let avoidSet : Finset Atom :=
    Y ∪ (O.toList.flatMap fun e => (endS e).toList).toFinset ∪
      ((LawfulFiniteMap.toList M_ex).map (·.1)).toFinset ∪ H_reg ∪ O_cur
  obtain ⟨a, ha, hf⟩ := supp_fresh hs avoidSet
  have haY : a ∉ Y := fun h => ha (by simp [avoidSet, h])
  have haH : a ∉ H_reg := fun h => ha (by simp [avoidSet, h])
  have haOcur : a ∉ O_cur := fun h => ha (by simp [avoidSet, h])
  have haHid : a ∉ ls.st.w.hid := fun hh => by
    obtain ⟨b, hbH, hab⟩ := hp.hid_sub a hh
    have hab_eq : b = a := hf.2 b (.inl hab)
    exact haH (hab_eq ▸ hbH)
  have haO : ∀ e ∈ O, ¬ e.supp (W := World) a := fun e he hsp =>
    ha (by
      simp only [avoidSet, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
      exact .inl (.inl (.inl (.inr ⟨e, Finset.mem_toList.2 he, Finset.mem_toList.2 (endS_spec hsp)⟩))))
  have haM : get? M_ex a = none := by
    refine LawfulFiniteMap.toList_get?_none.mp fun v hv => ?_
    exact ha (by
      simp only [avoidSet, Finset.mem_union, List.mem_toFinset]
      exact .inl (.inl (.inr (List.mem_map_of_mem (f := (·.1)) hv))))
  imod (ghost_map_insert (GF := GF) (K := Atom) (V := Bool) (H := NMap) a false haM) $$ Hex with ⟨Hex, Ha⟩
  imod (ghost_map_update (GF := GF) (K := Nat) (V := ExEntry C) (H := NMap)
    (ExEntry.top (C := C) d H_cur (insert a O_cur) U_cur w_cur)) $$ Hst Htop with ⟨Hst, Htop⟩
  set M_st' := insert M_st 1 (ExEntry.top (C := C) d H_cur (insert a O_cur) U_cur w_cur)
  have hM_bind : ∀ t, get? M_st' (4 * t + 2) = get? M_st (4 * t + 2) ∧
      get? M_st' (4 * t + 3) = get? M_st (4 * t + 3) := fun t =>
    ⟨by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)],
     by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]⟩
  have hAcc_eq : ∀ K e, AccEnd ls.st M_st' K e → AccEnd ls.st M_st K e := by
    intro K e h; induction h with
    | top hm hns => exact .top hm fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_key hu he _ hns ih => exact .via_key hu he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_claim hu hk hd he _ hns ih => exact .via_claim hu hk hd he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
  have hKAcc_eq : ∀ O_k w_k K e, KAccFrom O_k w_k ls.st M_st' K e → KAccFrom O_k w_k ls.st M_st K e := by
    intro O_k w_k K e h; induction h with
    | top hm hns => exact .top hm fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_key hu he _ hns ih => exact .via_key hu he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_claim_old hu hk hd he _ hns ih => exact .via_claim_old hu hk hd he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
  imodintro
  iexists a
  isplitl []
  · ipureintro; exact ⟨haY, hf, haHid, haOcur⟩
  isplitl []
  · ipureintro; exact hs
  iexists O
  isplitr [Htop Ha HP]
  · iexists ls, P_O, H_m, V_m, Z_m, J_m, E_m
    iframe HHm HVm HZm HJm HEm HGR Hc
    isplitl []
    · ipureintro; exact ⟨rfl, hO, hdP, hL, hA, hI, hF, hE0, hE1⟩
    · rw [regXSeat_XP, ep_eq_exState]
      iframe HX_seat
      unfold ExState
      iexists insert M_ex a false, H_reg, R, M_st', d, H_cur, insert a O_cur, U_cur, w_cur, D_pers, Fs
      iframe Hex HH_reg Hst HHv HOw HDp HR
      ipureintro
      refine ⟨hp.po_eq, hp.r_dom, hp.noOpen, hp.open_unsealed, hp.halves_sub,
        fun x hx => by
          rw [LawfulPartialMap.get?_insert] at hx
          by_cases hax : a = x
          · subst hax; exact .inr (.inl (Finset.mem_insert_self _ _))
          · rw [ite_eq_right hax] at hx
            rcases hp.dom_ex x hx with h1 | h2 | h3 | h4
            · exact .inl h1
            · exact .inr (.inl (Finset.mem_insert_of_mem h2))
            · exact .inr (.inr (.inl h3))
            · exact .inr (.inr (.inr h4)),
        hp.h_alive, hp.hid_sub,
        fun x hxH hst => hp.hid_spec x hxH fun k s_b hm =>
          hst k s_b (by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hm),
        hp.w_top_le, hp.prot_alive, hp.dead_factor,
        fun t it ct ft ht hHS e he => by
          have hb := hp.bind_nested t it ct ft ht hHS e he
          cases e with
          | key r _ _ _ => obtain ⟨B, hB, h1, h2⟩ := hb; exact ⟨B, by rw [(hM_bind r.nat).1]; exact hB, h1, h2⟩
          | «show» r _ => obtain ⟨B, hB, h1, h2⟩ := hb; exact ⟨B, by rw [(hM_bind r.nat).1]; exact hB, h1, h2⟩
          | claim r _ => obtain ⟨B, hB, h1, h2⟩ := hb; exact ⟨B, by rw [(hM_bind r.nat).2]; exact hB, h1, h2⟩
          | busy _ => trivial,
        fun s i hi hnr x hxH hnd hle hacc => hp.slotInv s i hi hnr x hxH hnd hle (hAcc_eq {x} _ hacc),
        fun u iu hu hnd huh hns K hK hacc =>
          hp.sealedAtomClaimInv u iu hu hnd huh
            (fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)) K hK (hAcc_eq K _ hacc),
        ⟨by rw [LawfulPartialMap.get?_insert, ite_eq_left rfl],
         fun k s x hm => by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)] at hm; exact hp.mst.stored k s x hm,
         fun fr hfr => by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hp.mst.frames_in fr hfr,
         fun k d₀ H₀ O₀ U₀ w₀ d' H' U' w_e' O' H_hv hm => by
           rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)] at hm
           exact hp.mst.frames_out k d₀ H₀ O₀ U₀ w₀ d' H' U' w_e' O' H_hv hm,
         fun s hs => by obtain ⟨B, hB⟩ := hp.mst.slot_dom s hs; exact ⟨B, by rw [(hM_bind s.nat).1]; exact hB⟩,
         fun s hs => by rw [(hM_bind s.nat).1, (hM_bind s.nat).2]; exact hp.mst.slot_none s hs⟩,
        hp.stack,
        fun fr hfr => by
          obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hp.frames fr hfr
          exact ⟨f1,
            fun u p hup => by obtain ⟨B, hB, hsub⟩ := f2 u p hup; exact ⟨B, by rw [(hM_bind u.nat).2]; exact hB, hsub⟩,
            f3,
            fun s i hi hnr hnd x hxH hxh hle hk => f4 s i hi hnr hnd x hxH hxh hle (hKAcc_eq fr.O fr.w_e {x} _ hk),
            fun u iu hu hnd huh hns K hK hk => f5 u iu hu hnd huh
              (fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)) K hK (hKAcc_eq fr.O fr.w_e K _ hk),
            fun e ⟨K, hk⟩ => f6 e ⟨K, hKAcc_eq fr.O fr.w_e K e hk⟩⟩⟩
  · have hP : iprop(ghost_map_elem (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1) 1
          (ExEntry.top (C := C) d H_cur (insert a O_cur) U_cur w_cur) ∗
        ghost_map_elem (H := NMap) (RegExG.γ_ex GF (C := C)) (DFrac.own 1) a false ∗ P ls.st.w O) ⊢
        (iprop(liftI (StackTopEx (GF := GF) (C := C) d H_cur (insert a O_cur) U_cur w_cur) ∗
          liftI (IslandsExTok.ExAtom a) ∗ only (fun _ e => ¬ e.supp (W := World) a) P) : tProp GF C) ls.st.w O := by
      refine .trans ?_ (Graded.sep_intro_at
        (P := (liftI (StackTopEx (GF := GF) (C := C) d H_cur (insert a O_cur) U_cur w_cur) : tProp GF C) ls.st.w)
        (Q := (iprop(liftI (IslandsExTok.ExAtom a) ∗ only (fun _ e => ¬ e.supp (W := World) a) P) : tProp GF C) ls.st.w)
        (f₁ := ∅) (f₂ := O) (Finset.empty_union O).symm (Finset.disjoint_empty_left O))
      refine sep_mono (by
        iintro H; unfold liftI Timed.lift Graded.embed StackTopEx
        isplit
        · ipureintro; rfl
        · iexact H) ?_
      refine .trans ?_ (Graded.sep_intro_at
        (P := (liftI (IslandsExTok.ExAtom a) : tProp GF C) ls.st.w)
        (Q := (only (fun _ e => ¬ e.supp (W := World) a) P : tProp GF C) ls.st.w)
        (f₁ := ∅) (f₂ := O) (Finset.empty_union O).symm (Finset.disjoint_empty_left O))
      iintro ⟨Ha, HP⟩
      isplitl [Ha]
      · unfold liftI Timed.lift Graded.embed
        isplit
        · ipureintro; rfl
        · iexact Ha
      · unfold only Graded.only
        isplit
        · ipureintro; exact haO
        · iexact HP
    iapply hP $$ [Htop Ha HP]
    iframe Htop Ha HP

theorem freshDeadEx_clLR {w : World} {P : tProp GF C} (Y : Finset Atom) :
    ClLR interp w P ⊢ |==> ∃ a, ⌜a ∉ Y ∧ w.Fresh a ∧ a ∉ w.hid⌝ ∗
      ClLR interp w iprop(liftI (IslandsExTok.DeadEx a) ∗ only (fun _ e => ¬ e.supp (W := World) a) P) := by
  unfold ClLR
  iintro ⟨%hs, %O, HR, HP⟩
  unfold RegLR
  icases HR with ⟨%ls, %P_O, %H_m, %V_m, %Z_m, %J_m, %E_m, %hh, HHm, HVm, HZm, HJm, HEm, HGR, Hc, HX⟩
  obtain ⟨hw, hO, hdP, hL, hA, hI, hF, hE0, hE1⟩ := hh
  subst hw
  rw [regXSeat_XP, ep_eq_exState]
  unfold ExState
  icases HX with ⟨HX_seat, %M_ex, %H_reg, %R, %M_st, %d_top, %H_top, %O_top, %U_top, %w_top, %D_pers, %Fs,
    %hp, Hex, HH_reg, Hst, HHv, HOw, #HDp, #HR⟩
  let avoidSet : Finset Atom :=
    Y ∪ (O.toList.flatMap fun e => (endS e).toList).toFinset ∪
      ((LawfulFiniteMap.toList M_ex).map (·.1)).toFinset ∪ H_reg
  obtain ⟨a, ha, hf⟩ := supp_fresh hs avoidSet
  have haY : a ∉ Y := fun h => ha (by simp [avoidSet, h])
  have haH : a ∉ H_reg := fun h => ha (by simp [avoidSet, h])
  have haHid : a ∉ ls.st.w.hid := fun hh => by
    obtain ⟨b, hbH, hab⟩ := hp.hid_sub a hh
    exact haH ((hf.2 b (.inl hab)) ▸ hbH)
  have haO : ∀ e ∈ O, ¬ e.supp (W := World) a := fun e he hsp =>
    ha (by
      simp only [avoidSet, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
      exact .inl (.inl (.inr ⟨e, Finset.mem_toList.2 he, Finset.mem_toList.2 (endS_spec hsp)⟩)))
  have haM : get? M_ex a = none := by
    refine LawfulFiniteMap.toList_get?_none.mp fun v hv => ?_
    exact ha (by
      simp only [avoidSet, Finset.mem_union, List.mem_toFinset]
      exact .inl (.inr (List.mem_map_of_mem (f := (·.1)) hv)))
  imod (ghost_map_insert_persist (GF := GF) (K := Atom) (V := Bool) (H := NMap) a true haM) $$ Hex with ⟨Hex, #Hd⟩
  ihave #HDp' := deadExs_insert $$ [HDp Hd]
  · iframe HDp; iexact Hd
  imodintro
  iexists a
  isplitl []
  · ipureintro; exact ⟨haY, hf, haHid⟩
  isplitl []
  · ipureintro; exact hs
  iexists O
  isplitr [HP]
  · iexists ls, P_O, H_m, V_m, Z_m, J_m, E_m
    iframe HHm HVm HZm HJm HEm HGR Hc
    isplitl []
    · ipureintro; exact ⟨rfl, hO, hdP, hL, hA, hI, hF, hE0, hE1⟩
    · rw [regXSeat_XP, ep_eq_exState]
      iframe HX_seat
      unfold ExState
      iexists insert M_ex a true, H_reg, R, M_st, d_top, H_top, O_top, U_top, w_top, insert a D_pers, Fs
      iframe Hex HH_reg Hst HHv HOw HDp' HR
      ipureintro
      exact ⟨hp.po_eq, hp.r_dom, hp.noOpen, hp.open_unsealed, hp.halves_sub,
        fun x hx => by
          rw [LawfulPartialMap.get?_insert] at hx
          by_cases hax : a = x
          · subst hax; exact .inr (.inr (.inr (Finset.mem_insert_self _ _)))
          · rw [ite_eq_right hax] at hx
            rcases hp.dom_ex x hx with h1 | h2 | h3 | h4
            · exact .inl h1
            · exact .inr (.inl h2)
            · exact .inr (.inr (.inl h3))
            · exact .inr (.inr (.inr (Finset.mem_insert_of_mem h4))),
        hp.h_alive, hp.hid_sub, hp.hid_spec, hp.w_top_le, hp.prot_alive, hp.dead_factor,
        hp.bind_nested, hp.slotInv, hp.sealedAtomClaimInv, hp.mst, hp.stack, hp.frames⟩
  · have hP : iprop(IslandsExTok.DeadEx (GF := GF) a ∗ P ls.st.w O) ⊢
        (iprop(liftI (IslandsExTok.DeadEx a) ∗ only (fun _ e => ¬ e.supp (W := World) a) P) : tProp GF C) ls.st.w O := by
      refine .trans ?_ (Graded.sep_intro_at
        (P := (liftI (IslandsExTok.DeadEx a) : tProp GF C) ls.st.w)
        (Q := (only (fun _ e => ¬ e.supp (W := World) a) P : tProp GF C) ls.st.w)
        (f₁ := ∅) (f₂ := O) (Finset.empty_union O).symm (Finset.disjoint_empty_left O))
      iintro ⟨#Hd, HP⟩
      isplitr [HP]
      · unfold liftI Timed.lift Graded.embed
        isplit
        · ipureintro; rfl
        · iexact Hd
      · unfold only Graded.only
        isplit
        · ipureintro; exact haO
        · iexact HP
    iapply hP $$ [HP]
    iframe HP; iexact Hd

theorem retireEx_clLR {w : World} {P : tProp GF C} {d : Nat} {H_cur O_cur U_cur : Finset Atom}
    {w_cur : World} (a : Atom) :
    ClLR interp w iprop(liftI (StackTopEx (GF := GF) (C := C) d H_cur O_cur U_cur w_cur) ∗
      liftI (IslandsExTok.ExAtom a) ∗ P) ⊢
      |==> ClLR interp w iprop(liftI (StackTopEx (GF := GF) (C := C) d H_cur (O_cur.erase a) U_cur w_cur) ∗
        liftI (IslandsExTok.DeadEx a) ∗ P) := by
  refine clLR_embed.1.trans ?_
  refine (sep_mono_right clLR_embed.1).trans ?_
  refine .trans ?_ (BIUpdate.mono ((sep_mono_right clLR_embed.2).trans clLR_embed.2))
  unfold ClLR
  iintro ⟨Htop, Ha, %hs, %O, HR, HP⟩
  unfold RegLR
  icases HR with ⟨%ls, %P_O, %H_m, %V_m, %Z_m, %J_m, %E_m, %hh, HHm, HVm, HZm, HJm, HEm, HGR, Hc, HX⟩
  obtain ⟨hw, hO, hdP, hL, hA, hI, hF, hE0, hE1⟩ := hh
  subst hw
  rw [regXSeat_XP, ep_eq_exState]
  unfold ExState
  icases HX with ⟨HX_seat, %M_ex, %H_reg, %R, %M_st, %d_top, %H_top, %O_top, %U_top, %w_top, %D_pers, %Fs,
    %hp, Hex, HH_reg, Hst, HHv, HOw, #HDp, #HR⟩
  have htop_un : StackTopEx (GF := GF) (C := C) d H_cur O_cur U_cur w_cur ⊢
      ghost_map_elem (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1) 1
        (ExEntry.top (C := C) d H_cur O_cur U_cur w_cur) := .rfl
  icases htop_un $$ Htop with Htop
  icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst Htop with %htop_eq
  rw [hp.mst.top] at htop_eq
  have hteq : d = d_top ∧ H_cur = H_top ∧ O_cur = O_top ∧ U_cur = U_top ∧ w_cur = w_top := by
    have h := Option.some.inj htop_eq; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hteq
  have ha_un : IslandsExTok.ExAtom (GF := GF) a ⊢
      ghost_map_elem (H := NMap) (RegExG.γ_ex GF (C := C)) (DFrac.own 1) a false := .rfl
  icases ha_un $$ Ha with Ha
  imod (ghost_map_update (GF := GF) (K := Atom) (V := Bool) (H := NMap) true) $$ Hex Ha with ⟨Hex, Ha⟩
  imod (ghost_map_elem_persist (GF := GF) (K := Atom) (V := Bool) (H := NMap)
    (RegExG.γ_ex GF (C := C)) a (DFrac.own 1) true) $$ Ha with #Hd
  imod (ghost_map_update (GF := GF) (K := Nat) (V := ExEntry C) (H := NMap)
    (ExEntry.top (C := C) d H_cur (O_cur.erase a) U_cur w_cur)) $$ Hst Htop with ⟨Hst, Htop⟩
  ihave #HDp' := deadExs_insert $$ [HDp Hd]
  · iframe HDp; iexact Hd
  set M_st' := insert M_st 1 (ExEntry.top (C := C) d H_cur (O_cur.erase a) U_cur w_cur)
  have hM_bind : ∀ t, get? M_st' (4 * t + 2) = get? M_st (4 * t + 2) ∧
      get? M_st' (4 * t + 3) = get? M_st (4 * t + 3) := fun t =>
    ⟨by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)],
     by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]⟩
  have hAcc_eq : ∀ K e, AccEnd ls.st M_st' K e → AccEnd ls.st M_st K e := by
    intro K e h; induction h with
    | top hm hns => exact .top hm fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_key hu he _ hns ih => exact .via_key hu he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_claim hu hk hd he _ hns ih => exact .via_claim hu hk hd he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
  have hKAcc_eq : ∀ O_k w_k K e, KAccFrom O_k w_k ls.st M_st' K e → KAccFrom O_k w_k ls.st M_st K e := by
    intro O_k w_k K e h; induction h with
    | top hm hns => exact .top hm fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_key hu he _ hns ih => exact .via_key hu he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_claim_old hu hk hd he _ hns ih => exact .via_claim_old hu hk hd he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
  imodintro
  unfold StackTopEx
  iframe Htop
  isplitl []
  · iexact Hd
  isplitl []
  · ipureintro; exact hs
  iexists O
  iframe HP
  iexists ls, P_O, H_m, V_m, Z_m, J_m, E_m
  iframe HHm HVm HZm HJm HEm HGR Hc
  isplitl []
  · ipureintro; exact ⟨rfl, hO, hdP, hL, hA, hI, hF, hE0, hE1⟩
  · rw [regXSeat_XP, ep_eq_exState]
    iframe HX_seat
    unfold ExState
    iexists insert M_ex a true, H_reg, R, M_st', d, H_cur, O_cur.erase a, U_cur, w_cur, insert a D_pers, Fs
    iframe Hex HH_reg Hst HHv HOw HDp' HR
    ipureintro
    refine ⟨hp.po_eq, hp.r_dom, hp.noOpen, hp.open_unsealed, hp.halves_sub,
      fun x hx => by
        rw [LawfulPartialMap.get?_insert] at hx
        by_cases hax : a = x
        · subst hax; exact .inr (.inr (.inr (Finset.mem_insert_self _ _)))
        · rw [ite_eq_right hax] at hx
          rcases hp.dom_ex x hx with h1 | h2 | h3 | h4
          · exact .inl h1
          · exact .inr (.inl (Finset.mem_erase.2 ⟨Ne.symm hax, h2⟩))
          · exact .inr (.inr (.inl h3))
          · exact .inr (.inr (.inr (Finset.mem_insert_of_mem h4))),
      hp.h_alive, hp.hid_sub,
      fun x hxH hst => hp.hid_spec x hxH fun k s_b hm =>
        hst k s_b (by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hm),
      hp.w_top_le, hp.prot_alive, hp.dead_factor,
      fun t it ct ft ht hHS e he => by
        have hb := hp.bind_nested t it ct ft ht hHS e he
        cases e with
        | key r _ _ _ => obtain ⟨B, hB, h1, h2⟩ := hb; exact ⟨B, by rw [(hM_bind r.nat).1]; exact hB, h1, h2⟩
        | «show» r _ => obtain ⟨B, hB, h1, h2⟩ := hb; exact ⟨B, by rw [(hM_bind r.nat).1]; exact hB, h1, h2⟩
        | claim r _ => obtain ⟨B, hB, h1, h2⟩ := hb; exact ⟨B, by rw [(hM_bind r.nat).2]; exact hB, h1, h2⟩
        | busy _ => trivial,
      fun s i hi hnr x hxH hnd hle hacc => hp.slotInv s i hi hnr x hxH hnd hle (hAcc_eq {x} _ hacc),
      fun u iu hu hnd huh hns K hK hacc =>
        hp.sealedAtomClaimInv u iu hu hnd huh
          (fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)) K hK (hAcc_eq K _ hacc),
      ⟨by rw [LawfulPartialMap.get?_insert, ite_eq_left rfl],
       fun k s x hm => by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)] at hm; exact hp.mst.stored k s x hm,
       fun fr hfr => by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hp.mst.frames_in fr hfr,
       fun k d₀ H₀ O₀ U₀ w₀ d' H' U' w_e' O' H_hv hm => by
         rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)] at hm
         exact hp.mst.frames_out k d₀ H₀ O₀ U₀ w₀ d' H' U' w_e' O' H_hv hm,
       fun s hs => by obtain ⟨B, hB⟩ := hp.mst.slot_dom s hs; exact ⟨B, by rw [(hM_bind s.nat).1]; exact hB⟩,
       fun s hs => by rw [(hM_bind s.nat).1, (hM_bind s.nat).2]; exact hp.mst.slot_none s hs⟩,
      hp.stack,
      fun fr hfr => by
        obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hp.frames fr hfr
        exact ⟨f1,
          fun u p hup => by obtain ⟨B, hB, hsub⟩ := f2 u p hup; exact ⟨B, by rw [(hM_bind u.nat).2]; exact hB, hsub⟩,
          f3,
          fun s i hi hnr hnd x hxH hxh hle hk => f4 s i hi hnr hnd x hxH hxh hle (hKAcc_eq fr.O fr.w_e {x} _ hk),
          fun u iu hu hnd huh hns K hK hk => f5 u iu hu hnd huh
            (fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)) K hK (hKAcc_eq fr.O fr.w_e K _ hk),
          fun e ⟨K, hk⟩ => f6 e ⟨K, hKAcc_eq fr.O fr.w_e K e hk⟩⟩⟩

/-! ## Slot/Claim binding updates (`keyIn_bind_*`, `keyOIn_bind_*`, `claimIn_bind_*`) -/

private theorem updLR_slotBind_upd {B B' A H : Finset Atom} {s : Slot} {e : End C}
    (he_key : (∃ m c p, e = .key s m c p) ∨ (∃ c, e = .show s c))
    (hdiff : ∀ b, (b ∈ B' ↔ b ∈ B) ∨ b ∈ A) :
    now (fun w => ∀ a ∈ A, a ∉ w.dead ∧ a ∉ w.hid) ∗ liftI (HiddenHalf H) ∗
      tokT e (IslandsExTok.SlotBind s B) ⊢
      updOf (UMLR interp) iprop(liftI (HiddenHalf H) ∗ tokT e (IslandsExTok.SlotBind s B')) := by
  intro w f
  refine Graded.sep_elim_at fun f₁ f₂ hf hd => ?_
  refine sep_elim_at_r fun f₂₁ f₂₂ hf₂ hd₂ => ?_
  show (iprop(⌜f₁ = ∅ ∧ ∀ a ∈ A, a ∉ w.dead ∧ a ∉ w.hid⌝ ∧ emp) ∗
        iprop(⌜f₂₁ = ∅⌝ ∧ HiddenHalf H) ∗
        iprop(⌜f₂₂ = {e}⌝ ∧ IslandsExTok.SlotBind s B)) ⊢
    Islands2.UpdG (RegLR (ii interp) w)
      ((iprop(liftI (HiddenHalf H) ∗ tokT e (IslandsExTok.SlotBind s B')) : tProp GF C) w) f
  iintro ⟨⟨⟨%hf₁, %hA_open⟩, -⟩, ⟨%hf₂₁, HH_ext⟩, ⟨%hf₂₂, Hsb⟩⟩
  subst hf₁ hf₂₁ hf₂₂
  rw [Finset.empty_union] at hf₂; subst hf₂
  rw [Finset.empty_union] at hf; subst hf
  unfold Islands2.UpdG
  iintro %F %hdis HR
  unfold RegLR
  icases HR with ⟨%ls, %P_O, %H_m, %V_m, %Z_m, %J_m, %E_m, %hh, HHm, HVm, HZm, HJm, HEm, HGR, Hc, HX⟩
  obtain ⟨hw, hO, hdP, hL, hA, hI, hF, hE0, hE1⟩ := hh
  subst hw
  rw [regXSeat_XP, ep_eq_exState]
  unfold ExState
  icases HX with ⟨HX_seat, %M_ex, %H_reg, %R, %M_st, %d_top, %H_top, %O_top, %U_top, %w_top, %D_pers, %Fs,
    %hp, Hex, HH_reg, Hst, HHv, HOw, #HDp, #HR⟩
  icases (ghost_var_agree (GF := GF) (RegExG.γ_H GF (C := C)) H_reg (DFrac.own (1 : Qp).half) H
    (DFrac.own (1 : Qp).half)) $$ HH_reg HH_ext with %hHeq
  subst hHeq
  have hsb_un : IslandsExTok.SlotBind (GF := GF) s B ⊢
      ghost_map_elem (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1) (4 * s.nat + 2)
        (ExEntry.slotBind (C := C) B) := .rfl
  icases hsb_un $$ Hsb with Hsb
  icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst Hsb with %hB_get
  imod (ghost_map_update (GF := GF) (K := Nat) (V := ExEntry C) (H := NMap)
    (ExEntry.slotBind (C := C) B')) $$ Hst Hsb with ⟨Hst, Hsb⟩
  set M_st' := insert M_st (4 * s.nat + 2) (ExEntry.slotBind (C := C) B')
  have heO : e ∈ ls.st.O := by rw [hO]; simp
  have he_slot : e.slot = s := by rcases he_key with ⟨m, c, p, rfl⟩ | ⟨c, rfl⟩ <;> rfl
  have hno_fp_slot : ∀ t it e', ls.st.get t = some it → e' ∈ it.fp →
      (match e' with | .key r _ _ _ | .show r _ => r ≠ s | _ => True) := by
    intro t it e' ht hfp'
    have hagree_s : ∃ is, ls.st.get s = some is ∧ is.keyEnd s = e := by
      rcases he_key with ⟨m, c, p, rfl⟩ | ⟨c, rfl⟩
      · obtain ⟨is, his, -, hke, -⟩ := hL.inv.part.key_agree s m c p (.inl heO)
        exact ⟨is, his, hke⟩
      · obtain ⟨is, his, -, hke, -⟩ := hL.inv.part.show_agree s c (.inl heO)
        exact ⟨is, his, hke⟩
    obtain ⟨is, his, hke_s⟩ := hagree_s
    have his0 : ls.nv.st.get s = some is := his
    cases e' with
    | key r m c p =>
      intro hEq; subst hEq
      obtain ⟨j, hj, -, hke_j, -⟩ := hL.inv.part.key_agree r m c p (.inr ⟨t, it, ht, hfp'⟩)
      rw [his0] at hj; cases hj
      rw [hke_s] at hke_j
      exact hL.inv.part.disjO e t ⟨it, ht, hke_j ▸ hfp'⟩ heO
    | «show» r c =>
      intro hEq; subst hEq
      obtain ⟨j, hj, -, hke_j, -⟩ := hL.inv.part.show_agree r c (.inr ⟨t, it, ht, hfp'⟩)
      rw [his0] at hj; cases hj
      rw [hke_s] at hke_j
      exact hL.inv.part.disjO e t ⟨it, ht, hke_j ▸ hfp'⟩ heO
    | claim _ _ => trivial
    | busy _ => trivial
  have hno_PO_key : ∀ e' ∈ P_O, match e' with | .key r _ _ _ | .show r _ => r ≠ s | _ => True := by
    intro e' he'
    have hne : e' ≠ e := fun h => Finset.disjoint_left.1 hdP (by simp) (h ▸ he')
    have hagree_s : ∃ is, ls.st.get s = some is ∧ is.keyEnd s = e := by
      rcases he_key with ⟨m, c, p, rfl⟩ | ⟨c, rfl⟩
      · obtain ⟨is, his, -, hke, -⟩ := hL.inv.part.key_agree s m c p (.inl heO)
        exact ⟨is, his, hke⟩
      · obtain ⟨is, his, -, hke, -⟩ := hL.inv.part.show_agree s c (.inl heO)
        exact ⟨is, his, hke⟩
    obtain ⟨is, his, hke_s⟩ := hagree_s
    have his0 : ls.nv.st.get s = some is := his
    have he'O : e' ∈ ls.st.O := by rw [hO]; exact Finset.mem_union_right _ he'
    cases e' with
    | key r m c p =>
      intro hEq; subst hEq
      obtain ⟨j, hj, -, hke_j, -⟩ := hL.inv.part.key_agree r m c p (.inl he'O)
      rw [his0] at hj; cases hj; exact hne (hke_j.symm.trans hke_s)
    | «show» r c =>
      intro hEq; subst hEq
      obtain ⟨j, hj, -, hke_j, -⟩ := hL.inv.part.show_agree r c (.inl he'O)
      rw [his0] at hj; cases hj; exact hne (hke_j.symm.trans hke_s)
    | claim _ _ => trivial
    | busy _ => trivial
  have hSealed_hid : ∀ K : Finset Atom, (∀ a ∈ K, a ∈ ls.st.w.hid) →
      ∀ x, SealedEnd ls.st M_st' K x ↔ SealedEnd ls.st M_st K x := by
    intro K hKh x
    have hA_nd : ∀ b ∈ A, ¬ dead (killT K ls.st.w) b := fun b hbA ⟨c, hc, hbc⟩ => by
      rcases hc with hc | hc
      · exact (hA_open b hbA).1 (ls.st.w.dead_down hbc hc)
      · exact (hA_open b hbA).2 (ls.st.w.hid_down hbc (hKh c (Finset.mem_toList.1 hc)))
    cases x with
    | key r _ _ _ =>
      simp only [SealedEnd, M_st']
      rw [LawfulPartialMap.get?_insert]
      by_cases hEq : 4 * s.nat + 2 = 4 * r.nat + 2
      · rw [ite_eq_left hEq]
        have hr_eq : s.nat = r.nat := by omega
        rw [← hr_eq, hB_get]
        constructor
        · rintro ⟨_, b, ⟨rfl⟩, hb, hdb⟩
          rcases hdiff b with hiff | hbA
          · exact ⟨B, b, rfl, hiff.1 hb, hdb⟩
          · exact absurd hdb (hA_nd b hbA)
        · rintro ⟨_, b, ⟨rfl⟩, hb, hdb⟩
          rcases hdiff b with hiff | hbA
          · exact ⟨B', b, rfl, hiff.2 hb, hdb⟩
          · exact absurd hdb (hA_nd b hbA)
      · rw [ite_eq_right hEq]
    | «show» r _ =>
      simp only [SealedEnd, M_st']
      rw [LawfulPartialMap.get?_insert]
      by_cases hEq : 4 * s.nat + 2 = 4 * r.nat + 2
      · rw [ite_eq_left hEq]
        have hr_eq : s.nat = r.nat := by omega
        rw [← hr_eq, hB_get]
        constructor
        · rintro ⟨_, b, ⟨rfl⟩, hb, hdb⟩
          rcases hdiff b with hiff | hbA
          · exact ⟨B, b, rfl, hiff.1 hb, hdb⟩
          · exact absurd hdb (hA_nd b hbA)
        · rintro ⟨_, b, ⟨rfl⟩, hb, hdb⟩
          rcases hdiff b with hiff | hbA
          · exact ⟨B', b, rfl, hiff.2 hb, hdb⟩
          · exact absurd hdb (hA_nd b hbA)
      · rw [ite_eq_right hEq]
    | claim r _ =>
      simp only [SealedEnd, M_st']
      rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]
    | busy _ => exact Iff.rfl
  have hAcc_back : ∀ K : Finset Atom, (∀ a ∈ K, a ∈ ls.st.w.hid) →
      ∀ x, AccEnd ls.st M_st' K x → AccEnd ls.st M_st K x := by
    intro K hKh x h
    induction h with
    | top hm hns => exact .top hm fun hs => hns ((hSealed_hid K hKh _).2 hs)
    | via_key hu hf' _ hns ih => exact .via_key hu hf' ih fun hs => hns ((hSealed_hid K hKh _).2 hs)
    | via_claim hu hk hd hf' _ hns ih => exact .via_claim hu hk hd hf' ih fun hs => hns ((hSealed_hid K hKh _).2 hs)
  have hKAcc_back : ∀ fr ∈ Fs, ∀ K x, KAccFrom fr.O fr.w_e ls.st M_st' K x →
      KAccFrom fr.O fr.w_e ls.st M_st K x := by
    intro fr hfr K x h
    have hns_of : ∀ {y}, (match y with | .key r _ _ _ | .show r _ => r ≠ s | _ => True) →
        ¬ SealedEnd ls.st M_st' K y → ¬ SealedEnd ls.st M_st K y := by
      intro y hne hns hs
      apply hns
      cases y with
      | key r _ _ _ =>
        obtain ⟨B0, b, hB0, hb, hdb⟩ := hs
        exact ⟨B0, b, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by
          intro eq; exact hne (Slot.nat_inj.1 (by omega)).symm)]; exact hB0, hb, hdb⟩
      | «show» r _ =>
        obtain ⟨B0, b, hB0, hb, hdb⟩ := hs
        exact ⟨B0, b, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by
          intro eq; exact hne (Slot.nat_inj.1 (by omega)).symm)]; exact hB0, hb, hdb⟩
      | claim r _ =>
        obtain ⟨B0, b, hB0, hb, hdb⟩ := hs
        exact ⟨B0, b, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hB0, hb, hdb⟩
      | busy _ => exact hs
    induction h with
    | top hm hns =>
      exact .top hm (hns_of (hno_PO_key _ (hp.po_eq ▸ mem_framesO.2 ⟨fr, hfr, hm⟩)) hns)
    | via_key hu hf' _ hns ih =>
      exact .via_key hu hf' ih (hns_of (hno_fp_slot _ _ _ hu hf') hns)
    | via_claim_old hu hk hd hf' _ hns ih =>
      exact .via_claim_old hu hk hd hf' ih (hns_of (hno_fp_slot _ _ _ hu hf') hns)
  imodintro
  iexists {e}
  isplitl []
  · ipureintro; exact hdis
  isplitr [HH_ext Hsb]
  · iexists ls, P_O, H_m, V_m, Z_m, J_m, E_m
    iframe HHm HVm HZm HJm HEm HGR Hc
    isplitl []
    · ipureintro; exact ⟨rfl, hO, hdP, hL, hA, hI, hF, hE0, hE1⟩
    · rw [regXSeat_XP, ep_eq_exState]
      iframe HX_seat
      unfold ExState
      iexists M_ex, H_reg, R, M_st', d_top, H_top, O_top, U_top, w_top, D_pers, Fs
      iframe Hex HH_reg Hst HHv HOw HDp HR
      ipureintro
      refine ⟨hp.po_eq, hp.r_dom, hp.noOpen, hp.open_unsealed, hp.halves_sub, hp.dom_ex,
        hp.h_alive, hp.hid_sub,
        fun a haH hst => hp.hid_spec a haH fun k s_b hm =>
          hst k s_b (by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hm),
        hp.w_top_le, hp.prot_alive, hp.dead_factor,
        fun t it ct ft ht hHS x hx => by
          have hb := hp.bind_nested t it ct ft ht hHS x hx
          have hxfp : x ∈ it.fp := by rcases hHS with h | h <;> simpa [Isl.fp, Stage.fp, h] using hx
          have hne := hno_fp_slot t it x ht hxfp
          cases x with
          | key r _ _ _ =>
            obtain ⟨B0, hB0, h1, h2⟩ := hb
            exact ⟨B0, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by intro eq; exact hne (Slot.nat_inj.1 (by omega)).symm)]; exact hB0, h1, h2⟩
          | «show» r _ =>
            obtain ⟨B0, hB0, h1, h2⟩ := hb
            exact ⟨B0, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by intro eq; exact hne (Slot.nat_inj.1 (by omega)).symm)]; exact hB0, h1, h2⟩
          | claim r _ =>
            obtain ⟨B0, hB0, h1, h2⟩ := hb
            exact ⟨B0, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hB0, h1, h2⟩
          | busy _ => trivial,
        fun t j hj hnr a haH hnd hle hacc => by
          by_cases hah : a ∈ ls.st.w.hid
          · exact hp.slotInv t j hj hnr a haH hnd hle
              (hAcc_back {a} (fun x hx => (Finset.mem_singleton.1 hx) ▸ hah) _ hacc)
          · exact .inr hah,
        fun u iu hu hnd huh hns K hK hacc => by
          have hKh : ∀ a ∈ K, a ∈ ls.st.w.hid := fun a ha => by
            rcases hK with rfl | ⟨a₀, -, ha₀h, rfl⟩
            · cases ha
            · exact (Finset.mem_singleton.1 ha) ▸ ha₀h
          have hns0 : ¬ SealedEnd ls.st M_st {u.atom} (.claim u iu.prom) :=
            fun hs => hns ((hSealed_hid {u.atom} (fun x hx => (Finset.mem_singleton.1 hx) ▸ huh) _).2 hs)
          exact hp.sealedAtomClaimInv u iu hu hnd huh hns0 K hK (hAcc_back K hKh _ hacc),
        ⟨by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hp.mst.top,
         fun k t a hm => by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)] at hm; exact hp.mst.stored k t a hm,
         fun fr hfr => by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hp.mst.frames_in fr hfr,
         fun k d₀ H₀ O₀ U₀ w₀ d' H' U' w_e' O' H_hv hm => by
           rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)] at hm
           exact hp.mst.frames_out k d₀ H₀ O₀ U₀ w₀ d' H' U' w_e' O' H_hv hm,
         fun t ht => by
           by_cases hts : t = s
           · subst hts; exact ⟨B', by rw [LawfulPartialMap.get?_insert, ite_eq_left rfl]⟩
           · obtain ⟨B0, hB0⟩ := hp.mst.slot_dom t ht
             exact ⟨B0, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by intro eq; exact hts (Slot.nat_inj.1 (by omega)).symm)]; exact hB0⟩,
         fun t ht => by
           have hts : t ≠ s := fun heq => by
             subst heq; obtain ⟨h2, -⟩ := hp.mst.slot_none t ht; rw [hB_get] at h2; cases h2
           obtain ⟨h2, h3⟩ := hp.mst.slot_none t ht
           exact ⟨by rw [LawfulPartialMap.get?_insert, ite_eq_right (by intro eq; exact hts (Slot.nat_inj.1 (by omega)).symm)]; exact h2,
                  by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact h3⟩⟩,
        hp.stack,
        fun fr hfr => by
          obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hp.frames fr hfr
          exact ⟨f1,
            fun u p hup => by
              obtain ⟨B0, hB0, hsub⟩ := f2 u p hup
              exact ⟨B0, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hB0, hsub⟩,
            f3,
            fun t j hj hnr hnd a haH hah hle hk => f4 t j hj hnr hnd a haH hah hle (hKAcc_back fr hfr {a} _ hk),
            fun u iu hu hnd huh hns K hK hk =>
              f5 u iu hu hnd huh (fun hs => hns (by
                obtain ⟨B0, b, hB0, hb, hdb⟩ := hs
                exact ⟨B0, b, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hB0, hb, hdb⟩))
                K hK (hKAcc_back fr hfr K _ hk),
            fun x ⟨K, hk⟩ => f6 x ⟨K, hKAcc_back fr hfr K x hk⟩⟩⟩
  · iapply (Graded.sep_intro_at
      (P := (liftI (HiddenHalf H_reg) : tProp GF C) ls.st.w)
      (Q := (tokT e (IslandsExTok.SlotBind s B') : tProp GF C) ls.st.w)
      (f₁ := ∅) (f₂ := {e}) (Finset.empty_union _).symm (Finset.disjoint_empty_left _)) $$ [HH_ext Hsb]
    isplitl [HH_ext]
    · unfold liftI Timed.lift Graded.embed
      isplit
      · ipureintro; rfl
      · iexact HH_ext
    · unfold tokT Timed.lift Graded.tok
      isplit
      · ipureintro; rfl
      · iexact Hsb

private theorem updLR_claimBind_upd {B B' A H : Finset Atom} {s : Slot} {p : C}
    (hdiff : ∀ b, (b ∈ B' ↔ b ∈ B) ∨ b ∈ A) :
    now (fun w => ∀ a ∈ A, a ∉ w.dead ∧ a ∉ w.hid) ∗ liftI (HiddenHalf H) ∗
      ClaimIn B s p ⊢
      updOf (UMLR interp) iprop(liftI (HiddenHalf H) ∗ ClaimIn B' s p) := by
  intro w f
  refine Graded.sep_elim_at fun f₁ f₂ hf hd => ?_
  refine sep_elim_at_r fun f₂₁ f₂₂ hf₂ hd₂ => ?_
  show (iprop(⌜f₁ = ∅ ∧ ∀ a ∈ A, a ∉ w.dead ∧ a ∉ w.hid⌝ ∧ emp) ∗
        iprop(⌜f₂₁ = ∅⌝ ∧ HiddenHalf H) ∗
        iprop(⌜f₂₂ = {.claim s p}⌝ ∧ IslandsExTok.ClaimBind s B)) ⊢
    Islands2.UpdG (RegLR (ii interp) w)
      ((iprop(liftI (HiddenHalf H) ∗ ClaimIn B' s p) : tProp GF C) w) f
  iintro ⟨⟨⟨%hf₁, %hA_open⟩, -⟩, ⟨%hf₂₁, HH_ext⟩, ⟨%hf₂₂, Hcb⟩⟩
  subst hf₁ hf₂₁ hf₂₂
  rw [Finset.empty_union] at hf₂; subst hf₂
  rw [Finset.empty_union] at hf; subst hf
  unfold Islands2.UpdG
  iintro %F %hdis HR
  unfold RegLR
  icases HR with ⟨%ls, %P_O, %H_m, %V_m, %Z_m, %J_m, %E_m, %hh, HHm, HVm, HZm, HJm, HEm, HGR, Hc, HX⟩
  obtain ⟨hw, hO, hdP, hL, hA, hI, hF, hE0, hE1⟩ := hh
  subst hw
  rw [regXSeat_XP, ep_eq_exState]
  unfold ExState
  icases HX with ⟨HX_seat, %M_ex, %H_reg, %R, %M_st, %d_top, %H_top, %O_top, %U_top, %w_top, %D_pers, %Fs,
    %hp, Hex, HH_reg, Hst, HHv, HOw, #HDp, #HR⟩
  icases (ghost_var_agree (GF := GF) (RegExG.γ_H GF (C := C)) H_reg (DFrac.own (1 : Qp).half) H
    (DFrac.own (1 : Qp).half)) $$ HH_reg HH_ext with %hHeq
  subst hHeq
  have hcb_un : IslandsExTok.ClaimBind (GF := GF) s B ⊢
      ghost_map_elem (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1) (4 * s.nat + 3)
        (ExEntry.claimBind (C := C) B) := .rfl
  icases hcb_un $$ Hcb with Hcb
  icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst Hcb with %hB_get
  imod (ghost_map_update (GF := GF) (K := Nat) (V := ExEntry C) (H := NMap)
    (ExEntry.claimBind (C := C) B')) $$ Hst Hcb with ⟨Hst, Hcb⟩
  set M_st' := insert M_st (4 * s.nat + 3) (ExEntry.claimBind (C := C) B')
  have heO : End.claim s p ∈ ls.st.O := by rw [hO]; simp
  obtain ⟨is, his, hpr_s, -, -⟩ := hL.inv.part.claim_agree s p (.inl heO)
  have hno_fp_cl : ∀ t it e', ls.st.get t = some it → e' ∈ it.fp →
      (match e' with | .claim r _ => r ≠ s | _ => True) := by
    intro t it e' ht hfp'
    cases e' with
    | claim r p' =>
      intro hEq; subst hEq
      obtain ⟨j, hj, hpr_j, -⟩ := hL.inv.part.claim_agree r p' (.inr ⟨t, it, ht, hfp'⟩)
      rw [his] at hj; cases hj; rw [hpr_s] at hpr_j; subst hpr_j
      exact hL.inv.part.disjO (.claim r p) t ⟨it, ht, hfp'⟩ heO
    | _ => trivial
  have hno_PO_cl : ∀ e' ∈ P_O, match e' with | .claim r _ => r ≠ s | _ => True := by
    intro e' he'
    have hne : e' ≠ .claim s p := fun h => Finset.disjoint_left.1 hdP (by simp) (h ▸ he')
    have he'O : e' ∈ ls.st.O := by rw [hO]; exact Finset.mem_union_right _ he'
    cases e' with
    | claim r p' =>
      intro hEq; subst hEq
      obtain ⟨j, hj, hpr_j, -⟩ := hL.inv.part.claim_agree r p' (.inl he'O)
      rw [his] at hj; cases hj; rw [hpr_s] at hpr_j; subst hpr_j
      exact hne rfl
    | _ => trivial
  have hSealed_hid : ∀ K : Finset Atom, (∀ a ∈ K, a ∈ ls.st.w.hid) →
      ∀ x, SealedEnd ls.st M_st' K x ↔ SealedEnd ls.st M_st K x := by
    intro K hKh x
    have hA_nd : ∀ b ∈ A, ¬ dead (killT K ls.st.w) b := fun b hbA ⟨c, hc, hbc⟩ => by
      rcases hc with hc | hc
      · exact (hA_open b hbA).1 (ls.st.w.dead_down hbc hc)
      · exact (hA_open b hbA).2 (ls.st.w.hid_down hbc (hKh c (Finset.mem_toList.1 hc)))
    cases x with
    | key r _ _ _ => simp only [SealedEnd, M_st']; rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]
    | «show» r _ => simp only [SealedEnd, M_st']; rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]
    | claim r _ =>
      simp only [SealedEnd, M_st']
      rw [LawfulPartialMap.get?_insert]
      by_cases hEq : 4 * s.nat + 3 = 4 * r.nat + 3
      · rw [ite_eq_left hEq]
        have hr_eq : s.nat = r.nat := by omega
        rw [← hr_eq, hB_get]
        constructor
        · rintro ⟨_, b, ⟨rfl⟩, hb, hdb⟩
          rcases hdiff b with hiff | hbA
          · exact ⟨B, b, rfl, hiff.1 hb, hdb⟩
          · exact absurd hdb (hA_nd b hbA)
        · rintro ⟨_, b, ⟨rfl⟩, hb, hdb⟩
          rcases hdiff b with hiff | hbA
          · exact ⟨B', b, rfl, hiff.2 hb, hdb⟩
          · exact absurd hdb (hA_nd b hbA)
      · rw [ite_eq_right hEq]
    | busy _ => exact Iff.rfl
  have hAcc_back : ∀ K : Finset Atom, (∀ a ∈ K, a ∈ ls.st.w.hid) →
      ∀ x, AccEnd ls.st M_st' K x → AccEnd ls.st M_st K x := by
    intro K hKh x h
    induction h with
    | top hm hns => exact .top hm fun hs => hns ((hSealed_hid K hKh _).2 hs)
    | via_key hu hf' _ hns ih => exact .via_key hu hf' ih fun hs => hns ((hSealed_hid K hKh _).2 hs)
    | via_claim hu hk hd hf' _ hns ih => exact .via_claim hu hk hd hf' ih fun hs => hns ((hSealed_hid K hKh _).2 hs)
  have hKAcc_ne_cl : ∀ fr ∈ Fs, ∀ K r p', KAccFrom fr.O fr.w_e ls.st M_st' K (.claim r p') → r ≠ s := by
    intro fr hfr K r p' h
    cases h with
    | top hm _ => exact hno_PO_cl _ (hp.po_eq ▸ mem_framesO.2 ⟨fr, hfr, hm⟩)
    | via_key hu hf' _ _ => exact hno_fp_cl _ _ _ hu hf'
    | via_claim_old hu _ _ hf' _ _ => exact hno_fp_cl _ _ _ hu hf'
  have hKAcc_back : ∀ fr ∈ Fs, ∀ K x, KAccFrom fr.O fr.w_e ls.st M_st' K x →
      KAccFrom fr.O fr.w_e ls.st M_st K x := by
    intro fr hfr K x h
    have hns_of : ∀ {y}, (match y with | .claim r _ => r ≠ s | _ => True) →
        ¬ SealedEnd ls.st M_st' K y → ¬ SealedEnd ls.st M_st K y := by
      intro y hne hns hs
      apply hns
      cases y with
      | key r _ _ _ =>
        obtain ⟨B0, b, hB0, hb, hdb⟩ := hs
        exact ⟨B0, b, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hB0, hb, hdb⟩
      | «show» r _ =>
        obtain ⟨B0, b, hB0, hb, hdb⟩ := hs
        exact ⟨B0, b, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hB0, hb, hdb⟩
      | claim r _ =>
        obtain ⟨B0, b, hB0, hb, hdb⟩ := hs
        exact ⟨B0, b, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by
          intro eq; exact hne (Slot.nat_inj.1 (by omega)).symm)]; exact hB0, hb, hdb⟩
      | busy _ => exact hs
    induction h with
    | top hm hns =>
      exact .top hm (hns_of (hno_PO_cl _ (hp.po_eq ▸ mem_framesO.2 ⟨fr, hfr, hm⟩)) hns)
    | via_key hu hf' _ hns ih =>
      exact .via_key hu hf' ih (hns_of (hno_fp_cl _ _ _ hu hf') hns)
    | via_claim_old hu hk hd hf' _ hns ih =>
      exact .via_claim_old hu hk hd hf' ih (hns_of (hno_fp_cl _ _ _ hu hf') hns)
  imodintro
  iexists {.claim s p}
  isplitl []
  · ipureintro; exact hdis
  isplitr [HH_ext Hcb]
  · iexists ls, P_O, H_m, V_m, Z_m, J_m, E_m
    iframe HHm HVm HZm HJm HEm HGR Hc
    isplitl []
    · ipureintro; exact ⟨rfl, hO, hdP, hL, hA, hI, hF, hE0, hE1⟩
    · rw [regXSeat_XP, ep_eq_exState]
      iframe HX_seat
      unfold ExState
      iexists M_ex, H_reg, R, M_st', d_top, H_top, O_top, U_top, w_top, D_pers, Fs
      iframe Hex HH_reg Hst HHv HOw HDp HR
      ipureintro
      refine ⟨hp.po_eq, hp.r_dom, hp.noOpen, hp.open_unsealed, hp.halves_sub, hp.dom_ex,
        hp.h_alive, hp.hid_sub,
        fun a haH hst => hp.hid_spec a haH fun k s_b hm =>
          hst k s_b (by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hm),
        hp.w_top_le, hp.prot_alive, hp.dead_factor,
        fun t it ct ft ht hHS x hx => by
          have hb := hp.bind_nested t it ct ft ht hHS x hx
          have hxfp : x ∈ it.fp := by rcases hHS with h | h <;> simpa [Isl.fp, Stage.fp, h] using hx
          have hne := hno_fp_cl t it x ht hxfp
          cases x with
          | key r _ _ _ =>
            obtain ⟨B0, hB0, h1, h2⟩ := hb
            exact ⟨B0, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hB0, h1, h2⟩
          | «show» r _ =>
            obtain ⟨B0, hB0, h1, h2⟩ := hb
            exact ⟨B0, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hB0, h1, h2⟩
          | claim r _ =>
            obtain ⟨B0, hB0, h1, h2⟩ := hb
            exact ⟨B0, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by intro eq; exact hne (Slot.nat_inj.1 (by omega)).symm)]; exact hB0, h1, h2⟩
          | busy _ => trivial,
        fun t j hj hnr a haH hnd hle hacc => by
          by_cases hah : a ∈ ls.st.w.hid
          · exact hp.slotInv t j hj hnr a haH hnd hle
              (hAcc_back {a} (fun x hx => (Finset.mem_singleton.1 hx) ▸ hah) _ hacc)
          · exact .inr hah,
        fun u iu hu hnd huh hns K hK hacc => by
          have hKh : ∀ a ∈ K, a ∈ ls.st.w.hid := fun a ha => by
            rcases hK with rfl | ⟨a₀, -, ha₀h, rfl⟩
            · cases ha
            · exact (Finset.mem_singleton.1 ha) ▸ ha₀h
          have hns0 : ¬ SealedEnd ls.st M_st {u.atom} (.claim u iu.prom) :=
            fun hs => hns ((hSealed_hid {u.atom} (fun x hx => (Finset.mem_singleton.1 hx) ▸ huh) _).2 hs)
          exact hp.sealedAtomClaimInv u iu hu hnd huh hns0 K hK (hAcc_back K hKh _ hacc),
        ⟨by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hp.mst.top,
         fun k t a hm => by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)] at hm; exact hp.mst.stored k t a hm,
         fun fr hfr => by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hp.mst.frames_in fr hfr,
         fun k d₀ H₀ O₀ U₀ w₀ d' H' U' w_e' O' H_hv hm => by
           rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)] at hm
           exact hp.mst.frames_out k d₀ H₀ O₀ U₀ w₀ d' H' U' w_e' O' H_hv hm,
         fun t ht => by
           obtain ⟨B0, hB0⟩ := hp.mst.slot_dom t ht
           exact ⟨B0, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hB0⟩,
         fun t ht => by
           have hts : t ≠ s := fun heq => by
             subst heq; obtain ⟨-, h3⟩ := hp.mst.slot_none t ht; rw [hB_get] at h3; cases h3
           obtain ⟨h2, h3⟩ := hp.mst.slot_none t ht
           exact ⟨by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact h2,
                  by rw [LawfulPartialMap.get?_insert, ite_eq_right (by intro eq; exact hts (Slot.nat_inj.1 (by omega)).symm)]; exact h3⟩⟩,
        hp.stack,
        fun fr hfr => by
          obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hp.frames fr hfr
          exact ⟨f1,
            fun u p' hup => by
              have hne : u ≠ s := hno_PO_cl _ (hp.po_eq ▸ mem_framesO.2 ⟨fr, hfr, hup⟩)
              obtain ⟨B0, hB0, hsub⟩ := f2 u p' hup
              exact ⟨B0, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by intro eq; exact hne (Slot.nat_inj.1 (by omega)).symm)]; exact hB0, hsub⟩,
            f3,
            fun t j hj hnr hnd a haH hah hle hk => f4 t j hj hnr hnd a haH hah hle (hKAcc_back fr hfr {a} _ hk),
            fun u iu hu hnd huh hns K hK hk => by
              have hne : u ≠ s := hKAcc_ne_cl fr hfr K u iu.prom hk
              exact f5 u iu hu hnd huh (fun hs => hns (by
                obtain ⟨B0, b, hB0, hb, hdb⟩ := hs
                exact ⟨B0, b, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by intro eq; exact hne (Slot.nat_inj.1 (by omega)).symm)]; exact hB0, hb, hdb⟩))
                K hK (hKAcc_back fr hfr K _ hk),
            fun x ⟨K, hk⟩ => f6 x ⟨K, hKAcc_back fr hfr K x hk⟩⟩⟩
  · iapply (Graded.sep_intro_at
      (P := (liftI (HiddenHalf H_reg) : tProp GF C) ls.st.w)
      (Q := (ClaimIn B' s p : tProp GF C) ls.st.w)
      (f₁ := ∅) (f₂ := {.claim s p}) (Finset.empty_union _).symm (Finset.disjoint_empty_left _)) $$ [HH_ext Hcb]
    isplitl [HH_ext]
    · unfold liftI Timed.lift Graded.embed
      isplit
      · ipureintro; rfl
      · iexact HH_ext
    · unfold ClaimIn tokT Timed.lift Graded.tok
      isplit
      · ipureintro; rfl
      · iexact Hcb

private theorem updLR_slotBind_add {B A : Finset Atom} {s : Slot} {e : End C}
    (he_key : (∃ m c p, e = .key s m c p) ∨ (∃ c, e = .show s c)) :
    tokT e (IslandsExTok.SlotBind s B) ⊢
      updOf (UMLR interp) (tokT e (IslandsExTok.SlotBind s (B ∪ A))) := by
  intro w f
  show iprop(⌜f = {e}⌝ ∧ IslandsExTok.SlotBind s B) ⊢
    Islands2.UpdG (RegLR (ii interp) w) ((tokT e (IslandsExTok.SlotBind s (B ∪ A)) : tProp GF C) w) f
  iintro ⟨%hf, Hsb⟩
  subst hf
  unfold Islands2.UpdG
  iintro %F %hdis HR
  unfold RegLR
  icases HR with ⟨%ls, %P_O, %H_m, %V_m, %Z_m, %J_m, %E_m, %hh, HHm, HVm, HZm, HJm, HEm, HGR, Hc, HX⟩
  obtain ⟨hw, hO, hdP, hL, hA, hI, hF, hE0, hE1⟩ := hh
  subst hw
  rw [regXSeat_XP, ep_eq_exState]
  unfold ExState
  icases HX with ⟨HX_seat, %M_ex, %H_reg, %R, %M_st, %d_top, %H_top, %O_top, %U_top, %w_top, %D_pers, %Fs,
    %hp, Hex, HH_reg, Hst, HHv, HOw, #HDp, #HR⟩
  have hsb_un : IslandsExTok.SlotBind (GF := GF) s B ⊢
      ghost_map_elem (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1) (4 * s.nat + 2)
        (ExEntry.slotBind (C := C) B) := .rfl
  icases hsb_un $$ Hsb with Hsb
  icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst Hsb with %hB_get
  imod (ghost_map_update (GF := GF) (K := Nat) (V := ExEntry C) (H := NMap)
    (ExEntry.slotBind (C := C) (B ∪ A))) $$ Hst Hsb with ⟨Hst, Hsb⟩
  set M_st' := insert M_st (4 * s.nat + 2) (ExEntry.slotBind (C := C) (B ∪ A))
  have heO : e ∈ ls.st.O := by rw [hO]; simp
  have hagree_s : ∃ is, ls.st.get s = some is ∧ is.keyEnd s = e := by
    rcases he_key with ⟨m, c, p, rfl⟩ | ⟨c, rfl⟩
    · obtain ⟨is, his, -, hke, -⟩ := hL.inv.part.key_agree s m c p (.inl heO)
      exact ⟨is, his, hke⟩
    · obtain ⟨is, his, -, hke, -⟩ := hL.inv.part.show_agree s c (.inl heO)
      exact ⟨is, his, hke⟩
  obtain ⟨is, his, hke_s⟩ := hagree_s
  have his0 : ls.nv.st.get s = some is := his
  have hno_fp_slot : ∀ t it e', ls.st.get t = some it → e' ∈ it.fp →
      (match e' with | .key r _ _ _ | .show r _ => r ≠ s | _ => True) := by
    intro t it e' ht hfp'
    cases e' with
    | key r m c p =>
      intro hEq; subst hEq
      obtain ⟨j, hj, -, hke_j, -⟩ := hL.inv.part.key_agree r m c p (.inr ⟨t, it, ht, hfp'⟩)
      rw [his0] at hj; cases hj; rw [hke_s] at hke_j
      exact hL.inv.part.disjO e t ⟨it, ht, hke_j ▸ hfp'⟩ heO
    | «show» r c =>
      intro hEq; subst hEq
      obtain ⟨j, hj, -, hke_j, -⟩ := hL.inv.part.show_agree r c (.inr ⟨t, it, ht, hfp'⟩)
      rw [his0] at hj; cases hj; rw [hke_s] at hke_j
      exact hL.inv.part.disjO e t ⟨it, ht, hke_j ▸ hfp'⟩ heO
    | claim _ _ => trivial
    | busy _ => trivial
  have hSealed_mono : ∀ K x, SealedEnd ls.st M_st K x → SealedEnd ls.st M_st' K x := by
    intro K x hs
    cases x with
    | key r _ _ _ =>
      obtain ⟨B0, b, hB0, hb, hdb⟩ := hs
      by_cases hEq : 4 * s.nat + 2 = 4 * r.nat + 2
      · have hr : s.nat = r.nat := by omega
        rw [← hr, hB_get] at hB0; cases hB0
        exact ⟨B ∪ A, b, by rw [LawfulPartialMap.get?_insert, ite_eq_left hEq], Finset.mem_union_left _ hb, hdb⟩
      · exact ⟨B0, b, by rw [LawfulPartialMap.get?_insert, ite_eq_right hEq]; exact hB0, hb, hdb⟩
    | «show» r _ =>
      obtain ⟨B0, b, hB0, hb, hdb⟩ := hs
      by_cases hEq : 4 * s.nat + 2 = 4 * r.nat + 2
      · have hr : s.nat = r.nat := by omega
        rw [← hr, hB_get] at hB0; cases hB0
        exact ⟨B ∪ A, b, by rw [LawfulPartialMap.get?_insert, ite_eq_left hEq], Finset.mem_union_left _ hb, hdb⟩
      · exact ⟨B0, b, by rw [LawfulPartialMap.get?_insert, ite_eq_right hEq]; exact hB0, hb, hdb⟩
    | claim r _ =>
      obtain ⟨B0, b, hB0, hb, hdb⟩ := hs
      exact ⟨B0, b, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hB0, hb, hdb⟩
    | busy _ => exact hs
  have hAcc_back : ∀ K x, AccEnd ls.st M_st' K x → AccEnd ls.st M_st K x := by
    intro K x h; induction h with
    | top hm hns => exact .top hm fun hs => hns (hSealed_mono K _ hs)
    | via_key hu hf' _ hns ih => exact .via_key hu hf' ih fun hs => hns (hSealed_mono K _ hs)
    | via_claim hu hk hd hf' _ hns ih => exact .via_claim hu hk hd hf' ih fun hs => hns (hSealed_mono K _ hs)
  have hKAcc_back : ∀ O_k w_k K x, KAccFrom O_k w_k ls.st M_st' K x → KAccFrom O_k w_k ls.st M_st K x := by
    intro O_k w_k K x h; induction h with
    | top hm hns => exact .top hm fun hs => hns (hSealed_mono K _ hs)
    | via_key hu hf' _ hns ih => exact .via_key hu hf' ih fun hs => hns (hSealed_mono K _ hs)
    | via_claim_old hu hk hd hf' _ hns ih => exact .via_claim_old hu hk hd hf' ih fun hs => hns (hSealed_mono K _ hs)
  imodintro
  iexists {e}
  isplitl []
  · ipureintro; exact hdis
  isplitr [Hsb]
  · iexists ls, P_O, H_m, V_m, Z_m, J_m, E_m
    iframe HHm HVm HZm HJm HEm HGR Hc
    isplitl []
    · ipureintro; exact ⟨rfl, hO, hdP, hL, hA, hI, hF, hE0, hE1⟩
    · rw [regXSeat_XP, ep_eq_exState]
      iframe HX_seat
      unfold ExState
      iexists M_ex, H_reg, R, M_st', d_top, H_top, O_top, U_top, w_top, D_pers, Fs
      iframe Hex HH_reg Hst HHv HOw HDp HR
      ipureintro
      refine ⟨hp.po_eq, hp.r_dom, hp.noOpen, hp.open_unsealed, hp.halves_sub, hp.dom_ex,
        hp.h_alive, hp.hid_sub,
        fun a haH hst => hp.hid_spec a haH fun k s_b hm =>
          hst k s_b (by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hm),
        hp.w_top_le, hp.prot_alive, hp.dead_factor,
        fun t it ct ft ht hHS x hx => by
          have hb := hp.bind_nested t it ct ft ht hHS x hx
          have hxfp : x ∈ it.fp := by rcases hHS with h | h <;> simpa [Isl.fp, Stage.fp, h] using hx
          have hne := hno_fp_slot t it x ht hxfp
          cases x with
          | key r _ _ _ =>
            obtain ⟨B0, hB0, h1, h2⟩ := hb
            exact ⟨B0, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by intro eq; exact hne (Slot.nat_inj.1 (by omega)).symm)]; exact hB0, h1, h2⟩
          | «show» r _ =>
            obtain ⟨B0, hB0, h1, h2⟩ := hb
            exact ⟨B0, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by intro eq; exact hne (Slot.nat_inj.1 (by omega)).symm)]; exact hB0, h1, h2⟩
          | claim r _ =>
            obtain ⟨B0, hB0, h1, h2⟩ := hb
            exact ⟨B0, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hB0, h1, h2⟩
          | busy _ => trivial,
        fun t j hj hnr a haH hnd hle hacc => hp.slotInv t j hj hnr a haH hnd hle (hAcc_back {a} _ hacc),
        fun u iu hu hnd huh hns K hK hacc =>
          hp.sealedAtomClaimInv u iu hu hnd huh (fun hs => hns (hSealed_mono {u.atom} _ hs)) K hK (hAcc_back K _ hacc),
        ⟨by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hp.mst.top,
         fun k t a hm => by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)] at hm; exact hp.mst.stored k t a hm,
         fun fr hfr => by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hp.mst.frames_in fr hfr,
         fun k d₀ H₀ O₀ U₀ w₀ d' H' U' w_e' O' H_hv hm => by
           rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)] at hm
           exact hp.mst.frames_out k d₀ H₀ O₀ U₀ w₀ d' H' U' w_e' O' H_hv hm,
         fun t ht => by
           by_cases hts : t = s
           · subst hts; exact ⟨B ∪ A, by rw [LawfulPartialMap.get?_insert, ite_eq_left rfl]⟩
           · obtain ⟨B0, hB0⟩ := hp.mst.slot_dom t ht
             exact ⟨B0, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by intro eq; exact hts (Slot.nat_inj.1 (by omega)).symm)]; exact hB0⟩,
         fun t ht => by
           have hts : t ≠ s := fun heq => by
             subst heq; obtain ⟨h2, -⟩ := hp.mst.slot_none t ht; rw [hB_get] at h2; cases h2
           obtain ⟨h2, h3⟩ := hp.mst.slot_none t ht
           exact ⟨by rw [LawfulPartialMap.get?_insert, ite_eq_right (by intro eq; exact hts (Slot.nat_inj.1 (by omega)).symm)]; exact h2,
                  by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact h3⟩⟩,
        hp.stack,
        fun fr hfr => by
          obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hp.frames fr hfr
          exact ⟨f1,
            fun u p hup => by
              obtain ⟨B0, hB0, hsub⟩ := f2 u p hup
              exact ⟨B0, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hB0, hsub⟩,
            f3,
            fun t j hj hnr hnd a haH hah hle hk => f4 t j hj hnr hnd a haH hah hle (hKAcc_back fr.O fr.w_e {a} _ hk),
            fun u iu hu hnd huh hns K hK hk =>
              f5 u iu hu hnd huh (fun hs => hns (hSealed_mono {u.atom} _ hs)) K hK (hKAcc_back fr.O fr.w_e K _ hk),
            fun x ⟨K, hk⟩ => f6 x ⟨K, hKAcc_back fr.O fr.w_e K x hk⟩⟩⟩
  · unfold tokT Timed.lift Graded.tok
    isplit
    · ipureintro; rfl
    · iexact Hsb

private theorem updLR_claimBind_add {B A : Finset Atom} {s : Slot} {p : C} :
    ClaimIn B s p ⊢ updOf (UMLR interp) (ClaimIn (B ∪ A) s p) := by
  intro w f
  show iprop(⌜f = {.claim s p}⌝ ∧ IslandsExTok.ClaimBind s B) ⊢
    Islands2.UpdG (RegLR (ii interp) w) ((ClaimIn (B ∪ A) s p : tProp GF C) w) f
  iintro ⟨%hf, Hcb⟩
  subst hf
  unfold Islands2.UpdG
  iintro %F %hdis HR
  unfold RegLR
  icases HR with ⟨%ls, %P_O, %H_m, %V_m, %Z_m, %J_m, %E_m, %hh, HHm, HVm, HZm, HJm, HEm, HGR, Hc, HX⟩
  obtain ⟨hw, hO, hdP, hL, hA, hI, hF, hE0, hE1⟩ := hh
  subst hw
  rw [regXSeat_XP, ep_eq_exState]
  unfold ExState
  icases HX with ⟨HX_seat, %M_ex, %H_reg, %R, %M_st, %d_top, %H_top, %O_top, %U_top, %w_top, %D_pers, %Fs,
    %hp, Hex, HH_reg, Hst, HHv, HOw, #HDp, #HR⟩
  have hcb_un : IslandsExTok.ClaimBind (GF := GF) s B ⊢
      ghost_map_elem (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1) (4 * s.nat + 3)
        (ExEntry.claimBind (C := C) B) := .rfl
  icases hcb_un $$ Hcb with Hcb
  icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst Hcb with %hB_get
  imod (ghost_map_update (GF := GF) (K := Nat) (V := ExEntry C) (H := NMap)
    (ExEntry.claimBind (C := C) (B ∪ A))) $$ Hst Hcb with ⟨Hst, Hcb⟩
  set M_st' := insert M_st (4 * s.nat + 3) (ExEntry.claimBind (C := C) (B ∪ A))
  have heO : End.claim s p ∈ ls.st.O := by rw [hO]; simp
  obtain ⟨is, his, hpr_s, -, -⟩ := hL.inv.part.claim_agree s p (.inl heO)
  have hno_fp_cl : ∀ t it e', ls.st.get t = some it → e' ∈ it.fp →
      (match e' with | .claim r _ => r ≠ s | _ => True) := by
    intro t it e' ht hfp'
    cases e' with
    | claim r p' =>
      intro hEq; subst hEq
      obtain ⟨j, hj, hpr_j, -⟩ := hL.inv.part.claim_agree r p' (.inr ⟨t, it, ht, hfp'⟩)
      rw [his] at hj; cases hj; rw [hpr_s] at hpr_j; subst hpr_j
      exact hL.inv.part.disjO (.claim r p) t ⟨it, ht, hfp'⟩ heO
    | _ => trivial
  have hno_PO_cl : ∀ e' ∈ P_O, match e' with | .claim r _ => r ≠ s | _ => True := by
    intro e' he'
    have hne : e' ≠ .claim s p := fun h => Finset.disjoint_left.1 hdP (by simp) (h ▸ he')
    have he'O : e' ∈ ls.st.O := by rw [hO]; exact Finset.mem_union_right _ he'
    cases e' with
    | claim r p' =>
      intro hEq; subst hEq
      obtain ⟨j, hj, hpr_j, -⟩ := hL.inv.part.claim_agree r p' (.inl he'O)
      rw [his] at hj; cases hj; rw [hpr_s] at hpr_j; subst hpr_j
      exact hne rfl
    | _ => trivial
  have hSealed_mono : ∀ K x, SealedEnd ls.st M_st K x → SealedEnd ls.st M_st' K x := by
    intro K x hs
    cases x with
    | key r _ _ _ =>
      obtain ⟨B0, b, hB0, hb, hdb⟩ := hs
      exact ⟨B0, b, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hB0, hb, hdb⟩
    | «show» r _ =>
      obtain ⟨B0, b, hB0, hb, hdb⟩ := hs
      exact ⟨B0, b, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hB0, hb, hdb⟩
    | claim r _ =>
      obtain ⟨B0, b, hB0, hb, hdb⟩ := hs
      by_cases hEq : 4 * s.nat + 3 = 4 * r.nat + 3
      · have hr : s.nat = r.nat := by omega
        rw [← hr, hB_get] at hB0; cases hB0
        exact ⟨B ∪ A, b, by rw [LawfulPartialMap.get?_insert, ite_eq_left hEq], Finset.mem_union_left _ hb, hdb⟩
      · exact ⟨B0, b, by rw [LawfulPartialMap.get?_insert, ite_eq_right hEq]; exact hB0, hb, hdb⟩
    | busy _ => exact hs
  have hAcc_back : ∀ K x, AccEnd ls.st M_st' K x → AccEnd ls.st M_st K x := by
    intro K x h; induction h with
    | top hm hns => exact .top hm fun hs => hns (hSealed_mono K _ hs)
    | via_key hu hf' _ hns ih => exact .via_key hu hf' ih fun hs => hns (hSealed_mono K _ hs)
    | via_claim hu hk hd hf' _ hns ih => exact .via_claim hu hk hd hf' ih fun hs => hns (hSealed_mono K _ hs)
  have hKAcc_back : ∀ O_k w_k K x, KAccFrom O_k w_k ls.st M_st' K x → KAccFrom O_k w_k ls.st M_st K x := by
    intro O_k w_k K x h; induction h with
    | top hm hns => exact .top hm fun hs => hns (hSealed_mono K _ hs)
    | via_key hu hf' _ hns ih => exact .via_key hu hf' ih fun hs => hns (hSealed_mono K _ hs)
    | via_claim_old hu hk hd hf' _ hns ih => exact .via_claim_old hu hk hd hf' ih fun hs => hns (hSealed_mono K _ hs)
  imodintro
  iexists {.claim s p}
  isplitl []
  · ipureintro; exact hdis
  isplitr [Hcb]
  · iexists ls, P_O, H_m, V_m, Z_m, J_m, E_m
    iframe HHm HVm HZm HJm HEm HGR Hc
    isplitl []
    · ipureintro; exact ⟨rfl, hO, hdP, hL, hA, hI, hF, hE0, hE1⟩
    · rw [regXSeat_XP, ep_eq_exState]
      iframe HX_seat
      unfold ExState
      iexists M_ex, H_reg, R, M_st', d_top, H_top, O_top, U_top, w_top, D_pers, Fs
      iframe Hex HH_reg Hst HHv HOw HDp HR
      ipureintro
      refine ⟨hp.po_eq, hp.r_dom, hp.noOpen, hp.open_unsealed, hp.halves_sub, hp.dom_ex,
        hp.h_alive, hp.hid_sub,
        fun a haH hst => hp.hid_spec a haH fun k s_b hm =>
          hst k s_b (by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hm),
        hp.w_top_le, hp.prot_alive, hp.dead_factor,
        fun t it ct ft ht hHS x hx => by
          have hb := hp.bind_nested t it ct ft ht hHS x hx
          have hxfp : x ∈ it.fp := by rcases hHS with h | h <;> simpa [Isl.fp, Stage.fp, h] using hx
          have hne := hno_fp_cl t it x ht hxfp
          cases x with
          | key r _ _ _ =>
            obtain ⟨B0, hB0, h1, h2⟩ := hb
            exact ⟨B0, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hB0, h1, h2⟩
          | «show» r _ =>
            obtain ⟨B0, hB0, h1, h2⟩ := hb
            exact ⟨B0, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hB0, h1, h2⟩
          | claim r _ =>
            obtain ⟨B0, hB0, h1, h2⟩ := hb
            exact ⟨B0, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by intro eq; exact hne (Slot.nat_inj.1 (by omega)).symm)]; exact hB0, h1, h2⟩
          | busy _ => trivial,
        fun t j hj hnr a haH hnd hle hacc => hp.slotInv t j hj hnr a haH hnd hle (hAcc_back {a} _ hacc),
        fun u iu hu hnd huh hns K hK hacc =>
          hp.sealedAtomClaimInv u iu hu hnd huh (fun hs => hns (hSealed_mono {u.atom} _ hs)) K hK (hAcc_back K _ hacc),
        ⟨by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hp.mst.top,
         fun k t a hm => by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)] at hm; exact hp.mst.stored k t a hm,
         fun fr hfr => by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hp.mst.frames_in fr hfr,
         fun k d₀ H₀ O₀ U₀ w₀ d' H' U' w_e' O' H_hv hm => by
           rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)] at hm
           exact hp.mst.frames_out k d₀ H₀ O₀ U₀ w₀ d' H' U' w_e' O' H_hv hm,
         fun t ht => by
           obtain ⟨B0, hB0⟩ := hp.mst.slot_dom t ht
           exact ⟨B0, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hB0⟩,
         fun t ht => by
           have hts : t ≠ s := fun heq => by
             subst heq; obtain ⟨-, h3⟩ := hp.mst.slot_none t ht; rw [hB_get] at h3; cases h3
           obtain ⟨h2, h3⟩ := hp.mst.slot_none t ht
           exact ⟨by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact h2,
                  by rw [LawfulPartialMap.get?_insert, ite_eq_right (by intro eq; exact hts (Slot.nat_inj.1 (by omega)).symm)]; exact h3⟩⟩,
        hp.stack,
        fun fr hfr => by
          obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hp.frames fr hfr
          exact ⟨f1,
            fun u p' hup => by
              have hne : u ≠ s := hno_PO_cl _ (hp.po_eq ▸ mem_framesO.2 ⟨fr, hfr, hup⟩)
              obtain ⟨B0, hB0, hsub⟩ := f2 u p' hup
              exact ⟨B0, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by intro eq; exact hne (Slot.nat_inj.1 (by omega)).symm)]; exact hB0, hsub⟩,
            f3,
            fun t j hj hnr hnd a haH hah hle hk => f4 t j hj hnr hnd a haH hah hle (hKAcc_back fr.O fr.w_e {a} _ hk),
            fun u iu hu hnd huh hns K hK hk =>
              f5 u iu hu hnd huh (fun hs => hns (hSealed_mono {u.atom} _ hs)) K hK (hKAcc_back fr.O fr.w_e K _ hk),
            fun x ⟨K, hk⟩ => f6 x ⟨K, hKAcc_back fr.O fr.w_e K x hk⟩⟩⟩
  · unfold ClaimIn tokT Timed.lift Graded.tok
    isplit
    · ipureintro; rfl
    · iexact Hcb

theorem keyIn_bind_add_clLR {B A : Finset Atom} {s : Slot} {m : KMode} {c p : C} :
    KeyIn B s m c p ⊢ updOf (UMLR interp) (KeyIn (B ∪ A) s m c p) :=
  updLR_slotBind_add (by cases m with | edit => exact .inl ⟨.edit, c, p, rfl⟩ | «show» => exact .inr ⟨c, rfl⟩)

theorem keyOIn_bind_add_clLR {B A : Finset Atom} {s : Slot} {c p : C} :
    KeyOIn B s c p ⊢ updOf (UMLR interp) (KeyOIn (B ∪ A) s c p) :=
  updLR_slotBind_add (.inl ⟨.own, c, p, rfl⟩)

theorem claimIn_bind_add_clLR {B A : Finset Atom} {s : Slot} {p : C} :
    ClaimIn B s p ⊢ updOf (UMLR interp) (ClaimIn (B ∪ A) s p) :=
  updLR_claimBind_add

/-! ## Enclosed drop & owner-key laws (`dropX_in`, `drop_claim_in`, `drop_showX_in`, `own_unmark_in`, `own_inertX_in`) -/

theorem dropX_in_clLR {B : Finset Atom} {s : Slot} {c p : C} :
    (iprop(inertX s c p ∗ KeyIn B s .edit c p) : tProp GF C) ⊢ updOf (UMLR interp) emp := by
  unfold inertX
  refine sep_exists_right.1.trans (exists_elim fun R => sep_exists_right.1.trans (exists_elim fun Zs =>
    sep_exists_right.1.trans (exists_elim fun Ds => ?_)))
  refine persistent_and_sep_assoc.2.trans (pure_elim_left fun hR => log_openLR.trans fun w => ?_)
  refine now_sep_elim (ν := fun w => ∀ m ∈ Ds, m ∈ w.dead) fun hD => fact_sep_elim fun hF => ?_
  exact (embed_tok_in.trans (tokM_mono sep_elim_left)).trans
    (Islands2.Lodger.drop_lawLRXS (ii interp) (w := w) (fun v hv => ⟨R, hR, hF v hv⟩) hD)

theorem drop_claim_in_clLR {B : Finset Atom} {s : Slot} {p : C} :
    (ClaimIn B s p : tProp GF C) ⊢ updOf (UMLR interp) emp := fun w =>
  (show (ClaimIn B s p : tProp GF C) w ⊢ Graded.tok (.claim s p) emp from
    fun _ => and_mono_right Affine.affine).trans
    (Islands2.Lodger.drop_claim_lawLR (ii interp) fun _ _ hL hp hne hPO =>
      Islands2.Lodger.seat_dropClaimP hL hp hne hPO)

theorem drop_showX_in_clLR {B : Finset Atom} {s : Slot} {c p : C} :
    (iprop(fundedOnX c ∗ KeyIn B s .show c p) : tProp GF C) ⊢ updOf (UMLR interp) emp := by
  unfold fundedOnX
  refine sep_exists_right.1.trans (exists_elim fun R => sep_exists_right.1.trans (exists_elim fun Zs =>
    sep_exists_right.1.trans (exists_elim fun Ds => ?_)))
  refine persistent_and_sep_assoc.2.trans (pure_elim_left fun hR => log_openLR.trans fun w => ?_)
  refine now_sep_elim (ν := fun w => ∀ m ∈ Ds, m ∈ w.dead) fun hD => fact_sep_elim fun hF => ?_
  exact (embed_tok_in.trans (tokM_mono sep_elim_left)).trans
    (Islands2.Lodger.drop_show_lawLRXS (ii interp) (w := w) (fun v hv => ⟨R, hR, hF v hv⟩) hD)

theorem own_unmark_in_clLR {B : Finset Atom} {s : Slot} {c p : C} :
    (iprop(alive s.atom ∗ KeyOIn B s c p) : tProp GF C) ⊢ updOf (UMLR interp) (KeyIn B s .edit c p) := fun w =>
  now_sep_elim (ν := fun x => s.atom ∉ x.dead) fun _ =>
    Islands2.Lodger.retag_lawLRS (ii interp) (w := w) (m₀ := .own) (m := .edit)
      (R0 := IslandsExTok.SlotBind s B) (by decide) trivial (.inr ⟨rfl, rfl⟩)

theorem own_inertX_in_clLR {B : Finset Atom} {s : Slot} {c p : C} :
    (iprop(dead s.atom ∗ KeyOIn B s c p) : tProp GF C) ⊢
      updOf (UMLR interp) iprop(inertX s c p ∗ KeyIn B s .edit c p) := fun w =>
  now_sep_elim (ν := fun x => s.atom ∈ x.dead) fun hd =>
    (Islands2.Lodger.own_dead_lawLRXS (ii interp) (w := w) (R0 := IslandsExTok.SlotBind s B) hd).trans <|
      (Islands2.UpdG_mono <| tok_lvl_out.trans <|
        (sep_mono_right inertX_of_reg).trans <|
        (sep_mono_left (Islands2.Lodger.retag_lawLRS (ii interp) (w := w) (m₀ := .own) (m := .edit)
          (R0 := IslandsExTok.SlotBind s B) (by decide) trivial (.inr ⟨rfl, rfl⟩))).trans <|
        Islands2.UpdG_frame_r.trans (Islands2.UpdG_mono sep_comm.1)).trans Islands2.UpdG_trans

theorem keyIn_bind_sub_clLR {B A H : Finset Atom} {s : Slot} {m : KMode} {c p : C} (_ : Disjoint A H) :
    now (fun w => ∀ a ∈ A, a ∉ w.dead ∧ a ∉ w.hid) ∗ liftI (HiddenHalf H) ∗ KeyIn B s m c p ⊢
      updOf (UMLR interp) iprop(liftI (HiddenHalf H) ∗ KeyIn (B \ A) s m c p) :=
  updLR_slotBind_upd (by cases m with | edit => exact .inl ⟨.edit, c, p, rfl⟩ | «show» => exact .inr ⟨c, rfl⟩)
    fun b => by by_cases hb : b ∈ A <;> simp [hb]

theorem keyOIn_bind_sub_clLR {B A H : Finset Atom} {s : Slot} {c p : C} (_ : Disjoint A H) :
    now (fun w => ∀ a ∈ A, a ∉ w.dead ∧ a ∉ w.hid) ∗ liftI (HiddenHalf H) ∗ KeyOIn B s c p ⊢
      updOf (UMLR interp) iprop(liftI (HiddenHalf H) ∗ KeyOIn (B \ A) s c p) :=
  updLR_slotBind_upd (.inl ⟨.own, c, p, rfl⟩) fun b => by by_cases hb : b ∈ A <;> simp [hb]

theorem claimIn_bind_sub_clLR {B A H : Finset Atom} {s : Slot} {p : C} (_ : Disjoint A H) :
    now (fun w => ∀ a ∈ A, a ∉ w.dead ∧ a ∉ w.hid) ∗ liftI (HiddenHalf H) ∗ ClaimIn B s p ⊢
      updOf (UMLR interp) iprop(liftI (HiddenHalf H) ∗ ClaimIn (B \ A) s p) :=
  updLR_claimBind_upd fun b => by by_cases hb : b ∈ A <;> simp [hb]

/-! ## Shared readiness caching & sealed-claim preservation for `setHid S` (`hide_fold` & `tick_killX_ex`) -/

private theorem accEndFrom_nv {O_root : Finset (End C)} {ls : LSt World C} {M_st : NMap (ExEntry C)}
    {K : Finset Atom} {e : End C} (h : AccEndFrom O_root ls.st M_st K e) :
    AccEndFrom O_root ls.nv.st M_st K e := by
  induction h with
  | top hm hns => exact .top hm hns
  | via_key hu he _ hns ih => exact .via_key hu he ih hns
  | via_claim hu hk hd he _ hns ih => exact .via_claim hu hk hd he ih hns

private theorem kAccFrom_nv_inv {O_k : Finset (End C)} {w_k : World} {ls : LSt World C}
    {M_st : NMap (ExEntry C)} {K : Finset Atom} {e : End C} (h : KAccFrom O_k w_k ls.nv.st M_st K e) :
    KAccFrom O_k w_k ls.st M_st K e := by
  induction h with
  | top hm hns => exact .top hm hns
  | via_key hu he _ hns ih => exact .via_key hu he ih hns
  | via_claim_old hu hk hd he _ hns ih => exact .via_claim_old hu hk hd he ih hns

private theorem kAccFrom_nv {O_k : Finset (End C)} {w_k : World} {ls : LSt World C}
    {M_st : NMap (ExEntry C)} {K : Finset Atom} {e : End C} (h : KAccFrom O_k w_k ls.st M_st K e) :
    KAccFrom O_k w_k ls.nv.st M_st K e := by
  induction h with
  | top hm hns => exact .top hm hns
  | via_key hu he _ hns ih => exact .via_key hu he ih hns
  | via_claim_old hu hk hd he _ hns ih => exact .via_claim_old hu hk hd he ih hns

private theorem frameOk_nv {ls : LSt World C} {R : Finset (Slot × Atom)} {M_st : NMap (ExEntry C)}
    {fr : FrameRec C} (hF : FrameOk ls.st R M_st fr.d fr.H fr.U fr.w_e fr.H_halves fr.O) :
    FrameOk ls.nv.st R M_st fr.d fr.H fr.U fr.w_e fr.H_halves fr.O := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hF
  exact ⟨f1, f2, f3,
    fun s i hi hnr hnd a haH hah hle hk => f4 s i hi hnr hnd a haH hah hle (kAccFrom_nv_inv hk),
    fun u iu hu hnd huh hns K hK hk => f5 u iu hu hnd huh hns K hK (kAccFrom_nv_inv hk),
    fun e ⟨K, hk⟩ => f6 e ⟨K, kAccFrom_nv_inv hk⟩⟩

open Classical in
private theorem cache_and_claim_setHid {ls : LSt World C} {O_ext : Finset (End C)}
    {M_st : NMap (ExEntry C)} {R : Finset (Slot × Atom)} {d_top : Nat}
    {H_top U_top S_hid : Finset Atom} {w_top : World} {Fs : List (FrameRec C)}
    {J_m : NMap (Slot × C × Finset (End C))} {Zs_all : List (Slot × C × Finset (End C))}
    (hL : LInvV ls) (hO : ls.st.O = O_ext ∪ framesO Fs) (hF : ls.F = Islands2.IssF J_m)
    (hLg_all : ∀ t c, ls.nv.Lg t c → finOf Zs_all t c)
    (hB : BindNested ls.st M_st)
    (hStack : StackOk d_top H_top U_top w_top Fs) (hw_top : w_top ≤ ls.st.w)
    (hpa : ∀ fr ∈ Fs, ∀ x, ProtF fr.d fr.U x → x ∉ fr.w_e.dead → x ∉ ls.st.w.dead)
    (hdf : ∀ fr ∈ Fs, ∀ z < fr.d, z ∉ fr.w_e.dead → z ∈ ls.st.w.dead →
      ∃ a₁ ∈ fr.H, a₁ ∈ fr.w_e.hid ∧ a₁ ∈ ls.st.w.dead ∧ fr.w_e.le z a₁)
    (hFrames : ∀ fr ∈ Fs, FrameOk ls.st R M_st fr.d fr.H fr.U fr.w_e fr.H_halves fr.O)
    (hReadyR : ∀ s a, (s, a) ∈ R → ∀ i, ls.st.get s = some i → needReadyB i = true →
      ∃ w₀ R₀, IWorld.le w₀ ls.st.w ∧
        Codes.unf (W := World) (fun t c => ∃ f, (t, c, f) ∈ Islands2.IssF J_m) (dead w₀) i.code R₀ ∧
        (i.kind = .key .edit → Codes.le (killT {a} w₀) R₀ i.prom) ∧
        (i.kind = .key .own → Codes.le (killT {a} w₀) R₀ i.prom ∧
          ∀ v', IWorld.le (killT {a} w₀) v' → Codes.settles v' R₀))
    (hnoProt : ∀ a ∈ S_hid, ∀ x, ProtF d_top U_top x → x ∉ ls.st.w.dead → ¬ ls.st.w.le x a)
    (htop : ∀ a ∈ S_hid, ∀ z < d_top, z ∈ U_top → z ∉ ls.st.w.dead → ls.st.w.le z a →
      ∃ x ∈ H_top, w_top.le z x ∧ ls.st.w.le x a)
    (hO_spec : ∀ e ∈ O_ext, ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S_hid, K = {a}) →
      ¬ SealedEnd ls.st M_st K e →
        ReadyLiveX ls.nv.Lg (dead ls.st.w) (killT K ls.st.w) (Newly ls.st.w (killT K ls.st.w)) e) :
    ∃ R_add : Finset (Slot × Atom),
      (∀ p ∈ R_add, ls.st.get p.1 ≠ none) ∧
      (([∗list] z ∈ Zs_all, Islands2.FinM (GF := GF) (W := World) z.1 z.2.1 z.2.2) ⊢
        ReadySetInv (GF := GF) ls.st R_add) ∧
      (∀ s i, ls.st.get s = some i → needReadyB i = true →
        ∀ a ∈ S_hid, ¬ dead ls.st.w s.atom → ls.st.w.le s.atom a → AccEnd ls.st M_st {a} (i.keyEnd s) →
          (s, a) ∈ R_add) ∧
      (∀ u iu, ls.st.get u = some iu → ¬ dead ls.st.w u.atom → u.atom ∈ (ls.st.w.setHid S_hid).hid →
        ¬ SealedEnd ls.st M_st {u.atom} (.claim u iu.prom) →
        ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S_hid, K = {a}) →
          AccEnd ls.st M_st K (.claim u iu.prom) →
          ExCodes.settlesLive (killT K ls.st.w) iu.prom) := by
  have hlog_u : ∀ u iu c f c', ls.nv.st.get u = some iu → Islands2.Seat.HS iu c f → ls.nv.Lg u c' → c' = c := by
    intro u iu c f c' hu hHS ⟨f', hf'⟩
    obtain ⟨j, hj, hgone | ⟨_, hHS'⟩⟩ := hL.base.log.2 u c' f' hf'
    · rw [hu] at hj; cases hj; rcases hHS with h | h <;> rw [hgone] at h <;> cases h
    · rw [hu] at hj; cases hj; exact (Islands2.Seat.HS.unique hHS' hHS).1.symm
  have hfac_K : ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S_hid, K = {a}) →
      ∀ fr ∈ Fs, ∀ z < fr.d, z ∉ ls.st.w.dead → dead (killT K ls.st.w) z →
        ∃ a₀ ∈ fr.H, a₀ ∈ fr.w_e.hid ∧ fr.w_e.le z a₀ ∧ dead (killT K ls.st.w) a₀ := by
    intro K hK fr hfr z hz hnd hdz
    rcases hK with rfl | ⟨a, haS, rfl⟩
    · exact absurd ((killT_empty_le ls.st.w).2 hdz) hnd
    · have hza : ls.st.w.le z a := by
        obtain ⟨c, hc, hzc⟩ := hdz
        rcases hc with hc | hc
        · exact absurd (ls.st.w.dead_down hzc hc) hnd
        · have rfl_c : c = a := by simpa using hc
          exact rfl_c ▸ hzc
      obtain ⟨a₀, ha₀H, ha₀h, hza₀, ha₀a⟩ :=
        hStack.factor_alive hw_top hpa (hnoProt a haS) hnd hza
          (fun hz_lt hzU => htop a haS z hz_lt hzU hnd hza) fr hfr hz
      exact ⟨a₀, ha₀H, ha₀h, hza₀, ⟨a, .inr (by simp), ha₀a⟩⟩
  let R_add : Finset (Slot × Atom) :=
    ((ls.st.tab.map (·.1)).flatMap fun s => S_hid.toList.map fun a => (s, a)).toFinset.filter fun p =>
      (match ls.st.get p.1 with
      | some i => needReadyB i && decide (¬ dead ls.st.w p.1.atom) &&
          decide (ls.st.w.le p.1.atom p.2) && decide (AccEnd ls.st M_st {p.2} (i.keyEnd p.1))
      | none => false) = true
  have hR_spec : ∀ p ∈ R_add, ∃ i, ls.st.get p.1 = some i ∧ needReadyB i = true ∧
      p.2 ∈ S_hid ∧ ¬ dead ls.st.w p.1.atom ∧ ls.st.w.le p.1.atom p.2 ∧
      AccEnd ls.st M_st {p.2} (i.keyEnd p.1) := by
    intro p hp
    have ⟨hprod, hflt⟩ := Finset.mem_filter.1 hp
    have haS : p.2 ∈ S_hid := by
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map] at hprod
      obtain ⟨_, _, a, ha, heq⟩ := hprod
      have : a = p.2 := congrArg Prod.snd heq
      exact this ▸ Finset.mem_toList.1 ha
    cases hg : ls.st.get p.1 with
    | none => simp [hg] at hflt
    | some i =>
      simp only [hg, Bool.and_eq_true, decide_eq_true_eq] at hflt
      exact ⟨i, rfl, hflt.1.1.1, haS, hflt.1.1.2, hflt.1.2, hflt.2⟩
  refine ⟨R_add,
    fun p hp => by obtain ⟨i, hi, -⟩ := hR_spec p hp; rw [hi]; nofun,
    ?_,
    fun s i hi hnr a haS hnd hle hacc => by
      refine Finset.mem_filter.2 ⟨?_, ?_⟩
      · simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map]
        exact ⟨s, List.mem_map.1 (lookup_ne_none_mem (by change ls.st.get s ≠ none; rw [hi]; nofun)),
          a, Finset.mem_toList.2 haS, rfl⟩
      · simp only [hi, hnr, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hnd, hle⟩, hacc⟩,
    ?_⟩
  · unfold ReadySetInv
    refine readySetInv_of_list R_add.toList fun p hp => ?_
    obtain ⟨i, hi, hnr, haS, hnd, hle_sa, hacc⟩ := hR_spec p (Finset.mem_toList.1 hp)
    have hN_s : Newly ls.st.w (killT {p.2} ls.st.w) p.1.atom := ⟨⟨p.2, .inr (by simp), hle_sa⟩, hnd⟩
    have hRes : ∃ R₀, Codes.unf (W := World) (finOf Zs_all) (dead ls.st.w) i.code R₀ ∧
        (i.kind = .key .edit → Codes.le (killT {p.2} ls.st.w) R₀ i.prom) ∧
        (i.kind = .key .own → Codes.le (killT {p.2} ls.st.w) R₀ i.prom ∧
          ∀ v', IWorld.le (killT {p.2} ls.st.w) v' → Codes.settles v' R₀) := by
      have from_red : ReadyLiveX ls.nv.Lg (dead ls.st.w) (killT {p.2} ls.st.w)
          (Newly ls.st.w (killT {p.2} ls.st.w)) (i.keyEnd p.1) →
          ∃ R₀, Codes.unf (W := World) (finOf Zs_all) (dead ls.st.w) i.code R₀ ∧
            (i.kind = .key .edit → Codes.le (killT {p.2} ls.st.w) R₀ i.prom) ∧
            (i.kind = .key .own → Codes.le (killT {p.2} ls.st.w) R₀ i.prom ∧
              ∀ v', IWorld.le (killT {p.2} ls.st.w) v' → Codes.settles v' R₀) := fun hred => by
        rcases (needReadyB_iff.1 hnr).2.2.2 with hked | hkown
        · unfold Isl.keyEnd at hred; rw [hked] at hred
          obtain ⟨R₀, hR₀, -, hle⟩ := hred
          exact ⟨R₀, Laws.unf_mono hLg_all (fun _ h => h) hR₀, fun _ => hle hN_s,
            fun h => by rw [hked] at h; cases h⟩
        · unfold Isl.keyEnd at hred; rw [hkown] at hred
          obtain ⟨R₀, hR₀, -, hle⟩ := hred
          exact ⟨R₀, Laws.unf_mono hLg_all (fun _ h => h) hR₀,
            (fun h => by rw [hkown] at h; cases h), fun _ => hle hN_s⟩
      have hacc_nv : AccEndFrom (O_ext ∪ framesO Fs) ls.nv.st M_st {p.2} (i.keyEnd p.1) := by
        unfold AccEnd at hacc; rw [hO] at hacc; exact accEndFrom_nv hacc
      rcases accEndFrom_union_elim hacc_nv with hO_acc | hF_acc
      · exact from_red (readyLiveX_of_accEndFrom hL.base.inv hL.base.exactAll hB hlog_u
          (fun e he hns => hO_spec e he {p.2} (.inr ⟨p.2, haS, rfl⟩) hns) hO_acc)
      · obtain ⟨fr, hfr, hfr_acc⟩ := accEndFrom_framesO_elim hF_acc
        rcases accEndFrom_split_kAccFrom (w_k := fr.w_e) hfr_acc with hkacc | ⟨u₀, iu₀, hu₀, hks₀, hnd₀, hd₀, hku₀, hrest⟩
        · have hkacc0 := kAccFrom_nv_inv hkacc
          have hs_lt : p.1.atom < fr.d := (hFrames fr hfr).2.2.2.2.2 _ ⟨{p.2}, hkacc0⟩ p.1.atom (by
            unfold Isl.keyEnd; cases i.kind <;> exact .inl rfl)
          obtain ⟨a₀, ha₀H, ha₀h, hle_sa₀, ha₀a⟩ :=
            hStack.factor_alive hw_top hpa (hnoProt p.2 haS) hnd hle_sa
              (fun hz hzU => htop p.2 haS p.1.atom hz hzU hnd hle_sa) fr hfr hs_lt
          have hka₀ : KAccFrom fr.O fr.w_e ls.st M_st {a₀} (i.keyEnd p.1) :=
            kAccFrom_le_set (killT_le_of_le_atom le_rfl ha₀a) hkacc0
          have hR_in : (p.1, a₀) ∈ R := (hFrames fr hfr).2.2.2.1 p.1 i hi hnr hnd a₀ ha₀H ha₀h hle_sa₀ hka₀
          obtain ⟨w₀, R₀, hw₀, hunf, hed, hown⟩ := hReadyR p.1 a₀ hR_in i hi hnr
          have hle_kill : killT {a₀} w₀ ≤ killT {p.2} ls.st.w := killT_le_of_le_atom hw₀ ha₀a
          exact ⟨R₀,
            Laws.unf_mono (fun t c ⟨f, hf⟩ => hLg_all t c ⟨f, hF.symm ▸ hf⟩) (fun _ h => IWorld.dead_mono hw₀ h) hunf,
            fun hked => Laws.le_mono hle_kill (hed hked),
            fun hkown => ⟨Laws.le_mono hle_kill (hown hkown).1,
              fun v' hv' => (hown hkown).2 v' (le_trans hle_kill hv')⟩⟩
        · exact from_red (readyLiveX_of_newly_dead_claim hL hB (frameOk_nv (hFrames fr hfr))
            (le_trans (hStack.le_top fr hfr).2.1 hw_top) (hdf fr hfr)
            (hfac_K {p.2} (.inr ⟨p.2, haS, rfl⟩) fr hfr) hu₀ hks₀ hnd₀ hd₀ hku₀ hrest)
    obtain ⟨R₀, hR₀, hed, hown⟩ := hRes
    unfold ReadyEntry
    rw [hi]; dsimp only; rw [hnr]; simp only [↓reduceIte]
    unfold HSlotOk
    iintro #HL
    iexists ls.st.w, Zs_all, R₀
    iframe HL
    ipureintro
    exact ⟨IWorld.le_refl _, hR₀, hed, hown⟩
  · intro u iu hu hnd huh hns K hK hacc
    have hacc_u : AccEndFrom (O_ext ∪ framesO Fs) ls.nv.st M_st K (.claim u iu.prom) := by
      unfold AccEnd at hacc; rw [hO] at hacc; exact accEndFrom_nv hacc
    rcases accEndFrom_union_elim hacc_u with hO_acc | hF_acc
    · have hred := readyLiveX_of_accEndFrom hL.base.inv hL.base.exactAll hB hlog_u
        (fun e he hns' => hO_spec e he K hK hns') hO_acc
      rcases hred with hp | ⟨hd, -⟩
      · exact hp
      · exact absurd hd hnd
    · obtain ⟨fr, hfr, hfr_acc⟩ := accEndFrom_framesO_elim hF_acc
      have hw_fr : fr.w_e ≤ ls.st.w := le_trans (hStack.le_top fr hfr).2.1 hw_top
      rcases accEndFrom_split_kAccFrom (w_k := fr.w_e) hfr_acc with hkacc | ⟨u₀, iu₀, hu₀, hks₀, hnd₀, hd₀, hku₀, hrest⟩
      · have hkacc0 := kAccFrom_nv_inv hkacc
        have hu_lt : u.atom < fr.d := (hFrames fr hfr).2.2.2.2.2 (.claim u iu.prom) ⟨K, hkacc0⟩ u.atom (.inl rfl)
        obtain ⟨a_u, ha_uS, hle_ua⟩ := (World.mem_setHid ls.st.w).1 huh
        obtain ⟨a₁, _, ha₁h, hle_u1, _⟩ :=
          hStack.factor_alive hw_top hpa (hnoProt a_u ha_uS) hnd hle_ua
            (fun hz hzU => htop a_u ha_uS u.atom hz hzU hnd hle_ua) fr hfr hu_lt
        have hu_hid : u.atom ∈ fr.w_e.hid := fr.w_e.hid_down hle_u1 ha₁h
        have hnd_wk : ¬ dead fr.w_e u.atom := fun hd => hnd (IWorld.dead_mono hw_fr hd)
        exact settlesLive_of_kAcc_claim (hFrames fr hfr) hw_fr (hdf fr hfr) (hfac_K K hK fr hfr)
          hu hnd_wk hu_hid hns hkacc0
      · have hred := readyLiveX_of_newly_dead_claim hL hB (frameOk_nv (hFrames fr hfr)) hw_fr (hdf fr hfr)
          (hfac_K K hK fr hfr) hu₀ hks₀ hnd₀ hd₀ hku₀ hrest
        rcases hred with hp | ⟨hd, -⟩
        · exact hp
        · exact absurd hd hnd

/-! ## `hide_fold`, `hide_forgetMutBorrow`, `unhide`, `storedEx_dead` -/

open Classical in
theorem hide_fold_clLR (Rreq : IReq (ii interp))
    {w : World} {P : tProp GF C} {d : Nat} {H_cur O_cur U_cur H A S_hid : Finset Atom}
    {w_cur : World} {Zs : List (Slot × C × Finset (End C))}
    (_hdisj : Disjoint A H)
    (halive : ∀ a ∈ A, a ∉ w.dead)
    (hSsub : S_hid ⊆ H ∪ A)
    (hSclosed : ∀ a ∈ H ∪ A, a ∈ (w.setHid S_hid).hid → a ∈ S_hid)
    (hnoProt : ∀ a ∈ S_hid, ∀ x, ProtF d U_cur x → x ∉ w.dead → ¬ w.le x a)
    (htop : ∀ a ∈ S_hid, ∀ z < d, z ∈ U_cur → z ∉ w.dead → w.le z a →
      ∃ x ∈ H_cur, w_cur.le z x ∧ w.le x a) :
    ClLR interp w iprop(liftI (StackTopEx (GF := GF) (C := C) d H_cur O_cur U_cur w_cur) ∗
      liftI (HiddenHalf (GF := GF) H) ∗
      liftI (LiveDebts (GF := GF) w ((H ∪ A) \ S_hid)) ∗
      evFin Zs ∗
      readyOrSealed Zs S_hid (tick (·.setHid S_hid) P)) ⊢
      |==> ClLR interp (w.setHid S_hid) iprop(
        liftI (StackTopEx (GF := GF) (C := C) d H_cur (O_cur \ A) U_cur w_cur) ∗
        liftI (HiddenHalf (GF := GF) (H ∪ A)) ∗ P) := by
  refine clLR_embed.1.trans ?_
  refine (sep_mono_right clLR_embed.1).trans ?_
  refine (sep_mono_right (sep_mono_right clLR_embed.1)).trans ?_
  refine (sep_mono_right (sep_mono_right (sep_mono_right
    ((clLR_mono (sep_mono_left evFin_evFinL.1)).trans clLR_embed.1)))).trans ?_
  refine .trans ?_ (BIUpdate.mono ((sep_mono_right clLR_embed.2).trans clLR_embed.2))
  unfold ClLR
  iintro ⟨Htop, HH_ext, #HLive, #HZs, %hs, %O_ext, HR, HP_rs⟩
  unfold RegLR
  icases HR with ⟨%ls, %P_O, %H_m, %V_m, %Z_m, %J_m, %E_m, %hh, HHm, HVm, HZm, HJm, HEm, HGR, Hc, HX⟩
  obtain ⟨hw, hO, hdP, hL, hA, hI, hF, hE0, hE1⟩ := hh
  subst hw
  rw [regXSeat_XP, ep_eq_exState]
  unfold ExState
  icases HX with ⟨HX_seat, %M_ex, %H_reg, %R, %M_st, %d_top, %H_top, %O_top, %U_top, %w_top, %D_pers, %Fs,
    %hp, Hex, HH_reg, Hst, HHv, HOw, #HDp, #HR⟩
  have htop_un : StackTopEx (GF := GF) (C := C) d H_cur O_cur U_cur w_cur ⊢
      ghost_map_elem (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1) 1
        (ExEntry.top (C := C) d H_cur O_cur U_cur w_cur) := .rfl
  icases htop_un $$ Htop with Htop
  icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst Htop with %htop_eq
  rw [hp.mst.top] at htop_eq
  have hteq : d = d_top ∧ H_cur = H_top ∧ O_cur = O_top ∧ U_cur = U_top ∧ w_cur = w_top := by
    have h := Option.some.inj htop_eq; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hteq
  icases (ghost_var_agree (GF := GF) (RegExG.γ_H GF (C := C)) H_reg (DFrac.own (1 : Qp).half) H
    (DFrac.own (1 : Qp).half)) $$ HH_reg HH_ext with %hHeq
  subst hHeq
  icases extract_liveDebts $$ [Hst HLive] with ⟨%hDebts, Hst⟩
  · iframe Hst; iexact HLive
  icases (extract_readyOrSealed (GF := GF) (st := ls.st) (step := id) (P := tick (·.setHid S_hid) P) rfl) $$
    [Hst HP_rs] with ⟨%hO_rs, Hst, HP⟩
  · iframe Hst HP_rs
  have hZs_ent : evFinL (GF := GF) (W := World) Zs ⊢
      [∗list] z ∈ Zs, Islands2.FinM (GF := GF) (W := World) z.1 z.2.1 z.2.2 := .rfl
  ihave #HZs' := hZs_ent $$ HZs
  icases (fin_lookup_list_ex (J := J_m) (Zs := Zs)) $$ HJm HZs' with ⟨%hZs_in, HJm⟩
  icases (readySetInv_lookup (st := ls.st) (R := R) (J := J_m)) $$ [HJm HR] with ⟨%hReadyR, HJm⟩
  · iframe HJm HR
  imod (Islands2.fin_all (GF := GF) (W := World) (J := J_m)) $$ HJm with ⟨%J2, %Zs_all, %hJ2, HJm, #HL_all⟩
  obtain ⟨hJ2_eq, hZs_all⟩ := hJ2
  have hLg_all : ∀ t c, ls.nv.Lg t c → finOf Zs_all t c := fun t c ⟨f, hf⟩ =>
    ⟨f, (hZs_all _).2 (hF ▸ hf)⟩
  have hnoOut : ∀ s i, ls.st.get s = some i → i.stage.isOut = false := by
    intro s i his
    cases hout : i.stage.isOut
    · rfl
    · have hbusy : End.busy s ∈ ls.st.O := (hL.inv.part.busy_out s).1.2 ⟨i, his, hout⟩
      rw [hO] at hbusy
      rcases Finset.mem_union.1 hbusy with h1 | h2
      · exact absurd rfl ((hO_rs _ h1).1 s)
      · rw [hp.po_eq] at h2
        obtain ⟨fr, hfr, hmem⟩ := mem_framesO.1 h2
        exact absurd rfl ((hp.frames fr hfr).1 _ hmem s)
  have hO_spec : ∀ e ∈ O_ext, ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S_hid, K = {a}) →
      ¬ SealedEnd ls.st M_st K e →
        ReadyLiveX ls.nv.Lg (dead ls.st.w) (killT K ls.st.w) (Newly ls.st.w (killT K ls.st.w)) e :=
    fun e he K hK hns => ((hO_rs e he).2 K hK hns).mono
      (fun t c h => by obtain ⟨f, hf⟩ := hZs_in t c h; exact ⟨f, hF.symm ▸ hf⟩) (fun _ h => h)
  obtain ⟨R_add, hR_dom, hAdd_ready, hSlot_add, hClaim_add⟩ :=
    cache_and_claim_setHid (GF := GF) hL (hp.po_eq ▸ hO) hF hLg_all hp.bind_nested hp.stack hp.w_top_le
      hp.prot_alive hp.dead_factor hp.frames hReadyR hnoProt htop hO_spec
  ihave #HR_add := hAdd_ready $$ HL_all
  ihave #HR' := readySetInv_union (R₁ := R) (R₂ := R_add) $$ [HR HR_add]
  · isplitl
    · iexact HR
    · iexact HR_add
  set w' : World := ls.st.w.setHid S_hid
  have hwv : IWorld.le ls.st.w w' := ls.st.w.le_setHid S_hid
  set st' : St World C := { ls.st with w := w' }
  imod (ghost_var_update_halves (GF := GF) (H_reg ∪ A) (RegExG.γ_H GF (C := C)) H_reg H_reg) $$
    HH_reg HH_ext with ⟨HH_reg, HH_ext⟩
  imod (ghost_map_update (GF := GF) (K := Nat) (V := ExEntry C) (H := NMap)
    (ExEntry.top (C := C) d H_cur (O_cur \ A) U_cur w_cur)) $$ Hst Htop with ⟨Hst, Htop⟩
  imod (seatX_world (v := w')) $$ HX_seat with HX_seat
  set M_st' := insert M_st 1 (ExEntry.top (C := C) d H_cur (O_cur \ A) U_cur w_cur)
  have hM_bind : ∀ t, get? M_st' (4 * t + 2) = get? M_st (4 * t + 2) ∧
      get? M_st' (4 * t + 3) = get? M_st (4 * t + 3) := fun t =>
    ⟨by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)],
     by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]⟩
  have hAcc_eq : ∀ K e, AccEnd st' M_st' K e → AccEnd ls.st M_st K e := by
    intro K e h; induction h with
    | top hm hns => exact .top hm fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_key hu he _ hns ih => exact .via_key hu he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_claim hu hk hd he _ hns ih => exact .via_claim hu hk hd he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
  have hKAcc_eq : ∀ O_k w_k K e, KAccFrom O_k w_k st' M_st' K e → KAccFrom O_k w_k st' M_st K e := by
    intro O_k w_k K e h; induction h with
    | top hm hns => exact .top hm fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_key hu he _ hns ih => exact .via_key hu he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_claim_old hu hk hd he _ hns ih => exact .via_claim_old hu hk hd he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
  have hc := Islands2.contents_mono (interp := ii interp) (w := ls.st.w) (v := w') (st := ls.st) (st' := st') rfl
    fun _ _ _ _ _ _ => Rreq.mono hwv
  ihave Hc := hc $$ Hc
  have hc2 : Islands2.contents (ii interp) w' st' ⊢ Islands2.contents (ii interp) w' (ls.withSt st').st := .rfl
  icases hc2 $$ Hc with Hc
  have hG : GateLR (GF := GF) ls ⊢ GateLR (ls.withSt st') := .rfl
  icases hG $$ HGR with HGR
  have hP_un : tick (·.setHid S_hid) P ls.st.w O_ext ⊢ P w' O_ext := .rfl
  icases hP_un $$ HP with HP
  imodintro
  unfold StackTopEx
  iframe Htop HH_ext
  isplitl []
  · ipureintro; exact hs
  iexists O_ext
  iframe HP
  iexists ls.withSt st', P_O, H_m, V_m, Z_m, J2, E_m
  iframe HHm HVm HZm HJm HEm HGR Hc
  isplitl []
  · ipureintro
    refine ⟨rfl, hO, hdP, lInvV_setHid hL S_hid, ⟨fun s r p hp_h => ?_, hA.view⟩, hI, by rw [hJ2_eq]; exact hF, hE0, hE1⟩
    obtain ⟨i, hi, h1, h2, h4⟩ := hA.hole s r p hp_h
    exact ⟨i, hi, h1, h2, h4.imp_right fun ⟨a, k, b⟩ => ⟨a, k, IWorld.le_trans b hwv⟩⟩
  · have hstW : ({ ls.st with w := w' } : St World C) = (ls.withSt st').st := rfl
    rw [regXSeat_XP, ep_eq_exState, ← hstW]
    iframe HX_seat
    unfold ExState
    iexists M_ex, H_reg ∪ A, R ∪ R_add, M_st', d, H_cur, O_cur \ A, U_cur, w_cur, D_pers, Fs
    iframe Hex HH_reg Hst HHv HOw HDp
    isplitl []
    · ipureintro
      refine ⟨hp.po_eq,
        fun p hp' => (Finset.mem_union.1 hp').elim (hp.r_dom p) (hR_dom p),
        fun s i his hop _ _ => by have := hnoOut s i his; simp [hop, Stage.isOut] at this,
        fun s i his hop _ _ => by have := hnoOut s i his; simp [hop, Stage.isOut] at this,
        fun fr hfr => (hp.halves_sub fr hfr).trans Finset.subset_union_left,
        fun x hx => by
          rcases hp.dom_ex x hx with h1 | h2 | h3 | h4
          · exact .inl (Finset.mem_union_left _ h1)
          · by_cases hxA : x ∈ A
            · exact .inl (Finset.mem_union_right _ hxA)
            · exact .inr (.inl (Finset.mem_sdiff.2 ⟨h2, hxA⟩))
          · exact .inr (.inr (.inl h3))
          · exact .inr (.inr (.inr h4)),
        fun a ha => (Finset.mem_union.1 ha).elim (hp.h_alive a) (halive a),
        fun x hx => by
          obtain ⟨a, haS, hxa⟩ := (World.mem_setHid ls.st.w).1 hx
          exact ⟨a, hSsub haS, hxa⟩,
        fun a haHA hall => by
          by_cases haS : a ∈ S_hid
          · exact (World.mem_setHid ls.st.w).2 ⟨a, haS, ls.st.w.le_refl a⟩
          · obtain ⟨s_b, hnd_b, k, hk⟩ := hDebts a (Finset.mem_sdiff.2 ⟨haHA, haS⟩)
            exact absurd (hall k s_b (by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hk)) hnd_b,
        le_trans hp.w_top_le hwv,
        hp.prot_alive, hp.dead_factor,
        fun t it ct ft ht hHS e he => by
          have hb := hp.bind_nested t it ct ft ht hHS e he
          cases e with
          | key r _ _ _ => obtain ⟨B, hB, h1, h2⟩ := hb; exact ⟨B, by rw [(hM_bind r.nat).1]; exact hB, h1, h2⟩
          | «show» r _ => obtain ⟨B, hB, h1, h2⟩ := hb; exact ⟨B, by rw [(hM_bind r.nat).1]; exact hB, h1, h2⟩
          | claim r _ => obtain ⟨B, hB, h1, h2⟩ := hb; exact ⟨B, by rw [(hM_bind r.nat).2]; exact hB, h1, h2⟩
          | busy _ => trivial,
        fun s i his hnr a haHA hnd hle hacc => by
          by_cases hah : a ∈ w'.hid
          · exact .inl (Finset.mem_union_right _
              (hSlot_add s i his hnr a (hSclosed a haHA hah) hnd hle (hAcc_eq {a} _ hacc)))
          · exact .inr hah,
        fun u iu hu hnd huh hns K hK hacc => by
          have hKS : K = ∅ ∨ ∃ a ∈ S_hid, K = {a} :=
            hK.imp id fun ⟨a, haHA, hah, heq⟩ => ⟨a, hSclosed a haHA hah, heq⟩
          have hns0 : ¬ SealedEnd ls.st M_st {u.atom} (.claim u iu.prom) :=
            fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
          exact ExLaws.settlesLive_mono_dead (killT_mono hwv) (fun _ h => h)
            (hClaim_add u iu hu hnd huh hns0 K hKS (hAcc_eq K _ hacc)),
        ⟨by rw [LawfulPartialMap.get?_insert, ite_eq_left rfl],
         fun k s x hm => by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)] at hm; exact hp.mst.stored k s x hm,
         fun fr hfr => by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hp.mst.frames_in fr hfr,
         fun k d₀ H₀ O₀ U₀ w₀ d' H' U' w_e' O' H_hv hm => by
           rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)] at hm
           exact hp.mst.frames_out k d₀ H₀ O₀ U₀ w₀ d' H' U' w_e' O' H_hv hm,
         fun s hs => by obtain ⟨B, hB⟩ := hp.mst.slot_dom s hs; exact ⟨B, by rw [(hM_bind s.nat).1]; exact hB⟩,
         fun s hs => by rw [(hM_bind s.nat).1, (hM_bind s.nat).2]; exact hp.mst.slot_none s hs⟩,
        hp.stack,
        fun fr hfr => by
          obtain ⟨f1, f2, f3, f4, f5, f6⟩ := frameOk_world hwv (hp.frames fr hfr)
          exact ⟨f1,
            fun u p hup => by obtain ⟨B, hB, hsub⟩ := f2 u p hup; exact ⟨B, by rw [(hM_bind u.nat).2]; exact hB, hsub⟩,
            fun s i hi hnr hki => by
              obtain ⟨hlt, hrest⟩ := f3 s i hi hnr hki
              exact ⟨hlt, fun hnd a haH hle => (hrest hnd a haH hle).imp_left (Finset.mem_union_left _)⟩,
            fun s i hi hnr hnd a haH hah hle hk =>
              Finset.mem_union_left _ (f4 s i hi hnr hnd a haH hah hle (hKAcc_eq fr.O fr.w_e {a} _ hk)),
            fun u iu hu hnd huh hns K hK hk =>
              f5 u iu hu hnd huh (fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs))
                K hK (hKAcc_eq fr.O fr.w_e K _ hk),
            fun e ⟨K, hk⟩ => f6 e ⟨K, hKAcc_eq fr.O fr.w_e K e hk⟩⟩⟩
    · iapply readySetInv_world hwv $$ HR'

private theorem inertX_at {w : World} {s_b : Slot} {C_packed p_b : C} {f : Finset (End C)} :
    (inertX (GF := GF) s_b C_packed p_b : tProp GF C) w f ⊢
      iprop(⌜f = ∅⌝ ∧ ∃ (Zs : List (Slot × C × Finset (End C))) (D : Atom → Prop) (R : C),
        ⌜(∀ a, D a → dead w a) ∧ Codes.unf (W := World) (finOf Zs) D C_packed R ∧
          ∀ v, IWorld.le w v → Codes.settles v R ∧ (dead v s_b.atom → Codes.le v R p_b)⌝ ∗
        ([∗list] z ∈ Zs, Islands2.FinM (GF := GF) (W := World) z.1 z.2.1 z.2.2)) := by
  have h0 : (inertX (GF := GF) s_b C_packed p_b : tProp GF C) ⊢
      iprop(∃ (R : C) (Zs : List (Slot × C × Finset (End C))) (Ds : List Atom),
        ⌜Codes.unf (W := World) (finOf Zs) (· ∈ Ds) C_packed R⌝ ∧
          (liftI (evFinL (GF := GF) (W := World) Zs) ∗
            now (fun w => ∀ m ∈ Ds, m ∈ w.dead) ∗
            fact (fun w => Codes.settles w R ∧ (dead w s_b.atom → Codes.le w R p_b)))) := by
    unfold inertX evLog
    refine exists_mono fun R => exists_mono fun Zs => exists_mono fun Ds => and_mono_right ?_
    exact (sep_mono_left (sep_mono evFin_evFinL.1 deaths_now)).trans sep_assoc.1
  refine (h0 w f).trans ?_
  refine (Timed.exists_at₂).1.trans (exists_elim fun R =>
    (Timed.exists_at₂).1.trans (exists_elim fun Zs =>
    (Timed.exists_at₂).1.trans (exists_elim fun Ds => ?_)))
  refine pure_elim_left fun hunf => ?_
  refine Graded.sep_elim_at fun a₁ a₂ ha _ => ?_
  refine sep_elim_at_r (α := End C) fun b₁ b₂ hb _ => ?_
  have hfact : ∀ (φ : World → Prop) (b₂ : Finset (End C)),
      (fact φ : tProp GF C) w b₂ ⊢ iprop(⌜b₂ = ∅ ∧ ∀ v, w ≤ v → φ v⌝) := by
    intro φ b₂
    have h1 : (fact φ : tProp GF C) w b₂ ⊢ iprop(⌜b₂ = ∅⌝) := by
      refine (forall_elim w).trans ?_
      have h2 : (iprop(⌜w ≤ w⌝ → (now φ : tProp GF C) w b₂) : IProp GF) ⊢ (now φ : tProp GF C) w b₂ :=
        (and_intro .rfl (pure_intro le_rfl)).trans (imp_elim .rfl)
      exact h2.trans (and_elim_l.trans (pure_mono fun h => h.1))
    have h2 : (fact φ : tProp GF C) w b₂ ⊢ iprop(⌜∀ v, w ≤ v → φ v⌝) := by
      classical
      by_cases hφ : ∀ v, w ≤ v → φ v
      · exact pure_intro hφ
      · push Not at hφ
        obtain ⟨v, hwv, hnv⟩ := hφ
        refine (forall_elim v).trans ?_
        have h3 : (iprop(⌜w ≤ v⌝ → (now φ : tProp GF C) v b₂) : IProp GF) ⊢ (now φ : tProp GF C) v b₂ :=
          (and_intro .rfl (pure_intro hwv)).trans (imp_elim .rfl)
        exact h3.trans (and_elim_l.trans (pure_mono fun h => False.elim (hnv h.2)))
    exact (and_intro h1 h2).trans pure_and.1
  refine (sep_mono_right (sep_mono_right (hfact _ b₂))).trans ?_
  show (iprop(⌜a₁ = ∅⌝ ∧ evFinL (GF := GF) (W := World) Zs) ∗
        iprop(⌜b₁ = ∅ ∧ ∀ m ∈ Ds, m ∈ w.dead⌝ ∧ emp) ∗
        iprop(⌜b₂ = ∅ ∧ ∀ v, w ≤ v → Codes.settles v R ∧ (dead v s_b.atom → Codes.le v R p_b)⌝)) ⊢ _
  iintro ⟨⟨%ha₁, #HZ⟩, ⟨⟨%hb₁, %hDs⟩, -⟩, %h2⟩
  obtain ⟨hb₂, hFac⟩ := h2
  subst ha₁ hb₁ hb₂
  rw [Finset.empty_union] at hb; subst hb
  rw [Finset.empty_union] at ha; subst ha
  isplit
  · ipureintro; rfl
  · iexists Zs, (· ∈ Ds), R
    isplitl []
    · ipureintro; exact ⟨hDs, hunf, hFac⟩
    · have hZ_un : evFinL (GF := GF) (W := World) Zs ⊢
          [∗list] z ∈ Zs, Islands2.FinM (GF := GF) (W := World) z.1 z.2.1 z.2.2 := .rfl
      iapply hZ_un; iexact HZ

open Classical in
theorem hide_forgetMutBorrow_clLR {w : World} {P : tProp GF C} {s_b : Slot} {C_packed p_b : C}
    {d : Nat} {H_cur O_cur U_cur H A : Finset Atom} {w_cur : World}
    (_hdisj : Disjoint A H)
    (hA_open : ∀ a ∈ A, a ∉ w.dead ∧ a ∉ w.hid)
    (hEx : ∀ a ∈ A, ExCodes.exIn (W := World) C_packed a) :
    ClLR interp w iprop(liftI (StackTopEx (GF := GF) (C := C) d H_cur O_cur U_cur w_cur) ∗
      liftI (HiddenHalf (GF := GF) H) ∗
      alive s_b.atom ∗ Key s_b .edit C_packed p_b ∗ inertX s_b C_packed p_b ∗ P) ⊢
      |==> ClLR interp w iprop(liftI (StackTopEx (GF := GF) (C := C) d H_cur (O_cur \ A) U_cur w_cur) ∗
        liftI (HiddenHalf (GF := GF) (H ∪ A)) ∗
        ([∗list] a ∈ A.toList, liftI (IslandsExTok.StoredEx s_b a)) ∗ P) := by
  refine clLR_embed.1.trans ?_
  refine (sep_mono_right clLR_embed.1).trans ?_
  refine .trans ?_ (BIUpdate.mono
    ((sep_mono_right (sep_mono_right clLR_embed_list)).trans ((sep_mono_right clLR_embed.2).trans clLR_embed.2)))
  unfold ClLR
  iintro ⟨Htop, HH_ext, %hs, %O_all, HR, Hrest⟩
  have hsplit : (iprop(alive s_b.atom ∗ Key s_b .edit C_packed p_b ∗ inertX s_b C_packed p_b ∗ P) :
      tProp GF C) w O_all ⊢
      iprop(∃ (O_P : Finset (End C)) (Zs_in : List (Slot × C × Finset (End C))) (D_in : Atom → Prop) (R_in : C),
        ⌜O_all = {End.key s_b .edit C_packed p_b} ∪ O_P ∧
          Disjoint {End.key s_b .edit C_packed p_b} O_P ∧
          ¬ dead w s_b.atom ∧
          (∀ a, D_in a → dead w a) ∧
          Codes.unf (W := World) (finOf Zs_in) D_in C_packed R_in ∧
          ∀ v, IWorld.le w v → Codes.settles v R_in ∧ (dead v s_b.atom → Codes.le v R_in p_b)⌝ ∗
        ([∗list] z ∈ Zs_in, Islands2.FinM (GF := GF) (W := World) z.1 z.2.1 z.2.2) ∗
        P w O_P) := by
    refine Graded.sep_elim_at fun f₁ f₂ hf _ => ?_
    refine sep_elim_at_r (α := End C) fun f₂₁ f₂₂ hf₂ hd₂ => ?_
    refine sep_assoc.2.trans (sep_elim_at_r (α := End C) fun f₃₁ f₃₂ hf₃ _ => ?_)
    iintro ⟨⟨Hal, Hkey⟩, Hin, HP⟩
    have hal' : (alive s_b.atom : tProp GF C) w f₁ ⊢ iprop(⌜f₁ = ∅ ∧ ¬ dead w s_b.atom⌝ ∧ emp) := .rfl
    icases hal' $$ Hal with ⟨⟨%hf₁, %hal_b⟩, -⟩
    have hkey' : (Key s_b .edit C_packed p_b : tProp GF C) w f₂₁ ⊢
        iprop(⌜f₂₁ = {End.key s_b .edit C_packed p_b}⌝ ∧ IslandsTok.KeyR s_b .edit C_packed p_b) := .rfl
    icases hkey' $$ Hkey with ⟨%hf₂₁, -⟩
    icases inertX_at $$ Hin with ⟨%hf₃₁, %Zs_in, %D_in, %R_in, %hIn_pure, #HZ_in⟩
    subst hf₁ hf₂₁ hf₃₁
    rw [Finset.empty_union] at hf₃; subst hf₃
    rw [Finset.empty_union] at hf; subst hf
    iexists f₂₂, Zs_in, D_in, R_in
    iframe HZ_in HP
    ipureintro
    exact ⟨hf₂, hd₂, hal_b, hIn_pure.1, hIn_pure.2.1, hIn_pure.2.2⟩
  icases hsplit $$ Hrest with ⟨%O_P, %Zs_in, %D_in, %R_in, %hSp, #HZ_in, HP⟩
  obtain ⟨hOall, hdkP, hal_b, hD_in, hR_in, hFac_in⟩ := hSp
  unfold RegLR
  icases HR with ⟨%ls, %P_O, %H_m, %V_m, %Z_m, %J_m, %E_m, %hh, HHm, HVm, HZm, HJm, HEm, HGR, Hc, HX⟩
  obtain ⟨hw, hO, hdP, hL, hA, hI, hF, hE0, hE1⟩ := hh
  subst hw
  icases (fin_lookup_list_ex (J := J_m) (Zs := Zs_in)) $$ HJm HZ_in with ⟨%hZsin_in, HJm⟩
  have hP := hL.inv.part
  have hkO : End.key s_b .edit C_packed p_b ∈ ls.st.O := by rw [hO, hOall]; simp
  obtain ⟨i_b, hi_b, hkd_b, hke_b, hop_b⟩ := hP.key_agree s_b .edit C_packed p_b (.inl hkO)
  have hk_not_OP : End.key s_b .edit C_packed p_b ∉ O_P := Finset.disjoint_left.1 hdkP (by simp)
  have hk_not_PO : End.key s_b .edit C_packed p_b ∉ P_O :=
    Finset.disjoint_left.1 hdP (by rw [hOall]; simp)
  have hdoP : Disjoint O_P P_O := (Finset.disjoint_union_left.1 (hOall ▸ hdP)).2
  have hkind_b : i_b.kind = .key .edit ∧ i_b.code = C_packed ∧ i_b.prom = p_b := by
    unfold Isl.keyEnd at hke_b; cases hk : i_b.kind <;> rw [hk] at hke_b <;> cases hke_b; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hk0_b, hkc_b, hkp_b⟩ := hkind_b
  have hst_b_ex : ∃ f_b, i_b.stage = .stored C_packed f_b := by
    cases hst : i_b.stage with
    | stored c₀ f₀ =>
      have heq := hL.base.exactAll s_b i_b c₀ f₀ hi_b (.inl hst)
      rw [hkc_b] at heq; exact ⟨f₀, heq ▸ rfl⟩
    | opened => exact absurd hst hop_b
    | reading c₀ f₀ =>
      have hbusy : End.busy s_b ∈ ls.st.O := (hP.busy_out s_b).1.2 ⟨i_b, hi_b, by simp [hst, Stage.isOut]⟩
      have hne_busy : End.busy s_b ≠ End.key s_b .edit C_packed p_b := by nofun
      have : End.key s_b .edit C_packed p_b ∈ ls.st.O := hkO
      rcases Islands2.reading_entry hL.base.inv hi_b hst with ⟨hsh, -⟩ | ⟨⟨x, hx⟩, -⟩ | ⟨-, hd⟩
      · rw [hk0_b] at hsh; cases hsh
      · exact absurd (hP.disjO (i_b.keyEnd s_b) x hx (hke_b ▸ hkO)) (fun h => h)
      · exact absurd hd hal_b
    | gone =>
      exact absurd ((hL.base.inv.live s_b i_b hi_b).1 hst (.inl hkd_b)) hal_b
  obtain ⟨f_b, hst_b⟩ := hst_b_ex
  have hpre_ret : ls.st.RetagPreX ls.Lg s_b i_b .inert := by
    refine ⟨hi_b, hke_b ▸ hkO, ?_⟩
    show match i_b.kind, Mode.inert with
      | .key .edit, .inert => Islands2.InertX ls.Lg (dead ls.st.w) ls.st.w s_b i_b.code i_b.prom
      | .key .inert, .edit => True
      | .key .edit, .own => ¬ dead ls.st.w s_b.atom
      | .key .own, .edit => True
      | _, _ => False
    rw [hk0_b, hkc_b, hkp_b]
    intro v hv
    exact ⟨R_in, Laws.unf_mono (fun t c h => by obtain ⟨f, hf⟩ := hZsin_in t c h; exact ⟨f, hF.symm ▸ hf⟩)
      (fun a ha => hD_in a ha) hR_in, hFac_in v hv⟩
  set st1 := ls.st.retag s_b i_b .inert
  set i1 : Isl C := { i_b with kind := .key .inert }
  set ls1 := ls.withSt st1
  have hL1 : LInvV ls1 := theorem_N hL (.retag s_b i_b .inert hpre_ret)
  have hget1 : ∀ t, st1.get t = if t = s_b then some i1 else ls.st.get t := St.get_upd hi_b rfl
  have hO1 : st1.O = (O_P ∪ P_O) ∪ {End.key s_b .inert C_packed p_b} := by
    show ls.st.O.erase (i_b.keyEnd s_b) ∪ {.key s_b .inert i_b.code i_b.prom} = _
    rw [hke_b, hkc_b, hkp_b, hO, hOall]
    ext e; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro (⟨hne', (h | h) | h⟩ | h)
      · exact absurd h hne'
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr h
    · rintro ((h | h) | h)
      · exact .inl ⟨fun e' => hk_not_OP (e' ▸ h), .inl (.inr h)⟩
      · exact .inl ⟨fun e' => hk_not_PO (e' ▸ h), .inr h⟩
      · exact .inr h
  have hnl_in : End.key s_b .inert C_packed p_b ∉ ls.st.O := fun h' => by
    obtain ⟨h1, -⟩ := hP.keyEnd_eq hi_b (.inl h') rfl
    rw [hke_b] at h1; cases h1
  have hin_not_OP : End.key s_b .inert C_packed p_b ∉ O_P := fun h => hnl_in (by rw [hO, hOall]; simp [h])
  have hin_not_PO : End.key s_b .inert C_packed p_b ∉ P_O := fun h => hnl_in (by rw [hO]; simp [h])
  have hpre_drop : st1.DropPre s_b i1 := ⟨by rw [hget1, ite_eq_left rfl], rfl, by rw [hO1, hkc_b, hkp_b]; simp⟩
  set st2 := st1.drop s_b i1
  set i2 : Isl C := { i1 with keyed := false }
  set ls2 := ls1.withSt st2
  have hL2 : LInvV ls2 := theorem_N hL1 (.drop s_b i1 hpre_drop)
  have hget2 : ∀ t, st2.get t = if t = s_b then some i2 else ls.st.get t := fun t => by
    have h := St.get_upd (st := st1) (st' := st2) (by rw [hget1, ite_eq_left rfl]) rfl t
    rw [h, hget1]; by_cases ht : t = s_b <;> simp [ht, i2]
  have hO2 : st2.O = O_P ∪ P_O := by
    show st1.O.erase (.key s_b .inert i1.code i1.prom) = _
    rw [hO1]; simp only [i1, hkc_b, hkp_b]
    ext e; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨hne', (h | h) | h⟩
      · exact .inl h
      · exact .inr h
      · exact absurd h hne'
    · rintro (h | h)
      · exact ⟨fun e' => hin_not_OP (e' ▸ h), .inl (.inl h)⟩
      · exact ⟨fun e' => hin_not_PO (e' ▸ h), .inl (.inr h)⟩
  have hi_b0 : ls.st.get s_b = some i_b := hi_b
  have hA2 : Islands2.Agree st2 H_m V_m := ⟨fun t r q hq => by
    obtain ⟨j, hj, h⟩ := hA.hole t r q hq
    by_cases ht : t = s_b
    · subst ht; rw [hi_b0] at hj; cases hj
      rcases h.2.2 with ⟨-, -, h4⟩ | ⟨-, h4, -⟩ <;> rw [hst_b] at h4 <;> cases h4
    · exact ⟨j, by rw [hget2, ite_eq_right ht]; exact hj, h⟩, hA.view⟩
  have htab2_fst : st2.tab.map (·.1) = ls.st.tab.map (·.1) :=
    (St.set_fst st1 s_b i2).trans (St.set_fst ls.st s_b i1)
  have hcont2 : Islands2.contents (ii interp) ls.st.w st2 = Islands2.contents (ii interp) ls.st.w ls.st := by
    refine Islands2.contents_congr htab2_fst fun t => ?_
    rw [hget2]; by_cases ht : t = s_b
    · rw [ite_eq_left ht, ht, hi_b0]; rfl
    · rw [ite_eq_right ht]
  have hG2 : GateLR (GF := GF) ls ⊢ GateLR ls2 := .rfl
  imod (Islands2.Lodger.seat_retagP hL (.inl rfl) hpre_ret (hke_b ▸ hk_not_PO) (hO ▸ Finset.subset_union_right)) $$
    HX with HX
  have hke1 : i1.keyEnd s_b = End.key s_b .inert C_packed p_b := by simp [i1, Isl.keyEnd, hkc_b, hkp_b]
  have hst1_eq : ls.st.retag s_b i_b .inert = ls1.st := rfl
  rw [hst1_eq]
  imod (Islands2.Lodger.seat_dropP hL1 hpre_drop (hke1 ▸ hin_not_PO)
    (by change P_O ⊆ st1.O; rw [hO1]; exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)) $$
    HX with HX
  have hst2_eq : ls1.st.drop s_b i1 = st2 := rfl
  rw [hst2_eq, regXSeat_XP, ep_eq_exState]
  unfold ExState
  icases HX with ⟨HX_seat, %M_ex, %H_reg, %R, %M_st, %d_top, %H_top, %O_top, %U_top, %w_top, %D_pers, %Fs,
    %hp, Hex, HH_reg, Hst, HHv, HOw, #HDp, #HR⟩
  have htop_un : StackTopEx (GF := GF) (C := C) d H_cur O_cur U_cur w_cur ⊢
      ghost_map_elem (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1) 1
        (ExEntry.top (C := C) d H_cur O_cur U_cur w_cur) := .rfl
  icases htop_un $$ Htop with Htop
  icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst Htop with %htop_eq
  rw [hp.mst.top] at htop_eq
  have hteq : d = d_top ∧ H_cur = H_top ∧ O_cur = O_top ∧ U_cur = U_top ∧ w_cur = w_top := by
    have h := Option.some.inj htop_eq; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hteq
  icases (ghost_var_agree (GF := GF) (RegExG.γ_H GF (C := C)) H_reg (DFrac.own (1 : Qp).half) H
    (DFrac.own (1 : Qp).half)) $$ HH_reg HH_ext with %hHeq
  subst hHeq
  imod (ghost_var_update_halves (GF := GF) (H_reg ∪ A) (RegExG.γ_H GF (C := C)) H_reg H_reg) $$
    HH_reg HH_ext with ⟨HH_reg, HH_ext⟩
  imod (ghost_map_update (GF := GF) (K := Nat) (V := ExEntry C) (H := NMap)
    (ExEntry.top (C := C) d H_cur (O_cur \ A) U_cur w_cur)) $$ Hst Htop with ⟨Hst, Htop⟩
  set M_st1 := insert M_st 1 (ExEntry.top (C := C) d H_cur (O_cur \ A) U_cur w_cur)
  have hMst1 : MStOk st2 M_st1 d H_cur (O_cur \ A) U_cur w_cur Fs :=
    ⟨by rw [LawfulPartialMap.get?_insert, ite_eq_left rfl],
     fun k s a hm => by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)] at hm; exact hp.mst.stored k s a hm,
     fun fr hfr => by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hp.mst.frames_in fr hfr,
     fun k d₀ H₀ O₀ U₀ w₀ d' H' U' w_e' O' H_hv hm => by
       rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)] at hm
       exact hp.mst.frames_out k d₀ H₀ O₀ U₀ w₀ d' H' U' w_e' O' H_hv hm,
     fun s hs => by obtain ⟨B, hB⟩ := hp.mst.slot_dom s hs; exact ⟨B, by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hB⟩,
     fun s hs => by
       obtain ⟨h2, h3⟩ := hp.mst.slot_none s hs
       exact ⟨by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact h2,
              by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact h3⟩⟩
  have hStored_A : ∀ a ∈ A.toList, StoredInv st2 s_b a := fun a ha =>
    ⟨i2, by rw [hget2, ite_eq_left rfl], rfl, rfl, .inr ⟨C_packed, f_b, hst_b, hEx a (Finset.mem_toList.1 ha)⟩⟩
  imod (insert_stored_list A.toList M_st1 hMst1 hStored_A) $$ Hst with ⟨%M_st', %hSt_res, Hst, #HStored⟩
  obtain ⟨hM_st', hst_mono, hst_new, hbind_eq1⟩ := hSt_res
  have hM_bind : ∀ t, get? M_st' (4 * t + 2) = get? M_st (4 * t + 2) ∧
      get? M_st' (4 * t + 3) = get? M_st (4 * t + 3) := fun t =>
    ⟨by rw [(hbind_eq1 t).1, LawfulPartialMap.get?_insert, ite_eq_right (by omega)],
     by rw [(hbind_eq1 t).2, LawfulPartialMap.get?_insert, ite_eq_right (by omega)]⟩
  have hAcc_eq : ∀ K e, AccEnd st2 M_st' K e → AccEnd st2 M_st K e := by
    intro K e h; induction h with
    | top hm hns => exact .top hm fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_key hu he _ hns ih => exact .via_key hu he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_claim hu hk hd he _ hns ih => exact .via_claim hu hk hd he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
  have hKAcc_eq : ∀ O_k w_k K e, KAccFrom O_k w_k st2 M_st' K e → KAccFrom O_k w_k st2 M_st K e := by
    intro O_k w_k K e h; induction h with
    | top hm hns => exact .top hm fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_key hu he _ hns ih => exact .via_key hu he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_claim_old hu hk hd he _ hns ih => exact .via_claim_old hu hk hd he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
  icases hG2 $$ HGR with HGR
  imodintro
  unfold StackTopEx
  iframe Htop HH_ext HStored
  isplitl []
  · ipureintro; exact hs
  iexists O_P
  iframe HP
  iexists ls2, P_O, H_m, V_m, Z_m, J_m, E_m
  have hls2_st : ls2.st = st2 := rfl
  rw [hls2_st, hcont2]
  iframe HHm HVm HZm HJm HEm HGR Hc
  isplitl []
  · ipureintro; exact ⟨rfl, hO2, hdoP, hL2, hA2, hI, hF, hE0, hE1⟩
  · rw [regXSeat_XP, ep_eq_exState]
    iframe HX_seat
    unfold ExState
    iexists M_ex, H_reg ∪ A, R, M_st', d, H_cur, O_cur \ A, U_cur, w_cur, D_pers, Fs
    iframe Hex HH_reg Hst HHv HOw HDp HR
    ipureintro
    refine ⟨hp.po_eq, hp.r_dom, hp.noOpen, hp.open_unsealed,
      fun fr hfr => (hp.halves_sub fr hfr).trans Finset.subset_union_left,
      fun x hx => by
        rcases hp.dom_ex x hx with h1 | h2 | h3 | h4
        · exact .inl (Finset.mem_union_left _ h1)
        · by_cases hxA : x ∈ A
          · exact .inl (Finset.mem_union_right _ hxA)
          · exact .inr (.inl (Finset.mem_sdiff.2 ⟨h2, hxA⟩))
        · exact .inr (.inr (.inl h3))
        · exact .inr (.inr (.inr h4)),
      fun a ha => (Finset.mem_union.1 ha).elim (hp.h_alive a) (fun h => (hA_open a h).1),
      fun x hx => by obtain ⟨a, haH, hxa⟩ := hp.hid_sub x hx; exact ⟨a, Finset.mem_union_left _ haH, hxa⟩,
      fun a haHA hall => by
        rcases Finset.mem_union.1 haHA with haH | haA
        · exact hp.hid_spec a haH fun k s_b' hm =>
            hall k s_b' (hst_mono k s_b' a (by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hm))
        · obtain ⟨k, hk⟩ := hst_new a (Finset.mem_toList.2 haA)
          exact absurd (hall k s_b hk) hal_b,
      hp.w_top_le, hp.prot_alive, hp.dead_factor,
      fun t it ct ft ht hHS e he => by
        have hb := hp.bind_nested t it ct ft ht hHS e he
        cases e with
        | key r _ _ _ => obtain ⟨B, hB, h1, h2⟩ := hb; exact ⟨B, by rw [(hM_bind r.nat).1]; exact hB, h1, h2⟩
        | «show» r _ => obtain ⟨B, hB, h1, h2⟩ := hb; exact ⟨B, by rw [(hM_bind r.nat).1]; exact hB, h1, h2⟩
        | claim r _ => obtain ⟨B, hB, h1, h2⟩ := hb; exact ⟨B, by rw [(hM_bind r.nat).2]; exact hB, h1, h2⟩
        | busy _ => trivial,
      fun s i hi hnr a haHA hnd hle hacc => by
        rcases Finset.mem_union.1 haHA with haH | haA
        · exact hp.slotInv s i hi hnr a haH hnd hle (hAcc_eq {a} _ hacc)
        · exact .inr (hA_open a haA).2,
      fun u iu hu hnd huh hns K hK hacc => by
        have hK0 : K = ∅ ∨ ∃ a ∈ H_reg, a ∈ st2.w.hid ∧ K = {a} := by
          rcases hK with rfl | ⟨a, haHA, hah, rfl⟩
          · exact .inl rfl
          · rcases Finset.mem_union.1 haHA with haH | haA
            · exact .inr ⟨a, haH, hah, rfl⟩
            · exact absurd hah (hA_open a haA).2
        have hns0 : ¬ SealedEnd st2 M_st {u.atom} (.claim u iu.prom) :=
          fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
        exact hp.sealedAtomClaimInv u iu hu hnd huh hns0 K hK0 (hAcc_eq K _ hacc),
      hM_st', hp.stack,
      fun fr hfr => by
        obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hp.frames fr hfr
        exact ⟨f1,
          fun u p hup => by obtain ⟨B, hB, hsub⟩ := f2 u p hup; exact ⟨B, by rw [(hM_bind u.nat).2]; exact hB, hsub⟩,
          f3,
          fun s i hi hnr hnd a haH hah hle hk => f4 s i hi hnr hnd a haH hah hle (hKAcc_eq fr.O fr.w_e {a} _ hk),
          fun u iu hu hnd huh hns K hK hk => f5 u iu hu hnd huh
            (fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)) K hK (hKAcc_eq fr.O fr.w_e K _ hk),
          fun e ⟨K, hk⟩ => f6 e ⟨K, hKAcc_eq fr.O fr.w_e K e hk⟩⟩⟩

open Classical in
theorem unhide_clLR (Rreq : IReq (ii interp)) {w : World} {P : tProp GF C}
    {d : Nat} {H_cur O_cur U_cur H A S_hid : Finset Atom} {w_cur : World}
    (hSsub : S_hid ⊆ H \ A)
    (hS_old : ∀ a ∈ S_hid, a ∈ w.hid)
    (hSclosed : ∀ a ∈ H \ A, a ∈ (w.setHid S_hid).hid → a ∈ S_hid) :
    ClLR interp w iprop(liftI (StackTopEx (GF := GF) (C := C) d H_cur O_cur U_cur w_cur) ∗
      liftI (HiddenHalf (GF := GF) H) ∗
      liftI (LiveDebts (GF := GF) w ((H \ A) \ S_hid)) ∗
      ([∗list] x ∈ O_cur.toList, liftI (IslandsExTok.ExAtom x)) ∗
      ([∗list] a ∈ A.toList, liftI (IslandsExTok.ExAtom a)) ∗
      tick (·.setHid S_hid) P) ⊢
      |==> (⌜A ⊆ H ∧ Disjoint O_cur A⌝ ∗
        ClLR interp (w.setHid S_hid) iprop(
          liftI (StackTopEx (GF := GF) (C := C) d H_cur (O_cur ∪ A) U_cur w_cur) ∗
          liftI (HiddenHalf (GF := GF) (H \ A)) ∗
          ([∗list] x ∈ (O_cur ∪ A).toList, liftI (IslandsExTok.ExAtom x)) ∗ P)) := by
  refine clLR_embed.1.trans ?_
  refine (sep_mono_right clLR_embed.1).trans ?_
  refine (sep_mono_right (sep_mono_right clLR_embed.1)).trans ?_
  refine (sep_mono_right (sep_mono_right (sep_mono_right
    ((clLR_mono (sep_mono_left liftI_bigSepLR.2)).trans clLR_embed.1)))).trans ?_
  refine (sep_mono_right (sep_mono_right (sep_mono_right (sep_mono_right
    ((clLR_mono (sep_mono_left liftI_bigSepLR.2)).trans clLR_embed.1))))).trans ?_
  refine .trans ?_ (BIUpdate.mono (sep_mono_right
    ((sep_mono_right (sep_mono_right clLR_embed_list)).trans ((sep_mono_right clLR_embed.2).trans clLR_embed.2))))
  unfold ClLR
  iintro ⟨Htop, HH_ext, #HLive, HO_cur, HA, %hs, %O, HR, HP⟩
  unfold RegLR
  icases HR with ⟨%ls, %P_O, %H_m, %V_m, %Z_m, %J_m, %E_m, %hh, HHm, HVm, HZm, HJm, HEm, HGR, Hc, HX⟩
  obtain ⟨hw, hO, hdP, hL, hA, hI, hF, hE0, hE1⟩ := hh
  subst hw
  rw [regXSeat_XP, ep_eq_exState]
  unfold ExState
  icases HX with ⟨HX_seat, %M_ex, %H_reg, %R, %M_st, %d_top, %H_top, %O_top, %U_top, %w_top, %D_pers, %Fs,
    %hp, Hex, HH_reg, Hst, HHv, HOw, #HDp, #HR⟩
  have htop_un : StackTopEx (GF := GF) (C := C) d H_cur O_cur U_cur w_cur ⊢
      ghost_map_elem (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1) 1
        (ExEntry.top (C := C) d H_cur O_cur U_cur w_cur) := .rfl
  icases htop_un $$ Htop with Htop
  icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst Htop with %htop_eq
  rw [hp.mst.top] at htop_eq
  have hteq : d = d_top ∧ H_cur = H_top ∧ O_cur = O_top ∧ U_cur = U_top ∧ w_cur = w_top := by
    have h := Option.some.inj htop_eq; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hteq
  icases (ghost_var_agree (GF := GF) (RegExG.γ_H GF (C := C)) H_reg (DFrac.own (1 : Qp).half) H
    (DFrac.own (1 : Qp).half)) $$ HH_reg HH_ext with %hHeq
  subst hHeq
  icases extract_liveDebts $$ [Hst HLive] with ⟨%hDebts, Hst⟩
  · iframe Hst; iexact HLive
  -- Purely prove `A ⊆ H_reg ∧ Disjoint O_cur A ∧ ∀ fr ∈ Fs, Disjoint fr.H_halves A` without consuming any tokens!
  let GoodA : Prop := A ⊆ H_reg ∧ Disjoint O_cur A ∧ ∀ fr ∈ Fs, Disjoint fr.H_halves A
  have hGoodA_ent : iprop(ghost_map_auth (RegExG.γ_ex GF (C := C)) (DFrac.own 1) M_ex ∗
      ([∗list] x ∈ O_cur.toList, IslandsExTok.ExAtom (GF := GF) x) ∗
      ([∗list] a ∈ A.toList, IslandsExTok.ExAtom (GF := GF) a) ∗
      ExHalves (GF := GF) Fs ∗ ExOwned (GF := GF) Fs ∗ DeadExs (GF := GF) (C := C) D_pers) ⊢
      ⌜GoodA⌝ ∗
      (ghost_map_auth (RegExG.γ_ex GF (C := C)) (DFrac.own 1) M_ex ∗
      ([∗list] x ∈ O_cur.toList, IslandsExTok.ExAtom (GF := GF) x) ∗
      ([∗list] a ∈ A.toList, IslandsExTok.ExAtom (GF := GF) a) ∗
      ExHalves (GF := GF) Fs ∗ ExOwned (GF := GF) Fs ∗ DeadExs (GF := GF) (C := C) D_pers) := by
    by_cases hφ : GoodA
    · iintro H; iframe H; ipureintro; exact hφ
    · have hF : iprop(ghost_map_auth (RegExG.γ_ex GF (C := C)) (DFrac.own 1) M_ex ∗
          ([∗list] x ∈ O_cur.toList, IslandsExTok.ExAtom (GF := GF) x) ∗
          ([∗list] a ∈ A.toList, IslandsExTok.ExAtom (GF := GF) a) ∗
          ExHalves (GF := GF) Fs ∗ ExOwned (GF := GF) Fs ∗ DeadExs (GF := GF) (C := C) D_pers) ⊢
          iprop(False) := by
        iintro ⟨Hex, HOc, HA, HHv, HOw, #HDp⟩
        by_cases hdisO : Disjoint O_cur A
        · by_cases hdisHv : ∀ fr ∈ Fs, Disjoint fr.H_halves A
          · have hnsub : ¬ A ⊆ H_reg := fun hsub => hφ ⟨hsub, hdisO, hdisHv⟩
            rw [Finset.not_subset] at hnsub
            obtain ⟨a, haA, haH⟩ := hnsub
            icases (bigSepL_mem_extract (Finset.mem_toList.2 haA)) $$ HA with ⟨Ha, -⟩
            have ha_un : IslandsExTok.ExAtom (GF := GF) a ⊢
                ghost_map_elem (H := NMap) (RegExG.γ_ex GF (C := C)) (DFrac.own 1) a false := .rfl
            icases ha_un $$ Ha with Ha
            icases (ghost_map_lookup (GF := GF) (V := Bool) (H := NMap)) $$ Hex Ha with %hget_a
            rcases hp.dom_ex a (by rw [hget_a]; nofun) with h1 | h2 | h3 | h4
            · exact False.elim (haH h1)
            · exact False.elim (Finset.disjoint_left.1 hdisO h2 haA)
            · obtain ⟨fr, hfr, ha_fr⟩ := mem_framesOwned.1 h3
              unfold ExOwned
              icases (bigSepL_mem_extract hfr) $$ HOw with ⟨Hfr, -⟩
              icases (bigSepL_mem_extract (Finset.mem_toList.2 ha_fr)) $$ Hfr with ⟨Ha2, -⟩
              icases (IslandsExTok.exAtom_excl (GF := GF) a) $$ [Ha Ha2] with %hbot
              · iframe Ha Ha2
              exact False.elim hbot
            · unfold DeadExs
              ihave #Hd := (Islands2.bigSepL_persistent_of_mem (Finset.mem_toList.2 h4)) $$ HDp
              icases (IslandsExTok.deadEx_exAtom_excl (GF := GF) a) $$ [Hd Ha] with %hbot
              · iframe Hd Ha
              exact False.elim hbot
          · push Not at hdisHv
            obtain ⟨fr, hfr, hnd⟩ := hdisHv
            rw [Finset.not_disjoint_iff] at hnd
            obtain ⟨a, ha_fr, haA⟩ := hnd
            icases (bigSepL_mem_extract (Finset.mem_toList.2 haA)) $$ HA with ⟨Ha, -⟩
            unfold ExHalves
            icases (bigSepL_mem_extract hfr) $$ HHv with ⟨Hfr, -⟩
            icases (bigSepL_mem_extract (Finset.mem_toList.2 ha_fr)) $$ Hfr with ⟨Hhv, -⟩
            icases (IslandsExTok.exAtom_exHalf_excl (GF := GF) a) $$ [Ha Hhv] with %hbot
            · iframe Ha Hhv
            exact False.elim hbot
        · rw [Finset.not_disjoint_iff] at hdisO
          obtain ⟨a, haO, haA⟩ := hdisO
          icases (bigSepL_mem_extract (Finset.mem_toList.2 haO)) $$ HOc with ⟨Ha1, -⟩
          icases (bigSepL_mem_extract (Finset.mem_toList.2 haA)) $$ HA with ⟨Ha2, -⟩
          icases (IslandsExTok.exAtom_excl (GF := GF) a) $$ [Ha1 Ha2] with %hbot
          · iframe Ha1 Ha2
          exact False.elim hbot
      exact hF.trans false_elim
  icases hGoodA_ent $$ [Hex HO_cur HA HHv HOw] with ⟨%hGoodA, Hex, HO_cur, HA, HHv, HOw, -⟩
  · iframe Hex HO_cur HA HHv HOw; iexact HDp
  obtain ⟨hA_sub_H, hDisjOA, hDisjHv⟩ := hGoodA
  ihave HO_merged := (bigSepL_union_disj hDisjOA) $$ [HO_cur HA]
  · iframe HO_cur HA
  set w' : World := ls.st.w.setHid S_hid
  have hwv : IWorld.le ls.st.w w' := ls.st.w.le_setHid S_hid
  have hhid_sub : ∀ x, x ∈ w'.hid → x ∈ ls.st.w.hid := fun x hx => by
    obtain ⟨a, haS, hxa⟩ := (World.mem_setHid ls.st.w).1 hx
    exact ls.st.w.hid_down hxa (hS_old a haS)
  set st' : St World C := { ls.st with w := w' }
  imod (ghost_var_update_halves (GF := GF) (H_reg \ A) (RegExG.γ_H GF (C := C)) H_reg H_reg) $$
    HH_reg HH_ext with ⟨HH_reg, HH_ext⟩
  imod (ghost_map_update (GF := GF) (K := Nat) (V := ExEntry C) (H := NMap)
    (ExEntry.top (C := C) d H_cur (O_cur ∪ A) U_cur w_cur)) $$ Hst Htop with ⟨Hst, Htop⟩
  imod (seatX_world (v := w')) $$ HX_seat with HX_seat
  set M_st' := insert M_st 1 (ExEntry.top (C := C) d H_cur (O_cur ∪ A) U_cur w_cur)
  have hM_bind : ∀ t, get? M_st' (4 * t + 2) = get? M_st (4 * t + 2) ∧
      get? M_st' (4 * t + 3) = get? M_st (4 * t + 3) := fun t =>
    ⟨by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)],
     by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]⟩
  have hAcc_eq : ∀ K e, AccEnd st' M_st' K e → AccEnd ls.st M_st K e := by
    intro K e h; induction h with
    | top hm hns => exact .top hm fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_key hu he _ hns ih => exact .via_key hu he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_claim hu hk hd he _ hns ih => exact .via_claim hu hk hd he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
  have hKAcc_eq : ∀ O_k w_k K e, KAccFrom O_k w_k st' M_st' K e → KAccFrom O_k w_k st' M_st K e := by
    intro O_k w_k K e h; induction h with
    | top hm hns => exact .top hm fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_key hu he _ hns ih => exact .via_key hu he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_claim_old hu hk hd he _ hns ih => exact .via_claim_old hu hk hd he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
  have hc := Islands2.contents_mono (interp := ii interp) (w := ls.st.w) (v := w') (st := ls.st) (st' := st') rfl
    fun _ _ _ _ _ _ => Rreq.mono hwv
  ihave Hc := hc $$ Hc
  have hc2 : Islands2.contents (ii interp) w' st' ⊢ Islands2.contents (ii interp) w' (ls.withSt st').st := .rfl
  icases hc2 $$ Hc with Hc
  have hG : GateLR (GF := GF) ls ⊢ GateLR (ls.withSt st') := .rfl
  icases hG $$ HGR with HGR
  have hP_un : tick (·.setHid S_hid) P ls.st.w O ⊢ P w' O := .rfl
  icases hP_un $$ HP with HP
  imodintro
  isplitl []
  · ipureintro; exact ⟨hA_sub_H, hDisjOA⟩
  unfold StackTopEx
  iframe Htop HH_ext HO_merged
  isplitl []
  · ipureintro; exact hs
  iexists O
  iframe HP
  iexists ls.withSt st', P_O, H_m, V_m, Z_m, J_m, E_m
  iframe HHm HVm HZm HJm HEm HGR Hc
  isplitl []
  · ipureintro
    refine ⟨rfl, hO, hdP, lInvV_setHid hL S_hid, ⟨fun s r p hp_h => ?_, hA.view⟩, hI, hF, hE0, hE1⟩
    obtain ⟨i, hi, h1, h2, h4⟩ := hA.hole s r p hp_h
    exact ⟨i, hi, h1, h2, h4.imp_right fun ⟨a, k, b⟩ => ⟨a, k, IWorld.le_trans b hwv⟩⟩
  · have hstW : ({ ls.st with w := w' } : St World C) = (ls.withSt st').st := rfl
    rw [regXSeat_XP, ep_eq_exState, ← hstW]
    iframe HX_seat
    unfold ExState
    iexists M_ex, H_reg \ A, R, M_st', d, H_cur, O_cur ∪ A, U_cur, w_cur, D_pers, Fs
    iframe Hex HH_reg Hst HHv HOw HDp
    isplitl []
    · ipureintro
      refine ⟨hp.po_eq, hp.r_dom, hp.noOpen,
        fun s i his hop hk hnd hx => hp.open_unsealed s i his hop hk hnd (hhid_sub _ hx),
        fun fr hfr a ha => Finset.mem_sdiff.2 ⟨hp.halves_sub fr hfr ha,
          Finset.disjoint_left.1 (hDisjHv fr hfr) ha⟩,
        fun x hx => by
          rcases hp.dom_ex x hx with h1 | h2 | h3 | h4
          · by_cases hxA : x ∈ A
            · exact .inr (.inl (Finset.mem_union_right _ hxA))
            · exact .inl (Finset.mem_sdiff.2 ⟨h1, hxA⟩)
          · exact .inr (.inl (Finset.mem_union_left _ h2))
          · exact .inr (.inr (.inl h3))
          · exact .inr (.inr (.inr h4)),
        fun a ha => hp.h_alive a (Finset.mem_sdiff.1 ha).1,
        fun x hx => by
          obtain ⟨a, haS, hxa⟩ := (World.mem_setHid ls.st.w).1 hx
          exact ⟨a, hSsub haS, hxa⟩,
        fun a haDiff hall => by
          by_cases haS : a ∈ S_hid
          · exact (World.mem_setHid ls.st.w).2 ⟨a, haS, ls.st.w.le_refl a⟩
          · obtain ⟨s_b, hnd_b, k, hk⟩ := hDebts a (Finset.mem_sdiff.2 ⟨haDiff, haS⟩)
            exact absurd (hall k s_b (by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hk)) hnd_b,
        le_trans hp.w_top_le hwv,
        hp.prot_alive, hp.dead_factor,
        fun t it ct ft ht hHS e he => by
          have hb := hp.bind_nested t it ct ft ht hHS e he
          cases e with
          | key r _ _ _ => obtain ⟨B, hB, h1, h2⟩ := hb; exact ⟨B, by rw [(hM_bind r.nat).1]; exact hB, h1, h2⟩
          | «show» r _ => obtain ⟨B, hB, h1, h2⟩ := hb; exact ⟨B, by rw [(hM_bind r.nat).1]; exact hB, h1, h2⟩
          | claim r _ => obtain ⟨B, hB, h1, h2⟩ := hb; exact ⟨B, by rw [(hM_bind r.nat).2]; exact hB, h1, h2⟩
          | busy _ => trivial,
        fun s i his hnr a haDiff hnd hle hacc => by
          by_cases hah : a ∈ w'.hid
          · rcases hp.slotInv s i his hnr a (Finset.mem_sdiff.1 haDiff).1 hnd hle (hAcc_eq {a} _ hacc) with hR | hnh
            · exact .inl hR
            · exact absurd (hhid_sub a hah) hnh
          · exact .inr hah,
        fun u iu hu hnd huh hns K hK hacc => by
          have hK0 : K = ∅ ∨ ∃ a ∈ H_reg, a ∈ ls.st.w.hid ∧ K = {a} :=
            hK.imp id fun ⟨a, haDiff, hah, heq⟩ => ⟨a, (Finset.mem_sdiff.1 haDiff).1, hhid_sub a hah, heq⟩
          have hns0 : ¬ SealedEnd ls.st M_st {u.atom} (.claim u iu.prom) :=
            fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
          exact ExLaws.settlesLive_mono_dead (killT_mono hwv) (fun _ h => h)
            (hp.sealedAtomClaimInv u iu hu hnd (hhid_sub _ huh) hns0 K hK0 (hAcc_eq K _ hacc)),
        ⟨by rw [LawfulPartialMap.get?_insert, ite_eq_left rfl],
         fun k s x hm => by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)] at hm; exact hp.mst.stored k s x hm,
         fun fr hfr => by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hp.mst.frames_in fr hfr,
         fun k d₀ H₀ O₀ U₀ w₀ d' H' U' w_e' O' H_hv hm => by
           rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)] at hm
           exact hp.mst.frames_out k d₀ H₀ O₀ U₀ w₀ d' H' U' w_e' O' H_hv hm,
         fun s hs => by obtain ⟨B, hB⟩ := hp.mst.slot_dom s hs; exact ⟨B, by rw [(hM_bind s.nat).1]; exact hB⟩,
         fun s hs => by rw [(hM_bind s.nat).1, (hM_bind s.nat).2]; exact hp.mst.slot_none s hs⟩,
        hp.stack,
        fun fr hfr => by
          obtain ⟨f1, f2, f3, f4, f5, f6⟩ := frameOk_world hwv (hp.frames fr hfr)
          exact ⟨f1,
            fun u p hup => by obtain ⟨B, hB, hsub⟩ := f2 u p hup; exact ⟨B, by rw [(hM_bind u.nat).2]; exact hB, hsub⟩,
            f3,
            fun s i hi hnr hnd a haH hah hle hk =>
              f4 s i hi hnr hnd a haH hah hle (hKAcc_eq fr.O fr.w_e {a} _ hk),
            fun u iu hu hnd huh hns K hK hk =>
              f5 u iu hu hnd huh (fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs))
                K hK (hKAcc_eq fr.O fr.w_e K _ hk),
            fun e ⟨K, hk⟩ => f6 e ⟨K, hKAcc_eq fr.O fr.w_e K e hk⟩⟩⟩
    · iapply readySetInv_world hwv $$ HR

theorem storedEx_dead_clLR (hExInterp : ExInterp interp) {w : World} {P : tProp GF C}
    (s : Slot) (a : Atom) :
    IslandsExTok.StoredEx s a ∗ ClLR interp w iprop(liftI (IslandsExTok.ExAtom a) ∗ P) ⊢
      ⌜dead w s.atom⌝ ∗ ClLR interp w iprop(liftI (IslandsExTok.ExAtom a) ∗ P) := by
  refine (sep_mono_right clLR_embed.1).trans ?_
  refine .trans ?_ (sep_mono_right clLR_embed.2)
  unfold ClLR
  iintro ⟨#Hst_ex, Ha, %hs, %O, HR, HP⟩
  unfold RegLR
  icases HR with ⟨%ls, %P_O, %H_m, %V_m, %Z_m, %J_m, %E_m, %hh, HHm, HVm, HZm, HJm, HEm, HGR, Hc, HX⟩
  obtain ⟨hw, hO, hdP, hL, hA, hI, hF, hE0, hE1⟩ := hh
  subst hw
  rw [regXSeat_XP, ep_eq_exState]
  unfold ExState
  icases HX with ⟨HX_seat, %M_ex, %H_reg, %R, %M_st, %d_top, %H_top, %O_top, %U_top, %w_top, %D_pers, %Fs,
    %hp, Hex, HH_reg, Hst, HHv, HOw, #HDp, #HR⟩
  have hst_un : IslandsExTok.StoredEx (GF := GF) s a ⊢
      iprop(∃ k : Nat, ghost_map_elem (H := NMap) (RegExG.γ_st GF (C := C)) DFrac.discard (4 * k)
        (ExEntry.stored (C := C) s a)) := .rfl
  icases hst_un $$ Hst_ex with ⟨%k, #Hk⟩
  icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst Hk with %hm
  obtain ⟨i, hi, -, -, hdead | ⟨c, f, hst_c, hex_c⟩⟩ := hp.mst.stored k s a hm
  · isplitl []
    · ipureintro; exact hdead
    iframe Ha
    isplitl []
    · ipureintro; exact hs
    iexists O
    iframe HP
    iexists ls, P_O, H_m, V_m, Z_m, J_m, E_m
    iframe HHm HVm HZm HJm HEm HGR Hc
    isplitl []
    · ipureintro; exact ⟨rfl, hO, hdP, hL, hA, hI, hF, hE0, hE1⟩
    · rw [regXSeat_XP, ep_eq_exState]
      iframe HX_seat
      unfold ExState
      iexists M_ex, H_reg, R, M_st, d_top, H_top, O_top, U_top, w_top, D_pers, Fs
      iframe Hex HH_reg Hst HHv HOw HDp HR
      ipureintro; exact hp
  · have hmem : s ∈ ls.st.tab.map (·.1) := lookup_ne_none_mem (by change ls.st.get s ≠ none; rw [hi]; nofun)
    have hsp : Islands2.contents (ii interp) ls.st.w ls.st ⊢
        Islands2.cont (ii interp) ls.st.w (ls.st.get s) ∗ True :=
      (Islands2.star_split hmem hL.inv.part.nodup).1.trans (sep_mono_right true_intro)
    icases hsp $$ Hc with ⟨Hcs, -⟩
    have hcont_eq : Islands2.cont (ii interp) ls.st.w (ls.st.get s) = interp c ls.st.w f := by
      simp [Islands2.cont, hi, hst_c, ii]
    have hEx_ent : Islands2.cont (ii interp) ls.st.w (ls.st.get s) ⊢
        IslandsExTok.ExAtom (GF := GF) a ∗ True := by
      rw [hcont_eq]
      exact (hExInterp c a hex_c ls.st.w f).trans (embed_sep_at.1.trans (sep_mono_right true_intro))
    icases hEx_ent $$ Hcs with ⟨Ha2, -⟩
    icases (IslandsExTok.exAtom_excl (GF := GF) a) $$ [Ha Ha2] with %hbot
    · iframe Ha Ha2
    exact False.elim hbot

/-! ## `open_frame`, `close_frame`, and `tick_killX_ex` -/

open Classical in
theorem open_frame_clLR
    {w : World} {P J_rem : tProp GF C} {d₀ : Nat} {H₀ O₀ U₀ H H_halves : Finset Atom} {w₀ : World}
    (hi : Nat) (U_next : Nat → Finset Atom)
    (hU_sub : ∀ d, hi ≤ d → H ⊆ U_next d ∧ ∀ x ∈ U_next d, x < d + 1)
    (hProt_up : ∀ d, hi ≤ d → ∀ x, ProtF d₀ U₀ x → ProtF (d + 1) (U_next d) x)
    (hFac : ∀ d, hi ≤ d → ∀ z < d₀, z ∈ U₀ → ∀ a ∈ H, z ∉ w.dead → w.le z a →
      ∃ x, (ProtF d₀ U₀ x ∨ x ∈ H₀) ∧ w₀.le z x ∧ w.le x a)
    (hUnhid : ∀ d, hi ≤ d → ∀ a ∈ H, a ∉ w.hid → ∃ x, ProtF (d + 1) (U_next d) x ∧ x ∉ w.dead ∧ w.le x a)
    (_hStab : Stable J_rem)
    (hnbP : P ⊢ only (fun _ e => ∀ t, e ≠ End.busy t) P)
    (hnbJ : J_rem ⊢ only (fun _ e => ∀ t, e ≠ End.busy t) J_rem)
    (hBinds : BindsSub H_halves J_rem) :
    ClLR interp w iprop(liftI (StackTopEx (GF := GF) (C := C) d₀ H₀ O₀ U₀ w₀) ∗
      liftI (HiddenHalf (GF := GF) H) ∗
      ([∗list] a ∈ H_halves.toList, liftI (IslandsExTok.ExHalf a)) ∗
      ([∗list] x ∈ O₀.toList, liftI (IslandsExTok.ExAtom x)) ∗ P ∗ J_rem) ⊢
      |==> ∃ (d : Nat) (fk : Nat),
        ⌜hi ≤ d ∧ d₀ ≤ d ∧ (∀ a ∈ H, a < d) ∧ H_halves ⊆ H⌝ ∗
        ClLR interp w iprop(liftI (StackTopEx (GF := GF) (C := C) (d + 1) H ∅ (U_next d) w) ∗
          liftI (HiddenHalf (GF := GF) H) ∗
          only (fun _ e => ∀ a, e.supp (W := World) a → a < d) P ∗
          ParkedEx (GF := GF) fk d₀ H₀ O₀ U₀ w₀ (d + 1) H (U_next d) w H_halves w J_rem) := by
  refine clLR_embed.1.trans ?_
  refine (sep_mono_right clLR_embed.1).trans ?_
  refine (sep_mono_right (sep_mono_right ((clLR_mono (sep_mono_left liftI_bigSepLR.2)).trans clLR_embed.1))).trans ?_
  refine (sep_mono_right (sep_mono_right (sep_mono_right
    ((clLR_mono (sep_mono_left liftI_bigSepLR.2)).trans clLR_embed.1)))).trans ?_
  unfold ClLR
  iintro ⟨Htop, HH, HHv_in, HO₀_in, %hs, %O_all, HR, HPJ⟩
  have hsplit_PJ : (iprop(P ∗ J_rem) : tProp GF C) w O_all ⊢
      iprop(∃ (O_P O_J : Finset (End C)), ⌜O_all = O_P ∪ O_J ∧ Disjoint O_P O_J ∧
        (∀ e ∈ O_P, ∀ t, e ≠ End.busy t) ∧ (∀ e ∈ O_J, ∀ t, e ≠ End.busy t)⌝ ∧
        (P w O_P ∗ J_rem w O_J)) := by
    refine Graded.sep_elim_at fun O_P O_J hU hdis => ?_
    iintro ⟨HP, HJ⟩
    have hnp : P w O_P ⊢ iprop(⌜∀ e ∈ O_P, ∀ t, e ≠ End.busy t⌝ ∧ P w O_P) := hnbP w O_P
    icases hnp $$ HP with ⟨%hnb_OP, HP⟩
    have hnj : J_rem w O_J ⊢ iprop(⌜∀ e ∈ O_J, ∀ t, e ≠ End.busy t⌝ ∧ J_rem w O_J) := hnbJ w O_J
    icases hnj $$ HJ with ⟨%hnb_OJ, HJ⟩
    iexists O_P, O_J
    isplit
    · ipureintro; exact ⟨hU, hdis, hnb_OP, hnb_OJ⟩
    · iframe
  icases hsplit_PJ $$ HPJ with ⟨%O_P, %O_J, %hPJ_pure, HP, HJ_res⟩
  obtain ⟨hOall, hdPJ, hnb_OP, hnb_OJ⟩ := hPJ_pure
  unfold RegLR
  icases HR with ⟨%ls, %P_O, %H_m, %V_m, %Z_m, %J_m, %E_m, %hh, HHm, HVm, HZm, HJm, HEm, HGR, Hc, HX⟩
  obtain ⟨hw, hO, hdP, hL, hA, hI, hF, hE0, hE1⟩ := hh
  subst hw
  rw [regXSeat_XP, ep_eq_exState]
  unfold ExState
  icases HX with ⟨HX_seat, %M_ex, %H_reg, %R, %M_st, %d_top, %H_top, %O_top, %U_top, %w_top, %D_pers, %Fs,
    %hp, Hex, HH_reg, Hst, HHv, HOw, #HDp, #HR⟩
  have htop_un : StackTopEx (GF := GF) (C := C) d₀ H₀ O₀ U₀ w₀ ⊢
      ghost_map_elem (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1) 1
        (ExEntry.top (C := C) d₀ H₀ O₀ U₀ w₀) := .rfl
  icases htop_un $$ Htop with Htop
  icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst Htop with %htop_eq
  rw [hp.mst.top] at htop_eq
  have hteq : d₀ = d_top ∧ H₀ = H_top ∧ O₀ = O_top ∧ U₀ = U_top ∧ w₀ = w_top := by
    have h := Option.some.inj htop_eq; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hteq
  icases (ghost_var_agree (GF := GF) (RegExG.γ_H GF (C := C)) H_reg (DFrac.own (1 : Qp).half) H
    (DFrac.own (1 : Qp).half)) $$ HH_reg HH with %hHeq
  subst hHeq
  -- Purely prove `H_halves ⊆ H_reg` without consuming `Hex`, `HHv_in`, `HO₀_in`, `HOw`, `HDp`
  have hHv_sub_ent : iprop(ghost_map_auth (RegExG.γ_ex GF (C := C)) (DFrac.own 1) M_ex ∗
      ([∗list] a ∈ H_halves.toList, IslandsExTok.ExHalf (GF := GF) a) ∗
      ([∗list] x ∈ O₀.toList, IslandsExTok.ExAtom (GF := GF) x) ∗
      ExOwned (GF := GF) Fs ∗ DeadExs (GF := GF) (C := C) D_pers) ⊢
      ⌜H_halves ⊆ H_reg⌝ ∗
      (ghost_map_auth (RegExG.γ_ex GF (C := C)) (DFrac.own 1) M_ex ∗
      ([∗list] a ∈ H_halves.toList, IslandsExTok.ExHalf (GF := GF) a) ∗
      ([∗list] x ∈ O₀.toList, IslandsExTok.ExAtom (GF := GF) x) ∗
      ExOwned (GF := GF) Fs ∗ DeadExs (GF := GF) (C := C) D_pers) := by
    by_cases hsub : H_halves ⊆ H_reg
    · iintro H; iframe H; ipureintro; exact hsub
    · rw [Finset.not_subset] at hsub
      obtain ⟨a, haHv, haH⟩ := hsub
      have hF : iprop(ghost_map_auth (RegExG.γ_ex GF (C := C)) (DFrac.own 1) M_ex ∗
          ([∗list] a ∈ H_halves.toList, IslandsExTok.ExHalf (GF := GF) a) ∗
          ([∗list] x ∈ O₀.toList, IslandsExTok.ExAtom (GF := GF) x) ∗
          ExOwned (GF := GF) Fs ∗ DeadExs (GF := GF) (C := C) D_pers) ⊢ iprop(False) := by
        iintro ⟨Hex, HHv, HO₀, HOw, #HDp⟩
        icases (bigSepL_mem_extract (Finset.mem_toList.2 haHv)) $$ HHv with ⟨Hhv, -⟩
        have hhv_un : IslandsExTok.ExHalf (GF := GF) a ⊢
            ghost_map_elem (H := NMap) (RegExG.γ_ex GF (C := C)) (DFrac.own (1 : Qp).half) a false := .rfl
        icases hhv_un $$ Hhv with Hhv
        icases (ghost_map_lookup (GF := GF) (V := Bool) (H := NMap)) $$ Hex Hhv with %hget_a
        rcases hp.dom_ex a (by rw [hget_a]; nofun) with h1 | h2 | h3 | h4
        · exact False.elim (haH h1)
        · icases (bigSepL_mem_extract (Finset.mem_toList.2 h2)) $$ HO₀ with ⟨Ha, -⟩
          icases (IslandsExTok.exAtom_exHalf_excl (GF := GF) a) $$ [Ha Hhv] with %hbot
          · iframe Ha Hhv
          exact False.elim hbot
        · obtain ⟨fr, hfr, ha_fr⟩ := mem_framesOwned.1 h3
          unfold ExOwned
          icases (bigSepL_mem_extract hfr) $$ HOw with ⟨Hfr, -⟩
          icases (bigSepL_mem_extract (Finset.mem_toList.2 ha_fr)) $$ Hfr with ⟨Ha, -⟩
          icases (IslandsExTok.exAtom_exHalf_excl (GF := GF) a) $$ [Ha Hhv] with %hbot
          · iframe Ha Hhv
          exact False.elim hbot
        · unfold DeadExs
          ihave #Hd := (Islands2.bigSepL_persistent_of_mem (Finset.mem_toList.2 h4)) $$ HDp
          icases (IslandsExTok.deadEx_exHalf_excl (GF := GF) a) $$ [Hd Hhv] with %hbot
          · iframe Hd Hhv
          exact False.elim hbot
      exact hF.trans false_elim
  icases hHv_sub_ent $$ [Hex HHv_in HO₀_in HOw] with ⟨%hHv_sub, Hex, HHv_in, HO₀_in, HOw, -⟩
  · iframe Hex HHv_in HO₀_in HOw; iexact HDp
  -- Extract `BindsSub` for `O_J` without consuming `Hst` or `HJ_res`
  icases (extract_bindsSub hBinds) $$ [Hst HJ_res] with ⟨%hOJ_bind, Hst, HJ_res⟩
  · iframe Hst HJ_res
  set sH : Nat := H_reg.toList.foldr max 0
  set sTab : Nat := (ls.st.tab.map fun x => x.1.atom).foldr max 0
  set sOP : Nat := (O_P.toList.flatMap fun e => (endS e).toList).foldr max 0
  set sOJ : Nat := (O_J.toList.flatMap fun e => (endS e).toList).foldr max 0
  set sTabFp : Nat := (ls.st.tab.flatMap fun x => x.2.fp.toList.flatMap fun e => (endS e).toList).foldr max 0
  set d : Nat := hi + d₀ + sH + sTab + sOP + sOJ + sTabFp + 1
  have hhi_d : hi ≤ d := by omega
  have hd0_d : d₀ ≤ d := by omega
  have hH_d : ∀ a ∈ H_reg, a < d := fun a ha =>
    Nat.lt_of_le_of_lt (le_foldr_max H_reg.toList a (Finset.mem_toList.2 ha)) (by dsimp only [d, sH]; omega)
  have htab_d : ∀ s i, ls.st.get s = some i → s.atom < d := fun s i his => by
    have hmem : s ∈ ls.st.tab.map (·.1) := lookup_ne_none_mem (by change ls.st.get s ≠ none; rw [his]; nofun)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hmem
    exact Nat.lt_of_le_of_lt (le_foldr_max (ls.st.tab.map fun y => y.1.atom) x.1.atom (List.mem_map.2 ⟨x, hx, rfl⟩))
      (by dsimp only [d, sTab]; omega)
  have hOP_d : ∀ e ∈ O_P, ∀ a, e.supp (W := World) a → a < d := fun e he a hsp => by
    have hmem : a ∈ O_P.toList.flatMap fun e => (endS e).toList :=
      List.mem_flatMap.2 ⟨e, Finset.mem_toList.2 he, Finset.mem_toList.2 (endS_spec hsp)⟩
    exact Nat.lt_of_le_of_lt (le_foldr_max _ a hmem) (by dsimp only [d, sOP]; omega)
  have hOJ_d : ∀ e ∈ O_J, ∀ a, e.supp (W := World) a → a < d := fun e he a hsp => by
    have hmem : a ∈ O_J.toList.flatMap fun e => (endS e).toList :=
      List.mem_flatMap.2 ⟨e, Finset.mem_toList.2 he, Finset.mem_toList.2 (endS_spec hsp)⟩
    exact Nat.lt_of_le_of_lt (le_foldr_max _ a hmem) (by dsimp only [d, sOJ]; omega)
  have hTabFp_d : ∀ u iu, ls.st.get u = some iu → ∀ e ∈ iu.fp, ∀ a, e.supp (W := World) a → a < d := by
    intro u iu hu e he a hsp
    have hmem_tab : (u, iu) ∈ ls.st.tab := mem_of_lookup_some hu
    have hmem : a ∈ ls.st.tab.flatMap fun x => x.2.fp.toList.flatMap fun e => (endS e).toList :=
      List.mem_flatMap.2 ⟨(u, iu), hmem_tab,
        List.mem_flatMap.2 ⟨e, Finset.mem_toList.2 he, Finset.mem_toList.2 (endS_spec hsp)⟩⟩
    exact Nat.lt_of_le_of_lt (le_foldr_max _ a hmem) (by dsimp only [d, sTabFp]; omega)
  obtain ⟨fk, hfk_none⟩ := fresh_mod4_1 M_st
  set M_st1 := insert M_st 1 (ExEntry.top (C := C) (d + 1) H_reg ∅ (U_next d) ls.st.w)
  have hfk_none1 : get? M_st1 (4 * (fk + 1) + 1) = none := by
    rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hfk_none
  imod (ghost_map_update (GF := GF) (K := Nat) (V := ExEntry C) (H := NMap)
    (ExEntry.top (C := C) (d + 1) H_reg ∅ (U_next d) ls.st.w)) $$ Hst Htop with ⟨Hst, Htop⟩
  imod (ghost_map_insert (GF := GF) (K := Nat) (V := ExEntry C) (H := NMap)
    (4 * (fk + 1) + 1) (ExEntry.frame d₀ H₀ O₀ U₀ w₀ (d + 1) H_reg (U_next d) ls.st.w O_J H_halves) hfk_none1) $$
    Hst with ⟨Hst, Hfk⟩
  set M_st' := insert M_st1 (4 * (fk + 1) + 1)
    (ExEntry.frame d₀ H₀ O₀ U₀ w₀ (d + 1) H_reg (U_next d) ls.st.w O_J H_halves)
  have hM_bind : ∀ t, get? M_st' (4 * t + 2) = get? M_st (4 * t + 2) ∧
      get? M_st' (4 * t + 3) = get? M_st (4 * t + 3) := fun t =>
    ⟨by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega), LawfulPartialMap.get?_insert, ite_eq_right (by omega)],
     by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega), LawfulPartialMap.get?_insert, ite_eq_right (by omega)]⟩
  have hAcc_eq : ∀ K e, AccEnd ls.st M_st' K e → AccEnd ls.st M_st K e := by
    intro K e h; induction h with
    | top hm hns => exact .top hm fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_key hu he _ hns ih => exact .via_key hu he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_claim hu hk hd he _ hns ih => exact .via_claim hu hk hd he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
  have hKAcc_eq : ∀ O_k w_k K e, KAccFrom O_k w_k ls.st M_st' K e → KAccFrom O_k w_k ls.st M_st K e := by
    intro O_k w_k K e h; induction h with
    | top hm hns => exact .top hm fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_key hu he _ hns ih => exact .via_key hu he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_claim_old hu hk hd he _ hns ih => exact .via_claim_old hu hk hd he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
  -- Prove `FrameOk` for the newly parked frame `fr` directly from `hp.slotInv`, `hp.sealedAtomClaimInv`, `hOJ_bind`, `hp.bind_nested`!
  let fr : FrameRec C := ⟨fk, d₀, H₀, O₀, U₀, w₀, d + 1, H_reg, U_next d, ls.st.w, O_J, H_halves⟩
  have hOJ_sub_O : O_J ⊆ ls.st.O := fun e he => by rw [hO, hOall]; simp [he]
  have hFrame_new : FrameOk ls.st R M_st' (d + 1) H_reg (U_next d) ls.st.w H_halves O_J := by
    refine ⟨hnb_OJ,
      fun u p hup => by
        obtain ⟨B, hB, hsub⟩ := hOJ_bind (.claim u p) hup
        exact ⟨B, by rw [(hM_bind u.nat).2]; exact hB, hsub⟩,
      fun s i his hnr hki => ⟨Nat.lt_succ_of_lt (htab_d s i his), fun hnd a haH hle => ?_⟩,
      fun s i his hnr hnd a haH hah hle hkacc => by
        have hacc0 : AccEnd ls.st M_st {a} (i.keyEnd s) :=
          accEndFrom_mono_root hOJ_sub_O (kAccFrom_to_accEndFrom le_rfl (hKAcc_eq O_J ls.st.w {a} _ hkacc))
        exact (hp.slotInv s i his hnr a haH hnd hle hacc0).resolve_right (fun h => h hah),
      fun u iu hu hnd huh hns K hK hkacc => by
        have hacc0 : AccEnd ls.st M_st K (.claim u iu.prom) :=
          accEndFrom_mono_root hOJ_sub_O (kAccFrom_to_accEndFrom le_rfl (hKAcc_eq O_J ls.st.w K _ hkacc))
        have hns0 : ¬ SealedEnd ls.st M_st {u.atom} (.claim u iu.prom) :=
          fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
        exact hp.sealedAtomClaimInv u iu hu hnd huh hns0 K hK hacc0,
      fun e ⟨K, hkacc⟩ x hx => by
        cases hkacc with
        | top hm _ => exact Nat.lt_succ_of_lt (hOJ_d e hm x hx)
        | via_key hu hfp' _ _ => exact Nat.lt_succ_of_lt (hTabFp_d _ _ hu e hfp' x hx)
        | via_claim_old hu _ _ hfp' _ _ => exact Nat.lt_succ_of_lt (hTabFp_d _ _ hu e hfp' x hx)⟩
    -- 4-disjunct `KeyInEndsIn` readiness for `fr`
    by_cases hah : a ∈ ls.st.w.hid
    · by_cases hacc : AccEnd ls.st M_st {a} (i.keyEnd s)
      · exact .inl ((hp.slotInv s i his hnr a haH hnd hle hacc).resolve_right fun h => h hah)
      · -- Since `s →* r` reaches `O_J ⊆ ls.st.O` and `¬ AccEnd`, some node along the chain is `SealedEnd`!
        obtain ⟨r, ir, hstar, hir, hmem_r⟩ := hki
        have hwalk : ∀ {x ix}, ls.st.get x = some ix → KeyInStar ls.st x r →
            AccEnd ls.st M_st {a} (ix.keyEnd x) ∨
            (∃ b ∈ H_halves, ls.st.w.le b a) ∨
            (∃ t it c f b, KeyInStar ls.st x t ∧ KeyInEndsIn ls.st t O_J ∧
              ls.st.get t = some it ∧ Islands2.Seat.HS it c f ∧
              dead (killT {a} ls.st.w) b ∧ ExCodes.exIn (W := World) c b) := by
          intro x ix hix hxr
          induction hxr using Relation.ReflTransGen.head_induction_on generalizing ix with
          | refl =>
            rw [hir] at hix; cases hix
            by_cases hs_r : SealedEnd ls.st M_st {a} (ir.keyEnd r)
            · right; left
              have hb_r := hOJ_bind (ir.keyEnd r) hmem_r
              have hget_B : ∃ B b, get? M_st (4 * r.nat + 2) = some (.slotBind B) ∧
                  B ⊆ H_halves ∧ b ∈ B ∧ dead (killT {a} ls.st.w) b := by
                unfold Isl.keyEnd at hs_r hb_r
                cases hk : ir.kind with
                | key m =>
                  rw [hk] at hs_r hb_r
                  obtain ⟨B, b, hB, hb, hdb⟩ := hs_r
                  obtain ⟨B', hB', hsub⟩ := hb_r
                  rw [hB] at hB'; cases hB'; exact ⟨B, b, hB, hsub, hb, hdb⟩
                | «show» =>
                  rw [hk] at hs_r hb_r
                  obtain ⟨B, b, hB, hb, hdb⟩ := hs_r
                  obtain ⟨B', hB', hsub⟩ := hb_r
                  rw [hB] at hB'; cases hB'; exact ⟨B, b, hB, hsub, hb, hdb⟩
              obtain ⟨B, b, _, hsub, hb, hdb⟩ := hget_B
              have hb_al : ¬ dead ls.st.w b := hp.h_alive b (hHv_sub (hsub hb))
              obtain ⟨c, hc | hc, hbc⟩ := hdb
              · exact absurd (ls.st.w.dead_down hbc hc) hb_al
              · have rfl_c : c = a := by simpa using hc
                exact ⟨b, hsub hb, rfl_c ▸ hbc⟩
            · exact .inl (.top (hOJ_sub_O hmem_r) hs_r)
          | @head x y hxy hyr ih =>
            obtain ⟨ix', hix', iy, hiy, hfp'⟩ := hxy
            rw [hix] at hix'; cases hix'
            rcases ih hiy with hacc_y | hDisj2 | ⟨t, it, c, f, b, hyt, htO, ht, hHS, hdb, hex⟩
            · by_cases hs_x : SealedEnd ls.st M_st {a} (ix.keyEnd x)
              · right; right
                obtain ⟨c, f, hHS, _⟩ := Isl.fp_mem hfp'
                have hget_B : ∃ B b, get? M_st (4 * x.nat + 2) = some (.slotBind B) ∧
                    b ∈ B ∧ dead (killT {a} ls.st.w) b := by
                  unfold Isl.keyEnd at hs_x; cases hk : ix.kind <;> rw [hk] at hs_x <;> exact hs_x
                obtain ⟨B, b, hB, hb, hdb⟩ := hget_B
                have hxy' : ls.st.KeyIn x y := ⟨ix, hix, iy, hiy, hfp'⟩
                have hex := bindNested_keyIn_exIn hp.bind_nested hB hxy' hiy hHS b hb
                exact ⟨y, iy, c, f, b, .single hxy', ⟨r, ir, hyr, hir, hmem_r⟩, hiy, hHS, hdb, hex⟩
              · exact .inl (.via_key hiy hfp' hacc_y hs_x)
            · exact .inr (.inl hDisj2)
            · exact .inr (.inr ⟨t, it, c, f, b, .head ⟨ix, hix, iy, hiy, hfp'⟩ hyt, htO, ht, hHS, hdb, hex⟩)
        rcases hwalk his hstar with hacc_yes | hDisj2 | hDisj3
        · exact absurd hacc_yes hacc
        · exact .inr (.inl hDisj2)
        · exact .inr (.inr (.inl hDisj3))
    · exact .inr (.inr (.inr (hUnhid d hhi_d a haH hah)))
  have hdoP_PO : Disjoint O_P P_O := (Finset.disjoint_union_left.1 (hOall ▸ hdP)).1
  have hdOJ_PO : Disjoint O_J P_O := (Finset.disjoint_union_left.1 (hOall ▸ hdP)).2
  have hO_new : ls.st.O = O_P ∪ (O_J ∪ P_O) := by rw [hO, hOall, Finset.union_assoc]
  have hdP_new : Disjoint O_P (O_J ∪ P_O) := Finset.disjoint_union_right.2 ⟨hdPJ, hdoP_PO⟩
  have hHv_cons : iprop(([∗list] a ∈ H_halves.toList, IslandsExTok.ExHalf (GF := GF) a) ∗
      ExHalves (GF := GF) Fs) ⊢ ExHalves (GF := GF) (fr :: Fs) := by
    unfold ExHalves
    exact (BigSepL.bigSepL_cons (x := fr) (xs := Fs) (Φ := fun _ (f : FrameRec C) =>
      iprop([∗list] a ∈ f.H_halves.toList, IslandsExTok.ExHalf (GF := GF) a))).2
  have hOw_cons : iprop(([∗list] a ∈ O₀.toList, IslandsExTok.ExAtom (GF := GF) a) ∗
      ExOwned (GF := GF) Fs) ⊢ ExOwned (GF := GF) (fr :: Fs) := by
    unfold ExOwned
    exact (BigSepL.bigSepL_cons (x := fr) (xs := Fs) (Φ := fun _ (f : FrameRec C) =>
      iprop([∗list] a ∈ f.O₀.toList, IslandsExTok.ExAtom (GF := GF) a))).2
  imodintro
  iexists d, fk
  isplitl []
  · ipureintro; exact ⟨hhi_d, hd0_d, hH_d, hHv_sub⟩
  isplitl []
  · ipureintro; exact hs
  iexists O_P
  isplitr [Htop HH HP Hfk HJ_res]
  · iexists ls, O_J ∪ P_O, H_m, V_m, Z_m, J_m, E_m
    iframe HHm HVm HZm HJm HEm HGR Hc
    isplitl []
    · ipureintro; exact ⟨rfl, hO_new, hdP_new, hL, hA, hI, hF, hE0, hE1⟩
    · rw [regXSeat_XP, ep_eq_exState]
      iframe HX_seat
      unfold ExState
      iexists M_ex, H_reg, R, M_st', d + 1, H_reg, ∅, U_next d, ls.st.w, D_pers, fr :: Fs
      iframe Hex HH_reg Hst HDp HR
      isplitl []
      · ipureintro
        refine ⟨by simp [framesO, fr, hp.po_eq], hp.r_dom, hp.noOpen, hp.open_unsealed,
          fun fr' hfr' => by
            rcases List.mem_cons.1 hfr' with rfl | hfr''
            · exact hHv_sub
            · exact hp.halves_sub fr' hfr'',
          fun x hx => by
            rcases hp.dom_ex x hx with h1 | h2 | h3 | h4
            · exact .inl h1
            · exact .inr (.inr (.inl (mem_framesOwned.2 ⟨fr, List.mem_cons_self, h2⟩)))
            · obtain ⟨fr', hfr', hx'⟩ := mem_framesOwned.1 h3
              exact .inr (.inr (.inl (mem_framesOwned.2 ⟨fr', List.mem_cons_of_mem _ hfr', hx'⟩)))
            · exact .inr (.inr (.inr h4)),
          hp.h_alive, hp.hid_sub,
          fun a haH hst => hp.hid_spec a haH fun k s_b hm =>
            hst k s_b (by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega),
              LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hm),
          le_rfl,
          fun fr' hfr' x hpx hnd => by
            rcases List.mem_cons.1 hfr' with rfl | hfr''
            · exact hnd
            · exact hp.prot_alive fr' hfr'' x hpx hnd,
          fun fr' hfr' z hz hnd hd => by
            rcases List.mem_cons.1 hfr' with rfl | hfr''
            · exact absurd hd hnd
            · exact hp.dead_factor fr' hfr'' z hz hnd hd,
          fun t it ct ft ht hHS e he => by
            have hb := hp.bind_nested t it ct ft ht hHS e he
            cases e with
            | key r _ _ _ => obtain ⟨B, hB, h1, h2⟩ := hb; exact ⟨B, by rw [(hM_bind r.nat).1]; exact hB, h1, h2⟩
            | «show» r _ => obtain ⟨B, hB, h1, h2⟩ := hb; exact ⟨B, by rw [(hM_bind r.nat).1]; exact hB, h1, h2⟩
            | claim r _ => obtain ⟨B, hB, h1, h2⟩ := hb; exact ⟨B, by rw [(hM_bind r.nat).2]; exact hB, h1, h2⟩
            | busy _ => trivial,
          fun s i hi hnr a haH hnd hle hacc => hp.slotInv s i hi hnr a haH hnd hle (hAcc_eq {a} _ hacc),
          fun u iu hu hnd huh hns K hK hacc =>
            hp.sealedAtomClaimInv u iu hu hnd huh
              (fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)) K hK (hAcc_eq K _ hacc),
          ⟨by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega), LawfulPartialMap.get?_insert, ite_eq_left rfl],
           fun k s a hm => by
             rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega),
               LawfulPartialMap.get?_insert, ite_eq_right (by omega)] at hm
             exact hp.mst.stored k s a hm,
           fun fr' hfr' => by
             rcases List.mem_cons.1 hfr' with rfl | hfr''
             · rw [LawfulPartialMap.get?_insert, ite_eq_left rfl]
             · have hne : 4 * (fk + 1) + 1 ≠ 4 * (fr'.k + 1) + 1 := fun h => by
                 have h1 := hp.mst.frames_in fr' hfr''; rw [← h, hfk_none] at h1; cases h1
               rw [LawfulPartialMap.get?_insert, ite_eq_right hne, LawfulPartialMap.get?_insert, ite_eq_right (by omega)]
               exact hp.mst.frames_in fr' hfr'',
           fun k d₀' H₀' O₀' U₀' w₀' d' H' U' w_e' O' H_hv hm => by
             rw [LawfulPartialMap.get?_insert] at hm
             by_cases hk : 4 * (fk + 1) + 1 = 4 * (k + 1) + 1
             · rw [ite_eq_left hk] at hm
               have hk_eq : k = fk := by omega
               cases hm; subst hk_eq; exact List.mem_cons_self
             · rw [ite_eq_right hk, LawfulPartialMap.get?_insert, ite_eq_right (by omega)] at hm
               exact List.mem_cons_of_mem _ (hp.mst.frames_out k d₀' H₀' O₀' U₀' w₀' d' H' U' w_e' O' H_hv hm),
           fun s hs => by obtain ⟨B, hB⟩ := hp.mst.slot_dom s hs; exact ⟨B, by rw [(hM_bind s.nat).1]; exact hB⟩,
           fun s hs => by rw [(hM_bind s.nat).1, (hM_bind s.nat).2]; exact hp.mst.slot_none s hs⟩,
          ⟨rfl, rfl, rfl, rfl, Nat.lt_succ_of_le hd0_d, hp.w_top_le,
           hProt_up d hhi_d, hFac d hhi_d, hUnhid d hhi_d,
           fun a ha => Nat.lt_succ_of_lt (hH_d a ha), hp.po_eq ▸ hdOJ_PO, hp.stack⟩,
          fun fr' hfr' => by
            rcases List.mem_cons.1 hfr' with rfl | hfr''
            · exact hFrame_new
            · obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hp.frames fr' hfr''
              exact ⟨f1,
                fun u p hup => by obtain ⟨B, hB, hsub⟩ := f2 u p hup; exact ⟨B, by rw [(hM_bind u.nat).2]; exact hB, hsub⟩,
                f3,
                fun s i hi hnr hnd a haH hah hle hk => f4 s i hi hnr hnd a haH hah hle (hKAcc_eq fr'.O fr'.w_e {a} _ hk),
                fun u iu hu hnd huh hns K hK hk => f5 u iu hu hnd huh
                  (fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)) K hK (hKAcc_eq fr'.O fr'.w_e K _ hk),
                fun e ⟨K, hk⟩ => f6 e ⟨K, hKAcc_eq fr'.O fr'.w_e K e hk⟩⟩⟩
      · isplitl [HHv_in HHv]
        · iapply hHv_cons $$ [HHv_in HHv]; iframe HHv_in HHv
        · iapply hOw_cons $$ [HO₀_in HOw]; iframe HO₀_in HOw
  · have hpack : iprop(ghost_map_elem (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1) 1
          (ExEntry.top (C := C) (d + 1) H_reg ∅ (U_next d) ls.st.w) ∗ HiddenHalf (GF := GF) H_reg ∗
        P ls.st.w O_P ∗ (ghost_map_elem (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1)
          (4 * (fk + 1) + 1) (ExEntry.frame d₀ H₀ O₀ U₀ w₀ (d + 1) H_reg (U_next d) ls.st.w O_J H_halves) ∗
          J_rem ls.st.w O_J)) ⊢
        (iprop(liftI (StackTopEx (GF := GF) (C := C) (d + 1) H_reg ∅ (U_next d) ls.st.w) ∗
          liftI (HiddenHalf (GF := GF) H_reg) ∗
          only (fun _ e => ∀ a, e.supp (W := World) a → a < d) P ∗
          ParkedEx (GF := GF) fk d₀ H₀ O₀ U₀ w₀ (d + 1) H_reg (U_next d) ls.st.w H_halves ls.st.w J_rem) : tProp GF C)
          ls.st.w O_P := by
      refine .trans ?_ (Graded.sep_intro_at
        (P := (liftI (StackTopEx (GF := GF) (C := C) (d + 1) H_reg ∅ (U_next d) ls.st.w) : tProp GF C) ls.st.w)
        (Q := (iprop(liftI (HiddenHalf (GF := GF) H_reg) ∗
          only (fun _ e => ∀ a, e.supp (W := World) a → a < d) P ∗
          ParkedEx (GF := GF) fk d₀ H₀ O₀ U₀ w₀ (d + 1) H_reg (U_next d) ls.st.w H_halves ls.st.w J_rem) : tProp GF C) ls.st.w)
        (f₁ := ∅) (f₂ := O_P) (Finset.empty_union O_P).symm (Finset.disjoint_empty_left O_P))
      refine sep_mono (by
        iintro H; unfold liftI Timed.lift Graded.embed StackTopEx
        isplit
        · ipureintro; rfl
        · iexact H) ?_
      refine .trans ?_ (Graded.sep_intro_at
        (P := (liftI (HiddenHalf (GF := GF) H_reg) : tProp GF C) ls.st.w)
        (Q := (iprop(only (fun _ e => ∀ a, e.supp (W := World) a → a < d) P ∗
          ParkedEx (GF := GF) fk d₀ H₀ O₀ U₀ w₀ (d + 1) H_reg (U_next d) ls.st.w H_halves ls.st.w J_rem) : tProp GF C) ls.st.w)
        (f₁ := ∅) (f₂ := O_P) (Finset.empty_union O_P).symm (Finset.disjoint_empty_left O_P))
      refine sep_mono (by
        iintro H; unfold liftI Timed.lift Graded.embed
        isplit
        · ipureintro; rfl
        · iexact H) ?_
      refine .trans ?_ (Graded.sep_intro_at
        (P := (only (fun _ e => ∀ a, e.supp (W := World) a → a < d) P : tProp GF C) ls.st.w)
        (Q := (ParkedEx (GF := GF) fk d₀ H₀ O₀ U₀ w₀ (d + 1) H_reg (U_next d) ls.st.w H_halves ls.st.w J_rem : tProp GF C) ls.st.w)
        (f₁ := O_P) (f₂ := ∅) (Finset.union_empty O_P).symm (Finset.disjoint_empty_right O_P))
      iintro ⟨HP, Hfk, HJ⟩
      isplitl [HP]
      · unfold only Graded.only
        isplit
        · ipureintro; exact hOP_d
        · iexact HP
      · unfold ParkedEx liftI Timed.lift Graded.embed
        isplit
        · ipureintro; rfl
        · iexists O_J; iframe
    iapply hpack $$ [Htop HH HP Hfk HJ_res]
    iframe Htop HH HP Hfk HJ_res

open Classical in
theorem close_frame_clLR {w w' : World} {P J_rem : tProp GF C} {fk : Nat}
    {d₀ d : Nat} {H₀ O₀ U₀ H O_cal U H_halves : Finset Atom} {w₀ w_e : World}
    (hle : w ≤ w') (hStab : Stable J_rem) :
    ClLR interp w' iprop(liftI (StackTopEx (GF := GF) (C := C) d H O_cal U w_e) ∗
      ([∗list] x ∈ O_cal.toList, liftI (IslandsExTok.ExAtom x)) ∗ P ∗
      ParkedEx (GF := GF) fk d₀ H₀ O₀ U₀ w₀ d H U w_e H_halves w J_rem) ⊢
      |==> (⌜Disjoint O₀ O_cal⌝ ∗
        ClLR interp w' iprop(liftI (StackTopEx (GF := GF) (C := C) d₀ H₀ (O₀ ∪ O_cal) U₀ w₀) ∗
          ([∗list] a ∈ H_halves.toList, liftI (IslandsExTok.ExHalf a)) ∗
          ([∗list] x ∈ (O₀ ∪ O_cal).toList, liftI (IslandsExTok.ExAtom x)) ∗ P ∗ J_rem)) := by
  refine clLR_embed.1.trans ?_
  refine (sep_mono_right ((clLR_mono (sep_mono_left liftI_bigSepLR.2)).trans clLR_embed.1)).trans ?_
  refine (sep_mono_right (sep_mono_right ((clLR_mono sep_comm.1).trans clLR_embed.1))).trans ?_
  refine .trans ?_ (BIUpdate.mono (sep_mono_right
    ((sep_mono_right (sep_mono_right clLR_embed_list)).trans
      ((sep_mono_right clLR_embed_list).trans clLR_embed.2))))
  unfold ClLR
  iintro ⟨Htop, HO_cal, ⟨%O_J, Hfk, HJ_res⟩, %hs, %O_P, HR, HP⟩
  unfold RegLR
  icases HR with ⟨%ls, %P_O, %H_m, %V_m, %Z_m, %J_m, %E_m, %hh, HHm, HVm, HZm, HJm, HEm, HGR, Hc, HX⟩
  obtain ⟨hw, hO, hdP, hL, hA, hI, hF, hE0, hE1⟩ := hh
  subst hw
  rw [regXSeat_XP, ep_eq_exState]
  unfold ExState
  icases HX with ⟨HX_seat, %M_ex, %H_reg, %R, %M_st, %d_top, %H_top, %O_top, %U_top, %w_top, %D_pers, %Fs,
    %hp, Hex, HH_reg, Hst, HHv, HOw, #HDp, #HR⟩
  have htop_un : StackTopEx (GF := GF) (C := C) d H O_cal U w_e ⊢
      ghost_map_elem (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1) 1
        (ExEntry.top (C := C) d H O_cal U w_e) := .rfl
  icases htop_un $$ Htop with Htop
  icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst Htop with %htop_eq
  rw [hp.mst.top] at htop_eq
  have hteq : d = d_top ∧ H = H_top ∧ O_cal = O_top ∧ U = U_top ∧ w_e = w_top := by
    have h := Option.some.inj htop_eq; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hteq
  icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst Hfk with %hfk_eq
  let fr0 : FrameRec C := ⟨fk, d₀, H₀, O₀, U₀, w₀, d, H, U, w_e, O_J, H_halves⟩
  have hmem_Fs : fr0 ∈ Fs := hp.mst.frames_out fk d₀ H₀ O₀ U₀ w₀ d H U w_e O_J H_halves hfk_eq
  obtain ⟨Fs', hFs_eq⟩ : ∃ Fs', Fs = fr0 :: Fs' := by
    cases Fs with
    | nil => cases hmem_Fs
    | cons fr₁ Fs' =>
      rcases List.mem_cons.1 hmem_Fs with heq | htail
      · exact ⟨Fs', by rw [heq]⟩
      · exact absurd (hp.stack.tail_lt fr0 htail) (lt_irrefl d)
  subst hFs_eq
  have hHv_uncons : ExHalves (GF := GF) (fr0 :: Fs') ⊢
      ([∗list] a ∈ H_halves.toList, IslandsExTok.ExHalf (GF := GF) a) ∗ ExHalves (GF := GF) Fs' := by
    unfold ExHalves
    exact (BigSepL.bigSepL_cons (x := fr0) (xs := Fs') (Φ := fun _ (f : FrameRec C) =>
      iprop([∗list] a ∈ f.H_halves.toList, IslandsExTok.ExHalf (GF := GF) a))).1
  have hOw_uncons : ExOwned (GF := GF) (fr0 :: Fs') ⊢
      ([∗list] x ∈ O₀.toList, IslandsExTok.ExAtom (GF := GF) x) ∗ ExOwned (GF := GF) Fs' := by
    unfold ExOwned
    exact (BigSepL.bigSepL_cons (x := fr0) (xs := Fs') (Φ := fun _ (f : FrameRec C) =>
      iprop([∗list] x ∈ f.O₀.toList, IslandsExTok.ExAtom (GF := GF) x))).1
  icases hHv_uncons $$ HHv with ⟨HHv_out, HHv⟩
  icases hOw_uncons $$ HOw with ⟨HO₀_out, HOw⟩
  -- Prove `Disjoint O₀ O_cal` via `exAtom_excl` without consuming either list!
  have hDisjO_ent : iprop(([∗list] x ∈ O₀.toList, IslandsExTok.ExAtom (GF := GF) x) ∗
      ([∗list] x ∈ O_cal.toList, IslandsExTok.ExAtom (GF := GF) x)) ⊢
      ⌜Disjoint O₀ O_cal⌝ ∗
      (([∗list] x ∈ O₀.toList, IslandsExTok.ExAtom (GF := GF) x) ∗
       ([∗list] x ∈ O_cal.toList, IslandsExTok.ExAtom (GF := GF) x)) := by
    by_cases hd : Disjoint O₀ O_cal
    · iintro H; iframe H; ipureintro; exact hd
    · rw [Finset.not_disjoint_iff] at hd
      obtain ⟨a, ha0, haC⟩ := hd
      have hF : iprop(([∗list] x ∈ O₀.toList, IslandsExTok.ExAtom (GF := GF) x) ∗
          ([∗list] x ∈ O_cal.toList, IslandsExTok.ExAtom (GF := GF) x)) ⊢ iprop(False) := by
        iintro ⟨H1, H2⟩
        icases (bigSepL_mem_extract (Finset.mem_toList.2 ha0)) $$ H1 with ⟨Ha1, -⟩
        icases (bigSepL_mem_extract (Finset.mem_toList.2 haC)) $$ H2 with ⟨Ha2, -⟩
        icases (IslandsExTok.exAtom_excl (GF := GF) a) $$ [Ha1 Ha2] with %hbot
        · iframe Ha1 Ha2
        exact False.elim hbot
      exact hF.trans false_elim
  icases hDisjO_ent $$ [HO₀_out HO_cal] with ⟨%hDisjO, HO₀_out, HO_cal⟩
  · iframe HO₀_out HO_cal
  ihave HO_merged := (bigSepL_union_disj hDisjO) $$ [HO₀_out HO_cal]
  · iframe HO₀_out HO_cal
  obtain ⟨-, -, -, -, -, hw₀_le, -, -, -, -, hdOJ_Fs', hStack'⟩ := hp.stack
  have hPO_split : P_O = O_J ∪ framesO Fs' := by simpa [framesO, fr0] using hp.po_eq
  have hdOP_OJ : Disjoint O_P O_J := (Finset.disjoint_union_right.1 (hPO_split ▸ hdP)).1
  have hdOP_Fs' : Disjoint O_P (framesO Fs') := (Finset.disjoint_union_right.1 (hPO_split ▸ hdP)).2
  have hO_new : ls.st.O = (O_P ∪ O_J) ∪ framesO Fs' := by rw [hO, hPO_split, Finset.union_assoc]
  have hdP_new : Disjoint (O_P ∪ O_J) (framesO Fs') := Finset.disjoint_union_left.2 ⟨hdOP_Fs', hdOJ_Fs'⟩
  have htail_ne : ∀ fr ∈ Fs', fr.k ≠ fk := fun fr hfr heq => by
    have h1 := hp.mst.frames_in fr (List.mem_cons_of_mem _ hfr)
    rw [heq, hfk_eq] at h1
    have h2 : fr.d = d := by cases h1; rfl
    exact absurd (h2 ▸ hp.stack.tail_lt fr hfr) (lt_irrefl d)
  imod (ghost_map_delete (GF := GF) (K := Nat) (V := ExEntry C) (H := NMap)
    (4 * (fk + 1) + 1) (ExEntry.frame d₀ H₀ O₀ U₀ w₀ d H U w_e O_J H_halves)) $$ Hst Hfk with Hst
  imod (ghost_map_update (GF := GF) (K := Nat) (V := ExEntry C) (H := NMap)
    (ExEntry.top (C := C) d₀ H₀ (O₀ ∪ O_cal) U₀ w₀)) $$ Hst Htop with ⟨Hst, Htop⟩
  set M_st' := insert (delete M_st (4 * (fk + 1) + 1)) 1 (ExEntry.top (C := C) d₀ H₀ (O₀ ∪ O_cal) U₀ w₀)
  have hM_bind : ∀ t, get? M_st' (4 * t + 2) = get? M_st (4 * t + 2) ∧
      get? M_st' (4 * t + 3) = get? M_st (4 * t + 3) := fun t =>
    ⟨by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega), LawfulPartialMap.get?_delete, ite_eq_right (by omega)],
     by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega), LawfulPartialMap.get?_delete, ite_eq_right (by omega)]⟩
  have hAcc_eq : ∀ K e, AccEnd ls.st M_st' K e → AccEnd ls.st M_st K e := by
    intro K e h; induction h with
    | top hm hns => exact .top hm fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_key hu he _ hns ih => exact .via_key hu he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_claim hu hk hd he _ hns ih => exact .via_claim hu hk hd he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
  have hKAcc_eq : ∀ O_k w_k K e, KAccFrom O_k w_k ls.st M_st' K e → KAccFrom O_k w_k ls.st M_st K e := by
    intro O_k w_k K e h; induction h with
    | top hm hns => exact .top hm fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_key hu he _ hns ih => exact .via_key hu he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_claim_old hu hk hd he _ hns ih => exact .via_claim_old hu hk hd he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
  imodintro
  isplitl []
  · ipureintro; exact hDisjO
  unfold StackTopEx
  iframe Htop HHv_out HO_merged
  isplitl []
  · ipureintro; exact hs
  iexists O_P ∪ O_J
  isplitr [HP HJ_res]
  · iexists ls, framesO Fs', H_m, V_m, Z_m, J_m, E_m
    iframe HHm HVm HZm HJm HEm HGR Hc
    isplitl []
    · ipureintro; exact ⟨rfl, hO_new, hdP_new, hL, hA, hI, hF, hE0, hE1⟩
    · rw [regXSeat_XP, ep_eq_exState]
      iframe HX_seat
      unfold ExState
      iexists M_ex, H_reg, R, M_st', d₀, H₀, O₀ ∪ O_cal, U₀, w₀, D_pers, Fs'
      iframe Hex HH_reg Hst HHv HOw HDp HR
      ipureintro
      refine ⟨rfl, hp.r_dom, hp.noOpen, hp.open_unsealed,
        fun fr hfr => hp.halves_sub fr (List.mem_cons_of_mem _ hfr),
        fun x hx => by
          rcases hp.dom_ex x hx with h1 | h2 | h3 | h4
          · exact .inl h1
          · exact .inr (.inl (Finset.mem_union_right _ h2))
          · obtain ⟨fr', hfr', hx'⟩ := mem_framesOwned.1 h3
            rcases List.mem_cons.1 hfr' with rfl | htail
            · exact .inr (.inl (Finset.mem_union_left _ hx'))
            · exact .inr (.inr (.inl (mem_framesOwned.2 ⟨fr', htail, hx'⟩)))
          · exact .inr (.inr (.inr h4)),
        hp.h_alive, hp.hid_sub,
        fun a haH hst => hp.hid_spec a haH fun k s_b hm =>
          hst k s_b (by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega),
            LawfulPartialMap.get?_delete, ite_eq_right (by omega)]; exact hm),
        le_trans hw₀_le hp.w_top_le,
        fun fr hfr => hp.prot_alive fr (List.mem_cons_of_mem _ hfr),
        fun fr hfr => hp.dead_factor fr (List.mem_cons_of_mem _ hfr),
        fun t it ct ft ht hHS e he => by
          have hb := hp.bind_nested t it ct ft ht hHS e he
          cases e with
          | key r _ _ _ => obtain ⟨B, hB, h1, h2⟩ := hb; exact ⟨B, by rw [(hM_bind r.nat).1]; exact hB, h1, h2⟩
          | «show» r _ => obtain ⟨B, hB, h1, h2⟩ := hb; exact ⟨B, by rw [(hM_bind r.nat).1]; exact hB, h1, h2⟩
          | claim r _ => obtain ⟨B, hB, h1, h2⟩ := hb; exact ⟨B, by rw [(hM_bind r.nat).2]; exact hB, h1, h2⟩
          | busy _ => trivial,
        fun s i hi hnr a haH hnd hle hacc => hp.slotInv s i hi hnr a haH hnd hle (hAcc_eq {a} _ hacc),
        fun u iu hu hnd huh hns K hK hacc =>
          hp.sealedAtomClaimInv u iu hu hnd huh
            (fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)) K hK (hAcc_eq K _ hacc),
        ⟨by rw [LawfulPartialMap.get?_insert, ite_eq_left rfl],
         fun k s a hm => by
           rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega),
             LawfulPartialMap.get?_delete, ite_eq_right (by omega)] at hm
           exact hp.mst.stored k s a hm,
         fun fr hfr => by
           have hne : 4 * (fk + 1) + 1 ≠ 4 * (fr.k + 1) + 1 := fun h => htail_ne fr hfr (by omega)
           rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega), LawfulPartialMap.get?_delete, ite_eq_right hne]
           exact hp.mst.frames_in fr (List.mem_cons_of_mem _ hfr),
         fun k d₀' H₀' O₀' U₀' w₀' d' H' U' w_e' O' H_hv hm => by
           rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega), LawfulPartialMap.get?_delete] at hm
           by_cases hk : 4 * (fk + 1) + 1 = 4 * (k + 1) + 1
           · rw [ite_eq_left hk] at hm; cases hm
           · rw [ite_eq_right hk] at hm
             rcases List.mem_cons.1 (hp.mst.frames_out k d₀' H₀' O₀' U₀' w₀' d' H' U' w_e' O' H_hv hm) with heq | htail
             · have hkeq : k = fk := congrArg FrameRec.k heq
               exact absurd (by omega) hk
             · exact htail,
         fun s hs => by obtain ⟨B, hB⟩ := hp.mst.slot_dom s hs; exact ⟨B, by rw [(hM_bind s.nat).1]; exact hB⟩,
         fun s hs => by rw [(hM_bind s.nat).1, (hM_bind s.nat).2]; exact hp.mst.slot_none s hs⟩,
        hStack',
        fun fr hfr => by
          obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hp.frames fr (List.mem_cons_of_mem _ hfr)
          exact ⟨f1,
            fun u p hup => by obtain ⟨B, hB, hsub⟩ := f2 u p hup; exact ⟨B, by rw [(hM_bind u.nat).2]; exact hB, hsub⟩,
            f3,
            fun s i hi hnr hnd a haH hah hle hk => f4 s i hi hnr hnd a haH hah hle (hKAcc_eq fr.O fr.w_e {a} _ hk),
            fun u iu hu hnd huh hns K hK hk => f5 u iu hu hnd huh
              (fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)) K hK (hKAcc_eq fr.O fr.w_e K _ hk),
            fun e ⟨K, hk⟩ => f6 e ⟨K, hKAcc_eq fr.O fr.w_e K e hk⟩⟩⟩
  · ihave HJ' := ((at₂ hStab w O_J).trans (hence_at_le hle)) $$ HJ_res
    iapply (Graded.sep_intro_at (P := P ls.st.w) (Q := J_rem ls.st.w) (f₁ := O_P) (f₂ := O_J) rfl hdOP_OJ) $$ [HP HJ']
    iframe

open Classical in
theorem tick_killX_ex_clLR (Rreq : IReq (ii interp)) (hExInterp : ExInterp interp)
    {w : World} {P : tProp GF C} {d_cur : Nat} {H_cur O_cur U_cur H : Finset Atom} {w_cur : World}
    (A A_new D_dead S_hid' : Finset Atom) (Zs : List (Slot × C × Finset (End C)))
    (hKill : ∀ z, Newly w (killT A w) z →
      z ∉ H ∧ (z ∈ A_new ∨ z ∈ D_dead) ∧ ¬ ProtF d_cur U_cur z ∧
      (z < d_cur → ∃ a ∈ H_cur, Newly w (killT A w) a ∧ w_cur.le z a))
    (hD : ∀ b, dead w b → b ∈ D_dead)
    (hSsub : S_hid' ⊆ H)
    (_hSmono : ∀ a ∈ H, a ∈ w.hid → a ∈ S_hid')
    (hSclosed : ∀ a ∈ H, a ∈ ((killT A w).setHid S_hid').hid → a ∈ S_hid')
    (hnoProt : ∀ a ∈ S_hid', ∀ x, ProtF d_cur U_cur x → x ∉ (killT A w).dead → ¬ (killT A w).le x a)
    (htop : ∀ a ∈ S_hid', ∀ z < d_cur, z ∈ U_cur → z ∉ (killT A w).dead → (killT A w).le z a →
      ∃ x ∈ H_cur, w_cur.le z x ∧ (killT A w).le x a) :
    ClLR interp w iprop(liftI (StackTopEx (GF := GF) (C := C) d_cur H_cur O_cur U_cur w_cur) ∗
      liftI (HiddenHalf (GF := GF) H) ∗
      liftI (LiveDebts (GF := GF) (killT A w) (H \ S_hid')) ∗
      ([∗list] b ∈ D_dead.toList, liftI (IslandsExTok.DeadEx b)) ∗
      ([∗list] a ∈ A_new.toList, liftI (IslandsExTok.ExAtom a)) ∗
      evFin Zs ∗
      only (fun v e => ReadyOnLiveX (finOf Zs) (dead v) (killT A v) (Newly v (killT A v)) e)
        (readyOrSealedAt (killT A) Zs S_hid' (tick (fun v => (killT A v).setHid S_hid') P))) ⊢
      |==> ClLR interp ((killT A w).setHid S_hid') iprop(
        liftI (StackTopEx (GF := GF) (C := C) d_cur H_cur (O_cur \ A_new) U_cur w_cur) ∗
        liftI (HiddenHalf (GF := GF) H) ∗
        ([∗list] b ∈ (D_dead ∪ A_new).toList, liftI (IslandsExTok.DeadEx b)) ∗ P) := by
  refine clLR_embed.1.trans ?_
  refine (sep_mono_right clLR_embed.1).trans ?_
  refine (sep_mono_right (sep_mono_right clLR_embed.1)).trans ?_
  refine (sep_mono_right (sep_mono_right (sep_mono_right
    ((clLR_mono (sep_mono_left liftI_bigSepLR.2)).trans clLR_embed.1)))).trans ?_
  refine (sep_mono_right (sep_mono_right (sep_mono_right (sep_mono_right
    ((clLR_mono (sep_mono_left liftI_bigSepLR.2)).trans clLR_embed.1))))).trans ?_
  refine (sep_mono_right (sep_mono_right (sep_mono_right (sep_mono_right (sep_mono_right
    ((clLR_mono (sep_mono_left evFin_evFinL.1)).trans clLR_embed.1)))))).trans ?_
  refine .trans ?_ (BIUpdate.mono
    ((sep_mono_right (sep_mono_right clLR_embed_list)).trans
      ((sep_mono_right clLR_embed.2).trans clLR_embed.2)))
  unfold ClLR
  iintro ⟨Htop, HH, #HLive, #HD_dead, HA_new, #HZs, %hs, %O_ext, HR, HreadyP⟩
  have h2 : (only (fun v e => ReadyOnLiveX (finOf Zs) (dead v) (killT A v) (Newly v (killT A v)) e)
      (readyOrSealedAt (killT A) Zs S_hid' (tick (fun v => (killT A v).setHid S_hid') P)) : tProp GF C) w O_ext ⊢
      iprop(⌜∀ e ∈ O_ext, ReadyOnLiveX (finOf Zs) (dead w) (killT A w) (Newly w (killT A w)) e⌝ ∧
        readyOrSealedAt (killT A) Zs S_hid' (tick (fun v => (killT A v).setHid S_hid') P) w O_ext) := .rfl
  icases h2 $$ HreadyP with ⟨%hK, HP_rs⟩
  unfold RegLR
  icases HR with ⟨%ls, %P_O, %H_m, %V_m, %Z_m, %J_m, %E_m, %hh, HHm, HVm, HZm, HJm, HEm, HGR, Hc, HX⟩
  obtain ⟨hw, hO, hdP, hL, hA, hI, hF, hE0, hE1⟩ := hh
  subst hw
  rw [regXSeat_XP, ep_eq_exState]
  unfold ExState
  icases HX with ⟨HX_seat, %M_ex, %H_reg, %R, %M_st, %d_top, %H_top, %O_top, %U_top, %w_top, %D_pers, %Fs,
    %hp, Hex, HH_reg, Hst, HHv, HOw, #HDp, #HR⟩
  have htop_un : StackTopEx (GF := GF) (C := C) d_cur H_cur O_cur U_cur w_cur ⊢
      ghost_map_elem (H := NMap) (RegExG.γ_st GF (C := C)) (DFrac.own 1) 1
        (ExEntry.top (C := C) d_cur H_cur O_cur U_cur w_cur) := .rfl
  icases htop_un $$ Htop with Htop
  icases (ghost_map_lookup (GF := GF) (V := ExEntry C) (H := NMap)) $$ Hst Htop with %htop_eq
  rw [hp.mst.top] at htop_eq
  have hteq : d_cur = d_top ∧ H_cur = H_top ∧ O_cur = O_top ∧ U_cur = U_top ∧ w_cur = w_top := by
    have h := Option.some.inj htop_eq; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hteq
  icases (ghost_var_agree (GF := GF) (RegExG.γ_H GF (C := C)) H_reg (DFrac.own (1 : Qp).half) H
    (DFrac.own (1 : Qp).half)) $$ HH_reg HH with %hHeq
  subst hHeq
  set stK : St World C := ls.st.kill A
  set vK : World := killT A ls.st.w
  have hstK_w : stK.w = vK := rfl
  icases extract_liveDebts $$ [Hst HLive] with ⟨%hDebts, Hst⟩
  · iframe Hst; iexact HLive
  icases (extract_readyOrSealed (GF := GF) (st := stK) (step := killT A)
      (P := tick (fun v => (killT A v).setHid S_hid') P) rfl) $$ [Hst HP_rs] with ⟨%hO_rs, Hst, HP⟩
  · iframe Hst HP_rs
  have hZs_ent : evFinL (GF := GF) (W := World) Zs ⊢
      [∗list] z ∈ Zs, Islands2.FinM (GF := GF) (W := World) z.1 z.2.1 z.2.2 := .rfl
  ihave #HZs' := hZs_ent $$ HZs
  icases (fin_lookup_list_ex (J := J_m) (Zs := Zs)) $$ HJm HZs' with ⟨%hZs_in, HJm⟩
  icases (readySetInv_lookup (st := ls.st) (R := R) (J := J_m)) $$ [HJm HR] with ⟨%hReadyR, HJm⟩
  · iframe HJm HR
  imod (Islands2.fin_all (GF := GF) (W := World) (J := J_m)) $$ HJm with ⟨%J2, %Zs_all, %hJ2, HJm, #HL_all⟩
  obtain ⟨hJ2_eq, hZs_all⟩ := hJ2
  have hLg_all : ∀ t c, ls.nv.Lg t c → finOf Zs_all t c := fun t c ⟨f, hf⟩ =>
    ⟨f, (hZs_all _).2 (hF ▸ hf)⟩
  have hnoOut : ∀ s i, ls.st.get s = some i → i.stage.isOut = false := by
    intro s i his
    cases hout : i.stage.isOut
    · rfl
    · have hbusy : End.busy s ∈ ls.st.O := (hL.inv.part.busy_out s).1.2 ⟨i, his, hout⟩
      rw [hO] at hbusy
      rcases Finset.mem_union.1 hbusy with h1 | h2
      · exact absurd rfl ((hO_rs _ h1).1 s)
      · rw [hp.po_eq] at h2
        obtain ⟨fr, hfr, hmem⟩ := mem_framesO.1 h2
        exact absurd rfl ((hp.frames fr hfr).1 _ hmem s)
  -- Extract pure `NoStoredEx` at `vK = killT A ls.st.w` without consuming `Hc` or `HA_new`
  let NoStoredEx : Prop := ∀ t it c f b, ls.st.get t = some it → Islands2.Seat.HS it c f →
    dead vK b → ¬ ExCodes.exIn (W := World) c b
  have hNoStoredEx_ent : iprop(Islands2.contents (ii interp) ls.st.w ls.st ∗
      ([∗list] a ∈ A_new.toList, IslandsExTok.ExAtom (GF := GF) a) ∗
      ([∗list] b ∈ D_dead.toList, IslandsExTok.DeadEx (GF := GF) b)) ⊢ ⌜NoStoredEx⌝ := by
    by_cases hφ : NoStoredEx
    · exact pure_intro hφ
    · dsimp only [NoStoredEx] at hφ
      push Not at hφ
      obtain ⟨t, it, c, f, b, ht, hHS, hdb, hex_cb⟩ := hφ
      have hst_t : it.stage = .stored c f := by
        rcases hHS with hst | hread
        · exact hst
        · have ho := hnoOut t it ht; simp [hread, Stage.isOut] at ho
      have hmem : t ∈ ls.st.tab.map (·.1) := lookup_ne_none_mem (by change ls.st.get t ≠ none; rw [ht]; nofun)
      iintro ⟨Hc, HA, #HD⟩
      have hsp : Islands2.contents (ii interp) ls.st.w ls.st ⊢
          Islands2.cont (ii interp) ls.st.w (ls.st.get t) ∗ True :=
        (Islands2.star_split hmem hL.inv.part.nodup).1.trans (sep_mono_right true_intro)
      icases hsp $$ Hc with ⟨Hct, -⟩
      have hcont_eq : Islands2.cont (ii interp) ls.st.w (ls.st.get t) = interp c ls.st.w f := by
        simp [Islands2.cont, ht, hst_t, ii]
      have hEx_ent : Islands2.cont (ii interp) ls.st.w (ls.st.get t) ⊢
          IslandsExTok.ExAtom (GF := GF) b ∗ True := by
        rw [hcont_eq]
        exact (hExInterp c b hex_cb ls.st.w f).trans (embed_sep_at.1.trans (sep_mono_right true_intro))
      icases hEx_ent $$ Hct with ⟨Hb1, -⟩
      by_cases hdw : dead ls.st.w b
      · ihave #HDb := (Islands2.bigSepL_persistent_of_mem (Finset.mem_toList.2 (hD b hdw))) $$ HD
        icases (IslandsExTok.deadEx_exAtom_excl (GF := GF) b) $$ [HDb Hb1] with %hbot
        · iframe HDb Hb1
        exact False.elim hbot
      · rcases (hKill b ⟨hdb, hdw⟩).2.1 with hbA | hbD
        · icases (bigSepL_mem_extract (Finset.mem_toList.2 hbA)) $$ HA with ⟨Hb2, -⟩
          icases (IslandsExTok.exAtom_excl (GF := GF) b) $$ [Hb1 Hb2] with %hbot
          · iframe Hb1 Hb2
          exact False.elim hbot
        · ihave #HDb := (Islands2.bigSepL_persistent_of_mem (Finset.mem_toList.2 hbD)) $$ HD
          icases (IslandsExTok.deadEx_exAtom_excl (GF := GF) b) $$ [HDb Hb1] with %hbot
          · iframe HDb Hb1
          exact False.elim hbot
  icases (and_intro hNoStoredEx_ent .rfl) $$ [Hc HA_new] with ⟨%hNoStoredEx, Hc, HA_new, -⟩
  · iframe Hc HA_new; iexact HD_dead
  -- Step 1: prove `LInvV (ls.withSt stK)` via `theorem_N_kill_weak` + `key_in_P_O_or_ready_live` + `StackOk.factor_newly`!
  have hwK : IWorld.le ls.st.w vK := IWorld.le_kill _ _
  have hbusy : ∀ s, End.busy s ∈ ls.st.O → ¬ Newly ls.st.w vK s.atom := by
    intro s hs_b
    rw [hO] at hs_b
    rcases Finset.mem_union.1 hs_b with h1 | h2
    · exact absurd rfl ((hO_rs _ h1).1 s)
    · rw [hp.po_eq] at h2
      obtain ⟨fr, hfr, hmem⟩ := mem_framesO.1 h2
      exact absurd rfl ((hp.frames fr hfr).1 _ hmem s)
  have hK' : ∀ e ∈ ls.st.O \ P_O, ReadyOnLiveX ls.Lg (dead ls.st.w) vK (Newly ls.st.w vK) e := by
    intro e he
    have ⟨h1, h2⟩ := Finset.mem_sdiff.1 he
    rw [hO] at h1
    have heO : e ∈ O_ext := (Finset.mem_union.1 h1).resolve_right h2
    exact (hK e heO).mono (fun t c h => by obtain ⟨f, hf⟩ := hZs_in t c h; exact ⟨f, hF.symm ▸ hf⟩)
      (fun _ h => h)
  have hnoProt_kill : ∀ x, ProtF d_cur U_cur x → ¬ Newly ls.st.w vK x :=
    fun x hpx hNx => (hKill x hNx).2.2.1 hpx
  have hL_K : LInvV (ls.withSt stK) :=
    theorem_N_kill_weak hL hbusy fun s i hi hg hop hkd hN => by
      have hloc := hL.inv.part.key_here s i hi hkd hop
      have hK_po : ∀ e ∈ ls.nv.st.O \ framesO Fs, ReadyOnLiveX ls.nv.Lg (dead ls.nv.st.w)
          (IWorld.kill ls.nv.st.w A.toList) (Newly ls.nv.st.w (IWorld.kill ls.nv.st.w A.toList)) e :=
        hp.po_eq ▸ hK'
      rcases key_in_P_O_or_ready_live hL.base.inv hL.base.exactAll hNoStoredEx hK_po s i hi hloc with
        hred | ⟨fr, hfr, hkin⟩
      · refine ⟨fun hked => ?_, fun hkown => ?_⟩
        · unfold Isl.keyEnd at hred; rw [hked] at hred
          obtain ⟨R₀, hR₀, -, hle⟩ := hred
          exact ⟨R₀, hR₀, hle hN⟩
        · unfold Isl.keyEnd at hred; rw [hkown] at hred
          obtain ⟨R₀, hR₀, -, hown⟩ := hred
          exact ⟨R₀, hR₀, hown hN⟩
      · have solve_of_nr : needReadyB i = true →
            (i.kind = .key .edit → Islands2.Sat ls.Lg (dead ls.st.w) vK i.code i.prom) ∧
            (i.kind = .key .own → ∃ R₀, Codes.unf (W := World) ls.Lg (dead ls.st.w) i.code R₀ ∧
              Codes.le vK R₀ i.prom ∧ ∀ v', IWorld.le vK v' → Codes.settles v' R₀) := fun hnr => by
          obtain ⟨hlt, hrest⟩ := (hp.frames fr hfr).2.2.1 s i hi hnr hkin
          obtain ⟨a, haH, haN, hle_sa⟩ :=
            hp.stack.factor_newly hp.w_top_le hwK hnoProt_kill hN (fun h => (hKill s.atom hN).2.2.2 h) fr hfr hlt
          rcases hrest hN.2 a haH hle_sa with
            hR | ⟨b, hbHv, hba⟩ | ⟨t, it, c, f, b, _, _, ht, hHS, hdb, hex⟩ | ⟨x, hpx, hxnd, hxa⟩
          · obtain ⟨w₀, R₀, hw₀, hunf, hed, hown⟩ := hReadyR s a hR i hi hnr
            have hunf' : Codes.unf (W := World) ls.Lg (dead ls.st.w) i.code R₀ :=
              Laws.unf_mono (fun t c ⟨f, hf⟩ => ⟨f, hF.symm ▸ hf⟩) (fun _ h => IWorld.dead_mono hw₀ h) hunf
            have hw₀_le : killT {a} w₀ ≤ vK := killT_le_of_dead (le_trans hw₀ hwK) haN.1
            exact ⟨fun hked => ⟨R₀, hunf', Laws.le_mono hw₀_le (hed hked)⟩,
              fun hkown => ⟨R₀, hunf', Laws.le_mono hw₀_le (hown hkown).1,
                fun v' hv' => (hown hkown).2 v' (le_trans hw₀_le hv')⟩⟩
          · have hbH : b ∈ H_reg := hp.halves_sub fr hfr hbHv
            have hbd : b ∈ vK.dead := vK.dead_down (hwK.1 _ _ hba) haN.1
            exact False.elim ((hKill b ⟨hbd, hp.h_alive b hbH⟩).1 hbH)
          · have hdb_vK : dead vK b := IWorld.dead_mono (killT_le_of_dead hwK haN.1) hdb
            exact False.elim (hNoStoredEx t it c f b ht hHS hdb_vK hex)
          · have hxnd_w : x ∉ ls.st.w.dead := hp.prot_alive fr hfr x hpx hxnd
            have hxd_vK : x ∈ vK.dead :=
              vK.dead_down ((le_trans (le_trans (hp.stack.le_top fr hfr).2.1 hp.w_top_le) hwK).1 _ _ hxa) haN.1
            have hpx_top : ProtF d_cur U_cur x := (hp.stack.le_top fr hfr).2.2 x hpx
            exact False.elim (hnoProt_kill x hpx_top ⟨hxd_vK, hxnd_w⟩)
        exact ⟨fun hked => (solve_of_nr (needReadyB_iff.2 ⟨hg, hop, hkd, .inl hked⟩)).1 hked,
          fun hkown => (solve_of_nr (needReadyB_iff.2 ⟨hg, hop, hkd, .inr hkown⟩)).2 hkown⟩
  -- Step 2: establish `prot_alive` and `dead_factor` at `stK` (so `cache_and_claim_setHid` applies!)
  have hpa_K : ∀ fr ∈ Fs, ∀ x, ProtF fr.d fr.U x → x ∉ fr.w_e.dead → x ∉ vK.dead := fun fr hfr x hpx hxnd hxd =>
    hnoProt_kill x ((hp.stack.le_top fr hfr).2.2 x hpx) ⟨hxd, hp.prot_alive fr hfr x hpx hxnd⟩
  have hdf_K : ∀ fr ∈ Fs, ∀ z < fr.d, z ∉ fr.w_e.dead → z ∈ vK.dead →
      ∃ a₁ ∈ fr.H, a₁ ∈ fr.w_e.hid ∧ a₁ ∈ vK.dead ∧ fr.w_e.le z a₁ := by
    intro fr hfr z hz hnd_fr hzd
    by_cases hzd0 : z ∈ ls.st.w.dead
    · obtain ⟨a₁, ha₁H, ha₁h, ha₁d, hle⟩ := hp.dead_factor fr hfr z hz hnd_fr hzd0
      exact ⟨a₁, ha₁H, ha₁h, hwK.2 ha₁d, hle⟩
    · have hNz : Newly ls.st.w vK z := ⟨hzd, hzd0⟩
      obtain ⟨a₁, ha₁H, ha₁N, hle⟩ :=
        hp.stack.factor_newly hp.w_top_le hwK hnoProt_kill hNz (fun h => (hKill z hNz).2.2.2 h) fr hfr hz
      have ha₁h : a₁ ∈ fr.w_e.hid := by
        by_contra hnh
        have hunhid_fr : ∀ a ∈ fr.H, a ∉ fr.w_e.hid →
            ∃ x, ProtF fr.d fr.U x ∧ x ∉ fr.w_e.dead ∧ fr.w_e.le x a := by
          have go : ∀ {d_t} {H_t U_t : Finset Atom} {w_t : World} {Gs : List (FrameRec C)},
              StackOk d_t H_t U_t w_t Gs → ∀ g ∈ Gs, ∀ a ∈ g.H, a ∉ g.w_e.hid →
                ∃ x, ProtF g.d g.U x ∧ x ∉ g.w_e.dead ∧ g.w_e.le x a := by
            intro d_t H_t U_t w_t Gs hS g hg
            induction Gs generalizing d_t H_t U_t w_t with
            | nil => cases hg
            | cons g₀ Gs' ih =>
              obtain ⟨_, _, _, _, _, _, _, _, hu₀, _, _, hrest⟩ := hS
              rcases List.mem_cons.1 hg with rfl | hg'
              · exact hu₀
              · exact ih hrest hg'
          exact go hp.stack fr hfr
        obtain ⟨x, hpx, hxnd, hxa⟩ := hunhid_fr a₁ ha₁H hnh
        have hxd : x ∈ vK.dead :=
          vK.dead_down ((le_trans (le_trans (hp.stack.le_top fr hfr).2.1 hp.w_top_le) hwK).1 _ _ hxa) ha₁N.1
        exact hpa_K fr hfr x hpx hxnd hxd
      exact ⟨a₁, ha₁H, ha₁h, ha₁N.1, hle⟩
  have hReadyR_K : ∀ s a, (s, a) ∈ R → ∀ i, stK.get s = some i → needReadyB i = true →
      ∃ w₀ R₀, IWorld.le w₀ vK ∧
        Codes.unf (W := World) (fun t c => ∃ f, (t, c, f) ∈ Islands2.IssF J_m) (dead w₀) i.code R₀ ∧
        (i.kind = .key .edit → Codes.le (killT {a} w₀) R₀ i.prom) ∧
        (i.kind = .key .own → Codes.le (killT {a} w₀) R₀ i.prom ∧
          ∀ v', IWorld.le (killT {a} w₀) v' → Codes.settles v' R₀) := by
    intro s a hsa i hi hnr
    obtain ⟨w₀, R₀, hw₀, hunf, hed, hown⟩ := hReadyR s a hsa i hi hnr
    exact ⟨w₀, R₀, le_trans hw₀ hwK, hunf, hed, hown⟩
  have hO_spec_K : ∀ e ∈ O_ext, ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S_hid', K = {a}) →
      ¬ SealedEnd stK M_st K e →
        ReadyLiveX (ls.withSt stK).nv.Lg (dead stK.w) (killT K stK.w) (Newly stK.w (killT K stK.w)) e :=
    fun e he K hK hns => ((hO_rs e he).2 K hK hns).mono
      (fun t c h => by obtain ⟨f, hf⟩ := hZs_in t c h; exact ⟨f, hF.symm ▸ hf⟩) (fun _ h => h)
  -- Step 3: cache newly-ready `(s, a)` for `a ∈ S_hid'` and prove `sealedAtomClaimInv` at `w' := vK.setHid S_hid'`!
  obtain ⟨R_add, hR_dom, hAdd_ready, hSlot_add, hClaim_add⟩ :=
    cache_and_claim_setHid (GF := GF) (ls := ls.withSt stK) hL_K (hp.po_eq ▸ hO) hF hLg_all hp.bind_nested hp.stack
      (le_trans hp.w_top_le hwK) hpa_K hdf_K (fun fr hfr => frameOk_world hwK (hp.frames fr hfr))
      hReadyR_K hnoProt htop hO_spec_K
  ihave #HR_add := hAdd_ready $$ HL_all
  have hRS_K_eq : ReadySetInv (GF := GF) (ls.withSt stK).st R_add ⊢
      ReadySetInv (GF := GF) { ls.st with w := vK } R_add := .rfl
  ihave #HR_add' := hRS_K_eq $$ HR_add
  ihave #HR_K := readySetInv_world hwK $$ HR
  ihave #HR' := readySetInv_union (R₁ := R) (R₂ := R_add) $$ [HR_K HR_add']
  · isplitl
    · iexact HR_K
    · iexact HR_add'
  set w' : World := vK.setHid S_hid'
  have hvK_w' : IWorld.le vK w' := vK.le_setHid S_hid'
  have hw_w' : IWorld.le ls.st.w w' := le_trans hwK hvK_w'
  set st' : St World C := { ls.st with w := w' }
  imod (seatX_world (v := w')) $$ HX_seat with HX_seat
  imod (exAtom_to_dead_list A_new.toList M_ex) $$ [Hex HA_new] with ⟨%M_ex', %hdom_ex', Hex, #HD_new⟩
  · iframe Hex HA_new
  ihave HD_union := (deadEx_union_list (D₁ := D_dead) (D₂ := A_new) (D_dead ∪ A_new).toList
    fun b hb => Finset.mem_union.1 (Finset.mem_toList.1 hb)) $$ [HD_dead HD_new]
  · iframe HD_dead HD_new
  have hdp_un : DeadExs (GF := GF) (C := C) D_pers ⊢
      [∗list] b ∈ D_pers.toList, IslandsExTok.DeadEx (GF := GF) b := .rfl
  ihave #HDp0 := hdp_un $$ HDp
  ihave HDp'_l := (deadEx_union_list (D₁ := D_pers) (D₂ := A_new) (D_pers ∪ A_new).toList
    fun b hb => Finset.mem_union.1 (Finset.mem_toList.1 hb)) $$ [HDp0 HD_new]
  · iframe HDp0 HD_new
  have hdp_re : ([∗list] b ∈ (D_pers ∪ A_new).toList, IslandsExTok.DeadEx (GF := GF) b) ⊢
      DeadExs (GF := GF) (C := C) (D_pers ∪ A_new) := .rfl
  ihave HDp' := hdp_re $$ HDp'_l
  imod (ghost_map_update (GF := GF) (K := Nat) (V := ExEntry C) (H := NMap)
    (ExEntry.top (C := C) d_cur H_cur (O_cur \ A_new) U_cur w_cur)) $$ Hst Htop with ⟨Hst, Htop⟩
  set M_st' := insert M_st 1 (ExEntry.top (C := C) d_cur H_cur (O_cur \ A_new) U_cur w_cur)
  have hM_bind : ∀ t, get? M_st' (4 * t + 2) = get? M_st (4 * t + 2) ∧
      get? M_st' (4 * t + 3) = get? M_st (4 * t + 3) := fun t =>
    ⟨by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)],
     by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]⟩
  have hAcc_eq : ∀ K e, AccEnd st' M_st' K e → AccEnd stK M_st K e := by
    intro K e h; induction h with
    | top hm hns => exact .top hm fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_key hu he _ hns ih => exact .via_key hu he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_claim hu hk hd he _ hns ih => exact .via_claim hu hk hd he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
  have hKAcc_eq : ∀ O_k w_k K e, KAccFrom O_k w_k st' M_st' K e → KAccFrom O_k w_k st' M_st K e := by
    intro O_k w_k K e h; induction h with
    | top hm hns => exact .top hm fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_key hu he _ hns ih => exact .via_key hu he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
    | via_claim_old hu hk hd he _ hns ih => exact .via_claim_old hu hk hd he ih fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
  have hc := Islands2.contents_mono (interp := ii interp) (w := ls.st.w) (v := w') (st := ls.st) (st' := st') rfl
    fun _ _ _ _ _ _ => Rreq.mono hw_w'
  ihave Hc := hc $$ Hc
  have hc2 : Islands2.contents (ii interp) w' st' ⊢ Islands2.contents (ii interp) w' (ls.withSt st').st := .rfl
  icases hc2 $$ Hc with Hc
  have hG : GateLR (GF := GF) ls ⊢ GateLR (ls.withSt st') := .rfl
  icases hG $$ HGR with HGR
  have hL' : LInvV (ls.withSt st') := lInvV_setHid hL_K S_hid'
  have hP_un : tick (fun v => (killT A v).setHid S_hid') P ls.st.w O_ext ⊢ P w' O_ext := .rfl
  icases hP_un $$ HP with HP
  imodintro
  unfold StackTopEx
  iframe Htop HH HD_union
  isplitl []
  · ipureintro; exact supp_kill A hs
  iexists O_ext
  iframe HP
  iexists ls.withSt st', P_O, H_m, V_m, Z_m, J2, E_m
  iframe HHm HVm HZm HJm HEm HGR Hc
  isplitl []
  · ipureintro
    refine ⟨rfl, hO, hdP, hL', ⟨fun s r p hp_h => ?_, hA.view⟩, hI, by rw [hJ2_eq]; exact hF, hE0, hE1⟩
    obtain ⟨i, hi, h1, h2, h4⟩ := hA.hole s r p hp_h
    exact ⟨i, hi, h1, h2, h4.imp_right fun ⟨a, k, b⟩ => ⟨a, k, IWorld.le_trans b hw_w'⟩⟩
  · have hstW : ({ ls.st with w := w' } : St World C) = (ls.withSt st').st := rfl
    rw [regXSeat_XP, ep_eq_exState, ← hstW]
    iframe HX_seat
    unfold ExState
    iexists M_ex', H_reg, R ∪ R_add, M_st', d_cur, H_cur, O_cur \ A_new, U_cur, w_cur, D_pers ∪ A_new, Fs
    iframe Hex HH_reg Hst HHv HOw HDp'
    isplitl []
    · ipureintro
      refine ⟨hp.po_eq,
        fun p hp' => (Finset.mem_union.1 hp').elim (hp.r_dom p) (hR_dom p),
        fun s i his hop _ _ => by have := hnoOut s i his; simp [hop, Stage.isOut] at this,
        fun s i his hop _ _ => by have := hnoOut s i his; simp [hop, Stage.isOut] at this,
        hp.halves_sub,
        fun x hx => by
          rcases hdom_ex' x hx with hx0 | hxA
          · rcases hp.dom_ex x hx0 with h1 | h2 | h3 | h4
            · exact .inl h1
            · by_cases hxA' : x ∈ A_new
              · exact .inr (.inr (.inr (Finset.mem_union_right _ hxA')))
              · exact .inr (.inl (Finset.mem_sdiff.2 ⟨h2, hxA'⟩))
            · exact .inr (.inr (.inl h3))
            · exact .inr (.inr (.inr (Finset.mem_union_left _ h4)))
          · exact .inr (.inr (.inr (Finset.mem_union_right _ (Finset.mem_toList.1 hxA)))),
        fun a haH had => (hKill a ⟨had, hp.h_alive a haH⟩).1 haH,
        fun x hx => by
          obtain ⟨a, haS, hxa⟩ := (World.mem_setHid vK).1 hx
          exact ⟨a, hSsub haS, hxa⟩,
        fun a haH hall => by
          by_cases haS : a ∈ S_hid'
          · exact (World.mem_setHid vK).2 ⟨a, haS, vK.le_refl a⟩
          · obtain ⟨s_b, hnd_b, k, hk⟩ := hDebts a (Finset.mem_sdiff.2 ⟨haH, haS⟩)
            exact absurd (hall k s_b (by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hk)) hnd_b,
        le_trans hp.w_top_le hw_w',
        hpa_K, hdf_K,
        fun t it ct ft ht hHS e he => by
          have hb := hp.bind_nested t it ct ft ht hHS e he
          cases e with
          | key r _ _ _ => obtain ⟨B, hB, h1, h2⟩ := hb; exact ⟨B, by rw [(hM_bind r.nat).1]; exact hB, h1, h2⟩
          | «show» r _ => obtain ⟨B, hB, h1, h2⟩ := hb; exact ⟨B, by rw [(hM_bind r.nat).1]; exact hB, h1, h2⟩
          | claim r _ => obtain ⟨B, hB, h1, h2⟩ := hb; exact ⟨B, by rw [(hM_bind r.nat).2]; exact hB, h1, h2⟩
          | busy _ => trivial,
        fun s i his hnr a haH hnd hle hacc => by
          by_cases hah : a ∈ w'.hid
          · exact .inl (Finset.mem_union_right _
              (hSlot_add s i his hnr a (hSclosed a haH hah) hnd hle (hAcc_eq {a} _ hacc)))
          · exact .inr hah,
        fun u iu hu hnd huh hns K hK hacc => by
          have hKS : K = ∅ ∨ ∃ a ∈ S_hid', K = {a} :=
            hK.imp id fun ⟨a, haH, hah, heq⟩ => ⟨a, hSclosed a haH hah, heq⟩
          have hns0 : ¬ SealedEnd stK M_st {u.atom} (.claim u iu.prom) :=
            fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs)
          exact ExLaws.settlesLive_mono_dead (killT_mono hvK_w') (fun _ h => h)
            (hClaim_add u iu hu hnd huh hns0 K hKS (hAcc_eq K _ hacc)),
        ⟨by rw [LawfulPartialMap.get?_insert, ite_eq_left rfl],
         fun k s x hm => by
           rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)] at hm
           obtain ⟨i, hi, hk, hkd, hdisj⟩ := hp.mst.stored k s x hm
           exact ⟨i, hi, hk, hkd, hdisj.imp_left (IWorld.dead_mono hw_w')⟩,
         fun fr hfr => by rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)]; exact hp.mst.frames_in fr hfr,
         fun k d₀ H₀ O₀ U₀ w₀ d' H' U' w_e' O' H_hv hm => by
           rw [LawfulPartialMap.get?_insert, ite_eq_right (by omega)] at hm
           exact hp.mst.frames_out k d₀ H₀ O₀ U₀ w₀ d' H' U' w_e' O' H_hv hm,
         fun s hs => by obtain ⟨B, hB⟩ := hp.mst.slot_dom s hs; exact ⟨B, by rw [(hM_bind s.nat).1]; exact hB⟩,
         fun s hs => by rw [(hM_bind s.nat).1, (hM_bind s.nat).2]; exact hp.mst.slot_none s hs⟩,
        hp.stack,
        fun fr hfr => by
          obtain ⟨f1, f2, f3, f4, f5, f6⟩ := frameOk_world hw_w' (hp.frames fr hfr)
          exact ⟨f1,
            fun u p hup => by obtain ⟨B, hB, hsub⟩ := f2 u p hup; exact ⟨B, by rw [(hM_bind u.nat).2]; exact hB, hsub⟩,
            fun s i hi hnr hki => by
              obtain ⟨hlt, hrest⟩ := f3 s i hi hnr hki
              exact ⟨hlt, fun hnd a haH hle => (hrest hnd a haH hle).imp_left (Finset.mem_union_left _)⟩,
            fun s i hi hnr hnd a haH hah hle hk =>
              Finset.mem_union_left _ (f4 s i hi hnr hnd a haH hah hle (hKAcc_eq fr.O fr.w_e {a} _ hk)),
            fun u iu hu hnd huh hns K hK hk =>
              f5 u iu hu hnd huh (fun hs => hns ((sealedEnd_congr (fun _ => Iff.rfl) (hM_bind _)).2 hs))
                K hK (hKAcc_eq fr.O fr.w_e K _ hk),
            fun e ⟨K, hk⟩ => f6 e ⟨K, hKAcc_eq fr.O fr.w_e K e hk⟩⟩⟩
    · have hRW : ReadySetInv (GF := GF) { ls.st with w := vK } (R ∪ R_add) ⊢
          ReadySetInv (GF := GF) { ls.st with w := w' } (R ∪ R_add) :=
        readySetInv_world (st := { ls.st with w := vK }) hvK_w'
      iapply hRW $$ HR'

/-! ## Enclosed dead-end normalization (`normY_ex`, `normSY_ex`) -/

private theorem gol_take_rebind {t : Slot} {q : C} {P_O : Finset (End C)} {ls : LSt World C}
    {i : Isl C} {P : Islands2.Port C} {c₀ : C} {f : Finset (End C)} {B : Finset Atom}
    {mb : End C → Finset Atom}
    (hP : P = .claim ∨ P = .shown) (hL : LInvV ls) (hpre : ls.st.TakePre t i P c₀ f)
    (hq : SeatCodes.seat q = SeatCodes.seat i.prom ∨ SeatCodes.seat q = SeatCodes.seat i.code)
    (hPO : P_O ⊆ ls.st.O) :
    Islands2.RegX.XP (GF := GF) P_O ls.st ∗
      (if P = .claim then IslandsExTok.ClaimBind (GF := GF) t B else IslandsExTok.SlotBind (GF := GF) t B) ∗
      EndBinds (GF := GF) f mb ⊢
    |==> (Islands2.RegX.XP (GF := GF) P_O (ls.st.take t i P c₀ f) ∗
      Islands2.Lodger.GOL (GF := GF) (W := World) t q c₀ f ∗
      EndBinds (GF := GF) f (fun e => B ∪ mb e)) := by
  unfold Islands2.Lodger.GOL
  rw [regXSeat_XP, regXSeat_XP, ep_eq_exState, ep_eq_exState]
  iintro ⟨⟨HX, HE⟩, Htok, Hbinds⟩
  imod (Islands2.Lodger.lvl_of_getL hpre.2.1) $$ HX with ⟨HX, %lp, #Hl⟩
  imod (Islands2.Lodger.seat_take_oblL (x := SeatCodes.seat q) lp.1 hL hpre hq) $$ [HX] with ⟨HX, HS⟩
  · iframe HX; iexact Hl
  have h1 : ExState (GF := GF) P_O ls.nv.st = ExState (GF := GF) P_O ls.st :=
    (regXExtraEx (GF := GF) (C := C)).ep_views P_O ls.st []
  have h2 : ExState (GF := GF) P_O (ls.nv.st.take t i P c₀ f) =
      ExState (GF := GF) P_O (ls.st.take t i P c₀ f) :=
    (regXExtraEx (GF := GF) (C := C)).ep_views P_O (ls.st.take t i P c₀ f) []
  rw [← h1]
  imod (Islands2.ep_take_rebind hP ⟨hL.inv, hL.base.exactAll⟩ hpre hPO) $$ [HE Htok Hbinds] with ⟨HE, Hbinds'⟩
  · iframe HE Htok Hbinds
  rw [h2]
  imodintro
  iframe HX HE Hbinds'
  iexists lp
  iframe HS
  iexact Hl

private theorem pull_regLRN_rebind {interpAt : Finset Atom → C → tProp GF C}
    (hRb : Rebindable interp interpAt) {w : World} {o : Finset (End C)} {n : Nat}
    {B : Finset Atom} {s : Slot} {p : C} (hdd : dead w s.atom)
    (hd : Disjoint o {End.claim s p}) :
    Islands2.Lodger.RegLRN (ii interp) w (o ∪ {End.claim s p}) n ∗ IslandsExTok.ClaimBind (GF := GF) s B ⊢
      |==> ∃ (c₀ : C) (f : Finset (End C)) (m : Nat),
        ⌜Disjoint o f ∧ m < n⌝ ∗
        Islands2.Lodger.RegLRN (ii interp) w (o ∪ f) m ∗
        (interpAt B c₀ w f ∗ Islands2.Lodger.GOL (GF := GF) (W := World) s p c₀ f ∗
          Islands2.SatCert (GF := GF) w p c₀ ∗ Islands2.FinM (GF := GF) (W := World) s c₀ f) := by
  iintro ⟨HR, Htok⟩
  imod (Islands2.Lodger.issue_regLRN (O := o ∪ {End.claim s p}) (q := p) hdd (.inl rfl) (by simp)) $$
    HR with ⟨%k₁, %g₁, %-, HR, #Hf⟩
  have hstep : Islands2.Lodger.RegLRN (ii interp) w (o ∪ {End.claim s p}) n ∗
      (Islands2.Lodger.FinO (GF := GF) (W := World) s (some (k₁, g₁)) ∗ IslandsExTok.ClaimBind (GF := GF) s B) ⊢
      |==> ∃ (O' : Finset (End C)) (m : Nat), Islands2.Lodger.RegLRN (ii interp) w O' m ∗
        ∃ (c₀ : C) (f : Finset (End C)),
          ⌜O' = o ∪ f ∧ Disjoint o f ∧ m < n ∧ (k₁, g₁) = (c₀, f)⌝ ∗
          (interpAt B c₀ w f ∗ Islands2.Lodger.GOL (GF := GF) (W := World) s p c₀ f ∗
            Islands2.SatCert (GF := GF) w p c₀) := by
    refine Islands2.Lodger.regLRN_step ?_
    intro P_O ls H V J hw hO hdP hL hA hF hn
    subst hw hn
    iintro HH HV HJ Hc HX ⟨HK, Htok⟩
    icases Islands2.Lodger.finO_lookup $$ [HJ HK] with ⟨%hm, HJ⟩
    · iframe
    have hI0 := hL.inv
    have hP := hI0.part
    have hcO : End.claim s p ∈ ls.st.O := by rw [hO]; simp
    have hko : End.claim s p ∉ o := Finset.disjoint_singleton_right.1 hd
    have hdoP : Disjoint o P_O := (Finset.disjoint_union_left.1 hdP).1
    have hkcP : End.claim s p ∉ P_O := Finset.disjoint_singleton_left.1 (Finset.disjoint_union_left.1 hdP).2
    obtain ⟨i, hi0, hip, hig, hik⟩ := hP.claim_agree s p (.inl hcO)
    have hi : ls.st.get s = some i := hi0
    obtain ⟨c₀, f, hst⟩ : ∃ c₀ f, i.stage = .stored c₀ f := by
      rcases hs : i.stage with ⟨c₀, f⟩ | _ | ⟨c₀, f⟩ | _
      · exact ⟨c₀, f, rfl⟩
      · exact absurd hdd (hP.out_alive s i hi0 hs)
      · rcases Islands2.reading_entry hI0 hi0 hs with ⟨h, -⟩ | ⟨-, hd⟩ | ⟨⟨x, hx⟩, -⟩
        · exact absurd h hik
        · exact absurd hdd (hd.resolve_right hik)
        · rw [hip] at hx; exact absurd hcO (hP.disjO _ x hx)
      · exact absurd hs hig
    have hK : (k₁, g₁) = (c₀, f) := by
      obtain ⟨j, hj, hg | ⟨-, hc⟩⟩ := hL.base.log.2 s k₁ g₁ (show (s, k₁, g₁) ∈ ls.F by rw [hF]; exact hm _ rfl) <;>
        change ls.st.get s = some j at hj <;> rw [hi] at hj <;> cases hj
      · rw [hst] at hg; cases hg
      · obtain ⟨h₁, h₂⟩ := Islands2.Seat.HS.unique (.inl hst) hc; exact Prod.ext h₁ h₂
    obtain ⟨R, hR, hle⟩ := deadSat hL.base.inv hL.base.exactAll hi (.inl hst) hdd hik
    obtain ⟨Ds, hDs, hR'⟩ := Laws.unf_fin hR
    have hpre : ls.st.TakePre s i .claim c₀ f :=
      ⟨hdd, hi, hst, hik, show Islands2.Port.toks s i .claim ⊆ ls.st.O by simp [Islands2.Port.toks, hip, hcO]⟩
    have hins : ∀ e ∈ f, ls.nv.st.InFp e s := fun e hef => ⟨i, hi0, by simp [Isl.fp, Stage.fp, hst, hef]⟩
    have hog : Disjoint o f :=
      Finset.disjoint_left.2 fun e heo hef => hP.disjO e s (hins e hef) (by show e ∈ ls.st.O; rw [hO]; simp [heo])
    have hdfP : Disjoint f P_O :=
      Finset.disjoint_left.2 fun e hef heP => hP.disjO e s (hins e hef) (by show e ∈ ls.st.O; rw [hO]; simp [heP])
    have hdP' : Disjoint (o ∪ f) P_O := Finset.disjoint_union_left.2 ⟨hdoP, hdfP⟩
    have hO' : (ls.st.take s i .claim c₀ f).O = (o ∪ f) ∪ P_O := by
      show ls.st.O \ Islands2.Port.toks s i .claim ∪ Islands2.Port.release f .claim ∪
        (if Islands2.Port.keeps (C := C) .claim then {.busy s} else ∅) = _
      simp only [Islands2.Port.toks, Islands2.Port.release, Islands2.Port.keeps, hip, hO, Bool.false_eq_true, ite_false,
        Finset.union_empty]
      ext e
      have h1 : e ∈ o → e ≠ End.claim s p := fun h e' => hko (e' ▸ h)
      have h2 : e ∈ P_O → e ≠ End.claim s p := fun h e' => hkcP (e' ▸ h)
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] at h1 h2 ⊢
      tauto
    set i' : Isl C := { i with stage := Islands2.Port.after c₀ f (.claim : Islands2.Port C), keyed := Islands2.Port.keyedAfter i.keyed (.claim : Islands2.Port C) }
    have htabN : (ls.st.take s i .claim c₀ f).tab = (ls.nv.st.set s i').tab := rfl
    have htab : (ls.st.take s i .claim c₀ f).tab = (ls.st.set s i').tab := rfl
    have hA' : Islands2.Agree (ls.st.take s i .claim c₀ f) H V := ⟨fun t r q hq => by
      obtain ⟨j, hj, h⟩ := hA.hole t r q hq
      by_cases ht : t = s
      · subst ht; rw [hi] at hj; cases hj
        rcases h.2.2 with ⟨-, -, h4⟩ | ⟨-, h4, -⟩ <;> rw [hst] at h4 <;> cases h4
      · exact ⟨j, by rw [St.get_upd hi htab, ite_eq_right ht]; exact hj, h⟩, hA.view⟩
    have hc := Islands2.contents_upd (interp := ii interp) (w := ls.st.w) hP hi0 htabN
    have hci : Islands2.cont (ii interp) ls.st.w (some i) = interp c₀ ls.st.w f := by simp [Islands2.cont, hst, ii]
    have hci' : Islands2.cont (ii interp) ls.st.w (some i') = emp := by simp [Islands2.cont, i', Islands2.Port.after]
    rw [hci, hci'] at hc
    have hc' : Islands2.contents (ii interp) ls.st.w ls.st ⊢
        Islands2.contents (ii interp) ls.st.w (ls.st.take s i .claim c₀ f) ∗ interp c₀ ls.st.w f :=
      sep_emp.2.trans hc
    icases hc' $$ Hc with ⟨Hc, Hi⟩
    icases (hRb.2 B c₀ ls.st.w f) $$ Hi with ⟨%mb, Hbinds, Hw⟩
    imod (gol_take_rebind (t := s) (q := p) (P := .claim) (.inl rfl) hL hpre (.inl (by rw [hip]))
      (hO ▸ Finset.subset_union_right)) $$ [HX Htok Hbinds] with ⟨HX, HGOL, Hbinds'⟩
    · iframe HX Hbinds; simp only [↓reduceIte]; iexact Htok
    ihave Hi' := Hw $$ Hbinds'
    imod (Islands2.fin_all (GF := GF) (W := World) (J := J)) $$ HJ with ⟨%J2, %Zs, %hJ2, HJ, HL⟩
    obtain ⟨hJ2, hZs⟩ := hJ2
    imodintro
    iexists ls.st.take s i .claim c₀ f, o ∪ f, H, V, J2
    iframe HH HV HJ Hc HX
    isplitl []
    · ipureintro; exact ⟨.take _ _ _ _ _ hpre, rfl, hO', hdP', rfl, hA', hJ2⟩
    · iexists c₀, f
      iframe Hi' HGOL
      isplitl []
      · ipureintro; exact ⟨rfl, hog, Islands2.live_take_claim hpre, hK⟩
      · unfold Islands2.SatCert
        iexists (R, Zs, Ds)
        iframe HL
        ipureintro
        exact ⟨Laws.unf_mono (fun _ _ ⟨g, hg⟩ => ⟨g, (hZs _).2 (hF ▸ hg)⟩) (fun _ h => h) hR', hip ▸ hle, hDs⟩
  imod hstep $$ [HR Htok] with ⟨%O', %m, HR, %c₀, %f, %hh, Hi', HGOL, HSat⟩
  · iframe HR Htok; unfold Islands2.Lodger.FinO; iexact Hf
  obtain ⟨rfl, hdof, hmn, hK⟩ := hh
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hK
  imodintro
  iexists k₁, g₁, m
  iframe HR Hi' HGOL HSat
  isplitl []
  · ipureintro; exact ⟨hdof, hmn⟩
  · iexact Hf

private theorem done_regLRN_rebind {interpAt : Finset Atom → C → tProp GF C}
    (hRb : Rebindable interp interpAt) {w : World} {o : Finset (End C)} {n : Nat}
    {B : Finset Atom} {s : Slot} {q : C} (hdd : dead w s.atom)
    (hd : Disjoint o {End.show s q}) :
    Islands2.Lodger.RegLRN (ii interp) w (o ∪ {End.show s q}) n ∗ IslandsExTok.SlotBind (GF := GF) s B ⊢
      |==> ∃ (f : Finset (End C)) (m : Nat),
        ⌜Disjoint o f ∧ m < n⌝ ∗
        Islands2.Lodger.RegLRN (ii interp) w (o ∪ f) m ∗
        (interpAt B q w f ∗ Islands2.Lodger.GOL (GF := GF) (W := World) s q q f) := by
  have hstep : Islands2.Lodger.RegLRN (ii interp) w (o ∪ {End.show s q}) n ∗ IslandsExTok.SlotBind (GF := GF) s B ⊢
      |==> ∃ (O' : Finset (End C)) (m : Nat), Islands2.Lodger.RegLRN (ii interp) w O' m ∗
        ∃ (f : Finset (End C)),
          ⌜O' = o ∪ f ∧ Disjoint o f ∧ m < n⌝ ∗
          (interpAt B q w f ∗ Islands2.Lodger.GOL (GF := GF) (W := World) s q q f) := by
    refine Islands2.Lodger.regLRN_step ?_
    intro P_O ls H V J hw hO hdP hL hA hF hn
    subst hw hn
    iintro HH HV HJ Hc HX Htok
    have hI0 := hL.inv
    have hP := hI0.part
    have hkO : End.show s q ∈ ls.st.O := by rw [hO]; simp
    have hko : End.show s q ∉ o := Finset.disjoint_singleton_right.1 hd
    have hdoP : Disjoint o P_O := (Finset.disjoint_union_left.1 hdP).1
    have hksP : End.show s q ∉ P_O := Finset.disjoint_singleton_left.1 (Finset.disjoint_union_left.1 hdP).2
    obtain ⟨i, c₀, f, hi0, hks, hkc, hst⟩ := Islands2.show_stored hI0 hkO
    have hi : ls.st.get s = some i := hi0
    replace hst : i.stage = .stored c₀ f := by
      rcases hst with h | ⟨-, -, hal⟩
      · exact h
      · exact absurd hdd hal
    have hc_eq : c₀ = q := (hL.base.exactAll s i c₀ f hi0 (.inl hst)).trans hkc
    subst hc_eq
    have he : i.keyEnd s = .show s c₀ := by simp [Isl.keyEnd, hks, hkc]
    have hpre : ls.st.TakePre s i .shown c₀ f :=
      ⟨hdd, hi, hst, hks, show Islands2.Port.toks s i .shown ⊆ ls.st.O by simp [Islands2.Port.toks, he, hkO]⟩
    have hins : ∀ e ∈ f, ls.nv.st.InFp e s := fun e hef => ⟨i, hi0, by simp [Isl.fp, Stage.fp, hst, hef]⟩
    have hog : Disjoint o f :=
      Finset.disjoint_left.2 fun e heo hef => hP.disjO e s (hins e hef) (by show e ∈ ls.st.O; rw [hO]; simp [heo])
    have hdfP : Disjoint f P_O :=
      Finset.disjoint_left.2 fun e hef heP => hP.disjO e s (hins e hef) (by show e ∈ ls.st.O; rw [hO]; simp [heP])
    have hdP' : Disjoint (o ∪ f) P_O := Finset.disjoint_union_left.2 ⟨hdoP, hdfP⟩
    have hO' : (ls.st.take s i .shown c₀ f).O = (o ∪ f) ∪ P_O := by
      show ls.st.O \ Islands2.Port.toks s i .shown ∪ Islands2.Port.release f .shown ∪
        (if Islands2.Port.keeps (C := C) .shown then {.busy s} else ∅) = _
      simp only [Islands2.Port.toks, Islands2.Port.release, Islands2.Port.keeps, he, hO, Bool.false_eq_true, ite_false,
        Finset.union_empty]
      ext e
      have h1 : e ∈ o → e ≠ End.show s c₀ := fun h e' => hko (e' ▸ h)
      have h2 : e ∈ P_O → e ≠ End.show s c₀ := fun h e' => hksP (e' ▸ h)
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] at h1 h2 ⊢
      tauto
    set i' : Isl C := { i with stage := Islands2.Port.after c₀ f (.shown : Islands2.Port C), keyed := Islands2.Port.keyedAfter i.keyed (.shown : Islands2.Port C) }
    have htabN : (ls.st.take s i .shown c₀ f).tab = (ls.nv.st.set s i').tab := rfl
    have htab : (ls.st.take s i .shown c₀ f).tab = (ls.st.set s i').tab := rfl
    have hA' : Islands2.Agree (ls.st.take s i .shown c₀ f) H V := ⟨fun t r p' hq => by
      obtain ⟨j, hj, h⟩ := hA.hole t r p' hq
      by_cases ht : t = s
      · subst ht; rw [hi] at hj; cases hj
        rcases h.2.2 with ⟨-, -, h4⟩ | ⟨-, h4, -⟩ <;> rw [hst] at h4 <;> cases h4
      · exact ⟨j, by rw [St.get_upd hi htab, ite_eq_right ht]; exact hj, h⟩, hA.view⟩
    have hc := Islands2.contents_upd (interp := ii interp) (w := ls.st.w) hP hi0 htabN
    have hci : Islands2.cont (ii interp) ls.st.w (some i) = interp c₀ ls.st.w f := by simp [Islands2.cont, hst, ii]
    have hci' : Islands2.cont (ii interp) ls.st.w (some i') = emp := by simp [Islands2.cont, i', Islands2.Port.after]
    rw [hci, hci'] at hc
    have hc' : Islands2.contents (ii interp) ls.st.w ls.st ⊢
        Islands2.contents (ii interp) ls.st.w (ls.st.take s i .shown c₀ f) ∗ interp c₀ ls.st.w f :=
      sep_emp.2.trans hc
    icases hc' $$ Hc with ⟨Hc, Hi⟩
    icases (hRb.2 B c₀ ls.st.w f) $$ Hi with ⟨%mb, Hbinds, Hw⟩
    imod (gol_take_rebind (t := s) (q := c₀) (P := .shown) (.inr rfl) hL hpre (.inr (by rw [hkc]))
      (hO ▸ Finset.subset_union_right)) $$ [HX Htok Hbinds] with ⟨HX, HGOL, Hbinds'⟩
    · iframe HX Hbinds; simp only [reduceCtorEq, ↓reduceIte]; iexact Htok
    ihave Hi' := Hw $$ Hbinds'
    imodintro
    iexists ls.st.take s i .shown c₀ f, o ∪ f, H, V, J
    iframe HH HV HJ Hc HX
    isplitl []
    · ipureintro; exact ⟨.take _ _ _ _ _ hpre, rfl, hO', hdP', rfl, hA', rfl⟩
    · iexists f
      iframe Hi' HGOL
      ipureintro
      exact ⟨rfl, hog, Islands2.live_take_gone hpre rfl⟩
  refine hstep.trans (BIUpdate.mono ?_)
  iintro ⟨%O', %m, HR, %f, %hh, Hrest⟩
  obtain ⟨rfl, hdof, hmn⟩ := hh
  iexists f, m
  iframe HR Hrest
  ipureintro; exact ⟨hdof, hmn⟩

private theorem norm_loop_rebind {interpAt : Finset Atom → C → tProp GF C}
    (hRb : Rebindable interp interpAt) {w : World}
    (Q N : C → LP GF C)
    (PlC : C → Finset Atom → Slot → C → LP GF C)
    (PlS : C → Finset Atom → Slot → C → LP GF C)
    (hPlC : ∀ d B t q c₀ f₀,
      PlC d B t q ∗ (fun f => iprop(⌜f = f₀⌝ ∧ (interpAt B c₀ w f ∗
        Islands2.Lodger.GOL (GF := GF) (W := World) t q c₀ f ∗
        Islands2.SatCert (GF := GF) w q c₀ ∗ Islands2.FinM (GF := GF) (W := World) t c₀ f₀))) ⊢
      ∃ c', Graded.embed (nleAtLR (GF := GF) w c' d) ∗ Q c')
    (hPlS : ∀ d B t q f₀,
      PlS d B t q ∗ (fun f => iprop(⌜f = f₀⌝ ∧ (interpAt B q w f ∗
        Islands2.Lodger.GOL (GF := GF) (W := World) t q q f))) ⊢
      ∃ c', Graded.embed (nleAtLR (GF := GF) w c' d) ∗ Q c')
    (hStep : ∀ c, Q c ⊢ iprop(∃ d : C, Graded.embed (nleAtLR (GF := GF) w d c) ∗ (N d ∨
      ∃ (B : Finset Atom) (t : Slot) (q : C), ⌜dead w t.atom⌝ ∧
        ((Graded.tok (End.claim t q) (IslandsExTok.ClaimBind t B) ∗ PlC d B t q) ∨
         (Graded.tok (End.show t q) (IslandsExTok.SlotBind t B) ∗ PlS d B t q))))) :
    ∀ (n : Nat) (o f : Finset (End C)) (c : C), Disjoint o f →
      Islands2.Lodger.RegLRN (ii interp) w (o ∪ f) n ∗ Q c f ⊢
        |==> ∃ f', ⌜Disjoint o f'⌝ ∗ RegLR (ii interp) w (o ∪ f') ∗
          (iprop(∃ c' : C, Graded.embed (nleAtLR (GF := GF) w c' c) ∗ N c') : LP GF C) f' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro o f c₁ hd
  refine (sep_mono_right ((hStep c₁ f).trans Graded.exists_at.1)).trans ?_
  iintro ⟨HR, ⟨%d, HD⟩⟩
  icases embed_sep_at.1 $$ HD with ⟨Hrc, HD⟩
  rw [Graded.or_at]
  icases HD with (HG | HT)
  · imodintro
    iexists f
    isplitl []
    · ipureintro; exact hd
    isplitl [HR]
    · iapply Islands2.Lodger.regLRN_regLR; iexact HR
    · iapply Graded.exists_at.2
      iexists d
      iapply embed_sep_at.2
      iframe Hrc HG
  icases Graded.exists_at.1 $$ HT with ⟨%B, HT⟩
  icases Graded.exists_at.1 $$ HT with ⟨%t, HT⟩
  icases Graded.exists_at.1 $$ HT with ⟨%q, HT⟩
  rw [Graded.and_at, Graded.pure_at]
  icases HT with ⟨%htd, HT⟩
  have back : ∀ (c' : C) (f₂ f₃ : Finset (End C)) (m : Nat), m < n → Disjoint o (f₂ ∪ f₃) →
      nleAtLR (GF := GF) w c' c₁ ∗ Islands2.Lodger.RegLRN (ii interp) w (o ∪ f₂ ∪ f₃) m ∗ Q c' (f₂ ∪ f₃) ⊢
        |==> ∃ f', ⌜Disjoint o f'⌝ ∗ RegLR (ii interp) w (o ∪ f') ∗
          (iprop(∃ c' : C, Graded.embed (nleAtLR (GF := GF) w c' c₁) ∗ N c') : LP GF C) f' := by
    intro c' f₂ f₃ m hmn hdo'
    iintro ⟨Hr, HR, Hc⟩
    have hR : o ∪ f₂ ∪ f₃ = o ∪ (f₂ ∪ f₃) := Finset.union_assoc _ _ _
    rw [hR]
    imod ih m hmn o (f₂ ∪ f₃) c' hdo' $$ [HR Hc] with ⟨%f', %hf', HR, HY⟩
    · iframe
    imodintro
    iexists f'
    isplitl []
    · ipureintro; exact hf'
    iframe HR
    icases Graded.exists_at.1 $$ HY with ⟨%c'', HY⟩
    icases embed_sep_at.1 $$ HY with ⟨Hr', HY⟩
    iapply Graded.exists_at.2
    iexists c''
    iapply embed_sep_at.2
    iframe HY
    iapply nleAtLR_trans
    iframe
  rw [Graded.or_at]
  icases HT with (HT | HT)
  · irevert Hrc
    iapply (Graded.sep_elim_at (P := Graded.tok (End.claim t q) (IslandsExTok.ClaimBind t B)) (f := f)
      fun f₁ f₂ hf hd₁₂ => ?_ : _ ⊢ _ -∗ _) $$ HT HR
    rw [Graded.tok_at]
    iintro ⟨⟨%h₁, Hcb⟩, HP⟩ HR Hrc
    subst h₁
    have hdo : Disjoint (o ∪ f₂) {End.claim t q} := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_of_subset_right (fun x hx => hf ▸ Finset.mem_union_left _ hx) hd, hd₁₂.symm⟩
    have hO : o ∪ f = o ∪ f₂ ∪ {End.claim t q} := by
      rw [hf, Finset.union_comm {End.claim t q} f₂, Finset.union_assoc]
    rw [hO]
    have hdo' : ∀ f₃, Disjoint (o ∪ f₂) f₃ → Disjoint o (f₂ ∪ f₃) := fun f₃ hd₃ => Finset.disjoint_union_right.2
      ⟨Finset.disjoint_of_subset_right (fun x hx => hf ▸ Finset.mem_union_right _ hx) hd,
       Finset.disjoint_of_subset_left Finset.subset_union_left hd₃⟩
    imod (pull_regLRN_rebind hRb htd hdo) $$ [HR Hcb] with ⟨%c₀, %f₃, %m, %hm, HR, Hi⟩
    · iframe HR Hcb
    obtain ⟨hd₃, hmn⟩ := hm
    have hd23 : Disjoint f₂ f₃ := Finset.disjoint_of_subset_left Finset.subset_union_right hd₃
    ihave Hc := (Graded.sep_union (P := PlC d B t q)
      (Q := fun f => iprop(⌜f = f₃⌝ ∧ (interpAt B c₀ w f ∗
        Islands2.Lodger.GOL (GF := GF) (W := World) t q c₀ f ∗
        Islands2.SatCert (GF := GF) w q c₀ ∗ Islands2.FinM (GF := GF) (W := World) t c₀ f₃))) hd23).trans
      ((hPlC d B t q c₀ f₃) (f₂ ∪ f₃)) $$ [HP Hi]
    · iframe HP
      isplit
      · ipureintro; rfl
      · iexact Hi
    icases Graded.exists_at.1 $$ Hc with ⟨%c', Hc⟩
    icases embed_sep_at.1 $$ Hc with ⟨Hr, Hc⟩
    iapply (back c' f₂ f₃ m hmn (hdo' f₃ hd₃))
    iframe HR Hc
    iapply nleAtLR_trans
    iframe
  · irevert Hrc
    iapply (Graded.sep_elim_at (P := Graded.tok (End.show t q) (IslandsExTok.SlotBind t B)) (f := f)
      fun f₁ f₂ hf hd₁₂ => ?_ : _ ⊢ _ -∗ _) $$ HT HR
    rw [Graded.tok_at]
    iintro ⟨⟨%h₁, Hsb⟩, HP⟩ HR Hrc
    subst h₁
    have hdo : Disjoint (o ∪ f₂) {End.show t q} := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_of_subset_right (fun x hx => hf ▸ Finset.mem_union_left _ hx) hd, hd₁₂.symm⟩
    have hO : o ∪ f = o ∪ f₂ ∪ {End.show t q} := by
      rw [hf, Finset.union_comm {End.show t q} f₂, Finset.union_assoc]
    rw [hO]
    have hdo' : ∀ f₃, Disjoint (o ∪ f₂) f₃ → Disjoint o (f₂ ∪ f₃) := fun f₃ hd₃ => Finset.disjoint_union_right.2
      ⟨Finset.disjoint_of_subset_right (fun x hx => hf ▸ Finset.mem_union_right _ hx) hd,
       Finset.disjoint_of_subset_left Finset.subset_union_left hd₃⟩
    imod (done_regLRN_rebind hRb htd hdo) $$ [HR Hsb] with ⟨%f₃, %m, %hm, HR, Hi⟩
    · iframe HR Hsb
    obtain ⟨hd₃, hmn⟩ := hm
    have hd23 : Disjoint f₂ f₃ := Finset.disjoint_of_subset_left Finset.subset_union_right hd₃
    ihave Hc := (Graded.sep_union (P := PlS d B t q)
      (Q := fun f => iprop(⌜f = f₃⌝ ∧ (interpAt B q w f ∗
        Islands2.Lodger.GOL (GF := GF) (W := World) t q q f))) hd23).trans
      ((hPlS d B t q f₃) (f₂ ∪ f₃)) $$ [HP Hi]
    · iframe HP
      isplit
      · ipureintro; rfl
      · iexact Hi
    icases Graded.exists_at.1 $$ Hc with ⟨%c', Hc⟩
    icases embed_sep_at.1 $$ Hc with ⟨Hr, Hc⟩
    iapply (back c' f₂ f₃ m hmn (hdo' f₃ hd₃))
    iframe HR Hc
    iapply nleAtLR_trans
    iframe

theorem normY_ex_clLR (interpAt : Finset Atom → C → tProp GF C) (hRb : Rebindable interp interpAt)
    (G : World → C → Prop) (hG : NormSplitYEx interpAt G) {c : C} :
    interp c ⊢ updOf (UMLR interp) iprop(∃ c', nleU c' c ∗ now (G · c') ∗ interp c') := fun w => by
  let Q : C → LP GF C := fun c => (interpAt ∅ c : tProp GF C) w
  let N : C → LP GF C := fun d => iprop((now (G · d) : tProp GF C) w ∗ (interpAt ∅ d : tProp GF C) w)
  let PlC : C → Finset Atom → Slot → C → LP GF C := fun d B t q =>
    (iprop(∀ c₀ f₀, liftI (IslandsTok.FinR t c₀ f₀) ∗ leU c₀ q ∗ interpAt B c₀ -∗
      ∃ c', nleU c' d ∗ interpAt ∅ c') : tProp GF C) w
  let PlS : C → Finset Atom → Slot → C → LP GF C := fun d B _ q =>
    (iprop(interpAt B q -∗ ∃ c', nleU c' d ∗ interpAt ∅ c') : tProp GF C) w
  have hPlC : ∀ d B t q c₀ f₀,
      PlC d B t q ∗ (fun f => iprop(⌜f = f₀⌝ ∧ (interpAt B c₀ w f ∗
        Islands2.Lodger.GOL (GF := GF) (W := World) t q c₀ f ∗
        Islands2.SatCert (GF := GF) w q c₀ ∗ Islands2.FinM (GF := GF) (W := World) t c₀ f₀))) ⊢
      ∃ c', Graded.embed (nleAtLR (GF := GF) w c' d) ∗ Q c' := by
    intro d B t q c₀ f₀
    have hdrop : (show LP GF C from fun f => iprop(⌜f = f₀⌝ ∧ (interpAt B c₀ w f ∗
        Islands2.Lodger.GOL (GF := GF) (W := World) t q c₀ f ∗
        Islands2.SatCert (GF := GF) w q c₀ ∗ Islands2.FinM (GF := GF) (W := World) t c₀ f₀))) ⊢
        (show LP GF C from fun f => iprop(⌜f = f₀⌝ ∧ (interpAt B c₀ w f ∗ (emp : IProp GF) ∗
          Islands2.SatCert (GF := GF) w q c₀ ∗ Islands2.FinM (GF := GF) (W := World) t c₀ f₀))) :=
      fun _ => and_mono_right (sep_mono_right (sep_mono_left Affine.affine))
    refine (sep_mono_right (hdrop.trans (cert_fin_fib (Y := interpAt B c₀)))).trans ?_
    refine (sep_mono_left ((Pw.forall_at (Φ := fun c₀ : C => iprop(∀ f₀, liftI (IslandsTok.FinR t c₀ f₀) ∗ leU c₀ q ∗
      interpAt B c₀ -∗ ∃ c', nleU c' d ∗ interpAt ∅ c'))).1.trans ((forall_elim c₀).trans
      ((Pw.forall_at (Φ := fun f₀ => iprop(liftI (IslandsTok.FinR t c₀ f₀) ∗ leU c₀ q ∗ interpAt B c₀ -∗
        ∃ c', nleU c' d ∗ interpAt ∅ c'))).1.trans (forall_elim f₀))))).trans (wand_elim_left.trans ?_)
    refine (Pw.exists_at (Φ := fun c' : C => iprop(nleU c' d ∗ interpAt ∅ c'))).1.trans (exists_elim fun c' => ?_)
    exact (sep_mono_left (nle_embedAtLR (c' := c') (c := d))).trans
      (exists_intro (Ψ := fun c' : C => (iprop(Graded.embed (nleAtLR (GF := GF) w c' d) ∗ Q c') : LP GF C)) c')
  have hPlS : ∀ d B t q f₀,
      PlS d B t q ∗ (fun f => iprop(⌜f = f₀⌝ ∧ (interpAt B q w f ∗
        Islands2.Lodger.GOL (GF := GF) (W := World) t q q f))) ⊢
      ∃ c', Graded.embed (nleAtLR (GF := GF) w c' d) ∗ Q c' := by
    intro d B t q f₀
    have hdrop : (show LP GF C from fun f => iprop(⌜f = f₀⌝ ∧ (interpAt B q w f ∗
        Islands2.Lodger.GOL (GF := GF) (W := World) t q q f))) ⊢ (interpAt B q : tProp GF C) w :=
      fun _ => and_elim_r.trans sep_elim_left
    refine (sep_mono_right hdrop).trans (wand_elim_left.trans ?_)
    refine (Pw.exists_at (Φ := fun c' : C => iprop(nleU c' d ∗ interpAt ∅ c'))).1.trans (exists_elim fun c' => ?_)
    exact (sep_mono_left (nle_embedAtLR (c' := c') (c := d))).trans
      (exists_intro (Ψ := fun c' : C => (iprop(Graded.embed (nleAtLR (GF := GF) w c' d) ∗ Q c') : LP GF C)) c')
  have hStep : ∀ c, Q c ⊢ iprop(∃ d : C, Graded.embed (nleAtLR (GF := GF) w d c) ∗ (N d ∨
      ∃ (B : Finset Atom) (t : Slot) (q : C), ⌜dead w t.atom⌝ ∧
        ((Graded.tok (End.claim t q) (IslandsExTok.ClaimBind t B) ∗ PlC d B t q) ∨
         (Graded.tok (End.show t q) (IslandsExTok.SlotBind t B) ∗ PlS d B t q)))) := by
    intro c
    refine (Pw.entails_iff.mp (hG c) w).trans ?_
    refine Pw.exists_at.1.trans (exists_mono fun d => sep_mono (nle_embedAtLR (c' := d) (c := c)) ?_)
    refine or_mono .rfl ?_
    refine Pw.exists_at.1.trans (exists_mono fun B => Pw.exists_at.1.trans (exists_mono fun t =>
      Pw.exists_at.1.trans (exists_mono fun q => ?_)))
    refine now_sep_elim (ν := fun x => t.atom ∈ x.dead) fun ht => and_intro (pure_intro ht) ?_
    refine or_mono .rfl ?_
    refine (Pw.exists_at (Φ := fun p : C => iprop(KeyIn B t .show q p ∗ (interpAt B q -∗ ∃ c', nleU c' d ∗ interpAt ∅ c')))).1.trans
      (exists_elim fun _ => .rfl)
  have hN : Q c ⊢ Islands2.Lodger.updLR (ii interp) w iprop(∃ c' : C, Graded.embed (nleAtLR (GF := GF) w c' c) ∗ N c') := by
    intro f
    unfold Islands2.Lodger.updLR Islands2.UpdG
    iintro HQ %o %hd HR
    icases Islands2.Lodger.regLR_regLRN $$ HR with ⟨%n, HR⟩
    iapply (norm_loop_rebind hRb Q N PlC PlS hPlC hPlS hStep n o f c hd)
    iframe HR HQ
  have h0 : interp c w ⊢ Q c := by dsimp only [Q]; rw [hRb.1 c]
  refine (h0.trans hN).trans (Islands2.UpdG_mono ?_)
  refine exists_elim fun c' => ?_
  have hN_eq : N c' ⊢ (iprop(now (G · c') ∗ interp c') : tProp GF C) w := by dsimp only [N]; rw [hRb.1 c']; exact .rfl
  exact (sep_mono (embed_at_empty (P := nleU c' c) (w := w)) hN_eq).trans
    ((exists_intro (Ψ := fun c' : C => (iprop(nleU c' c ∗ now (G · c') ∗ interp c') : tProp GF C) w) c').trans
      (Pw.exists_at (Φ := fun c' : C => iprop(nleU (GF := GF) c' c ∗ now (G · c') ∗ interp c'))).2)

theorem normSY_ex_clLR (interpAt : Finset Atom → C → tProp GF C) (hRb : Rebindable interp interpAt)
    (G : World → C → Prop) {l : ℚ} (hG : NormSplitSYEx interpAt G l) {c : C} :
    (SeatedC l (SeatCodes.seat c) c (interp c) : tProp GF C) ⊢
      updOf (UMLR interp) iprop(∃ c', nleU c' c ∗ now (G · c') ∗ SeatedC l (SeatCodes.seat c') c' (interp c')) := fun w => by
  let Q : C → LP GF C := fun c => (SeatedC l (SeatCodes.seat c) c (interpAt ∅ c) : tProp GF C) w
  let N : C → LP GF C := fun d => iprop((now (G · d) : tProp GF C) w ∗ Q d)
  let PlC : C → Finset Atom → Slot → C → LP GF C := fun d B t q =>
    (iprop(∀ (c₀ : C) (l₀ : ℚ) (p₀ : C) (f₀ : Finset (End C)),
      liftI (IslandsTok.FinR t c₀ f₀) ∗ leU c₀ q ∗ liftI (IslandsTok.LvlR t l₀ p₀) ∗
      SeatedC l₀ (SeatCodes.seat q) c₀ (interpAt B c₀) -∗
        ∃ c', nleU c' d ∗ SeatedC l (SeatCodes.seat c') c' (interpAt ∅ c')) : tProp GF C) w
  let PlS : C → Finset Atom → Slot → C → LP GF C := fun d B t q =>
    (iprop(∀ (l₀ : ℚ) (p₀ : C), liftI (IslandsTok.LvlR t l₀ p₀) ∗
      SeatedC l₀ (SeatCodes.seat q) q (interpAt B q) -∗
        ∃ c', nleU c' d ∗ SeatedC l (SeatCodes.seat c') c' (interpAt ∅ c')) : tProp GF C) w
  have hAns : ∀ d, (iprop(∃ c', nleU c' d ∗ SeatedC l (SeatCodes.seat c') c' (interpAt ∅ c')) : tProp GF C) w ⊢
      ∃ c', Graded.embed (nleAtLR (GF := GF) w c' d) ∗ Q c' := fun d =>
    (Pw.exists_at (Φ := fun c' : C => iprop(nleU c' d ∗ SeatedC l (SeatCodes.seat c') c' (interpAt ∅ c')))).1.trans
      (exists_elim fun c' => (sep_mono_left (nle_embedAtLR (c' := c') (c := d))).trans
        (exists_intro (Ψ := fun c' : C => (iprop(Graded.embed (nleAtLR (GF := GF) w c' d) ∗ Q c') : LP GF C)) c'))
  have hPlC : ∀ d B t q c₀ f₀,
      PlC d B t q ∗ (fun f => iprop(⌜f = f₀⌝ ∧ (interpAt B c₀ w f ∗
        Islands2.Lodger.GOL (GF := GF) (W := World) t q c₀ f ∗
        Islands2.SatCert (GF := GF) w q c₀ ∗ Islands2.FinM (GF := GF) (W := World) t c₀ f₀))) ⊢
      ∃ c', Graded.embed (nleAtLR (GF := GF) w c' d) ∗ Q c' := by
    intro d B t q c₀ f₀
    have hS : (show LP GF C from fun f => iprop(⌜f = f₀⌝ ∧ (interpAt B c₀ w f ∗
        Islands2.Lodger.GOL (GF := GF) (W := World) t q c₀ f ∗
        Islands2.SatCert (GF := GF) w q c₀ ∗ Islands2.FinM (GF := GF) (W := World) t c₀ f₀))) ⊢
        (show LP GF C from fun f => iprop((interpAt B c₀ w f ∗
          Islands2.Lodger.GOL (GF := GF) (W := World) t q c₀ f ∗
          Islands2.SatCert (GF := GF) w q c₀) ∗ Islands2.FinM (GF := GF) (W := World) t c₀ f₀)) :=
      fun _ => pure_elim_left fun _ => (sep_mono_right sep_assoc.2).trans sep_assoc.2
    refine (sep_mono_right (hS.trans sep_embed_fib)).trans ((sep_mono_right sep_comm.1).trans (sep_assoc.2.trans ?_))
    refine (sep_mono_right ((show (show LP GF C from fun f => iprop(interpAt B c₀ w f ∗
        Islands2.Lodger.GOL (GF := GF) (W := World) t q c₀ f ∗ Islands2.SatCert (GF := GF) w q c₀)) ⊢
        (show LP GF C from fun f => iprop(GQo (interpAt B) w t q c₀ f ∗ Islands2.SatCert (GF := GF) w q c₀))
        from fun _ => (sep_mono_right (sep_mono_left gol_go)).trans sep_assoc.2).trans
      (sep_embed_fib.trans (sep_comm.1.trans (sep_mono_left satCert_leU))))).trans ?_
    refine (sep_mono_right (sep_mono_right (go_out (interp := interpAt B) (w := w) (t := t) (q := q) (c₀ := c₀)))).trans ?_
    refine (sep_mono_right (sep_exists_left.1.trans (exists_mono fun _ => sep_exists_left.1))).trans ?_
    refine sep_exists_left.1.trans (exists_elim fun l₀ => sep_exists_left.1.trans (exists_elim fun p₀ => ?_))
    refine (sep_assoc.1.trans ?_).trans (hAns d)
    have hP : PlC d B t q ⊢ (iprop(liftI (IslandsTok.FinR t c₀ f₀) ∗ leU c₀ q ∗ liftI (IslandsTok.LvlR t l₀ p₀) ∗
        SeatedC l₀ (SeatCodes.seat q) c₀ (interpAt B c₀) -∗
          ∃ c', nleU c' d ∗ SeatedC l (SeatCodes.seat c') c' (interpAt ∅ c')) : tProp GF C) w :=
      (Pw.forall_at (Φ := fun c₀ => iprop(∀ l₀ p₀ f₀, liftI (IslandsTok.FinR t c₀ f₀) ∗ leU c₀ q ∗
        liftI (IslandsTok.LvlR t l₀ p₀) ∗ SeatedC l₀ (SeatCodes.seat q) c₀ (interpAt B c₀) -∗
          ∃ c', nleU c' d ∗ SeatedC l (SeatCodes.seat c') c' (interpAt ∅ c')))).1.trans <|
      (forall_elim c₀).trans <|
      (Pw.forall_at (Φ := fun l₀ => iprop(∀ p₀ f₀, liftI (IslandsTok.FinR t c₀ f₀) ∗ leU c₀ q ∗
        liftI (IslandsTok.LvlR t l₀ p₀) ∗ SeatedC l₀ (SeatCodes.seat q) c₀ (interpAt B c₀) -∗
          ∃ c', nleU c' d ∗ SeatedC l (SeatCodes.seat c') c' (interpAt ∅ c')))).1.trans <|
      (forall_elim l₀).trans <|
      (Pw.forall_at (Φ := fun p₀ => iprop(∀ f₀, liftI (IslandsTok.FinR t c₀ f₀) ∗ leU c₀ q ∗
        liftI (IslandsTok.LvlR t l₀ p₀) ∗ SeatedC l₀ (SeatCodes.seat q) c₀ (interpAt B c₀) -∗
          ∃ c', nleU c' d ∗ SeatedC l (SeatCodes.seat c') c' (interpAt ∅ c')))).1.trans <|
      (forall_elim p₀).trans <|
      (Pw.forall_at (Φ := fun f₀ => iprop(liftI (IslandsTok.FinR t c₀ f₀) ∗ leU c₀ q ∗
        liftI (IslandsTok.LvlR t l₀ p₀) ∗ SeatedC l₀ (SeatCodes.seat q) c₀ (interpAt B c₀) -∗
          ∃ c', nleU c' d ∗ SeatedC l (SeatCodes.seat c') c' (interpAt ∅ c')))).1.trans (forall_elim f₀)
    exact (sep_mono_left hP).trans wand_elim_left
  have hPlS : ∀ d B t q f₀,
      PlS d B t q ∗ (fun f => iprop(⌜f = f₀⌝ ∧ (interpAt B q w f ∗
        Islands2.Lodger.GOL (GF := GF) (W := World) t q q f))) ⊢
      ∃ c', Graded.embed (nleAtLR (GF := GF) w c' d) ∗ Q c' := by
    intro d B t q f₀
    have hGQo : (show LP GF C from fun f => iprop(⌜f = f₀⌝ ∧ (interpAt B q w f ∗
        Islands2.Lodger.GOL (GF := GF) (W := World) t q q f))) ⊢ GQo (interpAt B) w t q q :=
      fun _ => and_elim_r.trans (sep_mono_right gol_go)
    refine (sep_mono_right (hGQo.trans (go_out (interp := interpAt B) (w := w) (t := t) (q := q) (c₀ := q)))).trans ?_
    refine sep_exists_left.1.trans (exists_elim fun l₀ => sep_exists_left.1.trans (exists_elim fun p₀ => ?_))
    refine (sep_mono_left ?_).trans (wand_elim_left.trans (hAns d))
    exact (Pw.forall_at (Φ := fun l₀ => iprop(∀ p₀, liftI (IslandsTok.LvlR t l₀ p₀) ∗
        SeatedC l₀ (SeatCodes.seat q) q (interpAt B q) -∗
          ∃ c', nleU c' d ∗ SeatedC l (SeatCodes.seat c') c' (interpAt ∅ c')))).1.trans <|
      (forall_elim l₀).trans <|
      (Pw.forall_at (Φ := fun p₀ => iprop(liftI (IslandsTok.LvlR t l₀ p₀) ∗
        SeatedC l₀ (SeatCodes.seat q) q (interpAt B q) -∗
          ∃ c', nleU c' d ∗ SeatedC l (SeatCodes.seat c') c' (interpAt ∅ c')))).1.trans (forall_elim p₀)
  have hStep : ∀ c, Q c ⊢ iprop(∃ d : C, Graded.embed (nleAtLR (GF := GF) w d c) ∗ (N d ∨
      ∃ (B : Finset Atom) (t : Slot) (q : C), ⌜dead w t.atom⌝ ∧
        ((Graded.tok (End.claim t q) (IslandsExTok.ClaimBind t B) ∗ PlC d B t q) ∨
         (Graded.tok (End.show t q) (IslandsExTok.SlotBind t B) ∗ PlS d B t q)))) := by
    intro c
    refine (Pw.entails_iff.mp (hG c) w).trans ?_
    refine Pw.exists_at.1.trans (exists_mono fun d => sep_mono (nle_embedAtLR (c' := d) (c := c)) ?_)
    refine or_mono .rfl ?_
    refine Pw.exists_at.1.trans (exists_mono fun B => Pw.exists_at.1.trans (exists_mono fun t =>
      Pw.exists_at.1.trans (exists_mono fun q => ?_)))
    refine now_sep_elim (ν := fun x => t.atom ∈ x.dead) fun ht => and_intro (pure_intro ht) ?_
    refine or_mono .rfl ?_
    refine (Pw.exists_at (Φ := fun p : C => iprop(KeyIn B t .show q p ∗
      (∀ (l₀ : ℚ) (p₀ : C), liftI (IslandsTok.LvlR t l₀ p₀) ∗ SeatedC l₀ (SeatCodes.seat q) q (interpAt B q) -∗
        ∃ c', nleU c' d ∗ SeatedC l (SeatCodes.seat c') c' (interpAt ∅ c'))))).1.trans
      (exists_elim fun _ => .rfl)
  have hN : Q c ⊢ Islands2.Lodger.updLR (ii interp) w iprop(∃ c' : C, Graded.embed (nleAtLR (GF := GF) w c' c) ∗ N c') := by
    intro f
    unfold Islands2.Lodger.updLR Islands2.UpdG
    iintro HQ %o %hd HR
    icases Islands2.Lodger.regLR_regLRN $$ HR with ⟨%n, HR⟩
    iapply (norm_loop_rebind hRb Q N PlC PlS hPlC hPlS hStep n o f c hd)
    iframe HR HQ
  have h0 : (SeatedC l (SeatCodes.seat c) c (interp c) : tProp GF C) w ⊢ Q c := by
    dsimp only [Q]; rw [hRb.1 c]
  refine (h0.trans hN).trans (Islands2.UpdG_mono ?_)
  refine exists_elim fun c' => ?_
  have hN_eq : N c' ⊢ (iprop(now (G · c') ∗ SeatedC l (SeatCodes.seat c') c' (interp c')) : tProp GF C) w := by
    dsimp only [N, Q]; rw [hRb.1 c']; exact .rfl
  exact (sep_mono (embed_at_empty (P := nleU c' c) (w := w)) hN_eq).trans
    ((exists_intro (Ψ := fun c' : C => (iprop(nleU c' c ∗ now (G · c') ∗
        SeatedC l (SeatCodes.seat c') c' (interp c')) : tProp GF C) w) c').trans
      (Pw.exists_at (Φ := fun c' : C => iprop(nleU (GF := GF) c' c ∗ now (G · c') ∗
        SeatedC l (SeatCodes.seat c') c' (interp c')))).2)

/-! ## `IslandsEx` instance and initialization (`clEx_initRdI`) -/

/-- `IslandsEx` over `ClLR` with `regXExtraEx` (reusing `islandsModelLR` with `regXExtraEx`). -/
@[instance_reducible] def islandsExModelLR [SeatReads GF C X interp] (R : IReq (ii interp)) (hU : HeadReq interp)
    (hExInterp : ExInterp interp) (hBindInterp : ExBindInterp interp) :
    letI : Islands2.RegXExtra GF World C := regXExtraEx
    letI : IslandsExTok GF := instIslandsExTokEx (C := C)
    letI : IslandsTokBind GF C := instIslandsTokBindEx
    letI : Islands2.StoreBindReq GF World C (ii interp) := storeBindReq_of_exBindInterp hBindInterp
    letI := islandsModelLR R hU
    IslandsEx GF C interp :=
  letI : Islands2.RegXExtra GF World C := regXExtraEx
  letI : IslandsExTok GF := instIslandsExTokEx (C := C)
  letI : IslandsTokBind GF C := instIslandsTokBindEx
  letI : Islands2.StoreBindReq GF World C (ii interp) := storeBindReq_of_exBindInterp hBindInterp
  letI := islandsModelLR R hU
  { openCapTriv := ()
    openR_openCapTriv := rfl
    openOk_openCapTriv := fun _ => trivial
    StackTop := StackTopEx (GF := GF) (C := C)
    FrameTk := Nat
    Parked := ParkedEx (GF := GF)
    parked_stable := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => Timed.stable_liftI
    parked_nobusy := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => Timed.only_liftI
    parked_avoid := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Timed.only_liftI
    parked_frameI := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Timed.only_liftI
    parked_bindsSub := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => bindsSub_liftI
    parked_readyOrSealedAt := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => readyOrSealedAt_liftI
    freshEx := freshEx_clLR
    freshDeadEx := freshDeadEx_clLR
    retireEx := retireEx_clLR
    keyIn_bind_add := keyIn_bind_add_clLR
    keyOIn_bind_add := keyOIn_bind_add_clLR
    claimIn_bind_add := claimIn_bind_add_clLR
    keyIn_bind_sub := keyIn_bind_sub_clLR
    keyOIn_bind_sub := keyOIn_bind_sub_clLR
    claimIn_bind_sub := claimIn_bind_sub_clLR
    dropX_in := dropX_in_clLR
    drop_claim_in := drop_claim_in_clLR
    drop_showX_in := drop_showX_in_clLR
    own_unmark_in := own_unmark_in_clLR
    own_inertX_in := own_inertX_in_clLR
    normY_ex := normY_ex_clLR
    normSY_ex := normSY_ex_clLR
    hide_fold := hide_fold_clLR R
    hide_forgetMutBorrow := hide_forgetMutBorrow_clLR
    unhide := unhide_clLR R
    storedEx_dead := storedEx_dead_clLR hExInterp
    open_frame := open_frame_clLR
    close_frame := close_frame_clLR
    tick_killX_ex := tick_killX_ex_clLR R hExInterp }

/-- Initialize `ClLR` (with `regXExtraEx`) at an unsealed world `w` from `InitLR GF C ∗ InitEx GF C w`,
    yielding the judgement token `RdILR 0`. -/
theorem clEx_initRdI (w : World) (hs : Supp w) (hseal : ∀ a, a ∉ w.hid) :
    letI : Islands2.RegXExtra GF World C := regXExtraEx
    InitLR GF C ∗ InitEx GF C w ⊢ |==> ClLR interp w (RdILR (GF := GF) (C := C) 0) := by
  let _ : Islands2.RegXExtra GF World C := regXExtraEx
  unfold ClLR InitLR
  iintro ⟨⟨HH, HV, HZ, HJ, HE, HL⟩, HEx⟩
  have hx : iprop(ghost_map_auth (RegG.γL GF) (DFrac.own 1) (∅ : NMap (ℚ × C)) ∗ InitEx GF C w) ⊢
      Islands2.RegX.XPInit (GF := GF) (W := World) (C := C) w := by
    show iprop(ghost_map_auth (RegG.γL GF) (DFrac.own 1) (∅ : NMap (ℚ × C)) ∗ InitEx GF C w) ⊢
      iprop(ghost_map_auth (RegG.γL GF) (DFrac.own 1) (∅ : NMap (ℚ × C)) ∗
        (⌜∀ a, ¬ IWorld.sealed w a⌝ ∗ InitEx GF C w))
    iintro ⟨HL, HEx⟩
    iframe HL
    isplitl []
    · ipureintro; exact hseal
    · iexact HEx
  icases hx $$ [HL HEx] with HXP
  · iframe HL HEx
  imod (Islands2.Lodger.regLR_init (ii interp) w) $$ [HH HV HZ HJ HE HXP] with ⟨HR, HW⟩
  · iframe
  imodintro
  isplitl []
  · ipureintro; exact hs
  iexists ∅
  iframe HR
  have hr : Islands2.Lodger.RdI (GF := GF) (C := C) 0 ⊢ (RdILR (GF := GF) (C := C) 0 : tProp GF C) w ∅ :=
    and_intro (pure_intro rfl) .rfl
  iapply hr
  iexact HW

end ExModel

end BorrowCheck.BL.IslandsI
