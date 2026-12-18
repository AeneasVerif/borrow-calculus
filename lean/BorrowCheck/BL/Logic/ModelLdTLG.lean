module

public import BorrowCheck.BL.Logic.ModelLdTL

@[expose] public noncomputable section

/-! L3: the laws of `IslandsG` / `IslandsO` over the lodger's registry, each with EXACTLY the statement of its field
    (`U := UMLR`, the tokens `tokModelLR`). -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Iris.Std Timed
open Islands (IWorld Newly)
open Islands2 (Codes Laws Ready ReadyNew Pin RegG IReq UpdG UpdG_mono UpdG_intro UpdG_trans UpdG_frame_r LvlM regXSeat withG)
open Islands2.Lodger (RegLR updLR RegLG LSt LInvV Liens LienLaws)
open Islands2.Seat (SeatCodes)
open Islands2.Seat.SeatCodes (seat celled cellAt)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [RegG GF World C] [RegLG GF C]
  [Liens World C] [Laws World C] [LienLaws World C] [Islands2.RegXExtra GF World C]
  {X : Type} [SeatCodes C X] [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)]

local instance regXSeatLRG : Islands2.RegX GF World C := regXSeat

variable {interp : C → tProp GF C}

theorem tokM_mono {e : Islands2.End C} {R R' : IProp GF} (h : R ⊢ R') :
    (Graded.tok e R : LP GF C) ⊢ Graded.tok e R' := fun f => by
  rw [Graded.tok_at, Graded.tok_at]; exact and_mono_right h

theorem embed_tok_in {e : Islands2.End C} {A B : IProp GF} :
    (iprop(Graded.embed A ∗ Graded.tok e B) : LP GF C) ⊢ Graded.tok e iprop(A ∗ B) := fun _ =>
  Graded.sep_elim_at fun f₁ f₂ hf _ => Graded.pure_and_sep_elim₂ fun h₁ h₂ => by
    subst h₁; rw [Finset.empty_union] at hf; subst hf h₂; exact and_intro (pure_intro rfl) .rfl

theorem umLR_own_mark {s : Slot} {c p : C}
    {κ : Islands2.RegXExtra.OpenCap (GF := GF) (W := World) (C := C)}
    (hκ : Islands2.RegXExtra.OpenOk (GF := GF) (W := World) (C := C) κ s.atom) :
    (iprop(liftI (Islands2.RegXExtra.OpenR (GF := GF) (W := World) (C := C) κ) ∗ openable s.atom ∗ Key s .edit c p) :
        tProp GF C) ⊢
      updOf (UMLR interp) iprop(liftI (Islands2.RegXExtra.OpenR (GF := GF) (W := World) (C := C) κ) ∗ KeyO s c p) :=
  fun w => sep_left_comm.1.trans <| now_sep_elim (ν := fun x => s.atom ∉ x.dead ∧ s.atom ∉ x.hid) fun ⟨ha, hsh⟩ =>
    embed_tok_in.trans <|
      (Islands2.Lodger.retag_own_mark_lawLRS (ii interp) (w := w) ha hsh hκ).trans <|
        UpdG_mono fun f => by
          rw [Graded.tok_at]
          iintro ⟨%hf, HO, HKe⟩
          iapply (Graded.sep_intro_at
            (P := (liftI (Islands2.RegXExtra.OpenR (GF := GF) (W := World) (C := C) κ) : tProp GF C) w)
            (Q := (KeyO (GF := GF) s c p : tProp GF C) w)
            (f₁ := ∅) (f₂ := f) (Finset.empty_union f).symm (Finset.disjoint_empty_left f))
          isplitl [HO]
          · unfold liftI Timed.lift Graded.embed
            isplit
            · ipureintro; rfl
            · iexact HO
          · unfold KeyO tokT Timed.lift Graded.tok
            isplit
            · ipureintro; exact hf
            · iexact HKe

theorem umLR_own_unmark {s : Slot} {c p : C} :
    (iprop(alive s.atom ∗ KeyO s c p) : tProp GF C) ⊢ updOf (UMLR interp) (Key s .edit c p) := fun w =>
  now_sep_elim (ν := fun x => s.atom ∉ x.dead) fun _ =>
    Islands2.Lodger.retag_lawLRS (ii interp) (w := w) (m₀ := .own) (m := .edit) (by decide) trivial (.inr ⟨rfl, rfl⟩)

theorem umLR_claim_lvl {s : Slot} {p : C} :
    (Claim s p : tProp GF C) ⊢ updOf (UMLR interp) iprop(Claim s p ∗ ∃ (l : ℚ), liftI (IslandsTok.LvlR s l p)) :=
  fun w => (Islands2.Lodger.claim_lvl_lawLR (ii interp) (w := w)
    (R0 := Islands2.RegXExtra.ClaimExtra (GF := GF) (W := World) (C := C) s)).trans (UpdG_mono tok_lvl_out)

theorem umLR_key_lvl {s : Slot} {c p : C} :
    (Key s .edit c p : tProp GF C) ⊢
      updOf (UMLR interp) iprop(Key s .edit c p ∗ ∃ (l : ℚ), liftI (IslandsTok.LvlR s l p)) :=
  fun w => (Islands2.Lodger.key_lvl_lawLR (ii interp) (w := w) (m := .edit)
    (R0 := Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s)).trans (UpdG_mono tok_lvl_out)

theorem umLR_show_lvl {s : Slot} {c p : C} :
    (Key s .show c p : tProp GF C) ⊢
      updOf (UMLR interp) iprop(Key s .show c p ∗ ∃ (l : ℚ) (p' : C), liftI (IslandsTok.LvlR s l p')) := fun w =>
  (Islands2.Lodger.show_lvl_lawLR (ii interp) (w := w)
    (R0 := Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s)).trans
    (UpdG_mono (tok_lvl_out.trans (sep_mono_right (ex_pair (s := s) w))))

theorem umLR_take {s : Slot} {c p : C} {l : ℚ}
    {κ : Islands2.RegXExtra.OpenCap (GF := GF) (W := World) (C := C)}
    (hκ : Islands2.RegXExtra.OpenOk (GF := GF) (W := World) (C := C) κ s.atom) :
    (iprop(liftI (Islands2.RegXExtra.OpenR (GF := GF) (W := World) (C := C) κ) ∗
        openable s.atom ∗ Key s .edit c p ∗ liftI (IslandsTok.LvlR s l p)) : tProp GF C) ⊢
      updOf (UMLR interp) iprop(liftI (Islands2.RegXExtra.OpenR (GF := GF) (W := World) (C := C) κ) ∗
        SeatedC l (seat p) c (interp c) ∗ Hole s (.key .edit c p)) := fun w =>
  sep_left_comm.1.trans <| now_sep_elim (ν := fun x => s.atom ∉ x.dead ∧ s.atom ∉ x.hid) fun ⟨ha, hsh⟩ =>
    (sep_mono_right (fun _ => Graded.sep_elim_at fun f₁ f₂ hf _ => Graded.pure_and_sep_elim₂ fun h₁ h₂ => by
      subst h₂; rw [Finset.union_empty] at hf; subst hf h₁; exact and_intro (pure_intro rfl) .rfl)).trans <|
    embed_tok_in.trans <|
      (Islands2.Lodger.take_lawLRS (ii interp) (w := w) (m := .edit) (c := c) (p := p) (l := l) ha hsh hκ).trans <|
        UpdG_mono <| exists_elim fun pin => pure_elim_left fun ⟨hk, hc, hp⟩ => by
          have hout : (show LP GF C from fun f => iprop(interp c w f ∗
              (Islands2.RegXExtra.OpenR (GF := GF) (W := World) (C := C) κ ∗
                Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s ∗
                Islands2.SeatG0 (GF := GF) l (seat p) c f))) ⊢
              iprop((Graded.embed (Islands2.RegXExtra.OpenR (GF := GF) (W := World) (C := C) κ) ∗
                SQ interp l (seat p) c w) ∗
                Graded.embed (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s)) := fun f => by
            refine .trans ?_ (Graded.sep_intro_at
              (P := iprop(Graded.embed (Islands2.RegXExtra.OpenR (GF := GF) (W := World) (C := C) κ) ∗
                SQ interp l (seat p) c w))
              (Q := Graded.embed (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s))
              (f₁ := f) (f₂ := ∅) (Finset.union_empty f).symm (Finset.disjoint_empty_right f))
            iintro ⟨Hi, HO, HKe, HS⟩
            isplitr [HKe]
            · iapply (Graded.sep_intro_at
                (P := Graded.embed (Islands2.RegXExtra.OpenR (GF := GF) (W := World) (C := C) κ))
                (Q := SQ interp l (seat p) c w) (f₁ := ∅) (f₂ := f)
                (Finset.empty_union f).symm (Finset.disjoint_empty_left f))
              isplitl [HO]
              · rw [Graded.embed_at]
                isplit
                · ipureintro; rfl
                · iexact HO
              · unfold SQ; iframe
            · rw [Graded.embed_at]
              isplit
              · ipureintro; rfl
              · iexact HKe
          exact (sep_mono_left hout).trans <| sep_assoc.1.trans <|
            (sep_mono (sep_mono_right seated_out) (holeLR_close (w := w) (π := .key .edit c p) ⟨hk, hc, hp⟩)).trans
              sep_assoc.1

theorem umLR_put (R : IReq (ii interp)) [Islands2.StoreBindReq GF World C (ii interp)]
    (hU : HeadReq interp) {s : Slot} {c p c' : C} {l : ℚ} :
    (iprop(Hole s (.key .edit c p) ∗ liftI (IslandsTok.LvlR s l p) ∗
      GuardC l (seat p) c' (interp c')) : tProp GF C) ⊢ updOf (UMLR interp) (Key s .edit c' p) := fun w =>
  (sep_mono_left holeLR_open).trans <| wand_elim <| exists_elim fun pin => pure_elim_left fun ⟨hk, _, hp⟩ =>
    wand_intro <| sep_assoc.1.trans <|
      (sep_mono_right (sep_mono_right (guardC_lvl_at hU))).trans <| by
        have hQ : ∀ f, (iprop(Graded.embed (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s) ∗
            GQL interp s l p (seat p) c' w) : LP GF C) f ⊢
            iprop(⌜celled c' ∧ seat c' = seat p ∧ Islands2.Seat.HeadUniq c' f⌝ ∧
              (ii interp c' w f ∗ (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s ∗
                LvlM (GF := GF) (W := World) s l p ∗ Islands2.SeatG0 (GF := GF) l (seat p) c' f))) := fun f =>
          embed_sep_at.1.trans <| by
            unfold GQL
            iintro ⟨HKe, %hφ, Hi, Hl, HS⟩
            isplit
            · ipureintro; exact hφ
            iframe Hi HKe Hl HS
        exact (Islands2.Lodger.put_lawLRS (ii interp) R (w := w) hk hp hQ).trans (UpdG_mono (tokM_mono sep_elim_left))

theorem umLR_lend (R : IReq (ii interp)) [Islands2.StoreBindReq GF World C (ii interp)]
    (hU : HeadReq interp) {a : Atom} {c : C} (p : C) {l : ℚ}
    {κ : Islands2.RegXExtra.OpenCap (GF := GF) (W := World) (C := C)}
    (hκ : Islands2.RegXExtra.OpenOk (GF := GF) (W := World) (C := C) κ a) :
    (iprop(liftI (Islands2.RegXExtra.OpenR (GF := GF) (W := World) (C := C) κ) ∗
        openable a ∗ GuardC l (seat p) c (interp c)) : tProp GF C) ⊢
      updOf (UMLR interp) iprop(liftI (Islands2.RegXExtra.OpenR (GF := GF) (W := World) (C := C) κ) ∗
        ∃ s, ⌜s.atom = a⌝ ∧ (Key s .edit c p ∗ Claim s p ∗ liftI (IslandsTok.LvlR s l p))) :=
  fun w => sep_left_comm.1.trans <| now_sep_elim (ν := fun x => a ∉ x.dead ∧ a ∉ x.hid) fun ⟨ha, hsh⟩ => by
    let Q' : LP GF C := fun f => iprop(⌜celled c ∧ seat c = seat p ∧ Islands2.Seat.HeadUniq c f⌝ ∧
      (interp c w f ∗ (Islands2.RegXExtra.OpenR (GF := GF) (W := World) (C := C) κ ∗
        Islands2.SeatG0 (GF := GF) l (seat p) c f)))
    have hin : (iprop(liftI (Islands2.RegXExtra.OpenR (GF := GF) (W := World) (C := C) κ) ∗
        GuardC l (seat p) c (interp c)) : tProp GF C) w ⊢ Q' := fun f =>
      embed_sep_at.1.trans <| (sep_mono_right (guardC_at hU f)).trans <| by
        unfold GQ Q'
        iintro ⟨HO, %hφ, Hi, HS⟩
        isplitr
        · ipureintro; exact hφ
        iframe Hi HO HS
    refine hin.trans <| (Islands2.Lodger.lend_lawLRS (ii interp) R (w := w) (c := c) (p := p) (l := l) ha hsh hκ
      (Q := Q') (fun _ => .rfl)).trans (UpdG_mono ?_)
    refine exists_elim fun s => pure_elim_left fun hs => ?_
    have hsplit : (Graded.tok (Islands2.End.key s .edit c p)
        iprop(Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s ∗
          Islands2.RegXExtra.OpenR (GF := GF) (W := World) (C := C) κ ∗
          LvlM (GF := GF) (W := World) s l p) : LP GF C) ⊢
        iprop(Graded.tok (Islands2.End.key s .edit c p) (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s) ∗
          Graded.embed (Islands2.RegXExtra.OpenR (GF := GF) (W := World) (C := C) κ) ∗
          Graded.embed (LvlM (GF := GF) (W := World) s l p)) := fun f => by
      rw [Graded.tok_at]
      iintro ⟨%hf, HKe, HO, Hl⟩
      iapply (Graded.sep_intro_at
        (P := Graded.tok (Islands2.End.key s .edit c p) (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s))
        (Q := iprop(Graded.embed (Islands2.RegXExtra.OpenR (GF := GF) (W := World) (C := C) κ) ∗
          Graded.embed (LvlM (GF := GF) (W := World) s l p)))
        (f₁ := f) (f₂ := ∅) (Finset.union_empty f).symm (Finset.disjoint_empty_right f))
      isplitl [HKe]
      · rw [Graded.tok_at]
        isplit
        · ipureintro; exact hf
        · iexact HKe
      · iapply (Graded.sep_intro_at
          (P := Graded.embed (Islands2.RegXExtra.OpenR (GF := GF) (W := World) (C := C) κ))
          (Q := Graded.embed (LvlM (GF := GF) (W := World) s l p))
          (f₁ := ∅) (f₂ := ∅) (Finset.empty_union ∅).symm (Finset.disjoint_empty_left ∅))
        isplitl [HO]
        · rw [Graded.embed_at]
          isplit
          · ipureintro; rfl
          · iexact HO
        · rw [Graded.embed_at]
          isplit
          · ipureintro; rfl
          · iexact Hl
    have h1 : (iprop((Graded.tok (Islands2.End.key s .edit c p)
          (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s) ∗
        Graded.embed (Islands2.RegXExtra.OpenR (GF := GF) (W := World) (C := C) κ) ∗
        Graded.embed (LvlM (GF := GF) (W := World) s l p)) ∗
        Graded.tok (Islands2.End.claim s p) (Islands2.RegXExtra.ClaimExtra (GF := GF) (W := World) (C := C) s)) : LP GF C) ⊢
        iprop(Graded.embed (Islands2.RegXExtra.OpenR (GF := GF) (W := World) (C := C) κ) ∗
          (⌜s.atom = a⌝ ∧ (Graded.tok (Islands2.End.key s .edit c p)
              (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s) ∗
            Graded.tok (Islands2.End.claim s p) (Islands2.RegXExtra.ClaimExtra (GF := GF) (W := World) (C := C) s) ∗
            Graded.embed (LvlM (GF := GF) (W := World) s l p)))) := by
      iintro ⟨⟨Hk, HO, Hl⟩, Hc⟩
      iframe HO
      isplit
      · ipureintro; exact hs
      iframe Hk Hc Hl
    exact (sep_mono_left hsplit).trans <| h1.trans (sep_mono_right ((exists_intro (Ψ := fun s : Slot => (iprop(⌜s.atom = a⌝ ∧
      (Key (GF := GF) s .edit c p ∗ Claim s p ∗ liftI (IslandsTok.LvlR s l p))) : tProp GF C) w) s).trans
        (Pw.exists_at (Φ := fun s : Slot => iprop(⌜s.atom = a⌝ ∧
          (Key (GF := GF) s .edit c p ∗ Claim s p ∗ liftI (IslandsTok.LvlR s l p))))).2))

end BorrowCheck.BL.IslandsI
