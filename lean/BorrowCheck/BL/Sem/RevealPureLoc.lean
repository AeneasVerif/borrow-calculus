module

public import BorrowCheck.BL.Sem.LookRunPureLoc
public import BorrowCheck.BL.Sem.ReadNodePureLoc

@[expose] public noncomputable section

/-! L4, located: REVEAL's pure half — L2 with the look's `KeyRP` (`lookPathK`), and the look's run recording `EndsAt`
    (`LookDom.look_ends`). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris
open Worlds (dead dead_mono)

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K]

def KeyOk (ss : List SStepG) : Prop := ∀ l r, ss = l ++ .key :: r → l.getLast? = some .ref

theorem KeyOk.nil : KeyOk [] := fun l r h => by cases l <;> cases h

theorem KeyOk.head {ss : List SStepG} (h : KeyOk ss) : ss.head? ≠ some .key := fun e => by
  cases ss with
  | nil => cases e
  | cons s ss => cases e; exact absurd (h [] ss rfl) (by simp)

theorem KeyOk.cons {s : SStepG} {ss : List SStepG} (hs : s ≠ .key) (h : KeyOk ss) : KeyOk (s :: ss) := by
  intro l r e
  cases l with
  | nil => cases e; exact absurd rfl hs
  | cons s' l =>
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, e⟩ := e
    cases l with
    | nil => subst e; exact absurd rfl h.head
    | cons x l => rw [List.getLast?_cons_cons]; exact h _ _ e

theorem KeyOk.refKey {ss : List SStepG} (h : KeyOk ss) : KeyOk (.ref :: .key :: ss) := by
  intro l r e
  cases l with
  | nil => cases e
  | cons s l =>
    cases l with
    | nil => simp only [List.nil_append, List.cons_append, List.cons.injEq] at e; obtain ⟨rfl, -⟩ := e; rfl
    | cons s₂ l =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl, e⟩ := e
      cases l with
      | nil => cases (h [] r e)
      | cons x l => rw [List.getLast?_cons_cons, List.getLast?_cons_cons]; exact h _ _ e

/-- L2 with the look's premise `KeyRP`: the path's `key` steps follow a `ref` step. -/
def _root_.BorrowCheck.BL.Share.LookPathK (U : Share CAtom K B) (p : List NStep) : Prop :=
  ∃ ss : List SStepG, KeyOk ss ∧
    ((∃ old, GetAtG old U ss ∧ old.IsCell ∧ SStepG.flatL ss = p) ∨
     (∃ (b : B) (T : Share CAtom K B) (a : CAtom) (L : Layout B) (p₂ : List NStep), Leaf.isRef (K := K) b = true ∧
        GetAtG (.ptr b (.life (.read T) a (.none L))) U ss ∧ p = SStepG.flatL ss ++ .box :: p₂ ∧
        T.NarrowPathL p₂ ∧ ∀ w, U.LiveOn p w → a.atom ∉ w.dead ∧ T.LiveOn p₂ w)) ∧
    ∀ w, U.LiveOn p w → LiveP w U ss

theorem _root_.BorrowCheck.BL.Share.LookPathK.lift {U u : Share CAtom K B} {p p' : List NStep} {pre : List SStepG}
    (hk : ∀ ss, KeyOk ss → KeyOk (pre ++ ss)) (hp : p = SStepG.flatL pre ++ p')
    (hget : ∀ old ss, GetAtG old u ss → GetAtG old U (pre ++ ss))
    (hlive : ∀ w, U.LiveOn p w → u.LiveOn p' w)
    (hlp : ∀ w ss, U.LiveOn p w → LiveP w u ss → LiveP w U (pre ++ ss))
    (ih : u.LookPathK p') : U.LookPathK p := by
  obtain ⟨ss, hko, hc, hl⟩ := ih
  refine ⟨pre ++ ss, hk ss hko, ?_, fun w hw => hlp w ss hw (hl w (hlive w hw))⟩
  rcases hc with ⟨old, hg, hcell, hf⟩ | ⟨b, T, a, L, p₂, hb, hg, hpe, hT, hat⟩
  · exact .inl ⟨old, hget _ _ hg, hcell, by rw [SStepG.flatL_append, hf, hp]⟩
  · exact .inr ⟨b, T, a, L, p₂, hb, hget _ _ hg, by rw [hp, hpe, SStepG.flatL_append, List.append_assoc], hT,
      fun w hw => hat w (hlive w hw)⟩

/-- L2 (LOOK-PATH), with `KeyOk`. -/
theorem _root_.BorrowCheck.BL.Share.NarrowPathL.lookPathK {U : Share CAtom K B} {p : List NStep} (hn : U.NarrowPathL p) :
    U.LookPathK p := by
  induction hn with
  | here h => exact ⟨[], .nil, .inl ⟨_, .nil, h, rfl⟩, fun _ _ => .nil⟩
  | nom hz h => exact ⟨[], .nil, .inl ⟨_, .nil, ⟨hz, h⟩, rfl⟩, fun _ _ => .nil⟩
  | field h _ ih =>
    refine Share.LookPathK.lift (pre := [.tup _]) (fun _ h => h.cons (by simp)) rfl
      (fun _ _ hg => .tup (List.getElem?_eq_getElem h) hg)
      (fun w hw => ⟨fun a ha => hw.1 a (.field h ha), fun a ha => hw.2 a (.field h ha)⟩)
      (fun _ _ _ hl => .tup (List.getElem?_eq_getElem h) hl) ih
  | cfield h _ ih =>
    refine Share.LookPathK.lift (pre := [.con _ _]) (fun _ h => h.cons (by simp)) rfl
      (fun _ _ hg => .con (List.getElem?_eq_getElem h) hg)
      (fun w hw => ⟨fun a ha => hw.1 a (.cfield h ha), fun a ha => hw.2 a (.cfield h ha)⟩)
      (fun _ _ _ hl => .con (List.getElem?_eq_getElem h) hl) ih
  | box hk hp _ ih =>
    refine Share.LookPathK.lift (pre := [.box]) (fun _ h => h.cons (by simp)) rfl (fun _ _ hg => .box hk hp hg)
      (fun w hw => ⟨fun a ha => hw.1 a (.box ha), fun a ha => hw.2 a (.box ha)⟩)
      (fun _ _ _ hl => .box hl) ih
  | @shr b T a L p hk hT _ =>
    exact ⟨[], .nil, .inr ⟨b, T, a, L, p, hk, .nil, rfl, hT,
      fun w hw => ⟨hw.1 a .here, fun a' ha => hw.1 a' (.shr ha), fun a' ha => hw.2 a' (.shr ha)⟩⟩, fun _ _ => .nil⟩
  | @edit b C P a L p hk _ ih =>
    refine Share.LookPathK.lift (pre := [.ref, .key]) (fun _ h => h.refKey) rfl
      (fun _ _ hg => .ref hk rfl (.key hg))
      (fun w hw => ⟨fun a' ha => hw.1 a' (.edit ha), fun a' ha => hw.2 a' (.edit ha)⟩)
      (fun _ _ hw hl => .ref (.key (hw.1 a .editHere) hl)) ih
  | @ended m σ p _ ih =>
    refine Share.LookPathK.lift (pre := [.loan]) (fun _ h => h.cons (by simp)) rfl (fun _ _ hg => .loan hg)
      (fun w hw => ⟨fun a ha => hw.1 a (.ended ha), fun a ha => hw.2 a (.ended ha)⟩)
      (fun _ _ hw hl => .loan (hw.2 m .here) hl) ih
  | shown _ ih =>
    refine Share.LookPathK.lift (pre := [.shr]) (fun _ h => h.cons (by simp)) rfl (fun _ _ hg => .shr hg)
      (fun w hw => ⟨fun a ha => hw.1 a (.shown ha), fun a ha => hw.2 a (.shown ha)⟩)
      (fun _ _ _ hl => .shr hl) ih
  | @owner C P F a m p _ ih =>
    refine Share.LookPathK.lift (pre := [.own]) (fun _ h => h.cons (by simp)) rfl (fun _ _ hg => .own hg)
      (fun w hw => ⟨fun a' ha => hw.1 a' (.owner ha), fun a' ha => hw.2 a' (.owner ha)⟩)
      (fun _ _ hw hl => .own (hw.1 a .ownerHere) hl) ih

/-- The cell's tags are distinct (`EndsAt.here`'s premise, bpure). -/
def _root_.BorrowCheck.BL.Share.TagsNodup : Share CAtom K B → Prop
  | .variant _ alts => (alts.map Prod.fst).Nodup
  | .nom b kc ats σs => ((Leaf.unfold b kc ats σs).map Prod.fst).Nodup
  | _ => True

/-- The link of a live key / owner atom crossed: `Lk e a`. -/
def LinkW (w : World) (e a : CAtom) : Prop := ∀ u : World, w ≤ u → dead u e = true → dead u a = true

theorem EndsAt.cell {N : CAtom → Prop} {Lk : CAtom → CAtom → Prop} {old : Share CAtom K B} {b' : B} {k : Nat}
    {xs : List (Share CAtom K B)} (hc : old.IsCell) (hnd : old.TagsNodup) :
    EndsAt N Lk (.variant b' [(k, xs)]) old [] k := by
  cases old with
  | variant b alts => exact .here hnd
  | nom b kc ats σs => exact .nom hc.1 (.here hnd)
  | _ => exact hc.elim

private theorem set_getElem_self'' {α : Type} {xs : List α} {i : Nat} {x : α} (h : i < (xs.set i x).length) :
    (xs.set i x)[i] = x := by simp

section Run

variable {w : World} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}
  {E : Share CAtom K B × Loc → Prop}

/-- LOOK (C6), the pure half with the record: as `LookDom.look`, and at a one-alternative end the walk's record
    `EndsAt` of the unfolding (dead owners in `D`, links of the live key / owner atoms). -/
theorem LookDom.look_ends (hD : ∀ a, D a → a ∈ w.dead) (hfun : ∀ t c₁ c₂, L t c₁ → L t c₂ → c₁ = c₂)
    (hE : ∀ c, E c → c.1.isNone = false) {c : Share CAtom K B × Loc} {U : Share CAtom K B} {ss : List SStepG}
    (h : LookDom w L D E c U ss) {old : Share CAtom K B} (hG : GetAtG old U ss)
    (ho : old.hollow (dead w) = false) (hc : old.IsCell) (hnd : old.TagsNodup) (hl : LookInv L D w c U) :
    ∃ R' z ℓz, ResC w L D c R' ∧ STKg w (fun e : CAtom => D e.atom) R' U ss z ∧ LookInv L D w (z, ℓz) old ∧
      E (z, ℓz) ∧ ∀ (b' : B) (k : Nat) (xs : List (Share CAtom K B)), z = .variant b' [(k, xs)] →
        EndsAt (fun e : CAtom => D e.atom) (LinkW w) R' U (SStepG.flatL ss) k := by
  induction h generalizing old with
  | stop he =>
    cases hG
    exact ⟨_, _, _, .keep, .nil, hl, he, fun _ _ _ e => e ▸ EndsAt.cell hc hnd⟩
  | pin _ ih =>
    obtain ⟨R, z, ℓz, hR, hK, hz, he, hA⟩ := ih hG ho hc hnd hl.pin
    exact ⟨_, z, ℓz, .pin hR, .pin hK, hz, he, fun b k xs e => .pin (hA b k xs e)⟩
  | lend _ ih =>
    obtain ⟨R, z, ℓz, hR, hK, hz, he, hA⟩ := ih hG ho hc hnd hl.lend
    exact ⟨_, z, ℓz, .lend hR, .lend hK, hz, he, fun b k xs e => .lend (hA b k xs e)⟩
  | @claim t P U ss c' ℓ hdt hcl' hcl hsat _ ih =>
    obtain ⟨R, z, ℓz, hR, hK, hz, he, hA⟩ :=
      ih hG ho hc hnd (LookInv.claim hfun (dead_of_D hD hdt) hcl' hsat.lookInv hl)
    obtain ⟨R₀, h₀, hle₀⟩ := hsat
    have hlay : R.layout = P.layout :=
      (ResF.layout (ResC.res hR)).symm.trans ((ResF.layout h₀).trans (layout_eq_of_leHf hle₀))
    exact ⟨R, z, ℓz, .claim hdt hcl' hcl hlay (STKgQ.not_none hK (hE _ he)) hR ⟨R₀, h₀, hle₀⟩, hK, hz, he, hA⟩
  | cont hde _ ih =>
    obtain ⟨R, z, ℓz, hR, hK, hz, he, hA⟩ := ih hG ho hc hnd (hl.cont (dead_of_D hD hde))
    exact ⟨_, z, ℓz, .editD hde .keep hR, .cont hde hK, hz, he, fun b k xs e => .cont hde (hA b k xs e)⟩
  | loan hm _ ih =>
    cases hG with
    | loan hG' =>
      obtain ⟨R, z, ℓz, hR, hK, hz, he, hA⟩ := ih hG' ho hc hnd ((LookInv.dead_right_iff hm).1 hl)
      exact ⟨R, z, ℓz, hR, .loan hm hK, hz, he, fun b k xs e => .ended (hA b k xs e)⟩
  | shr _ ih =>
    cases hG with
    | shr hG' =>
      obtain ⟨R, z, ℓz, hR, hK, hz, he, hA⟩ := ih hG' ho hc hnd (LookInv.show_right_iff.1 hl)
      exact ⟨R, z, ℓz, hR, .shr hK, hz, he, fun b k xs e => .shown (hA b k xs e)⟩
  | @tup σs Us i u ss ℓ hi hu _ ih =>
    cases hG with
    | tup hu' hG' =>
      rw [hu] at hu'; cases hu'
      obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hu
      obtain ⟨-, hf⟩ := LookInv.tuple hl
      obtain ⟨R, z, ℓz, hR, hK, hz, he, hA⟩ := ih hG' ho hc hnd (hf i hi hi')
      refine ⟨.tuple (σs.set i R), z, ℓz, .tuple (by simp) fun j h₁ h₂ => ?_,
        .tup (by simpa using hi) hu (by rw [set_getElem_self'']; exact hK), hz, he, fun b k xs e => ?_⟩
      · by_cases e : j = i
        · subst e; rw [set_getElem_self'']; exact hR
        · rw [List.getElem_set_ne (Ne.symm e)]; exact .keep
      · simp only [SStepG.flatL_cons, SStepG.flat, List.singleton_append]
        exact .field hi' (by simpa using hi) (by rw [set_getElem_self'']; exact hA b k xs e)
  | @con σs us b n j u ss ℓ hj hu _ ih =>
    cases hG with
    | con hu' hG' =>
      rw [hu] at hu'; cases hu'
      obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hu
      obtain ⟨-, -, -, hf⟩ := LookInv.con_one hl
      obtain ⟨R, z, ℓz, hR, hK, hz, he, hA⟩ := ih hG' ho hc hnd (hf j hj hj')
      refine ⟨.variant b [(n, σs.set j R)], z, ℓz, .con (by simp) fun i h₁ h₂ => ?_,
        .con (by simpa using hj) hu (by rw [set_getElem_self'']; exact hK), hz, he, fun b' k xs e => ?_⟩
      · by_cases e : i = j
        · subst e; rw [set_getElem_self'']; exact hR
        · rw [List.getElem_set_ne (Ne.symm e)]; exact .keep
      · simp only [SStepG.flatL_cons, SStepG.flat, List.singleton_append]
        exact .cfield hj' (by simpa using hj) (by rw [set_getElem_self'']; exact hA b' k xs e)
  | box hk hy _ ih =>
    cases hG with
    | box _ _ hG' =>
      rcases LookInv.ptr hy hl with hh | ⟨-, r | ⟨hr, -⟩⟩
      · simp [Share.hollow, hk] at hh
      · obtain ⟨R, z, ℓz, hR, hK, hz, he, hA⟩ := ih hG' ho hc hnd r
        refine ⟨_, z, ℓz, .ptr hy hR, .box hk (.pin hK), hz, he, fun b k xs e => ?_⟩
        simp only [SStepG.flatL_cons, SStepG.flat, List.singleton_append]
        exact .box (.pin (hA b k xs e))
      · rw [hk] at hr; cases hr
  | ref hk hy hd' ih =>
    cases hG with
    | ref _ _ hG' =>
      obtain ⟨-, r⟩ := LookInv.ptr_live hy (hd'.bound_hollow hG' ho) hl
      obtain ⟨R, z, ℓz, hR, hK, hz, he, hA⟩ := ih hG' ho hc hnd r
      refine ⟨_, z, ℓz, .ptr hy hR, .ref hk (.pin hK), hz, he, fun b k xs e => ?_⟩
      simp only [SStepG.flatL_cons, SStepG.flat, List.singleton_append]
      exact .box (.pin (hA b k xs e))
  | key he' ha' _ ih =>
    cases hG with
    | key hG' =>
      obtain ⟨-, hlk, r⟩ := LookInv.key ha' hl
      obtain ⟨R, z, ℓz, hR, hK, hz, he, hA⟩ := ih hG' ho hc hnd r
      refine ⟨_, z, ℓz, .edit hR, .key ha' he' hK, hz, he, fun b k xs e => ?_⟩
      simp only [SStepG.flatL_cons, SStepG.flat, List.nil_append]
      exact .owner hlk (hA b k xs e)
  | own he' ha' hκ _ ih =>
    cases hG with
    | own hG' =>
      obtain ⟨hlk, r⟩ := LookInv.own hD he' hκ ha' hl
      obtain ⟨R, z, ℓz, hR, hK, hz, he, hA⟩ := ih hG' ho hc hnd r
      refine ⟨_, z, ℓz, .edit hR, .own ha' he' hκ trivial hK, hz, he, fun b k xs e => ?_⟩
      simp only [SStepG.flatL_cons, SStepG.flat, List.nil_append]
      exact .owner hlk (hA b k xs e)

/-- The look's run with its leaf replaceable and its record: any consistent unfolding `z'` of the leaf with a record
    `EndsAt z' old q k` is reached by a consistent unfolding of the stored code recording `EndsAt` along `⌊ss⌋ ++ q`
    (NEST: the leaf is the pinned pointer to the read node; REVEAL's next level supplies `q = box :: p₂`). -/
theorem LookDom.look_ends_plug (hD : ∀ a, D a → a ∈ w.dead) (hfun : ∀ t c₁ c₂, L t c₁ → L t c₂ → c₁ = c₂)
    {c : Share CAtom K B × Loc} {U : Share CAtom K B} {ss : List SStepG}
    (h : LookDom w L D E c U ss) {old : Share CAtom K B} (hG : GetAtG old U ss)
    (ho : old.hollow (dead w) = false) (hl : LookInv L D w c U) :
    ∃ z ℓz, LookInv L D w (z, ℓz) old ∧ E (z, ℓz) ∧
      ∀ (z' : Share CAtom K B) (q : List NStep) (k : Nat), ResC w L D (z, ℓz) z' → z'.isNone = false →
        EndsAt (fun e : CAtom => D e.atom) (LinkW w) z' old q k →
        ∃ R', ResC w L D c R' ∧ STKg w (fun e : CAtom => D e.atom) R' U ss z' ∧ EndsAt (fun e : CAtom => D e.atom) (LinkW w) R' U (SStepG.flatL ss ++ q) k := by
  induction h generalizing old with
  | stop he =>
    cases hG
    exact ⟨_, _, hl, he, fun z' q k hz' _ hA => ⟨z', hz', .nil, by rw [show SStepG.flatL [] = [] from rfl, List.nil_append]; exact hA⟩⟩
  | pin _ ih =>
    obtain ⟨z, ℓz, hz, he, hp⟩ := ih hG ho hl.pin
    exact ⟨z, ℓz, hz, he, fun z' q k h1 h2 h3 =>
      let ⟨R, hR, hK, hA⟩ := hp z' q k h1 h2 h3; ⟨_, .pin hR, .pin hK, .pin hA⟩⟩
  | lend _ ih =>
    obtain ⟨z, ℓz, hz, he, hp⟩ := ih hG ho hl.lend
    exact ⟨z, ℓz, hz, he, fun z' q k h1 h2 h3 =>
      let ⟨R, hR, hK, hA⟩ := hp z' q k h1 h2 h3; ⟨_, .lend hR, .lend hK, .lend hA⟩⟩
  | @claim t P U ss c' ℓ hdt hc hcl hsat _ ih =>
    obtain ⟨z, ℓz, hz, he, hp⟩ := ih hG ho (LookInv.claim hfun (dead_of_D hD hdt) hc hsat.lookInv hl)
    obtain ⟨R₀, h₀, hle₀⟩ := hsat
    refine ⟨z, ℓz, hz, he, fun z' q k h1 h2 h3 => ?_⟩
    obtain ⟨R, hR, hK, hA⟩ := hp z' q k h1 h2 h3
    have hlay : R.layout = P.layout :=
      (ResF.layout (ResC.res hR)).symm.trans ((ResF.layout h₀).trans (layout_eq_of_leHf hle₀))
    exact ⟨R, .claim hdt hc hcl hlay (STKgQ.not_none hK h2) hR ⟨R₀, h₀, hle₀⟩, hK, hA⟩
  | cont hde _ ih =>
    obtain ⟨z, ℓz, hz, he, hp⟩ := ih hG ho (hl.cont (dead_of_D hD hde))
    exact ⟨z, ℓz, hz, he, fun z' q k h1 h2 h3 => let ⟨R, hR, hK, hA⟩ := hp z' q k h1 h2 h3;
      ⟨_, .editD hde .keep hR, .cont hde hK, .cont hde hA⟩⟩
  | loan hm _ ih =>
    cases hG with
    | loan hG' =>
      obtain ⟨z, ℓz, hz, he, hp⟩ := ih hG' ho ((LookInv.dead_right_iff hm).1 hl)
      exact ⟨z, ℓz, hz, he, fun z' q k h1 h2 h3 => let ⟨R, hR, hK, hA⟩ := hp z' q k h1 h2 h3;
        ⟨R, hR, .loan hm hK, by simpa [SStepG.flatL_cons, SStepG.flat] using EndsAt.ended hA⟩⟩
  | shr _ ih =>
    cases hG with
    | shr hG' =>
      obtain ⟨z, ℓz, hz, he, hp⟩ := ih hG' ho (LookInv.show_right_iff.1 hl)
      exact ⟨z, ℓz, hz, he, fun z' q k h1 h2 h3 => let ⟨R, hR, hK, hA⟩ := hp z' q k h1 h2 h3;
        ⟨R, hR, .shr hK, by simpa [SStepG.flatL_cons, SStepG.flat] using EndsAt.shown hA⟩⟩
  | @tup σs Us i u ss ℓ hi hu _ ih =>
    cases hG with
    | tup hu' hG' =>
      rw [hu] at hu'; cases hu'
      obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hu
      obtain ⟨-, hf⟩ := LookInv.tuple hl
      obtain ⟨z, ℓz, hz, he, hp⟩ := ih hG' ho (hf i hi hi')
      refine ⟨z, ℓz, hz, he, fun z' q k h1 h2 h3 => ?_⟩
      obtain ⟨R, hR, hK, hA⟩ := hp z' q k h1 h2 h3
      refine ⟨.tuple (σs.set i R), .tuple (by simp) fun j h₁ h₂ => ?_,
        .tup (by simpa using hi) hu (by rw [set_getElem_self'']; exact hK), ?_⟩
      · by_cases e : j = i
        · subst e; rw [set_getElem_self'']; exact hR
        · rw [List.getElem_set_ne (Ne.symm e)]; exact .keep
      · simp only [SStepG.flatL_cons, SStepG.flat, List.cons_append]
        exact .field hi' (by simpa using hi) (by rw [set_getElem_self'']; exact hA)
  | @con σs us b n j u ss ℓ hj hu _ ih =>
    cases hG with
    | con hu' hG' =>
      rw [hu] at hu'; cases hu'
      obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hu
      obtain ⟨-, -, -, hf⟩ := LookInv.con_one hl
      obtain ⟨z, ℓz, hz, he, hp⟩ := ih hG' ho (hf j hj hj')
      refine ⟨z, ℓz, hz, he, fun z' q k h1 h2 h3 => ?_⟩
      obtain ⟨R, hR, hK, hA⟩ := hp z' q k h1 h2 h3
      refine ⟨.variant b [(n, σs.set j R)], .con (by simp) fun i h₁ h₂ => ?_,
        .con (by simpa using hj) hu (by rw [set_getElem_self'']; exact hK), ?_⟩
      · by_cases e : i = j
        · subst e; rw [set_getElem_self'']; exact hR
        · rw [List.getElem_set_ne (Ne.symm e)]; exact .keep
      · simp only [SStepG.flatL_cons, SStepG.flat, List.cons_append]
        exact .cfield hj' (by simpa using hj) (by rw [set_getElem_self'']; exact hA)
  | box hk hy _ ih =>
    cases hG with
    | box _ _ hG' =>
      rcases LookInv.ptr hy hl with hh | ⟨-, r | ⟨hr, -⟩⟩
      · simp [Share.hollow, hk] at hh
      · obtain ⟨z, ℓz, hz, he, hp⟩ := ih hG' ho r
        refine ⟨z, ℓz, hz, he, fun z' q k h1 h2 h3 => ?_⟩
        obtain ⟨R, hR, hK, hA⟩ := hp z' q k h1 h2 h3
        refine ⟨_, .ptr hy hR, .box hk (.pin hK), ?_⟩
        simp only [SStepG.flatL_cons, SStepG.flat, List.cons_append]
        exact .box (.pin hA)
      · rw [hk] at hr; cases hr
  | ref hk hy hd' ih =>
    cases hG with
    | ref _ _ hG' =>
      obtain ⟨-, r⟩ := LookInv.ptr_live hy (hd'.bound_hollow hG' ho) hl
      obtain ⟨z, ℓz, hz, he, hp⟩ := ih hG' ho r
      refine ⟨z, ℓz, hz, he, fun z' q k h1 h2 h3 => ?_⟩
      obtain ⟨R, hR, hK, hA⟩ := hp z' q k h1 h2 h3
      refine ⟨_, .ptr hy hR, .ref hk (.pin hK), ?_⟩
      simp only [SStepG.flatL_cons, SStepG.flat, List.cons_append]
      exact .box (.pin hA)
  | key he' ha' _ ih =>
    cases hG with
    | key hG' =>
      obtain ⟨-, hlk, r⟩ := LookInv.key ha' hl
      obtain ⟨z, ℓz, hz, he, hp⟩ := ih hG' ho r
      refine ⟨z, ℓz, hz, he, fun z' q k h1 h2 h3 => ?_⟩
      obtain ⟨R, hR, hK, hA⟩ := hp z' q k h1 h2 h3
      refine ⟨_, .edit hR, .key ha' he' hK, ?_⟩
      simp only [SStepG.flatL_cons, SStepG.flat, List.nil_append]
      exact .owner hlk hA
  | own he' ha' hκ _ ih =>
    cases hG with
    | own hG' =>
      obtain ⟨hlk, r⟩ := LookInv.own hD he' hκ ha' hl
      obtain ⟨z, ℓz, hz, he, hp⟩ := ih hG' ho r
      refine ⟨z, ℓz, hz, he, fun z' q k h1 h2 h3 => ?_⟩
      obtain ⟨R, hR, hK, hA⟩ := hp z' q k h1 h2 h3
      refine ⟨_, .edit hR, .own ha' he' hκ trivial hK, ?_⟩
      simp only [SStepG.flatL_cons, SStepG.flat, List.nil_append]
      exact .owner hlk hA

end Run

section Narrow

/-- `k` is a tag of the cell. -/
def _root_.BorrowCheck.BL.Share.HasTag : Share CAtom K B → Nat → Prop
  | .variant _ alts, k => ∃ σs, (k, σs) ∈ alts
  | .nom b kc ats σs, k => NomAlt.allZero (Leaf.unfoldEx b kc ats σs) = true ∧ ∃ xs, (k, xs) ∈ Leaf.unfold b kc ats σs
  | _, _ => False

/-- The bound narrowed along `⌊ss⌋` at a tag of the cell `GetAtG` reaches. -/
theorem _root_.BorrowCheck.BL.GetAtG.narrowAt {old U : Share CAtom K B} {ss : List SStepG} (h : GetAtG old U ss) {k : Nat}
    (ht : old.HasTag k) : ∃ U', U.NarrowAt (SStepG.flatL ss) k U' := by
  induction h with
  | nil =>
    cases old with
    | variant b alts => obtain ⟨σs, h⟩ := ht; exact ⟨_, .here h⟩
    | nom b kc ats σs => obtain ⟨hz, xs, h⟩ := ht; exact ⟨_, .nom hz (.here h)⟩
    | _ => exact ht.elim
  | @tup Us i u P hu _ ih =>
    obtain ⟨u', hu'⟩ := ih
    have hi : i < Us.length := (List.getElem?_eq_some_iff.1 hu).1
    have e : Us[i] = u := (List.getElem?_eq_some_iff.1 hu).2
    exact ⟨_, by rw [SStepG.flatL_cons]; exact .field hi (e ▸ hu')⟩
  | @con b n us j u P hu _ ih =>
    obtain ⟨u', hu'⟩ := ih
    have hi : j < us.length := (List.getElem?_eq_some_iff.1 hu).1
    have e : us[j] = u := (List.getElem?_eq_some_iff.1 hu).2
    exact ⟨_, by rw [SStepG.flatL_cons]; exact .cfield hi (e ▸ hu')⟩
  | box _ _ _ ih => obtain ⟨u', hu'⟩ := ih; exact ⟨_, by rw [SStepG.flatL_cons]; exact .box hu'⟩
  | ref _ _ _ ih => obtain ⟨u', hu'⟩ := ih; exact ⟨_, by rw [SStepG.flatL_cons]; exact .box hu'⟩
  | loan _ ih => obtain ⟨u', hu'⟩ := ih; exact ⟨_, by rw [SStepG.flatL_cons]; exact .ended hu'⟩
  | shr _ ih => obtain ⟨u', hu'⟩ := ih; exact ⟨_, by rw [SStepG.flatL_cons]; exact .shown hu'⟩
  | key _ ih => obtain ⟨u', hu'⟩ := ih; exact ⟨_, by rw [SStepG.flatL_cons]; exact .owner hu'⟩
  | own _ ih => obtain ⟨u', hu'⟩ := ih; exact ⟨_, by rw [SStepG.flatL_cons]; exact .owner hu'⟩

theorem LookInv.hasTag {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop} {w : World} {b b' : B} {m : Nat}
    {σs : List (Share CAtom K B)} {ℓz : Loc} {old : Share CAtom K B} {alts : List (Nat × List (Share CAtom K B))}
    (ho : old.hdR (dead w) = .variant b alts) (hc : old.IsCell)
    (hz : LookInv L D w (.variant b' [(m, σs)], ℓz) old) : old.HasTag m := by
  obtain ⟨R, hR, hle⟩ := hz
  have hm := leR_iff.1 hle w le_rfl
  rw [ho] at hm
  cases hR <;> simp [Share.hdR, Head.MatchR, Head.MatchS, Head.hollow] at hm
  all_goals
    obtain ⟨-, x, hx, -⟩ := hm
    cases old with
    | variant b₀ alts₀ =>
      cases alts₀ with
      | nil => cases ho
      | cons a₀ r₀ => simp only [Share.hdR] at ho; cases ho; exact ⟨x, hx⟩
    | nom b₀ kc ats σs₀ =>
      obtain ⟨hz, -⟩ := hc
      rw [Share.hdR_nom hz] at ho
      refine ⟨hz, ?_⟩
      show ∃ xs, (m, xs) ∈ Leaf.unfold b₀ kc ats σs₀
      generalize Leaf.unfold b₀ kc ats σs₀ = us at ho
      cases us with
      | nil => cases ho
      | cons a₀ r₀ => simp only [Share.hdR] at ho; cases ho; exact ⟨x, hx⟩
    | _ => exact hc.elim

end Narrow

section Pointee

variable {w : World} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}

theorem LookInv.unpin : ∀ {σ U : Share CAtom K B} {ℓ : Loc}, LookInv L D w (σ, ℓ) U → LookInv L D w (σ.unpin, ℓ) U
  | .pin _ _, _, _, h => by simpa [Share.unpin] using LookInv.unpin (LookInv.pin h)
  | .val _, _, _, h | .empty _, _, _, h | .tuple _, _, _, h | .variant _ _, _, _, h | .ptr _ _, _, _, h
  | .none _, _, _, h | .life _ _ _, _, _, h | .nom _ _ _ _, _, _, h | .fn _ _ _, _, _, h | .ex _ _, _, _, h => h

theorem LookInv.none_rd {T₀ : Share CAtom K B} {a : Slot} {L₀ L₁ : Layout B} {ℓ : Loc} (ha : dead w a = false)
    (h : LookInv L D w (.none L₁, ℓ) (.life (.read T₀) a (.none L₀))) : False := by
  obtain ⟨R, hR, hle⟩ := h
  rw [ResF.inv_noneLeaf hR] at hle
  rcases leR_iff.1 hle w le_rfl with ⟨h, -⟩ | m
  · simp [Share.hdR, Head.hollow, ha] at h
  · simp [Share.hdR, Head.MatchS, ha] at m

/-- Case 4's level-1 end: below the pins of a reference to a live reader, the pointee is a read node. -/
theorem LookInv.rd_pointee (hD : ∀ a, D a → a ∈ w.dead) {X T₀ : Share CAtom K B} {a : Slot} {L₀ : Layout B} {ℓ : Loc}
    (ha : dead w a = false)
    (hp : X.RefPointee = true) (h : LookInv L D w (X, ℓ) (.life (.read T₀) a (.none L₀))) :
    ∃ ρ a₀ L₁, X.unpin = .life (.read ρ) a₀ (.none L₁) := by
  have h' := LookInv.unpin h
  rcases Share.refPointee_unpin_cases X hp with ⟨C, P, e, L₁, hX⟩ | ⟨ρ, a₀, L₁, hX⟩ | ⟨L₁, hX⟩
  · rw [hX] at h'
    cases he : dead w e
    · obtain ⟨R, hR, hle⟩ := h'
      have m := leR_iff.1 hle w le_rfl
      rcases ResF.inv_edit hR with rfl | ⟨R_C, rfl, _⟩ | ⟨R_C, R_σ, rfl, hd, _, _⟩
      · simp [Share.hdR, Head.MatchR, Head.MatchS, Head.hollow, Share.hollow, ha, he] at m
      · simp [Share.hdR, Head.MatchR, Head.MatchS, Head.hollow, Share.hollow, ha, he] at m
      · rw [World.dead_iff.2 (hD _ hd)] at he; cases he
    · exact (LookInv.none_rd ha (LookInv.cont he h')).elim
  · exact ⟨ρ, a₀, L₁, hX⟩
  · rw [hX] at h'; exact (LookInv.none_rd ha h').elim

end Pointee

end BorrowCheck.BL.ResCore
