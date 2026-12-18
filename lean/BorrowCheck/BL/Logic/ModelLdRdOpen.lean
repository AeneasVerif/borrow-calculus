module

public import BorrowCheck.BL.Logic.ModelLdRd

@[expose] public section

/-! The reads on the lodger's registry (the port of `RegI4` / `RegIFzOpen`): each push is the step `take` at a view
    port, each pop the step `put` there, both kept by THEOREM N. I-5 `fz_open` walks the lock of a current
    certificate from its root (Z1), consuming `RdN n`; the ticket's epoch is `n`. `unread` returns `RdN n`. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)

namespace Lodger

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C]
  [RegLG GF C] [Liens W C]

/-- A read in progress, opened from a registry with outside ends `O₀` and the lodger's fields of `ls₀`. -/
structure RdSt (w : W) (V : NMap C) (O₀ : Finset (End C)) (ls₀ ls : LSt W C) (H : NMap (Pin W C))
    (θ : List (Slot × Pin W C)) : Prop where
  w : ls.st.w = w
  inv : LInvV ls
  agree : Agree ls.st H V
  rt : ls.st.rt = θ.map (·.1)
  O : ls.st.O = O₀ ∪ bset C (θ.map (·.1))
  disj : Disjoint O₀ (bset C (θ.map (·.1)))
  ep : ls.ep = ls₀.ep
  I : ls.I = ls₀.I
  F : ls.F = ls₀.F
  opn : ls.opn = ls₀.opn
  holes : ∀ yp ∈ θ, get? H (yp.1.hk true) = some yp.2

/-- Every node of `M` is in place with its content. -/
def WalkOK (st : St W C) (M : List (Seat.Cert C)) : Prop :=
  ∀ x ∈ M, ∃ i, st.get x.1 = some i ∧ Seat.HS i x.2.2.1 x.2.2.2

variable (interp : C → W → LPropI GF C) in
/-- The registry's resources a read moves. -/
def Opn (P_O : Finset (End C)) (w : W) (ls : LSt W C) (H : NMap (Pin W C)) : IProp GF :=
  iprop(contents interp w ls.st ∗ ghost_map_auth (RegG.γH GF) (DFrac.own 1) H ∗ RegX.XP P_O ls.st)

omit [IWorld W] [Codes W C] [RegG GF W C] [RegX GF W C] [Liens W C] in
theorem wrN_clash {n m : Nat} {S T : List Slot} :
    ⊢ WrN (GF := GF) (C := C) n S -∗ WrN (GF := GF) (C := C) m T -∗ False := by
  rw [wrN_capE, wrN_capE]; exact capE_clash

variable [Laws W C] [LienLaws W C] [RegXRd GF W C] {interp : C → W → LPropI GF C}

/-- One push: a stored island the read may enter is taken at its view port. -/
theorem push_open {P_O : Finset (End C)} {w : W} {V : NMap C} {O₀ : Finset (End C)} {ls₀ ls : LSt W C}
    {H : NMap (Pin W C)} {θ : List (Slot × Pin W C)} {M : List (Seat.Cert C)} {y : Slot} {j : Isl C}
    {c : C} {f : Finset (End C)} (hPO : P_O ⊆ O₀)
    (hS : RdSt w V O₀ ls₀ ls H θ) (hM : WalkOK ls.st M) (hj : ls.st.get y = some j) (hjs : j.stage = .stored c f)
    (hpush : ls.st.PushOK y) :
    ⊢ Opn interp P_O w ls H -∗ holesI θ -∗ readsI interp w θ -∗
      |==> ∃ (ls' : LSt W C) (H' : NMap (Pin W C)),
        ⌜RdSt w V O₀ ls₀ ls' H' ((y, ⟨j, c, f, w⟩) :: θ) ∧ WalkOK ls'.st M⌝ ∗
        Opn interp P_O w ls' H' ∗ holesI ((y, ⟨j, c, f, w⟩) :: θ) ∗ readsI interp w ((y, ⟨j, c, f, w⟩) :: θ) := by
  obtain ⟨hw, hL, hA, hrt, hO, hd, hep, hI, hF, hopn, hθ⟩ := hS
  subst hw
  have hP := hL.inv.part
  have hpre : ls.st.TakePre y j (.view c) c f := ⟨trivial, hj, hjs, hpush⟩
  set j' : Isl C := { j with stage := Port.after c f (Port.view c), keyed := Port.keyedAfter j.keyed (Port.view c) }
  have htab : (ls.st.take y j (.view c) c f).tab = (ls.st.set y j').tab := rfl
  have htabN : (ls.st.take y j (.view c) c f).tab = (ls.nv.st.set y j').tab := rfl
  have hget := St.get_upd hj htab
  have hH1 : get? H (y.hk true) = none := no_hole hA hj hjs true
  have hy : y ∉ θ.map (·.1) := fun h => by
    obtain ⟨⟨y', p⟩, hp, rfl⟩ := List.mem_map.1 h
    have := hθ _ hp
    simp only at this
    rw [hH1] at this; cases this
  have hbO : End.busy y ∉ ls.st.O := fun h' => by
    obtain ⟨k, hk, ho⟩ := (hP.busy_out y).1.1 h'
    change ls.st.get y = some k at hk
    rw [hj] at hk; cases hk; rw [hjs] at ho; cases ho
  have hO' : (ls.st.take y j (.view c) c f).O = O₀ ∪ bset C (y :: θ.map (·.1)) := by
    show ls.st.O \ Port.toks y j (.view c) ∪ Port.release f (.view c) ∪
      (if Port.keeps (C := C) (.view c) then {.busy y} else ∅) = _
    simp only [Port.toks, Port.release, Port.keeps, ite_true, Finset.sdiff_empty, Finset.union_empty, hO,
      bset_cons (y := y)]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hd' : Disjoint O₀ (bset C (y :: θ.map (·.1))) := by
    rw [bset_cons]
    exact Finset.disjoint_insert_right.2 ⟨fun h => hbO (by rw [hO]; exact Finset.mem_union_left _ h), hd⟩
  have hA' : Agree (ls.st.take y j (.view c) c f) (insert H (y.hk true) ⟨j, c, f, ls.st.w⟩) V :=
    agree_other hA hj hget rfl rfl _
      (fun t r ht => by
        rw [LawfulPartialMap.get?_insert, ite_eq_right (fun e => ht (Slot.hk_inj.1 e).1.symm)])
      (fun r q hq => by
        rw [LawfulPartialMap.get?_insert] at hq
        by_cases hr : r = true
        · subst hr; rw [ite_eq_left rfl] at hq; obtain rfl := Option.some.inj hq
          exact ⟨j', by rw [hget, ite_eq_left rfl], rfl, rfl, .inr ⟨rfl, rfl, IWorld.le_refl _⟩⟩
        · rw [ite_eq_right (fun e => hr (Slot.hk_inj.1 e).2.symm), no_hole hA hj hjs r] at hq; cases hq)
  have hW' : WalkOK (ls.st.take y j (.view c) c f) M := fun x hx => by
    obtain ⟨i, hi, hc⟩ := hM x hx
    by_cases hxy : x.1 = y
    · have hc' : Seat.HS j x.2.2.1 x.2.2.2 := by rw [hxy, hj] at hi; cases hi; exact hc
      obtain ⟨h1, h2⟩ := hs_eq (.inl hjs) hc'
      refine ⟨j', by rw [hget, ite_eq_left hxy], .inr ?_⟩
      show Port.after c f (Port.view c) = _
      rw [h1, h2]; rfl
    · exact ⟨i, by rw [hget, ite_eq_right hxy]; exact hi, hc⟩
  have hS' : RdSt ls.st.w V O₀ ls₀ (ls.withSt (ls.st.take y j (.view c) c f))
      (insert H (y.hk true) ⟨j, c, f, ls.st.w⟩) ((y, ⟨j, c, f, ls.st.w⟩) :: θ) :=
    { w := rfl
      inv := theorem_N hL (.take _ _ _ _ _ hpre)
      agree := hA'
      rt := by show y :: ls.st.rt = _; rw [hrt]; rfl
      O := hO'
      disj := hd'
      ep := hep
      I := hI
      F := hF
      opn := hopn
      holes := fun yp hyp => by
        rcases List.mem_cons.1 hyp with rfl | hyp
        · rw [LawfulPartialMap.get?_insert, ite_eq_left rfl]
        · rw [LawfulPartialMap.get?_insert, ite_eq_right (fun e => hy (by
            rw [(Slot.hk_inj.1 e).1]; exact List.mem_map.2 ⟨yp, hyp, rfl⟩))]
          exact hθ yp hyp }
  have hc := contents_upd (interp := interp) (w := ls.st.w) hP hj htabN
  have hci : cont interp ls.st.w (some j) = interp c ls.st.w f := by simp [cont, hjs]
  have hci' : cont interp ls.st.w (some j') = emp := by simp [cont, j', Port.after]
  rw [hci, hci'] at hc
  have hc' : contents interp ls.st.w ls.st ⊢
      contents interp ls.st.w (ls.withSt (ls.st.take y j (.view c) c f)).st ∗ interp c ls.st.w f :=
    sep_emp.2.trans hc
  have hX : (RegX.XP P_O ls.st : IProp GF) ⊢ |==> RegX.XP P_O (ls.withSt (ls.st.take y j (.view c) c f)).st :=
    RegXRd.rd_take hL hpre (hPO.trans (hO ▸ Finset.subset_union_left))
  unfold Opn
  iintro ⟨Hc, HH, HX⟩ HC Hr
  imod ghost_map_insert (y.hk true) (⟨j, c, f, ls.st.w⟩ : Pin W C) hH1 $$ HH with ⟨HH, Hy⟩
  icases hc' $$ Hc with ⟨Hc, Hiy⟩
  imod hX $$ HX with HX
  imodintro
  iexists ls.withSt (ls.st.take y j (.view c) c f), insert H (y.hk true) ⟨j, c, f, ls.st.w⟩
  simp only [holesI, readsI]
  iframe HC Hr Hc HH HX Hy Hiy
  ipureintro; exact ⟨hS', hW'⟩

/-- One hop: from a node on the ticket through an end of its content; the target joins the ticket or is on it. -/
theorem hop_open {P_O : Finset (End C)} {w : W} {V : NMap C} {O₀ : Finset (End C)} {ls₀ ls : LSt W C}
    {H : NMap (Pin W C)} {θ : List (Slot × Pin W C)} {M : List (Seat.Cert C)} {s y : Slot}
    {u uy : Finset Atom} {cs cy d : C} {fs fy : Finset (End C)} {e : End C} (hPO : P_O ⊆ O₀)
    (hS : RdSt w V O₀ ls₀ ls H θ) (hW : WalkOK ls.st M) (hsM : (s, u, cs, fs) ∈ M) (hyM : (y, uy, cy, fy) ∈ M)
    (hs : ∃ pin, (s, pin) ∈ θ) (he : e ∈ fs) (hv : Via w e y d) :
    ⊢ Opn interp P_O w ls H -∗ holesI θ -∗ readsI interp w θ -∗
      |==> ∃ (ls' : LSt W C) (H' : NMap (Pin W C)) (θ' : List (Slot × Pin W C)),
        ⌜RdSt w V O₀ ls₀ ls' H' θ' ∧ WalkOK ls'.st M ∧ (∃ pin, (y, pin) ∈ θ') ∧ ∀ z ∈ θ, z ∈ θ'⌝ ∗
        Opn interp P_O w ls' H' ∗ holesI θ' ∗ readsI interp w θ' := by
  by_cases hy : y ∈ θ.map (·.1)
  · obtain ⟨⟨y', py⟩, hyp, rfl⟩ := List.mem_map.1 hy
    iintro HO HC Hr
    imodintro
    iexists ls, H, θ
    iframe HO HC Hr
    ipureintro; exact ⟨hS, hW, ⟨py, hyp⟩, fun _ h => h⟩
  obtain ⟨pin, hp⟩ := hs
  have hI0 := hS.inv.inv
  have hh : get? H (s.hk true) = some pin := hS.holes _ hp
  obtain ⟨i, hi, hrd, -, -, -⟩ := hole_reading hS.agree hh
  obtain ⟨i', hi', hcs⟩ := hW _ hsM
  change ls.st.get s = some i' at hi'
  rw [hi] at hi'; cases hi'
  obtain ⟨h1, h2⟩ := hs_eq hcs (.inr hrd)
  have hrd' : i.stage = .reading cs fs := by rw [hrd, h1, h2]
  have hloc : ls.nv.st.Loc e := .inr ⟨s, i, hi, by simp [Isl.fp, Stage.fp, hrd', he]⟩
  have hv' : Via ls.nv.st.w e y d := by rw [show ls.nv.st.w = w from hS.w]; exact hv
  obtain ⟨j, hj, hje, -, -⟩ := hop_target hI0 hloc hv'
  change ls.st.get y = some j at hj
  obtain ⟨j₂, hj₂, hcy⟩ := hW _ hyM
  change ls.st.get y = some j₂ at hj₂
  rw [hj] at hj₂; cases hj₂
  have hyr : y ∉ ls.st.rt := by rw [hS.rt]; exact hy
  have hjs : j.stage = .stored cy fy := by
    rcases hcy with h | h
    · exact h
    · exact absurd ((hI0.live y j hj).2 _ _ h) hyr
  have hpush : ls.st.PushOK y := by
    refine .inr ⟨s, by rw [hS.rt]; exact List.mem_map.2 ⟨_, hp, rfl⟩, i, j, cs, fs, hi, hrd', hj, ?_⟩
    rcases hje with ⟨h, -, h'⟩ | ⟨h, -, -, h'⟩
    · exact .inl ⟨h ▸ he, h'⟩
    · exact .inr ⟨h ▸ he, h'⟩
  iintro HO HC Hr
  imod (push_open hPO hS hW hj hjs hpush) $$ HO HC Hr with ⟨%ls', %H', %h', HO, HC, Hr⟩
  imodintro
  iexists ls', H', _
  iframe HO HC Hr
  ipureintro; exact ⟨h'.1, h'.2, ⟨_, List.mem_cons_self⟩, fun _ h => List.mem_cons_of_mem _ h⟩

/-- The route, root first: one hop per edge; every node ends on the ticket. -/
theorem walk_open {P_O : Finset (End C)} {w : W} {V : NMap C} {O₀ : Finset (End C)} {ls₀ : LSt W C}
    {M : List (Seat.Cert C)} {r : Seat.Cert C} {L : List (Seat.Cert C)} (hPO : P_O ⊆ O₀) (hR : RouteW w r L) :
    (∀ x ∈ L, x ∈ M) → (∀ x ∈ L, Seat.LiveD x.2.1 w) →
    ∀ (ls : LSt W C) (H : NMap (Pin W C)) (θ : List (Slot × Pin W C)), RdSt w V O₀ ls₀ ls H θ → WalkOK ls.st M →
    (∃ pin, (r.1, pin) ∈ θ) →
    ⊢ Opn interp P_O w ls H -∗ holesI θ -∗ readsI interp w θ -∗
      |==> ∃ (ls' : LSt W C) (H' : NMap (Pin W C)) (θ' : List (Slot × Pin W C)),
        ⌜RdSt w V O₀ ls₀ ls' H' θ' ∧ WalkOK ls'.st M ∧ ∀ x ∈ L, ∃ pin, (x.1, pin) ∈ θ'⌝ ∗
        Opn interp P_O w ls' H' ∗ holesI θ' ∗ readsI interp w θ' := by
  induction hR with
  | root =>
    intro _ _ ls H θ hS hW hr
    iintro HO HC Hr
    imodintro
    iexists ls, H, θ
    iframe HO HC Hr
    ipureintro
    refine ⟨hS, hW, fun x hx => ?_⟩
    rw [List.mem_singleton] at hx; subst hx; exact hr
  | @key s u cs fs L t c f m k p hR he ih =>
    intro hM hl ls H θ hS hW hr
    iintro HO HC Hr
    imod (ih (fun x hx => hM x (List.mem_cons_of_mem _ hx)) (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      ls H θ hS hW hr) $$ HO HC Hr with ⟨%ls₁, %H₁, %θ₁, %h₁, HO, HC, Hr⟩
    imod (hop_open hPO h₁.1 h₁.2.1 (hM _ (List.mem_cons_of_mem _ List.mem_cons_self)) (hM _ List.mem_cons_self)
      (h₁.2.2 _ List.mem_cons_self) he
      (.inl ⟨⟨m, p, rfl⟩, hl _ List.mem_cons_self _ (Finset.mem_insert_self _ _)⟩)) $$ HO HC Hr
      with ⟨%ls₂, %H₂, %θ₂, %h₂, HO, HC, Hr⟩
    imodintro
    iexists ls₂, H₂, θ₂
    iframe HO HC Hr
    ipureintro
    refine ⟨h₂.1, h₂.2.1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h₂.2.2.1
    · obtain ⟨pin, hp⟩ := h₁.2.2 x hx; exact ⟨pin, h₂.2.2.2 _ hp⟩
  | @shown s u cs fs L t c f k hR he ih =>
    intro hM hl ls H θ hS hW hr
    iintro HO HC Hr
    imod (ih (fun x hx => hM x (List.mem_cons_of_mem _ hx)) (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      ls H θ hS hW hr) $$ HO HC Hr with ⟨%ls₁, %H₁, %θ₁, %h₁, HO, HC, Hr⟩
    imod (hop_open hPO h₁.1 h₁.2.1 (hM _ (List.mem_cons_of_mem _ List.mem_cons_self)) (hM _ List.mem_cons_self)
      (h₁.2.2 _ List.mem_cons_self) he (.inr (.inl rfl))) $$ HO HC Hr
      with ⟨%ls₂, %H₂, %θ₂, %h₂, HO, HC, Hr⟩
    imodintro
    iexists ls₂, H₂, θ₂
    iframe HO HC Hr
    ipureintro
    refine ⟨h₂.1, h₂.2.1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h₂.2.2.1
    · obtain ⟨pin, hp⟩ := h₁.2.2 x hx; exact ⟨pin, h₂.2.2.2 _ hp⟩
  | @claim s u cs fs L t c f p hR he hdd ih =>
    intro hM hl ls H θ hS hW hr
    iintro HO HC Hr
    imod (ih (fun x hx => hM x (List.mem_cons_of_mem _ hx)) (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      ls H θ hS hW hr) $$ HO HC Hr with ⟨%ls₁, %H₁, %θ₁, %h₁, HO, HC, Hr⟩
    imod (hop_open hPO h₁.1 h₁.2.1 (hM _ (List.mem_cons_of_mem _ List.mem_cons_self)) (hM _ List.mem_cons_self)
      (h₁.2.2 _ List.mem_cons_self) he (.inr (.inr ⟨rfl, hdd⟩))) $$ HO HC Hr
      with ⟨%ls₂, %H₂, %θ₂, %h₂, HO, HC, Hr⟩
    imodintro
    iexists ls₂, H₂, θ₂
    iframe HO HC Hr
    ipureintro
    refine ⟨h₂.1, h₂.2.1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h₂.2.2.1
    · obtain ⟨pin, hp⟩ := h₁.2.2 x hx; exact ⟨pin, h₂.2.2.2 _ hp⟩

/-- I-5 FZ-OPEN: a current certificate whose deadline lives is opened for reading, consuming `RdN n`; the route of
    its lock is read; the ticket's epoch is `n`; the target is read with exactly the certified content and ends. -/
theorem fz_open_lawLR {w : W} {n : Nat} {t : Slot} {d : Finset Atom} {c : C} {f : Finset (End C)}
    (hl : Seat.LiveD d w) :
    (embed iprop(WrN (GF := GF) (C := C) n [] ∗ FzRN (GF := GF) n t d c f) : LPropI GF C) ⊢
      updLR interp w iprop(∃ (θ : List (Slot × Pin W C)) (pin : Pin W C),
        ⌜(t, pin) ∈ θ ∧ pin.c = c ∧ pin.f = f⌝ ∧ (TicketLR (GF := GF) n θ ∗ readsL interp w θ)) := by
  refine UpdG_of fun o g hd => ?_
  rw [embed_at]
  iintro ⟨HR, %hg, HW, #Hz⟩
  subst hg
  rw [Finset.union_empty]
  unfold RegLR GateLR
  icases HR with ⟨%ls, %P_O, %H, %V, %Z, %J, %E, %hh, HH, HV, HZ, HJ, HE, HG, Hc, HX⟩
  obtain ⟨hw, hO, hdP, hL, hA, hI, hF, hE0, hE1⟩ := hh
  subst hw
  icases (wr_agree (GF := GF) (C := C)) $$ HE HW with ⟨%hn, HE, HW⟩
  rw [hE0] at hn
  obtain ⟨hn1, hopn⟩ := Prod.mk.inj (Option.some.inj hn)
  subst hn1
  icases HG with (⟨%hr0, Hrt⟩ | ⟨%n', HW'⟩)
  rotate_left
  · iexfalso; iapply wrN_clash $$ HW HW'
  icases ct_lookup $$ HZ Hz with ⟨%hm, HZ⟩
  obtain ⟨fl, hm⟩ := hm
  have hz : ls.Cur ⟨ls.ep, t, d, c, f, fl⟩ := ⟨by rw [hI]; exact hm, rfl, hl⟩
  obtain ⟨i₀, hi₀, hc₀, hlk⟩ := hL.cur hz
  obtain ⟨r, L, hR, hC, ⟨i, hi, hik, hrc⟩⟩ := locked_route hlk hi₀ hc₀
  have hsub := route_sub hR
  have hal : ¬ dead ls.st.w r.1.atom :=
    hl _ (hsub r (route_root_mem hR) _ rfl (by rw [route_root_atom hR]; exact Finset.mem_singleton_self _))
  have hlive : ∀ x ∈ (t, d, c, f) :: L, Seat.LiveD x.2.1 ls.st.w := fun x hx b hb =>
    hl b (hsub x hx (t, d, c, f) rfl hb)
  have hW0 : WalkOK ls.st ((t, d, c, f) :: L) := fun x hx => (hC x hx).imp fun _ ⟨a, b, _⟩ => ⟨a, b⟩
  have hst : i.stage = .stored r.2.2.1 r.2.2.2 := by
    rcases hrc with h | h
    · exact h
    · have := (hL.inv.live r.1 i hi).2 _ _ h
      change r.1 ∈ ls.st.rt at this
      rw [hr0] at this; cases this
  have hPO : P_O ⊆ ls.st.O := hO ▸ Finset.subset_union_right
  have hS0 : RdSt ls.st.w V ls.st.O ls ls H [] :=
    { w := rfl, inv := hL, agree := hA, rt := hr0, O := by simp [bset], disj := by simp [bset], ep := rfl,
      I := rfl, F := rfl, opn := rfl, holes := fun _ h => by cases h }
  have hpush : ls.st.PushOK r.1 := .inl ⟨i, hi, hik, hal⟩
  ihave HO : Opn interp P_O ls.st.w ls H $$ [Hc HH HX]
  · unfold Opn; iframe
  ihave HC0 : holesI (GF := GF) ([] : List (Slot × Pin W C)) $$ []
  · unfold holesI; iempintro
  ihave Hr0 : readsI interp ls.st.w ([] : List (Slot × Pin W C)) $$ []
  · unfold readsI; iempintro
  imod (push_open hPO hS0 hW0 hi hst hpush) $$ HO HC0 Hr0 with ⟨%ls₁, %H₁, %h₁, HO, HC, Hr⟩
  imod (walk_open hPO hR (fun x hx => hx) hlive ls₁ H₁ _ h₁.1 h₁.2 ⟨_, List.mem_cons_self⟩) $$ HO HC Hr
    with ⟨%ls₂, %H₂, %θ, %h₂, HO, HC, Hr⟩
  obtain ⟨hS₂, hW₂, hall⟩ := h₂
  obtain ⟨pin, hp⟩ := hall (t, d, c, f) List.mem_cons_self
  have hpf : pin.c = c ∧ pin.f = f := by
    obtain ⟨k, hk, hks, -⟩ := hole_reading hS₂.agree (hS₂.holes _ hp)
    obtain ⟨k', hk', hkc⟩ := hW₂ (t, d, c, f) List.mem_cons_self
    change ls₂.st.get t = some k' at hk'
    rw [hk] at hk'; cases hk'
    exact hs_eq hkc (.inr hks)
  have hnd : (θ.map (·.1)).Nodup := by rw [← hS₂.rt]; exact hS₂.inv.inv.rd.nodup
  unfold Opn
  iclear Hz
  icases HO with ⟨Hc, HH, HX⟩
  imod ghost_map_update (ls.ep, θ.map (·.1)) $$ HE Hrt with ⟨HE, Hrt⟩
  have hT := ticketLR_intro (GF := GF) (X := readsI interp ls.st.w θ) (n := ls.ep) (θ := θ) hnd
  have hdAll : Disjoint (o ∪ P_O) (bset C (θ.map (·.1))) := hO ▸ hS₂.disj
  have hdoB : Disjoint o (bset C (θ.map (·.1))) := (Finset.disjoint_union_left.1 hdAll).1
  have hdPB : Disjoint P_O (bset C (θ.map (·.1))) := (Finset.disjoint_union_left.1 hdAll).2
  imodintro
  iexists bset C (θ.map (·.1))
  isplitl []
  · ipureintro; exact hdoB
  isplitl [HH HV HZ HJ HE HW Hc HX]
  · iexists ls₂, P_O, H₂, V, Z, J, insert E 1 (ls.ep, θ.map (·.1))
    iframe HH HV HZ HJ HE Hc HX
    isplitl []
    · ipureintro
      refine ⟨hS₂.w, ?_, Finset.disjoint_union_left.2 ⟨hdP, hdPB.symm⟩, hS₂.inv, hS₂.agree,
        by rw [hS₂.I]; exact hI, by rw [hS₂.F]; exact hF, ?_, ?_⟩
      · rw [hS₂.O, hO]; ext e; simp only [Finset.mem_union]; tauto
      · rw [LawfulPartialMap.get?_insert, ite_eq_right (by decide), hE0, hS₂.ep, hS₂.opn]
      · rw [LawfulPartialMap.get?_insert, ite_eq_left rfl, hS₂.ep, hS₂.rt]
    · iright; iexists ls₂.ep; rw [hS₂.ep]; iexact HW
  iapply (exists_at (Φ := fun θ : List (Slot × Pin W C) => iprop(∃ (pin : Pin W C),
      ⌜(t, pin) ∈ θ ∧ pin.c = c ∧ pin.f = f⌝ ∧ (TicketLR (GF := GF) ls.ep θ ∗ readsL interp ls.st.w θ)))).mpr
  iexists θ
  iapply (exists_at (Φ := fun pin : Pin W C => iprop(
      ⌜(t, pin) ∈ θ ∧ pin.c = c ∧ pin.f = f⌝ ∧ (TicketLR (GF := GF) ls.ep θ ∗ readsL interp ls.st.w θ)))).mpr
  iexists pin
  rw [and_at, pure_at]
  isplit
  · ipureintro; exact ⟨hp, hpf.1, hpf.2⟩
  · have hs : (iprop(embed (readsI interp ls.st.w θ) ∗ TicketLR (GF := GF) ls.ep θ) : LPropI GF C) ⊢
        iprop(TicketLR (GF := GF) ls.ep θ ∗ readsL interp ls.st.w θ) :=
      sep_comm.1.trans (sep_mono_right (readsI_readsL θ))
    iapply (hs _)
    iapply hT
    iframe

/-- One pop: the island read last goes back at its view port. -/
theorem pop_open {P_O : Finset (End C)} {w : W} {V : NMap C} {O₀ : Finset (End C)} {ls₀ ls : LSt W C}
    {H : NMap (Pin W C)} {s : Slot} {pin : Pin W C} {θ : List (Slot × Pin W C)} (hPO : P_O ⊆ O₀)
    (hS : RdSt w V O₀ ls₀ ls H ((s, pin) :: θ)) :
    ⊢ Opn interp P_O w ls H -∗ RHoleI s pin -∗ interp pin.c w pin.f -∗
      |==> ∃ (ls' : LSt W C) (H' : NMap (Pin W C)), ⌜RdSt w V O₀ ls₀ ls' H' θ⌝ ∗ Opn interp P_O w ls' H' := by
  obtain ⟨hw, hL, hA, hrt, hO, hd, hep, hI, hF, hopn, hθ⟩ := hS
  subst hw
  have hI0 := hL.inv
  have hP := hI0.part
  have hH : get? H (s.hk true) = some pin := hθ _ List.mem_cons_self
  obtain ⟨i, hi, hst, -, -, -⟩ := hole_reading hA hH
  have hn : ((s, pin) :: θ).map (·.1) |>.Nodup := by rw [← hrt]; exact hI0.rd.nodup
  have hpre : ls.st.PutPreX ls.Lg s i (.view pin.c) pin.c pin.f pin.c pin.c pin.f :=
    ⟨hi, .inr ⟨hst, ⟨_, rfl⟩, by rw [hrt]; rfl⟩, Finset.empty_subset _, (hI0.bound s i _ _ hi (.inr hst)).2,
      ⟨rfl, rfl⟩⟩
  set i' : Isl C := { i with code := Port.newCode pin.c i.code (Port.view pin.c), stage := .stored pin.c pin.f }
  have htab : (ls.st.put s i (.view pin.c) pin.c pin.c pin.f).tab = (ls.st.set s i').tab := rfl
  have htabN : (ls.st.put s i (.view pin.c) pin.c pin.c pin.f).tab = (ls.nv.st.set s i').tab := rfl
  have hO' : (ls.st.put s i (.view pin.c) pin.c pin.c pin.f).O = O₀ ∪ bset C (θ.map (·.1)) := by
    show (ls.st.O.erase (.busy s)) \ Port.release pin.f (.view pin.c) ∪ Port.back (i'.keyEnd s) (.view pin.c) = _
    simp only [Port.release, Port.back, Finset.sdiff_empty, Finset.union_empty, hO]
    exact bset_erase hd hn
  have hA' : Agree (ls.st.put s i (.view pin.c) pin.c pin.c pin.f) (delete H (s.hk true)) V := ⟨fun t r q hq => by
    rw [LawfulPartialMap.get?_delete] at hq
    by_cases hk : s.hk true = t.hk r
    · rw [ite_eq_left hk] at hq; cases hq
    · rw [ite_eq_right hk] at hq
      obtain ⟨j, hj, h⟩ := hA.hole t r q hq
      by_cases ht : t = s
      · subst ht; rw [hi] at hj; cases hj
        rcases h.2.2 with ⟨-, -, h4⟩ | ⟨rfl, -⟩
        · rw [hst] at h4; cases h4
        · exact absurd rfl hk
      · exact ⟨j, by rw [St.get_upd hi htab, ite_eq_right ht]; exact hj, h⟩, hA.view⟩
  have hsθ : s ∉ θ.map (·.1) := (List.nodup_cons.1 hn).1
  have hS' : RdSt ls.st.w V O₀ ls₀ (ls.withSt (ls.st.put s i (.view pin.c) pin.c pin.c pin.f))
      (delete H (s.hk true)) θ :=
    { w := rfl
      inv := theorem_N hL (.put s i (.view pin.c) pin.c pin.f pin.c pin.f hpre)
      agree := hA'
      rt := by show ls.st.rt.tail = _; rw [hrt]; rfl
      O := hO'
      disj := Finset.disjoint_of_subset_right (bset_mono fun x hx => List.mem_cons_of_mem _ hx) hd
      ep := hep
      I := hI
      F := hF
      opn := hopn
      holes := fun yp hyp => by
        rw [LawfulPartialMap.get?_delete, ite_eq_right (fun e => hsθ (by
          rw [(Slot.hk_inj.1 e).1]; exact List.mem_map.2 ⟨yp, hyp, rfl⟩))]
        exact hθ yp (List.mem_cons_of_mem _ hyp) }
  have hc := contents_upd (interp := interp) (w := ls.st.w) hP hi htabN
  have hci : cont interp ls.st.w (some i) = emp := by simp [cont, hst]
  have hci' : cont interp ls.st.w (some i') = interp pin.c ls.st.w pin.f := by simp [cont, i']
  rw [hci, hci'] at hc
  have hX : (RegX.XP P_O ls.st : IProp GF) ⊢
      |==> RegX.XP P_O (ls.withSt (ls.st.put s i (.view pin.c) pin.c pin.c pin.f)).st :=
    RegXRd.rd_put hL hpre (hPO.trans (hO ▸ Finset.subset_union_left))
  have hc' : contents interp ls.st.w ls.st ∗ interp pin.c ls.st.w pin.f ⊢
      contents interp ls.st.w (ls.withSt (ls.st.put s i (.view pin.c) pin.c pin.c pin.f)).st := hc.trans sep_emp.1
  unfold Opn
  iintro ⟨Hc, HH, HX⟩ Hh Hi
  imod ghost_map_delete (s.hk true) pin $$ HH Hh with HH
  imod hX $$ HX with HX
  imodintro
  iexists ls.withSt (ls.st.put s i (.view pin.c) pin.c pin.c pin.f), delete H (s.hk true)
  iframe HH HX
  isplitl []
  · ipureintro; exact hS'
  iapply hc'
  iframe

/-- Pop every island read, read last first. -/
theorem unwind_open {P_O : Finset (End C)} {w : W} {V : NMap C} {O₀ : Finset (End C)} {ls₀ : LSt W C}
    (hPO : P_O ⊆ O₀) :
    ∀ (θ : List (Slot × Pin W C)) (ls : LSt W C) (H : NMap (Pin W C)), RdSt w V O₀ ls₀ ls H θ →
    ⊢ Opn interp P_O w ls H -∗ holesI θ -∗ readsI interp w θ -∗
      |==> ∃ (ls' : LSt W C) (H' : NMap (Pin W C)), ⌜RdSt w V O₀ ls₀ ls' H' []⌝ ∗ Opn interp P_O w ls' H'
  | [], ls, H, hS => by
    iintro HO - -
    imodintro
    iexists ls, H
    iframe HO
    ipureintro; exact hS
  | (y, p) :: L, ls, H, hS => by
    simp only [holesI, readsI]
    iintro HO ⟨Hh, HL⟩ ⟨Hi, HI⟩
    imod (pop_open hPO hS) $$ HO Hh Hi with ⟨%ls₁, %H₁, %h₁, HO⟩
    iapply (unwind_open hPO L ls₁ H₁ h₁) $$ HO HL HI

/-- The end of a read: every content read goes back, the judgement's token of the ticket's epoch comes out. -/
theorem unread_lawLR {w : W} {n : Nat} {θ : List (Slot × Pin W C)} :
    (iprop(TicketLR (GF := GF) n θ ∗ readsL interp w θ) : LPropI GF C) ⊢
      updLR interp w (embed (WrN (GF := GF) (C := C) n [])) := by
  refine UpdG_of fun o g hd => (sep_mono_right ((entails_iff.mp (sep_mono_right readsL_embed) g).trans
    ticketLR_elim)).trans ?_
  iintro ⟨HR, %hg, HC, Ht, Hi⟩
  subst hg
  unfold RegLR GateLR
  icases HR with ⟨%ls, %P_O, %H, %V, %Z, %J, %E, %hh, HH, HV, HZ, HJ, HE, HG, Hc, HX⟩
  obtain ⟨hw, hO, hdP, hL, hA, hI, hF, hE0, hE1⟩ := hh
  subst hw
  icases capE_agree $$ HE Ht with ⟨%hn, HE, Ht⟩
  rw [hE1] at hn
  obtain ⟨hn1, hrt⟩ := Prod.mk.inj (Option.some.inj hn)
  subst hn1
  icases HG with (⟨-, Hrt⟩ | ⟨%n', HW⟩)
  · iexfalso; iapply capE_clash $$ Ht Hrt
  icases (wr_agree (GF := GF) (C := C)) $$ HE HW with ⟨%hw', HE, HW⟩
  rw [hE0] at hw'
  obtain ⟨hn', hopn⟩ := Prod.mk.inj (Option.some.inj hw')
  subst hn'
  icases holes_lookup θ $$ HH HC with ⟨%hθ, HH, HC⟩
  have hdoP : Disjoint o P_O := (Finset.disjoint_union_left.1 hdP).1
  have hdbP : Disjoint (bset C (θ.map (·.1))) P_O := (Finset.disjoint_union_left.1 hdP).2
  have hS : RdSt ls.st.w V (o ∪ P_O) ls ls H θ :=
    { w := rfl, inv := hL, agree := hA, rt := hrt,
      O := by rw [hO]; ext e; simp only [Finset.mem_union]; tauto,
      disj := Finset.disjoint_union_left.2 ⟨hd, hdbP.symm⟩, ep := rfl, I := rfl, F := rfl,
      opn := rfl, holes := hθ }
  ihave HO : Opn interp P_O ls.st.w ls H $$ [Hc HH HX]
  · unfold Opn; iframe
  imod (unwind_open Finset.subset_union_right θ ls H hS) $$ HO HC Hi with ⟨%ls', %H', %hS', HO⟩
  unfold Opn
  icases HO with ⟨Hc, HH, HX⟩
  imod ghost_map_update (ls.ep, ([] : List Slot)) $$ HE Ht with ⟨HE, Ht⟩
  imodintro
  iexists ∅
  isplitl []
  · ipureintro; exact Finset.disjoint_empty_right o
  rw [Finset.union_empty]
  isplitl [HH HV HZ HJ HE Ht Hc HX]
  · iexists ls', P_O, H', V, Z, J, insert E 1 (ls.ep, ([] : List Slot))
    iframe HH HV HZ HJ HE Hc HX
    isplitl []
    · ipureintro
      refine ⟨hS'.w, by rw [hS'.O]; simp [bset], hdoP, hS'.inv, hS'.agree, by rw [hS'.I]; exact hI,
        by rw [hS'.F]; exact hF, ?_, ?_⟩
      · rw [LawfulPartialMap.get?_insert, ite_eq_right (by decide), hE0, hS'.ep, hS'.opn]
      · rw [LawfulPartialMap.get?_insert, ite_eq_left rfl, hS'.ep, hS'.rt]; rfl
    · ileft
      rw [hS'.ep]
      isplitl []
      · ipureintro; rw [hS'.rt]; rfl
      · iexact Ht
  · rw [embed_at]
    isplit
    · ipureintro; rfl
    · iexact HW

end Lodger

end BorrowCheck.BL.Islands2
