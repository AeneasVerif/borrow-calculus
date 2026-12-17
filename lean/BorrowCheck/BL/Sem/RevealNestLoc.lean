module

public import BorrowCheck.BL.Sem.RevealLoc
public import BorrowCheck.BL.Sem.RevealNestPureLoc

@[expose] public noncomputable section

/-! L4, located: REVEAL (L5, the ⁺ form) on every `NarrowPathL` path (`complete-proof-final.md` §1.9), by recursion on
    the path's length, L2 splitting END (`reveal_end`) from NEST (refresh, TRANSPORT, one look level, `nest_step`,
    the nested REVEAL at the pointee, BACK-C / DIA-C, `look_ends_plug`). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI (LCode LeafI interpI ReadsPLG)
open Islands2 (Codes)
open Worlds (dead dead_mono)

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [LeafI GF K]

local notation "T" => tProp GF (LCode Loc K B)

theorem EndOk.of_cell {w : World} {old : Share CAtom K B} (hc : old.IsCell) : EndOk w old := by
  left
  cases old with
  | variant b alts =>
    cases alts with
    | nil => exact (hc rfl).elim
    | cons x xs => exact ⟨⟨b, x :: xs, rfl⟩, rfl⟩
  | nom b kc ats σs =>
    refine ⟨?_, rfl⟩
    simp only [Share.hdR]
    have hc' : Leaf.unfold b kc ats σs ≠ [] := hc
    generalize Leaf.unfold b kc ats σs = us at hc' ⊢
    cases us with
    | nil => exact (hc' rfl).elim
    | cons x xs => exact ⟨b, x :: xs, rfl⟩
  | _ => exact hc.elim

section Reveal

variable [IslandsG GF (LCode Loc K B) interpI] [SeatReads GF (LCode Loc K B) Loc interpI]
  [IslandsIdxTok GF (LCode Loc K B) interpI] [IslandsIdx GF (LCode Loc K B) interpI]
  [IslandsFin GF (LCode Loc K B) interpI]

attribute [local instance] IslandsIdxTok.fzN_persistent IslandsIdxTok.root_persistent IslandsG.fin_persistent

variable {n : Nat} {w : World} {S : Mem.St GF}

/-- REVEAL⁺ on paths shorter than `N`. -/
theorem reveal_lt [RdrSwitch GF Loc Val K B interpI] [IslandsIdxHead GF (LCode Loc K B) interpI] (N : Nat) :
    ∀ {ρ U : Share CAtom K B} {ℓ : Loc} {p : List NStep} {a : Atom} {Zs₀ : SLog Loc K B} {Ds₀ : List Atom},
    p.length < N → U.NarrowPathL p → U.LiveOn p w →
    LookInv (finOf Zs₀) (· ∈ Ds₀) w (ρ, ℓ) U →
    (IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗ aliveD {a} ∗
      CertAtR (interp := interpI) {a} ℓ ρ ∗ evLog (GF := GF) Zs₀ Ds₀ ⊢
    upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ liftI (Mem.state S) ∗
      ∃ (ρo Wo r₁ U' : Share CAtom K B) (k : Nat) (Zs' : SLog Loc K B) (Ds' : List Atom) (ℓk : Loc) (v : Val)
        (b' : B) (vs : List Val),
        ⌜U.NarrowAt p k U' ∧ RawI.Reach S ℓ p ℓk ∧ Mem.reads S ℓk v ∧ Mem.IsCon (GF := GF) (Loc := Loc) v b' k vs ∧
          ResC w (finOf Zs') (· ∈ Ds') (ρ, ℓ) r₁ ∧ r₁.er = ρo.er ∧ ResC w (finOf Zs') (· ∈ Ds') (ρo, ℓ) Wo ∧
          LookInv (finOf Zs') (· ∈ Ds') w (ρo, ℓ) U ∧
          EndsAt (fun e : CAtom => e.atom ∈ Ds') (LinkW w) Wo U p k ∧ (∀ e ∈ Ds', e ∈ w.dead) ∧
          (∀ t c, finOf Zs₀ t c → finOf Zs' t c) ∧ (∀ e ∈ Ds₀, e ∈ Ds') ∧
          (∀ t c₁ c₂, finOf Zs' t c₁ → finOf Zs' t c₂ → c₁ = c₂)⌝ ∧
        (CertAtRN (interp := interpI) n {a} ℓ ρo ∗ evLog (GF := GF) Zs' Ds'))) := by
  induction N with
  | zero => intro _ _ _ _ _ _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ N ih =>
  intro ρ U ℓ p a Zs₀ Ds₀ hlen hn hlv hLI
  have hnd := hn.cellsNodupL
  obtain ⟨ss, hko, hc, hlp⟩ := hn.lookPathK
  rcases hc with ⟨old, hG, hcell, hf⟩ | ⟨b, Tr, a₁, L₀, p₂, hb, hG, hpe, hT, hat⟩
  · subst hf
    have hnd' : U.CellsNodupL (SStepG.flatL ss ++ []) := by rw [List.append_nil]; exact hnd
    exact reveal_end hko hG (hlp w hlv) (EndOk.of_cell hcell) hcell
      (CellsNodupL.tagsNodup hcell (hG.cellsNodup hnd')) hLI
  subst hpe
  have hlen₂ : p₂.length < N := by simp at hlen; omega
  obtain ⟨ha₁', hlv₂⟩ := hat w hlv
  have ha₁ : dead w a₁ = false := Bool.eq_false_iff.2 fun h => ha₁' (World.dead_iff.1 h)
  have hEk : EndOk w (.ptr b (.life (.read Tr) a₁ (.none L₀))) := .inr ⟨b, Tr, a₁, L₀, hb, ha₁, rfl⟩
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
    (· ∈ Ds₀ ++ Ds) r' ℓ U _ {a} (Zs₀ ++ Zs) (Ds₀ ++ Ds) hG (hlp w hlv) hEk hko.keyRP hI
    (fun _ _ h => h) (fun _ h => h)) $$ [HR HS]
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Ha
    isplitl []; iexact HcT; iexact Hl
  imod Hg with ⟨HR, HS, %Zs', %Ds', %v, %ce, %u', %⟨hd, hrd, hZf, hDf⟩, #Hl', #Ha', #Hce⟩
  have hZ : ∀ t c, finOf (Zs₀ ++ Zs) t c → finOf Zs' t c := fun t c h => hZf t c (hZ2 t c h)
  have hDD : ∀ e, e ∈ Ds₀ ++ Ds → e ∈ Ds' := fun e h => hDf e (hD2 e h)
  imod (evLog_fun (GF := GF) (interp := interpI) (C := LCode Loc K B)) $$ Hl' with #Hf'
  ihave %hfun' := (now_elim (ι := Islands2.End (LCode Loc K B)) (PROP := IProp GF) fun _ h => h) $$ Hf'
  ihave %hD' := (hD_of (GF := GF) (w := w) (Zs := Zs') (Ds := Ds')) $$ [Hw Hl']
  · isplitl []; iexact Hw; iexact Hl'
  obtain ⟨z, ℓz, hz, ⟨rfl, he⟩, -⟩ := LookDom.look_ends_plug (fun a h => hD' a h) hfun' hd hG hEk.hollow
    (hI.mono hZ hDD)
  obtain ⟨y, Y, ℓ', L', rfl, h1, h2, h3⟩ : ∃ y Y ℓ' L', z = .ptr b (.pin y Y) ∧ Mem.reads S ℓz v ∧
      Mem.IsPtr (GF := GF) v b ℓ' L' ∧ LocGeom.addr ℓ' = y := by
    obtain ⟨y, Y, _, ℓ', L', rfl, -⟩ := LookInv.end_ref ha₁ hz he.endS
    rcases he with ⟨_, _, _, _, e, -⟩ | ⟨b', y', Y', ℓ', L', e, h1, h2, h3⟩
    · cases e
    · simp only [Share.ptr.injEq, Share.pin.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨_, _, ℓ', L', rfl, h1, h2, h3⟩
  imod (nest_step (n := n) (w := w) (S := S) h3 hb ha₁ hz) $$ [HR HS]
    with ⟨HR, HS, %ρ₁, %ρ_c, %a₀, %L₁, %Zs₁, %Ds₁, %⟨hY, hρ, ha₀, hrdI⟩, #Hc₀, #Hl₁⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Ha'
    isplitl []; iexact Hce; iexact Hl'
  ihave #Hl2 := (evLog_app (GF := GF) (C := LCode Loc K B)) $$ [Hl' Hl₁]
  · isplitl []; iexact Hl'; iexact Hl₁
  have hZ2 : ∀ t c, finOf Zs' t c → finOf (Zs' ++ Zs₁) t c := fun t c h => by rw [finOf_app]; exact .inl h
  have hD2 : ∀ e, e ∈ Ds' → e ∈ Ds' ++ Ds₁ := fun e h => List.mem_append_left _ h
  have hTI : LookInv (finOf (Zs' ++ Zs₁)) (· ∈ Ds' ++ Ds₁) w (ρ_c, ℓ') Tr := by
    have h0 := ((LookInv.rd ha₁ hrdI).2).mono hZ2 hD2
    rcases hρ with rfl | hρ
    · exact h0
    · exact LookInv.of_res (c := (ρ_c, ℓ'))
        (hρ.mono (fun t c h => by rw [finOf_app]; exact .inr h) (fun e h => List.mem_append_right _ h)) h0
  have hal : now (· = w) ⊢@{T} aliveD {a₀.atom} :=
    now_mono fun _ e x hx h => by
      rw [Finset.mem_singleton] at hx; subst hx; rw [e] at h; rw [World.dead_iff.2 h] at ha₀; cases ha₀
  ihave #Ha₀ := hal $$ Hw
  ihave Hrec := (ih (ρ := ρ_c) (U := Tr) (ℓ := ℓ') (p := p₂) (a := a₀.atom) (Zs₀ := Zs' ++ Zs₁)
    (Ds₀ := Ds' ++ Ds₁) hlen₂ hT hlv₂ hTI) $$ [HR HS]
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Ha₀
    isplitl []; iexact Hc₀; iexact Hl2
  imod Hrec with ⟨HR, HS, %ρo', %Wo', %r₁', %T', %k, %Zs'', %Ds'', %ℓk, %v', %b', %vs,
    %⟨hNT, hReach, hv, hcon, hr₁', he', hWo', -, hEnd', hDw, hZ3, hD3, hfun''⟩, -, #Hl''⟩
  have hZ4 : ∀ t c, finOf Zs' t c → finOf Zs'' t c := fun t c h => hZ3 t c (hZ2 t c h)
  have hD4 : ∀ e, e ∈ Ds' → e ∈ Ds'' := fun e h => hD3 e (hD2 e h)
  have hZ5 : ∀ t c, finOf (Zs₀ ++ Zs) t c → finOf Zs'' t c := fun t c h => hZ4 t c (hZ t c h)
  have hD5 : ∀ e, e ∈ Ds₀ ++ Ds → e ∈ Ds'' := fun e h => hD4 e (hDD e h)
  obtain ⟨J, hJ, hEJ⟩ : ∃ J, ResC w (finOf Zs'') (· ∈ Ds'') (ρ₁, ℓ') J ∧
      EndsAt (fun e : CAtom => e.atom ∈ Ds'') (LinkW w) J Tr p₂ k := by
    rcases hρ with rfl | hρ
    · obtain ⟨ρ'', h, e⟩ := ResC.back hWo' hr₁' he'
      exact ⟨ρ'', h, hEnd'.er e.symm⟩
    · obtain ⟨ρ'', J, -, e, hJ, hJ'⟩ := ResC.back_dia hfun'' hWo' hr₁' he'
        (hρ.mono (fun t c h => hZ3 t c (by rw [finOf_app]; exact .inr h)) (fun e h => hD3 e (List.mem_append_right _ h)))
      exact ⟨J, hJ, EndsAt.res (hEnd'.er e.symm) hJ'⟩
  obtain ⟨Y', hY'R, hY'E⟩ := pins_endsAt (ResC.rd (a := a₀) (L₀ := L₁) hJ) (EndsAt.rd (a' := a₁) (L' := L₀) hEJ) hY
  obtain ⟨z₂, ℓz₂, -, ⟨e₂, -⟩, hp⟩ := LookDom.look_ends_plug (fun a h => hDw a h) hfun''
    (hd.mono hZ4 hD4) hG hEk.hollow ((hI.mono hZ hDD).mono hZ4 hD4)
  simp only [Prod.mk.injEq] at e₂
  obtain ⟨rfl, rfl⟩ := e₂
  obtain ⟨R', hR', -, hEnd⟩ := hp (.ptr b (.pin y Y')) (.box :: p₂) k (.ptr h3 hY'R) rfl (.box (.pin hY'E))
  obtain ⟨U', hNA⟩ := hG.narrowAt_app (Share.NarrowAt.shr (b := b) (a := a₁) (L := L₀) hNT)
  imodintro
  isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
  iexists r', R', r₁, U', k, Zs'', Ds'', ℓk, v', b', vs
  isplit
  rotate_left
  · isplitl []; iexact Hc'; iexact Hl''
  ipureintro
  exact ⟨hNA, hrd.reach_nest h2 hReach, hv, hcon,
    ResC.mono le_rfl (fun t c h => hZ5 t c (by rw [finOf_app]; exact .inr h))
      (fun e h => hD5 e (List.mem_append_right _ h)) hR1, her, hR', (hI.mono hZ hDD).mono hZ4 hD4, hEnd, hDw,
    fun t c h => hZ5 t c (hZ1 t c h), fun e h => hD5 e (hD1 e h), hfun''⟩

/-- REVEAL⁺ on every `NarrowPathL` path. -/
theorem reveal [RdrSwitch GF Loc Val K B interpI] [IslandsIdxHead GF (LCode Loc K B) interpI]
    {ρ U : Share CAtom K B} {ℓ : Loc} {p : List NStep} {a : Atom}
    {Zs₀ : SLog Loc K B} {Ds₀ : List Atom} (hn : U.NarrowPathL p) (hlv : U.LiveOn p w)
    (hLI : LookInv (finOf Zs₀) (· ∈ Ds₀) w (ρ, ℓ) U) :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗ aliveD {a} ∗
      CertAtR (interp := interpI) {a} ℓ ρ ∗ evLog (GF := GF) Zs₀ Ds₀ ⊢
    upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ liftI (Mem.state S) ∗
      ∃ (ρo Wo r₁ U' : Share CAtom K B) (k : Nat) (Zs' : SLog Loc K B) (Ds' : List Atom) (ℓk : Loc) (v : Val)
        (b' : B) (vs : List Val),
        ⌜U.NarrowAt p k U' ∧ RawI.Reach S ℓ p ℓk ∧ Mem.reads S ℓk v ∧ Mem.IsCon (GF := GF) (Loc := Loc) v b' k vs ∧
          ResC w (finOf Zs') (· ∈ Ds') (ρ, ℓ) r₁ ∧ r₁.er = ρo.er ∧ ResC w (finOf Zs') (· ∈ Ds') (ρo, ℓ) Wo ∧
          LookInv (finOf Zs') (· ∈ Ds') w (ρo, ℓ) U ∧
          EndsAt (fun e : CAtom => e.atom ∈ Ds') (LinkW w) Wo U p k ∧ (∀ e ∈ Ds', e ∈ w.dead) ∧
          (∀ t c, finOf Zs₀ t c → finOf Zs' t c) ∧ (∀ e ∈ Ds₀, e ∈ Ds') ∧
          (∀ t c₁ c₂, finOf Zs' t c₁ → finOf Zs' t c₂ → c₁ = c₂)⌝ ∧
        (CertAtRN (interp := interpI) n {a} ℓ ρo ∗ evLog (GF := GF) Zs' Ds')) :=
  reveal_lt (p.length + 1) (Nat.lt_succ_self _) hn hlv hLI

/-- B5 on `reveal`, at the reader's epoch `n`. -/
theorem shr_narrowX_n [RdrSwitch GF Loc Val K B interpI] [IslandsIdxHead GF (LCode Loc K B) interpI]
    {U : Share CAtom K B} {a : CAtom} {ℓ : Loc}
    {p : List NStep} (hn : U.NarrowPathL p) :
    liftI (Mem.state S) ∗ alive a.atom ∗ RawI.readLiveN (GF := GF) (Loc := Loc) U p ∗ RawI.shrZ (GF := GF) U a.atom ℓ ∗
      IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ⊢@{T}
      upd (interp := interpI) iprop(∃ (k : Nat) (U' : Share CAtom K B) (ℓk : Loc) (v : Val) (vs : List Val) (b' : B),
        ⌜U.NarrowAt p k U' ∧ RawI.Reach S ℓ p ℓk ∧ Mem.reads S ℓk v ∧ Mem.IsCon (GF := GF) (Loc := Loc) v b' k vs⌝ ∧
        (liftI (Mem.state S) ∗ RawI.shrZ (GF := GF) U' a.atom ℓ ∗ IslandsIdxTok.RdI (GF := GF) (interp := interpI) n)) := by
  have hen : alive a.atom ∗ RawI.shrZ (GF := GF) U a.atom ℓ ⊢@{T} shrDR (interp := interpI) none U {a.atom} ℓ := by
    rw [← shrD_switch (Val := Val)]
    unfold RawI.shrZ
    exact sep_or_left.1.trans (or_elim ((sep_comm.1.trans dead_alive).trans false_elim) sep_elim_right)
  unfold RawI.readLiveN
  refine (emp_sep.2.trans (sep_mono_left (evLog_nil (GF := GF) (C := LCode Loc K B)))).trans ?_
  iintro ⟨#Hl0, HS, #Ha, #Hlv, HZ, HR⟩
  ihave ⟨%w, %hw, #Hw⟩ := (nowTagR (GF := GF) (Loc := Loc) (K := K) (B := B)) $$ Hlv
  ihave HD := hen $$ [HZ]
  · isplitl []; iexact Ha; iexact HZ
  unfold shrDR
  icases HD with ⟨%r, #Hc, #Hle⟩
  have hfa : now (· = w) ∗ lerR (GF := GF) (Loc := Loc) {a.atom} r U ⊢@{T}
      ⌜(∀ b ∈ ({a.atom} : Finset Atom), b ∉ w.dead) → w ⊩ r ≤ʳ U⌝ := factAtR
  have hal : now (· = w) ∗ alive a.atom ⊢@{T} ⌜a.atom ∉ w.dead⌝ := nowAtR
  ihave %hle := hfa $$ [Hw Hle]
  · isplitl []; iexact Hw; iexact Hle
  ihave %ha := hal $$ [Hw Ha]
  · isplitl []; iexact Hw; iexact Ha
  have hle' : w ⊩ r ≤ʳ U := hle fun b hb => by rw [Finset.mem_singleton] at hb; exact hb ▸ ha
  have had : alive a.atom ⊢@{T} aliveD {a.atom} :=
    now_mono fun _ h b hb => by rw [Finset.mem_singleton] at hb; exact hb ▸ h
  ihave #HaD := had $$ Ha
  have hLI : LookInv (finOf ([] : SLog Loc K B)) (· ∈ ([] : List Atom)) w (r, ℓ) U := ⟨r, .keep, hle'⟩
  ihave Hrv := (reveal (n := n) (w := w) (S := S) hn hw hLI) $$ [HR HS]
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact HaD
    isplitl []; iexact Hc; iexact Hl0
  imod Hrv with ⟨HR, HS, %ρo, %Wo, %r₁, %U', %k, %Zs', %Ds', %ℓk, %v, %b', %vs,
    %⟨hA, hreach, hv, hcon, -, -, hWo, hI, hEnd, hDw, -, -, hfun⟩, #Hco, #Hl'⟩
  obtain ⟨R, hR, hRU⟩ := hI
  obtain ⟨W₁, hW₁, hW₁R⟩ := ResC.up (fun e h => hDw e h) hfun hWo hR
  have hW₁U : w ⊩ W₁ ≤ʳ U := leR_trans (leHf_leR hW₁R) hRU
  have hEnd₁ := EndsAt.res hEnd hW₁
  have hNR := narrowR (fun e h => World.dead_iff.2 (hDw _ h)) (fun e e' h => h) hEnd₁ hA
  have hres : Res (finOf Zs') (· ∈ Ds') (ρo, ℓ) W₁ := ResF.trans hWo.res hW₁
  ihave #Hc1 := (cert_res (interp := interpI) (n? := some n) (u := {a.atom}) hres) $$ [HaD Hl' Hco]
  · isplitl []; iexact HaD; isplitl []; iexact Hl'; iexact Hco
  ihave #Hc2 := (certAtG_forget (interp := interpI) (tol := true) (n? := some n) (u := {a.atom}) (ℓ := ℓ) (r := W₁)) $$ Hc1
  have hfact : now (· = w) ⊢@{T} lerR (GF := GF) (Loc := Loc) {a.atom} W₁ U' := by
    unfold lerR
    exact (now_mono fun _ e => e ▸ le_rfl).trans ((fact_of_stable (ν := fun v : World => w ≤ v)
      fun _ _ h₁ h₂ => _root_.le_trans h₂ h₁).trans (fact_mono fun v hv _ => hNR v hv (leR_mono hW₁U hv)))
  ihave #Hler := hfact $$ Hw
  have hfin : CertAtG (interp := interpI) true none {a.atom} ℓ W₁ ∗ lerR (GF := GF) (Loc := Loc) {a.atom} W₁ U' ⊢@{T}
      RawI.shrZ (GF := GF) U' a.atom ℓ := by
    unfold RawI.shrZ; rw [shrD_switch (Val := Val)]; unfold shrDR
    exact (exists_intro (Ψ := fun r => iprop(CertAtG (interp := interpI) true none {a.atom} ℓ r ∗
      lerR (GF := GF) (Loc := Loc) {a.atom} r U')) W₁).trans or_intro_r
  imodintro
  iexists k, U', ℓk, v, vs, b'
  isplit
  · ipureintro; exact ⟨hA, hreach, hv, hcon⟩
  isplitl [HS]; iexact HS
  isplitr [HR]
  · iapply hfin; isplitl []; iexact Hc2; iexact Hler
  iexact HR

/-- The twin of `shr_narrowX` (`Sem/SeenI.lean`, the theorem `shr_narrowX`, :211): its statement with `shrI = shrZ` and
    its `RdI` read as `∃ n, RdI n` of the indexed interface. -/
theorem shr_narrowX_twin [RdrSwitch GF Loc Val K B interpI] [IslandsIdxHead GF (LCode Loc K B) interpI]
    {U : Share CAtom K B} {a : CAtom} {ℓ : Loc} {S : Mem.St GF}
    {p : List NStep} (hn : U.NarrowPathL p) :
    liftI (Mem.state S) ∗ alive a.atom ∗ RawI.readLiveN (GF := GF) (Loc := Loc) U p ∗ RawI.shrZ (GF := GF) U a.atom ℓ ∗
      (∃ n, IslandsIdxTok.RdI (GF := GF) (interp := interpI) n) ⊢@{T}
      upd (interp := interpI) iprop(∃ (k : Nat) (U' : Share CAtom K B) (ℓk : Loc) (v : Val) (vs : List Val) (b' : B),
        ⌜U.NarrowAt p k U' ∧ RawI.Reach S ℓ p ℓk ∧ Mem.reads S ℓk v ∧ Mem.IsCon (GF := GF) (Loc := Loc) v b' k vs⌝ ∧
        (liftI (Mem.state S) ∗ RawI.shrZ (GF := GF) U' a.atom ℓ ∗
          ∃ n, IslandsIdxTok.RdI (GF := GF) (interp := interpI) n)) := by
  iintro ⟨HS, Ha, Hlv, HZ, ⟨%n, HR⟩⟩
  imod (shr_narrowX_n (n := n) (S := S) hn) $$ [HS Ha Hlv HZ HR]
    with ⟨%k, %U', %ℓk, %v, %vs, %b', %h, HS, HZ, HR⟩
  · isplitl [HS]; iexact HS; isplitl [Ha]; iexact Ha; isplitl [Hlv]; iexact Hlv; isplitl [HZ]; iexact HZ; iexact HR
  imodintro
  iexists k, U', ℓk, v, vs, b'
  isplit
  · ipureintro; exact h
  isplitl [HS]; iexact HS; isplitl [HZ]; iexact HZ
  iexists n; iexact HR

end Reveal

end BorrowCheck.BL.ResCore
