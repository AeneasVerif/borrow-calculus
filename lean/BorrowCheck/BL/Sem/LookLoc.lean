module

public import BorrowCheck.BL.Sem.LookNavLoc

@[expose] public noncomputable section

/-! L4, located: THE LOOK (C6) at the resource level (XC), unwired. `LookGoal` is the look's statement at one located
    code; one lemma per case of `core-r8.md` §4.3, run on the head chase in `LookHeadLoc` (`lookR` is C6); `look_root`
    the root instance C21 (i). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI (LCode LeafI rawI rawsI rawAltsI interpI ownerK keep_reads ReadsPLG)
open Islands2 (Codes)
open Worlds (dead dead_mono)

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]

local notation "T" => tProp GF (LCode Loc K B)

section Defs

/-- Where the look stops: a one-alternative cell with its tag read, or a pinned pointer with its pointer read. -/
def LookEndS (S : Mem.St GF) (c : Share CAtom K B × Loc) : Prop :=
  (∃ (b : B) (m : Nat) (σs : List (Share CAtom K B)) (v : Val) (vs : List Val), c.1 = .variant b [(m, σs)] ∧
    Mem.reads S c.2 v ∧ Mem.IsCon (GF := GF) (Loc := Loc) v b m vs ∧ vs.length = σs.length) ∨
  (∃ (b : B) (y : Nat) (X : Share CAtom K B) (v : Val) (ℓ' : Loc) (L : Layout B), c.1 = .ptr b (.pin y X) ∧
    Mem.reads S c.2 v ∧ Mem.IsPtr (GF := GF) v b ℓ' L ∧ LocGeom.addr ℓ' = y)

/-- `LookEndS` with the value read at the end. -/
def LookEndV (S : Mem.St GF) (v : Val) (c : Share CAtom K B × Loc) : Prop :=
  (∃ (b : B) (m : Nat) (σs : List (Share CAtom K B)) (vs : List Val), c.1 = .variant b [(m, σs)] ∧
    Mem.reads S c.2 v ∧ Mem.IsCon (GF := GF) (Loc := Loc) v b m vs ∧ vs.length = σs.length) ∨
  (∃ (b : B) (y : Nat) (X : Share CAtom K B) (ℓ' : Loc) (L : Layout B), c.1 = .ptr b (.pin y X) ∧
    Mem.reads S c.2 v ∧ Mem.IsPtr (GF := GF) v b ℓ' L ∧ LocGeom.addr ℓ' = y)

theorem LookEndV.endS {S : Mem.St GF} {v : Val} {c : Share CAtom K B × Loc} (h : LookEndV S v c) :
    LookEndS S c := by
  rcases h with ⟨b, m, σs, vs, h⟩ | ⟨b, y, X, ℓ', L, h⟩
  · exact .inl ⟨b, m, σs, v, vs, h⟩
  · exact .inr ⟨b, y, X, v, ℓ', L, h⟩

/-- The bound's part at the end of `ss`: a cell (case 3) or a shared reference of a live atom (case 4, level 1). -/
def EndOk (w : World) (old : Share CAtom K B) : Prop :=
  ((∃ (b : B) (alts : List (Nat × List (Share CAtom K B))), old.hdR (dead w) = .variant b alts) ∧ old.hollow (dead w) = false) ∨
  ∃ (b : B) (T₀ : Share CAtom K B) (a : CAtom) (L : Layout B), Leaf.isRef (K := K) b = true ∧ dead w a = false ∧
    old = .ptr b (.life (.read T₀) a (.none L))

/-- A `key` step follows a `ref` step; at the head of the path the witness is a reference's pointee. -/
def KeyRP (c : Share CAtom K B × Loc) (ss : List SStepG) : Prop :=
  ∀ l r, ss = l ++ .key :: r → l.getLast? = some .ref ∨ (l = [] ∧ c.1.RefPointee = true)

end Defs

section Goal

variable [IslandsG GF (LCode Loc K B) interpI] [SeatReads GF (LCode Loc K B) Loc interpI]
  [IslandsIdxTok GF (LCode Loc K B) interpI] [IslandsIdx GF (LCode Loc K B) interpI]
  [IslandsFin GF (LCode Loc K B) interpI]

attribute [local instance] IslandsIdxTok.fzN_persistent IslandsIdxTok.root_persistent IslandsG.fin_persistent

/-- The look's statement at the located code `c` against the bound `U` along `ss`. -/
def LookGoal (L₀ : Slot → (Share CAtom K B × Loc) → Prop) (D₀ : Atom → Prop) (n : Nat) (w : World)
    (S : Mem.St GF) (c : Share CAtom K B × Loc) (U : Share CAtom K B) (ss : List SStepG) : Prop :=
  ∀ (old : Share CAtom K B) (u : Finset Atom) (Zs : SLog Loc K B) (Ds : List Atom),
    GetAtG old U ss → LiveP w U ss → EndOk w old → KeyRP c ss → LookInv (finOf Zs) (· ∈ Ds) w c U →
    (∀ t c', L₀ t c' → finOf Zs t c') → (∀ a, D₀ a → a ∈ Ds) →
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗ aliveD u ∗
      CertAtTN (interp := interpI) n u c.2 c.1 ∗ evLog (GF := GF) Zs Ds ⊢
    upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ liftI (Mem.state S) ∗
      ∃ (Zs' : SLog Loc K B) (Ds' : List Atom) (v : Val) (ce : Share CAtom K B × Loc) (u' : Finset Atom),
        ⌜LookDom w (finOf Zs') (· ∈ Ds') (fun c' => c' = ce ∧ LookEndV (GF := GF) S v c') c U ss ∧
          ReadsPLG S c.2 U ss v ∧ (∀ t c', finOf Zs t c' → finOf Zs' t c') ∧ (∀ a ∈ Ds, a ∈ Ds')⌝ ∧
        (evLog (GF := GF) Zs' Ds' ∗ aliveD u' ∗ CertAtTN (interp := interpI) n u' ce.2 ce.1))

variable {n : Nat} {w : World} {S : Mem.St GF} {L₀ : Slot → (Share CAtom K B × Loc) → Prop} {D₀ : Atom → Prop}

private theorem noOpen1 {s : SubStep} (h1 : s ≠ .content) (h2 : s ≠ .cont) : NoOpen [s] := fun x hx => by
  simp only [List.mem_singleton] at hx; subst hx; exact ⟨h1, h2⟩

/-- Rewrite the input: a new certificate, a new log; map the output's pure facts. -/
private theorem goal_map {c c' : Share CAtom K B × Loc} {U U' : Share CAtom K B} {ss ss' : List SStepG}
    {u u' : Finset Atom} {Zs Zs₁ : SLog Loc K B} {Ds Ds₁ : List Atom} {old : Share CAtom K B}
    (h0 : ∀ t c₀, L₀ t c₀ → finOf Zs t c₀) (d0 : ∀ a, D₀ a → a ∈ Ds)
    (ih : LookGoal L₀ D₀ n w S c' U' ss') (hG : GetAtG old U' ss') (hl : LiveP w U' ss') (hE : EndOk w old)
    (hk : KeyRP c' ss') (hI : LookInv (finOf Zs₁) (· ∈ Ds₁) w c' U')
    (hin : IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗ aliveD u ∗
      CertAtTN (interp := interpI) n u c.2 c.1 ∗ evLog (GF := GF) Zs Ds ⊢
      upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗
        liftI (Mem.state S) ∗ aliveD u' ∗ CertAtTN (interp := interpI) n u' c'.2 c'.1 ∗ evLog (GF := GF) Zs₁ Ds₁))
    (hZ : ∀ t c₀, finOf Zs t c₀ → finOf Zs₁ t c₀) (hD : ∀ a ∈ Ds, a ∈ Ds₁)
    (hout : ∀ (L : Slot → (Share CAtom K B × Loc) → Prop) (D : Atom → Prop) (v : Val)
      (E : Share CAtom K B × Loc → Prop),
      (∀ t c₀, finOf Zs₁ t c₀ → L t c₀) → (∀ a ∈ Ds₁, D a) →
      LookDom w L D E c' U' ss' → ReadsPLG S c'.2 U' ss' v → LookDom w L D E c U ss ∧ ReadsPLG S c.2 U ss v) :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗ aliveD u ∗
      CertAtTN (interp := interpI) n u c.2 c.1 ∗ evLog (GF := GF) Zs Ds ⊢
    upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ liftI (Mem.state S) ∗
      ∃ (Zs' : SLog Loc K B) (Ds' : List Atom) (v : Val) (ce : Share CAtom K B × Loc) (u'' : Finset Atom),
        ⌜LookDom w (finOf Zs') (· ∈ Ds') (fun c₀ => c₀ = ce ∧ LookEndV (GF := GF) S v c₀) c U ss ∧
          ReadsPLG S c.2 U ss v ∧ (∀ t c₀, finOf Zs t c₀ → finOf Zs' t c₀) ∧ (∀ a ∈ Ds, a ∈ Ds')⌝ ∧
        (evLog (GF := GF) Zs' Ds' ∗ aliveD u'' ∗ CertAtTN (interp := interpI) n u'' ce.2 ce.1)) := by
  refine hin.trans ((IslandsG.upd_mono (ih old u' Zs₁ Ds₁ hG hl hE hk hI (fun t c₀ h => hZ t c₀ (h0 t c₀ h)) (fun a h => hD a (d0 a h)))).trans
    (IslandsG.upd_trans.trans (IslandsG.upd_mono ?_)))
  refine sep_mono_right (sep_mono_right (exists_mono fun Zs' => exists_mono fun Ds' => exists_mono fun v =>
    exists_mono fun ce => exists_mono fun u'' => and_mono_left (pure_mono fun ⟨h₁, h₂, h₃, h₄⟩ => ?_)))
  obtain ⟨a, b⟩ := hout _ _ v _ h₃ h₄ h₁ h₂
  exact ⟨a, b, fun t c₀ h => h₃ t c₀ (hZ t c₀ h), fun x hx => h₄ x (hD x hx)⟩

private theorem upd_frame_cert {u u' : Finset Atom} {c c' : Share CAtom K B × Loc} {Zs : SLog Loc K B}
    {Ds : List Atom} {Q : T}
    (hc : aliveD u ∗ now (· = w) ∗ CertAtTN (interp := interpI) n u c.2 c.1 ∗ evLog (GF := GF) Zs Ds ⊢
      aliveD u' ∗ CertAtTN (interp := interpI) n u' c'.2 c'.1 ∗ Q) :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗ aliveD u ∗
      CertAtTN (interp := interpI) n u c.2 c.1 ∗ evLog (GF := GF) Zs Ds ⊢
      upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗
        liftI (Mem.state S) ∗ aliveD u' ∗ CertAtTN (interp := interpI) n u' c'.2 c'.1 ∗ Q) := by
  refine (?_ : _ ⊢ _).trans IslandsG.upd_intro
  iintro ⟨HR, #Hw, HS, #Ha, #Hc, #Hl⟩
  ihave H := hc $$ [Ha Hw Hc Hl]
  · isplitl []; iexact Ha; isplitl []; iexact Hw; isplitl []; iexact Hc; iexact Hl
  icases H with ⟨Ha', Hc', HQ⟩
  isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS
  isplitl [Ha']; iexact Ha'; isplitl [Hc']; iexact Hc'; iexact HQ

/-- Case (a): a pin. -/
theorem look_pin {σ U : Share CAtom K B} {y : Nat} {ℓ : Loc} {ss : List SStepG}
    (ih : LookGoal L₀ D₀ n w S (σ, ℓ) U ss) : LookGoal L₀ D₀ n w S (.pin y σ, ℓ) U ss := by
  intro old u Zs Ds hG hl hE hk hI h0 d0
  refine goal_map h0 d0 (c' := (σ, ℓ)) (u' := u) (Zs₁ := Zs) (Ds₁ := Ds) ih hG hl hE (fun l r h => hk l r h) hI.pin
    (upd_frame_cert ?_) (fun _ _ h => h) (fun _ h => h) fun _ _ _ _ _ _ hd hr => ⟨.pin hd, hr⟩
  iintro ⟨#Ha, -, #Hc, #Hl⟩
  isplitl []; iexact Ha
  isplitl []
  · have h0 : CertAtTN (interp := interpI) n u ℓ (.pin y σ) ⊢@{T} CertAtTN (interp := interpI) n u ℓ σ :=
      cert_part0 (tol := false) (D := fun _ => False) (π := [.pin]) (Sub.pin .here) (noOpen1 (by intro h; cases h) (by intro h; cases h))
    ihave H := h0 $$ Hc
    iexact H
  · iexact Hl

/-- Case (b): a lender, alive or dead. -/
theorem look_lend {X U : Share CAtom K B} {s : Slot} {ℓ : Loc} {ss : List SStepG}
    (ih : LookGoal L₀ D₀ n w S (X, ℓ) U ss) : LookGoal L₀ D₀ n w S (.life .show s X, ℓ) U ss := by
  intro old u Zs Ds hG hl hE hk hI h0 d0
  refine goal_map h0 d0 (c' := (X, ℓ)) (u' := u) (Zs₁ := Zs) (Ds₁ := Ds) ih hG hl hE
    (fun l r h => (hk l r h).imp_right fun ⟨_, e⟩ => by simp [Share.RefPointee] at e) hI.lend
    (upd_frame_cert ?_) (fun _ _ h => h) (fun _ h => h) fun _ _ _ _ _ _ hd hr => ⟨.lend hd, hr⟩
  iintro ⟨#Ha, -, #Hc, #Hl⟩
  isplitl []; iexact Ha
  isplitl []
  · have h0 : CertAtTN (interp := interpI) n u ℓ (.life .show s X) ⊢@{T} CertAtTN (interp := interpI) n u ℓ X :=
      cert_part0 (tol := false) (D := fun _ => False) (π := [.shw]) (Sub.shw .here) (noOpen1 (by intro h; cases h) (by intro h; cases h))
    ihave H := h0 $$ Hc
    iexact H
  · iexact Hl

private theorem refPointee_cont {C P κ : Share CAtom K B} {e : Slot}
    (h : (Share.life (.edit C P) e κ).RefPointee = true) : κ.RefPointee = true := by
  cases κ <;> simp_all [Share.RefPointee]

/-- Case (d): an edit node whose atom is dead: `†e` joins the log, the certificate passes by `cont`. -/
theorem look_cont {C P κ U : Share CAtom K B} {e : Slot} {ℓ : Loc} {ss : List SStepG} (he : dead w e = true)
    (ih : LookGoal L₀ D₀ n w S (κ, ℓ) U ss) : LookGoal L₀ D₀ n w S (.life (.edit C P) e κ, ℓ) U ss := by
  intro old u Zs Ds hG hl hE hk hI h0 d0
  have hd : e.atom ∈ w.dead := World.dead_iff.1 he
  refine goal_map h0 d0 (c' := (κ, ℓ)) (u' := u) (Zs₁ := Zs) (Ds₁ := Ds ++ [e.atom]) ih hG hl hE
    (fun l r h => (hk l r h).imp_right fun ⟨a, b⟩ => ⟨a, refPointee_cont b⟩)
    ((hI.cont he).mono (fun _ _ h => h) fun _ h => List.mem_append_left _ h)
    (upd_frame_cert ?_) (fun _ _ h => h) (fun _ h => List.mem_append_left _ h)
    fun _ _ _ _ _ hD hd' hr => ⟨.cont (hD _ (by simp)) hd', hr⟩
  have hdd : now (· = w) ⊢@{T} [∗list] m ∈ [e.atom], dead m :=
    now_eq_deaths (GF := GF) (C := LCode Loc K B) fun m hm => by simp at hm; subst hm; exact hd
  have hc : aliveD (u ∪ ∅) ∗ ([∗list] m ∈ [e.atom], dead m) ∗
      CertAtTN (interp := interpI) n u ℓ (.life (.edit C P) e κ) ⊢@{T} CertAtTN (interp := interpI) n (u ∪ ∅) ℓ κ :=
    cert_part (tol := false) (π := [.cont]) (Sub.cont (by simp) .here)
  rw [Finset.union_empty] at hc
  iintro ⟨#Ha, #Hw, #Hc, #Hl⟩
  ihave #HD := hdd $$ Hw
  isplitl []; iexact Ha
  isplitl []
  · ihave H := hc $$ [Ha HD Hc]
    · isplitl []; iexact Ha; isplitl []; iexact HD; iexact Hc
    iexact H
  · iapply (evLog_deaths (GF := GF) (C := LCode Loc K B)); isplitl []; iexact Hl; iexact HD

/-- Case (e), a dead loan of the bound: a step of the bound only. -/
theorem look_loan {c : Share CAtom K B × Loc} {m : CAtom} {u₀ : Share CAtom K B} {ss : List SStepG}
    (ih : LookGoal L₀ D₀ n w S c u₀ ss) : LookGoal L₀ D₀ n w S c (.life .none m u₀) (.loan :: ss) := by
  intro old u Zs Ds hG hl hE hk hI h0 d0
  cases hG with | loan hG' =>
  cases hl with | loan hm hl' =>
  have hm' : dead w m = true := World.dead_iff.2 hm
  refine goal_map h0 d0 (c' := c) (u' := u) (Zs₁ := Zs) (Ds₁ := Ds) ih hG' hl' hE
    (fun l r h => by
      rcases hk (.loan :: l) r (by rw [h]; rfl) with h' | ⟨h', -⟩
      · cases l with
        | nil => simp at h'
        | cons x l => exact .inl (by simpa [List.getLast?_cons] using h')
      · cases h')
    ((LookInv.dead_right_iff hm').1 hI) (upd_frame_cert ?_) (fun _ _ h => h) (fun _ h => h)
    fun _ _ _ _ _ _ hd hr => ⟨.loan hm' hd, .loan hr⟩
  iintro ⟨#Ha, -, #Hc, #Hl⟩
  isplitl []; iexact Ha; isplitl []; iexact Hc; iexact Hl

/-- Case (e), a lender of the bound (any atom): a step of the bound only. -/
theorem look_shr {c : Share CAtom K B × Loc} {m : CAtom} {u₀ : Share CAtom K B} {ss : List SStepG}
    (ih : LookGoal L₀ D₀ n w S c u₀ ss) : LookGoal L₀ D₀ n w S c (.life .show m u₀) (.shr :: ss) := by
  intro old u Zs Ds hG hl hE hk hI h0 d0
  cases hG with | shr hG' =>
  cases hl with | shr hl' =>
  refine goal_map h0 d0 (c' := c) (u' := u) (Zs₁ := Zs) (Ds₁ := Ds) ih hG' hl' hE
    (fun l r h => by
      rcases hk (.shr :: l) r (by rw [h]; rfl) with h' | ⟨h', -⟩
      · cases l with
        | nil => simp at h'
        | cons x l => exact .inl (by simpa [List.getLast?_cons] using h')
      · cases h')
    (LookInv.show_right_iff.1 hI) (upd_frame_cert ?_) (fun _ _ h => h) (fun _ h => h)
    fun _ _ _ _ _ _ hd hr => ⟨.shr hd, .shr hr⟩
  iintro ⟨#Ha, -, #Hc, #Hl⟩
  isplitl []; iexact Ha; isplitl []; iexact Hc; iexact Hl

theorem evLog_one {t : Slot} {c : LCode Loc K B} {f : Finset (Islands2.End (LCode Loc K B))} {a : Atom} :
    liftI (IslandsTok.FinR (GF := GF) t c f) ∗ dead a ⊢@{T} evLog (GF := GF) [(t, c, f)] [a] := by
  unfold evLog evFin
  exact sep_mono (BigSepL.bigSepL_singleton (Φ := fun (_ : Nat) (z : Slot × LCode Loc K B ×
    Finset (Islands2.End (LCode Loc K B))) => (liftI (IslandsTok.FinR (GF := GF) z.1 z.2.1 z.2.2) : T))
    (x := (t, c, f))).2 (BigSepL.bigSepL_singleton (Φ := fun _ m => (dead m : T))).2

/-- Case (c): a dead claim. (NAV-CLAIM) gives the island's final code `c_t` at the same place and `SatF c_t (P,ℓ)`;
    the log takes `c_t`, `SatF`'s log and `†t`; the claim law moves the certificate to `c_t`. A claim whose final code
    is `none` faces no bound the look reads (`hnone`). -/
theorem look_claim [RdrSwitch GF Loc Val K B interpI]
    {t : Slot} {P U : Share CAtom K B} {ℓ : Loc} {ss : List SStepG} (ht : dead w t = true)
    (hnone : ∀ (L₀ : Layout B) (ℓ₀ : Loc) (Lx : Slot → (Share CAtom K B × Loc) → Prop) (Dx : Atom → Prop),
      ¬ LookInv Lx Dx w (.none L₀, ℓ₀) U)
    (ih : ∀ c', c'.2 = ℓ → (∀ c₀, L₀ t c₀ → c₀ = c') → LookGoal L₀ D₀ n w S c' U ss) :
    LookGoal L₀ D₀ n w S (.life .none t P, ℓ) U ss := by
  intro old u Zs Ds hG hl hE hk hI h0 d0
  have hd : t.atom ∈ w.dead := World.dead_iff.1 ht
  have hdt : now (· = w) ⊢@{T} dead t.atom := now_mono fun _ e => e ▸ hd
  iintro ⟨HR, #Hw, HS, #Ha, #Hc, #Hl⟩
  ihave #Hd := hdt $$ Hw
  imod (nav_claim_dead (GF := GF) (n := n) (u := u) (ℓ := ℓ) (t := t) (P := P)) $$ [HR Ha Hd Hc]
    with ⟨HR, %c_t, %f_t, %hloc, #HF, HSat⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; isplitl []; iexact Hd; iexact Hc
  unfold SatF
  icases HSat with ⟨%R, %Zs₂, %Ds₂, %hu, #Hl₂, #Hle⟩
  have hfe : leF (GF := GF) R ((P, ℓ) : LCode Loc K B) ⊢@{T}
      now (fun w' => Codes.le (W := World) w' R ((P, ℓ) : LCode Loc K B)) := fact_elim
  ihave #Hle' := hfe $$ Hle
  ihave %hw := ((log_now_sep_now (GF := GF) (C := LCode Loc K B) (ν := (· = w))
    (μ := fun w' => Codes.le (W := World) w' R ((P, ℓ) : LCode Loc K B))).trans (now_elim fun w' h => by
      obtain ⟨e', h⟩ := h; exact e' ▸ h)) $$ [Hw Hle']
  · isplitl []; iexact Hw; iexact Hle'
  obtain ⟨-, hRu⟩ := (RdrSwitch.hU (GF := GF) (Val := Val) (interp := interpI) _ _ _ _).1 hu
  ihave #H1 := (evLog_one (GF := GF) (t := t) (c := c_t) (f := f_t) (a := t.atom)) $$ [HF Hd]
  · isplitl []; iexact HF; iexact Hd
  ihave #H2 := (evLog_app (GF := GF) (C := LCode Loc K B)) $$ [Hl Hl₂]
  · isplitl []; iexact Hl; iexact Hl₂
  ihave #Hl₁ := (evLog_app (GF := GF) (C := LCode Loc K B)) $$ [H2 H1]
  · isplitl []; iexact H2; iexact H1
  imod (evLog_fun (GF := GF) (interp := interpI) (C := LCode Loc K B)) $$ Hl₁ with #Hf
  ihave %hfun := (now_elim (ι := Islands2.End (LCode Loc K B)) (PROP := IProp GF) fun _ h => h) $$ Hf
  ihave #Hn := (evLog_now (GF := GF) (C := LCode Loc K B)) $$ Hl₁
  ihave %hD₁ := ((log_now_sep_now (GF := GF) (C := LCode Loc K B) (ν := (· = w))).trans (now_elim fun w' h => by
      obtain ⟨e', h⟩ := h; exact e' ▸ h)) $$ [Hw Hn]
  · isplitl []; iexact Hw; iexact Hn
  have hZ : ∀ t' c', finOf Zs t' c' → finOf (Zs ++ Zs₂ ++ [(t, c_t, f_t)]) t' c' :=
    fun _ _ ⟨f, h⟩ => ⟨f, by simp [h]⟩
  have hZ₂ : ∀ t' c', finOf Zs₂ t' c' → finOf (Zs ++ Zs₂ ++ [(t, c_t, f_t)]) t' c' :=
    fun _ _ ⟨f, h⟩ => ⟨f, by simp [h]⟩
  have hc : finOf (Zs ++ Zs₂ ++ [(t, c_t, f_t)]) t c_t := ⟨f_t, by simp⟩
  have hDD : ∀ a ∈ Ds, a ∈ Ds ++ Ds₂ ++ [t.atom] := fun _ h => by simp [h]
  have hDD₂ : ∀ a ∈ Ds₂, a ∈ Ds ++ Ds₂ ++ [t.atom] := fun _ h => by simp [h]
  have hsat : SatH (finOf (Zs ++ Zs₂ ++ [(t, c_t, f_t)])) (· ∈ Ds ++ Ds₂ ++ [t.atom]) w c_t P :=
    ⟨R.1, hRu.mono hZ₂ hDD₂, hw.2⟩
  have hI' : LookInv (finOf (Zs ++ Zs₂ ++ [(t, c_t, f_t)])) (· ∈ Ds ++ Ds₂ ++ [t.atom]) w c_t U :=
    LookInv.claim hfun ht hc hsat.lookInv (hI.mono hZ hDD)
  have hN : c_t.1.isNone = false := by
    cases e : c_t.1 with
    | none L₀ =>
      obtain ⟨c₁, c₂⟩ := c_t
      simp only at e; subst e
      exact absurd hI' (hnone _ _ _ _)
    | _ => rfl
  have hL : c_t.1.layout = P.layout := (ResF.layout hRu).trans (layout_eq_of_leHf hw.2)
  have hRes : Res (finOf (Zs ++ Zs₂ ++ [(t, c_t, f_t)])) (· ∈ Ds ++ Ds₂ ++ [t.atom]) (.life .none t P, ℓ) c_t.1 :=
    .claim (by simp) hc hloc hL hN .keep
  ihave #Hc' := (cert_resT (interp := interpI) (n? := some n) (u := u) hRes) $$ [Ha Hl₁ Hc]
  · isplitl []; iexact Ha; isplitl []; iexact Hl₁; iexact Hc
  have hk' : KeyRP c_t ss := fun l r h => (hk l r h).imp_right fun ⟨_, e⟩ => by simp [Share.RefPointee] at e
  have hgoal := ih c_t hloc (fun c₀ h => hfun _ _ _ (hZ _ _ (h0 _ _ h)) hc) old u _ _ hG hl hE hk' hI'
    (fun t' c' h => hZ _ _ (h0 _ _ h)) (fun a h => hDD a (d0 a h))
  rw [hloc] at hgoal
  ihave Hg := hgoal $$ [HR Hw HS Ha Hc' Hl₁]
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Ha
    isplitl []; iexact Hc'; iexact Hl₁
  imod Hg with ⟨HR, HS, %Zs', %Ds', %v, %ce, %u', %⟨h₁, h₂, h₃, h₄⟩, Hl'⟩
  imodintro
  isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
  iexists Zs', Ds', v, ce, u'
  isplit
  · ipureintro
    refine ⟨.claim (h₄ _ (by simp)) (h₃ _ _ hc) hloc ⟨R.1, (hRu.mono hZ₂ hDD₂).mono h₃ h₄, hw.2⟩ h₁, ?_,
      fun t' c' h => h₃ t' c' (hZ t' c' h), fun a h => h₄ a (hDD a h)⟩
    exact h₂
  · iexact Hl'

theorem hD_of {Zs : SLog Loc K B} {Ds : List Atom} :
    now (· = w) ∗ evLog (GF := GF) Zs Ds ⊢@{T} ⌜∀ a ∈ Ds, a ∈ w.dead⌝ :=
  (sep_mono_right (evLog_now (GF := GF) (C := LCode Loc K B))).trans
    ((log_now_sep_now (GF := GF) (C := LCode Loc K B) (ν := (· = w))).trans (now_elim fun w' h => by
      obtain ⟨e', h⟩ := h; exact e' ▸ h))

/-- First a fact read through (NAV) with the clock and the state, then the rest. -/
private theorem goal_read {φ : Prop} {c : Share CAtom K B × Loc}
    {u : Finset Atom} {Zs : SLog Loc K B} {Ds : List Atom} {Q : T}
    (hread : (∀ a ∈ Ds, a ∈ w.dead) →
      IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ aliveD u ∗ CertAtTN (interp := interpI) n u c.2 c.1 ∗
        iprop(now (· = w) ∗ liftI (Mem.state S)) ⊢
      upd (interp := interpI) iprop(⌜φ⌝ ∧ (IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
        iprop(now (· = w) ∗ liftI (Mem.state S)))))
    (hthen : (∀ a ∈ Ds, a ∈ w.dead) → φ →
      IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗ aliveD u ∗
        CertAtTN (interp := interpI) n u c.2 c.1 ∗ evLog (GF := GF) Zs Ds ⊢ upd (interp := interpI) Q) :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗ aliveD u ∗
      CertAtTN (interp := interpI) n u c.2 c.1 ∗ evLog (GF := GF) Zs Ds ⊢ upd (interp := interpI) Q := by
  iintro ⟨HR, #Hw, HS, #Ha, #Hc, #Hl⟩
  ihave %hD := (hD_of (GF := GF) (Zs := Zs) (Ds := Ds)) $$ [Hw Hl]
  · isplitl []; iexact Hw; iexact Hl
  ihave H := (hread hD) $$ [HR Ha Hc Hw HS]
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; isplitl []; iexact Hc; isplitl []; iexact Hw; iexact HS
  imod H with ⟨%hφ, HR, -, HS⟩
  iapply (hthen hD hφ)
  isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Ha
  isplitl []; iexact Hc; iexact Hl

/-- SHAPE's realised node through (NAV). -/
theorem nav_nodeOk [RdrSwitch GF Loc Val K B interpI] {u : Finset Atom} {σ : Share CAtom K B} {ℓ : Loc} :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ aliveD u ∗ CertAtTN (interp := interpI) n u ℓ σ ∗
      now (· = w) ⊢
    upd (interp := interpI) iprop(⌜Transp w σ ∨ NodeOk w σ⌝ ∧
      (IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w))) := by
  refine nav_use (GF := GF) fun g r_c Zs Ds hr hn => ?_
  iintro ⟨#Hl, #Hw, HS⟩
  ihave %hD := (hD_of (GF := GF) (Zs := Zs) (Ds := Ds)) $$ [Hw Hl]
  · isplitl []; iexact Hw; iexact Hl
  ihave H := (strip_nodeOk (GF := GF) hD hr hn) $$ [Hw HS]
  · isplitl []; iexact Hw; iexact HS
  icases H with ⟨%h, HS⟩
  isplit
  · ipureintro; exact h
  · isplitl []; iexact Hw; iexact HS

private theorem keyRP_step {c c' : Share CAtom K B × Loc} {s : SStepG} {ss : List SStepG} (hs : s ≠ .ref)
    (hk : KeyRP c (s :: ss)) : KeyRP c' ss := fun l r h => by
  rcases hk (s :: l) r (by rw [h]; rfl) with h' | ⟨h', -⟩
  · cases l with
    | nil => simp at h'; exact absurd h' hs
    | cons x l => exact .inl (by simpa [List.getLast?_cons] using h')
  · cases h'

/-- Case (f), a tuple field. -/
theorem look_tup [RdrSwitch GF Loc Val K B interpI] {σ : Share CAtom K B} {ℓ : Loc}
    {Us : List (Share CAtom K B)} {i : Nat} {ss : List SStepG} (hok : NodeOk w σ) (hT : ¬ Transp w σ)
    (ih : ∀ (σs : List (Share CAtom K B)) (u' : Share CAtom K B) (h : i < σs.length), σ = .tuple σs →
      Us[i]? = some u' → LookGoal L₀ D₀ n w S (σs[i], LocGeom.field ℓ i) u' ss) :
    LookGoal L₀ D₀ n w S (σ, ℓ) (.tuple Us) (.tup i :: ss) := by
  intro old u Zs Ds hG hl hE hk hI h0 d0
  cases hG with | tup hu hG' =>
  cases hl with | tup hu' hl' =>
  rw [hu] at hu'; cases hu'
  refine goal_read (φ := ∃ σs vs, σ = .tuple σs ∧ vs.length = σs.length ∧
    Mem.reads S ℓ (Mem.tup GF vs)) (fun hD => ?_) (fun hD hφ => ?_)
  · rcases LookInv.shape_tuple (fun a h => hD a h) hok hI with h | ⟨σs, rfl⟩
    · exact absurd h hT
    refine (nav_use (GF := GF) (F := iprop(now (· = w) ∗ liftI (Mem.state S)))
      (φ := ∃ vs : List Val, vs.length = σs.length ∧ Mem.reads S ℓ (Mem.tup GF vs))
      fun g r_c Zs₀ Ds₀ hr hn => ?_).trans (IslandsG.upd_mono (and_mono_left
      (pure_mono fun ⟨vs, h1, h2⟩ => ⟨σs, vs, rfl, h1, h2⟩)))
    iintro ⟨-, ⟨#Hw, HS⟩, HQ⟩
    ihave H := (strip_read (S := S) (row_tuple (GF := GF) hr hn)
      (fun x _ => (Mem.node_reads (S := S) (ℓ := ℓ) (n := σs.length)))) $$ [HS HQ]
    · isplitl [HS]; iexact HS; iexact HQ
    icases H with ⟨%h, HS, HQ⟩
    isplit
    · ipureintro; obtain ⟨_, -, vs, h1, h2⟩ := h; exact ⟨vs, h1, h2⟩
    · isplitl [HS]
      · isplitl []; iexact Hw; iexact HS
      · iexact HQ
  · obtain ⟨σs, vs, rfl, hvs, hrd⟩ := hφ
    obtain ⟨hlen, hf⟩ := LookInv.tuple hI
    obtain ⟨hiU, rfl⟩ := List.getElem?_eq_some_iff.1 hu
    have hi : i < σs.length := hlen ▸ hiU
    refine goal_map h0 d0 (c' := (σs[i], LocGeom.field ℓ i)) (u' := u) (Zs₁ := Zs) (Ds₁ := Ds)
      (ih σs _ hi rfl hu) hG' hl' hE (keyRP_step (by intro h; cases h) hk) (hf i hi hiU)
      (upd_frame_cert ?_) (fun _ _ h => h) (fun _ h => h)
      fun _ _ _ _ _ _ hd hr => ⟨.tup hi hu hd, .tup hrd (hvs ▸ hi) hu hr⟩
    have h0 : CertAtTN (interp := interpI) n u ℓ (.tuple σs) ⊢@{T}
        CertAtTN (interp := interpI) n u (LocGeom.field ℓ i) σs[i] :=
      cert_part0 (tol := false) (D := fun _ => False) (π := [.fld i]) (Sub.fld hi .here)
        (noOpen1 (by intro h; cases h) (by intro h; cases h))
    iintro ⟨#Ha, -, #Hc, #Hl⟩
    ihave H := h0 $$ Hc
    isplitl []; iexact Ha; isplitl [H]; iexact H; iexact Hl

/-- Case (f), a field of a one-alternative variant. -/
theorem look_con [RdrSwitch GF Loc Val K B interpI] {σ : Share CAtom K B} {ℓ : Loc} {b : B} {k j : Nat}
    {us : List (Share CAtom K B)} {ss : List SStepG} (hok : NodeOk w σ) (hT : ¬ Transp w σ)
    (ih : ∀ (σs : List (Share CAtom K B)) (u' : Share CAtom K B) (h : j < σs.length), σ = .variant b [(k, σs)] →
      us[j]? = some u' → LookGoal L₀ D₀ n w S (σs[j], LocGeom.cfield ℓ k j) u' ss) :
    LookGoal L₀ D₀ n w S (σ, ℓ) (.variant b [(k, us)]) (.con k j :: ss) := by
  intro old u Zs Ds hG hl hE hk hI h0 d0
  cases hG with | con hu hG' =>
  cases hl with | con hu' hl' =>
  rw [hu] at hu'; cases hu'
  refine goal_read (φ := ∃ σs v vs, σ = .variant b [(k, σs)] ∧ vs.length = σs.length ∧
    Mem.IsCon (GF := GF) (Loc := Loc) v b k vs ∧ Mem.reads S ℓ v) (fun hD => ?_) (fun hD hφ => ?_)
  · rcases LookInv.shape_con (fun a h => hD a h) hok hI with h | ⟨σs, rfl⟩
    · exact absurd h hT
    refine (nav_use (GF := GF) (F := iprop(now (· = w) ∗ liftI (Mem.state S)))
      (φ := ∃ (v : Val) (vs : List Val), vs.length = σs.length ∧ Mem.IsCon (GF := GF) (Loc := Loc) v b k vs ∧
        Mem.reads S ℓ v)
      fun g r_c Zs₀ Ds₀ hr hn => ?_).trans (IslandsG.upd_mono (and_mono_left
      (pure_mono fun ⟨v, vs, h1, h2, h3⟩ => ⟨σs, v, vs, rfl, h1, h2, h3⟩)))
    obtain ⟨σs', e, hlen', -⟩ := nav_con hr hn
    have hrow : stripAt g (rawI (GF := GF) r_c ℓ) ⊢ ∃ x : Nat × List (Share CAtom K B),
        ⌜r_c = .variant b [(x.1, x.2)] ∧ ([(k, σs)] : List (Nat × List (Share CAtom K B))).map Prod.fst = [x.1]⌝ ∧
        (liftI (Mem.cnode ℓ b x.1 x.2.length) ∗ (liftI (Mem.cnode ℓ b x.1 x.2.length) -∗
          stripAt g (rawI (GF := GF) r_c ℓ))) := by
      refine (row_variant (GF := GF) hr hn).trans (exists_elim fun m => exists_elim fun σs_c => ?_)
      exact exists_intro (Ψ := fun x : Nat × List (Share CAtom K B) => iprop(⌜r_c = .variant b [(x.1, x.2)] ∧
        ([(k, σs)] : List (Nat × List (Share CAtom K B))).map Prod.fst = [x.1]⌝ ∧
        (liftI (Mem.cnode ℓ b x.1 x.2.length) ∗ (liftI (Mem.cnode ℓ b x.1 x.2.length) -∗
          stripAt g (rawI (GF := GF) r_c ℓ))))) (m, σs_c)
    iintro ⟨-, ⟨#Hw, HS⟩, HQ⟩
    ihave H := (strip_read (S := S) hrow (fun x _ => Mem.cnode_reads (S := S))) $$ [HS HQ]
    · isplitl [HS]; iexact HS; iexact HQ
    icases H with ⟨%h, HS, HQ⟩
    isplit
    · ipureintro
      obtain ⟨⟨m, σs_c⟩, ⟨e', hm⟩, v, vs, h1, h2, h3⟩ := h
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm
      subst hm
      rw [e] at e'
      simp only [Share.variant.injEq, List.cons.injEq, Prod.mk.injEq, and_true, true_and] at e'
      subst e'
      exact ⟨v, vs, h1.trans hlen'.symm, h2, h3⟩
    · isplitl [HS]
      · isplitl []; iexact Hw; iexact HS
      · iexact HQ
  · obtain ⟨σs, v, vs, rfl, hvs, hcon, hrd⟩ := hφ
    obtain ⟨-, -, hlen, hf⟩ := LookInv.con_one hI
    obtain ⟨hjU, rfl⟩ := List.getElem?_eq_some_iff.1 hu
    have hj : j < σs.length := hlen ▸ hjU
    refine goal_map h0 d0 (c' := (σs[j], LocGeom.cfield ℓ k j)) (u' := u) (Zs₁ := Zs) (Ds₁ := Ds)
      (ih σs _ hj rfl hu) hG' hl' hE (keyRP_step (by intro h; cases h) hk) (hf j hj hjU)
      (upd_frame_cert ?_) (fun _ _ h => h) (fun _ h => h)
      fun _ _ _ _ _ _ hd hr => ⟨.con hj hu hd, .con hrd hcon (hvs ▸ hj) hu hr⟩
    have h0 : CertAtTN (interp := interpI) n u ℓ (.variant b [(k, σs)]) ⊢@{T}
        CertAtTN (interp := interpI) n u (LocGeom.cfield ℓ k j) σs[j] :=
      cert_part0 (tol := false) (D := fun _ => False) (π := [.cfld j]) (Sub.cfld hj .here)
        (noOpen1 (by intro h; cases h) (by intro h; cases h))
    iintro ⟨#Ha, -, #Hc, #Hl⟩
    ihave H := h0 $$ Hc
    isplitl []; iexact Ha; isplitl [H]; iexact H; iexact Hl

theorem ResF.refPointee {f : Bool} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}
    {c : Share CAtom K B × Loc} {R : Share CAtom K B} (h : ResF f L D c R) (hp : c.1.RefPointee = true) :
    R.RefPointee = true := by
  induction h with
  | keep => exact hp
  | pin _ ih => exact ih hp
  | @edit C P σ R_C e ℓ _ _ => cases σ <;> simp_all [Share.RefPointee]
  | @editD C P σ R_C R e ℓ _ _ h₂ _ _ =>
    cases σ with
    | none L₀ => rw [ResF.inv_noneLeaf h₂]; simp [Share.RefPointee]
    | _ => simp [Share.RefPointee] at hp
  | rd => rfl
  | _ => simp [Share.RefPointee] at hp

/-- (NAV-P) with the reads of the pointer cell and, for a reference, the pointee's shape. -/
theorem nav_ptr_read [RdrSwitch GF Loc Val K B interpI] {u : Finset Atom} {b : B} {y : Nat}
    {X : Share CAtom K B} {ℓ : Loc} :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ aliveD u ∗
      CertAtTN (interp := interpI) n u ℓ (.ptr b (.pin y X)) ∗ iprop(now (· = w) ∗ liftI (Mem.state S)) ⊢
    upd (interp := interpI) iprop(⌜∃ (ℓ' : Loc) (L : Layout B) (v : Val), LocGeom.addr ℓ' = y ∧ Mem.reads S ℓ v ∧
        Mem.IsPtr (GF := GF) v b ℓ' L ∧ (∀ v', Mem.reads S ℓ' v' → Mem.Fits (GF := GF) (Loc := Loc) v' L) ∧
        (Leaf.isRef (K := K) b = true → X.RefPointee = true)⌝ ∧
      (IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ iprop(now (· = w) ∗ liftI (Mem.state S)))) := by
  refine nav_use (GF := GF) fun g r_c Zs₀ Ds₀ hr hn => ?_
  obtain ⟨X_c, rfl, -⟩ := ResF.head_ptr hr hn
  have hrow : stripAt g (rawI (GF := GF) (.ptr b (.pin y X_c)) ℓ) ⊢ ∃ x : Share CAtom K B × Loc,
      ⌜Share.ptr b (Share.pin y X_c) = .ptr b (.pin y x.1) ∧ x.1.layout = X.layout ∧ LocGeom.addr x.2 = y⌝ ∧
      (liftI (Mem.ptr ℓ b x.2 (Share.pin y x.1).layout) ∗ (liftI (Mem.ptr ℓ b x.2 (Share.pin y x.1).layout) -∗
        stripAt g (rawI (GF := GF) (.ptr b (.pin y X_c)) ℓ))) := by
    refine (row_ptr (GF := GF) hr hn).trans (exists_elim fun X' => exists_elim fun ℓ' => ?_)
    exact exists_intro (Ψ := fun x : Share CAtom K B × Loc => iprop(
      ⌜Share.ptr b (Share.pin y X_c) = .ptr b (.pin y x.1) ∧ x.1.layout = X.layout ∧ LocGeom.addr x.2 = y⌝ ∧
      (liftI (Mem.ptr ℓ b x.2 (Share.pin y x.1).layout) ∗ (liftI (Mem.ptr ℓ b x.2 (Share.pin y x.1).layout) -∗
        stripAt g (rawI (GF := GF) (.ptr b (.pin y X_c)) ℓ))))) (X', ℓ')
  have hrp : stripAt g (rawI (GF := GF) (.ptr b (.pin y X_c)) ℓ) ⊢@{T}
      ⌜Leaf.isRef (K := K) b = true → (Share.pin y X_c).RefPointee = true⌝ ∧
        stripAt g (rawI (GF := GF) (.ptr b (.pin y X_c)) ℓ) :=
    (stripAt_mono (and_intro RawI.rawI_ptr_refPointee .rfl)).trans stripAt_pure_and.1
  iintro ⟨-, ⟨#Hw, HS⟩, HQ⟩
  ihave H := hrp $$ HQ
  icases H with ⟨%hp, HQ⟩
  ihave H := (strip_read (S := S) hrow (fun x _ => ptr_readsL (S := S))) $$ [HS HQ]
  · isplitl [HS]; iexact HS; iexact HQ
  icases H with ⟨%h, HS, HQ⟩
  isplit
  · ipureintro
    obtain ⟨⟨X', ℓ'⟩, ⟨e, -, hy⟩, v, h1, h2, h3⟩ := h
    simp only [Share.ptr.injEq, Share.pin.injEq, true_and] at e
    subst e
    obtain ⟨ρ, e', hρ⟩ := ResF.inv_ptrAt hy hr
    simp only [Share.ptr.injEq, Share.pin.injEq, true_and] at e'
    subst e'
    exact ⟨ℓ', _, v, hy, h1, h2, h3, fun hb => ResF.refPointee hρ (hp hb)⟩
  · isplitl [HS]
    · isplitl []; iexact Hw; iexact HS
    · iexact HQ

theorem EndOk.hollow {old : Share CAtom K B} (h : EndOk w old) : old.hollow (dead w) = false := by
  rcases h with ⟨-, h⟩ | ⟨b, T₀, a, L, hb, ha, rfl⟩
  · exact h
  · simp [Share.hollow, Share.pinOf, ha]

private theorem ptr_goal {X : Share CAtom K B} {ℓ ℓ' : Loc} {b : B} {y : Nat} {u : Finset Atom}
    {Zs : SLog Loc K B} {Ds : List Atom} (hy : LocGeom.addr ℓ' = y) :
    aliveD u ∗ now (· = w) ∗ CertAtTN (interp := interpI) n u ℓ (.ptr b (.pin y X)) ∗ evLog (GF := GF) Zs Ds ⊢
      aliveD u ∗ CertAtTN (interp := interpI) n u ℓ' X ∗ evLog (GF := GF) Zs Ds := by
  have h0 : CertAtTN (interp := interpI) n u ℓ (.ptr b (.pin y X)) ⊢@{T} CertAtTN (interp := interpI) n u ℓ' X :=
    cert_part0 (tol := false) (D := fun _ => False) (π := [.deref]) (Sub.deref hy .here)
      (noOpen1 (by intro h; cases h) (by intro h; cases h))
  iintro ⟨#Ha, -, #Hc, #Hl⟩
  ihave H := h0 $$ Hc
  isplitl []; iexact Ha; isplitl [H]; iexact H; iexact Hl

/-- Case (f), a box. -/
theorem look_box [RdrSwitch GF Loc Val K B interpI] {σ : Share CAtom K B} {ℓ : Loc} {b : B}
    {u₀ : Share CAtom K B} {ss : List SStepG} (hok : NodeOk w σ) (hT : ¬ Transp w σ)
    (ih : ∀ (y : Nat) (X : Share CAtom K B) (ℓ' : Loc), σ = .ptr b (.pin y X) → LocGeom.addr ℓ' = y →
      LookGoal L₀ D₀ n w S (X, ℓ') u₀ ss) :
    LookGoal L₀ D₀ n w S (σ, ℓ) (.ptr b u₀) (.box :: ss) := by
  intro old u Zs Ds hG hl hE hk hI h0 d0
  cases hG with | box hb hp hG' =>
  cases hl with | box hl' =>
  have hh : (Share.ptr b u₀).hollow (dead w) = false := by simp [Share.hollow, hb]
  refine goal_read (φ := ∃ (y : Nat) (X : Share CAtom K B) (ℓ' : Loc) (L : Layout B) (v : Val),
    σ = .ptr b (.pin y X) ∧ LocGeom.addr ℓ' = y ∧ Mem.reads S ℓ v ∧ Mem.IsPtr (GF := GF) v b ℓ' L ∧
      (∀ v', Mem.reads S ℓ' v' → Mem.Fits (GF := GF) (Loc := Loc) v' L)) (fun hD => ?_) (fun hD hφ => ?_)
  · rcases LookInv.shape_ptr (fun a h => hD a h) hok hh hI with h | ⟨y, X, rfl⟩
    · exact absurd h hT
    exact (nav_ptr_read (GF := GF)).trans (IslandsG.upd_mono (and_mono_left
      (pure_mono fun ⟨ℓ', L, v, h1, h2, h3, h4, _⟩ => ⟨y, X, ℓ', L, v, rfl, h1, h2, h3, h4⟩)))
  · obtain ⟨y, X, ℓ', L, v, rfl, hy, hrd, hptr, hfit⟩ := hφ
    have hI' : LookInv (finOf Zs) (· ∈ Ds) w (X, ℓ') u₀ := by
      rcases LookInv.ptr hy hI with h | ⟨-, h | ⟨h, -⟩⟩
      · rw [hh] at h; cases h
      · exact h
      · rw [hb] at h; cases h
    exact goal_map h0 d0 (c' := (X, ℓ')) (u' := u) (Zs₁ := Zs) (Ds₁ := Ds) (ih y X ℓ' rfl hy) hG' hl' hE
      (keyRP_step (by intro h; cases h) hk) hI' (upd_frame_cert (ptr_goal hy)) (fun _ _ h => h) (fun _ h => h)
      fun _ _ _ _ _ _ hd hr => ⟨.box hb hy hd, .box hrd hptr hfit hr⟩

/-- Case (f), a reference: the pointee is a reference's pointee (RefPointee), what a `key` step needs. -/
theorem look_ref [RdrSwitch GF Loc Val K B interpI] {σ : Share CAtom K B} {ℓ : Loc} {b : B}
    {u₀ : Share CAtom K B} {ss : List SStepG} (hok : NodeOk w σ) (hT : ¬ Transp w σ)
    (ih : ∀ (y : Nat) (X : Share CAtom K B) (ℓ' : Loc), σ = .ptr b (.pin y X) → LocGeom.addr ℓ' = y →
      LookGoal L₀ D₀ n w S (X, ℓ') u₀ ss) :
    LookGoal L₀ D₀ n w S (σ, ℓ) (.ptr b u₀) (.ref :: ss) := by
  intro old u Zs Ds hG hl hE hk hI h0 d0
  cases hG with | ref hb hp hG' =>
  cases hl with | ref hl' =>
  have hu0 : u₀.hollow (dead w) = false := LiveP.hollow hl' hG' hE.hollow
  have hh : (Share.ptr b u₀).hollow (dead w) = false := by simp [Share.hollow, hu0]
  refine goal_read (φ := ∃ (y : Nat) (X : Share CAtom K B) (ℓ' : Loc) (L : Layout B) (v : Val),
    σ = .ptr b (.pin y X) ∧ LocGeom.addr ℓ' = y ∧ Mem.reads S ℓ v ∧ Mem.IsPtr (GF := GF) v b ℓ' L ∧
      (∀ v', Mem.reads S ℓ' v' → Mem.Fits (GF := GF) (Loc := Loc) v' L) ∧ X.RefPointee = true)
    (fun hD => ?_) (fun hD hφ => ?_)
  · rcases LookInv.shape_ptr (fun a h => hD a h) hok hh hI with h | ⟨y, X, rfl⟩
    · exact absurd h hT
    exact (nav_ptr_read (GF := GF)).trans (IslandsG.upd_mono (and_mono_left
      (pure_mono fun ⟨ℓ', L, v, h1, h2, h3, h4, h5⟩ => ⟨y, X, ℓ', L, v, rfl, h1, h2, h3, h4, h5 hb⟩)))
  · obtain ⟨y, X, ℓ', L, v, rfl, hy, hrd, hptr, hfit, hrp⟩ := hφ
    obtain ⟨-, hI'⟩ := LookInv.ptr_live hy hu0 hI
    have hk' : KeyRP (X, ℓ') ss := fun l r h => by
      rcases hk (.ref :: l) r (by rw [h]; rfl) with h' | ⟨h', -⟩
      · cases l with
        | nil => exact .inr ⟨rfl, hrp⟩
        | cons x l => exact .inl (by simpa [List.getLast?_cons] using h')
      · cases h'
    exact goal_map h0 d0 (c' := (X, ℓ')) (u' := u) (Zs₁ := Zs) (Ds₁ := Ds) (ih y X ℓ' rfl hy) hG' hl' hE hk' hI'
      (upd_frame_cert (ptr_goal hy)) (fun _ _ h => h) (fun _ h => h)
      fun _ _ _ _ _ _ hd hr => ⟨.ref hb hy hd, .ref hrd hptr hfit hr⟩

private theorem goal_hD {u : Finset Atom} {c : Share CAtom K B × Loc} {Zs : SLog Loc K B} {Ds : List Atom} {Q : T}
    (hthen : (∀ a ∈ Ds, a ∈ w.dead) →
      IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗ aliveD u ∗
        CertAtTN (interp := interpI) n u c.2 c.1 ∗ evLog (GF := GF) Zs Ds ⊢ upd (interp := interpI) Q) :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗ aliveD u ∗
      CertAtTN (interp := interpI) n u c.2 c.1 ∗ evLog (GF := GF) Zs Ds ⊢ upd (interp := interpI) Q := by
  iintro ⟨HR, #Hw, HS, #Ha, #Hc, #Hl⟩
  ihave %hD := (hD_of (GF := GF) (Zs := Zs) (Ds := Ds)) $$ [Hw Hl]
  · isplitl []; iexact Hw; iexact Hl
  iapply (hthen hD)
  isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Ha
  isplitl []; iexact Hc; iexact Hl

/-- The certificate passes into the content of a live edit node; its deadline takes the node's atom. -/
private theorem content_goal {C P κ : Share CAtom K B} {e : Slot} {ℓ : Loc} {u : Finset Atom}
    {Zs : SLog Loc K B} {Ds : List Atom} (he : dead w e = false) :
    aliveD u ∗ now (· = w) ∗ CertAtTN (interp := interpI) n u ℓ (.life (.edit C P) e κ) ∗ evLog (GF := GF) Zs Ds ⊢
      aliveD (u ∪ {e.atom}) ∗ CertAtTN (interp := interpI) n (u ∪ {e.atom}) ℓ C ∗ evLog (GF := GF) Zs Ds := by
  have hc : aliveD (u ∪ {e.atom}) ∗ ([∗list] m ∈ ([] : List Atom), dead m) ∗
      CertAtTN (interp := interpI) n u ℓ (.life (.edit C P) e κ) ⊢@{T}
      CertAtTN (interp := interpI) n (u ∪ {e.atom}) ℓ C :=
    cert_part (tol := false) (π := [.content]) (Sub.content (by simp) .here)
  have ha : aliveD u ∗ now (· = w) ⊢@{T} aliveD (u ∪ {e.atom}) :=
    (log_now_sep_now (GF := GF) (C := LCode Loc K B)).trans (now_mono fun w' ⟨h, e'⟩ a ha => by
      subst e'
      rcases Finset.mem_union.1 ha with ha | ha
      · exact h a ha
      · rw [Finset.mem_singleton.1 ha]; intro hd; rw [World.dead_iff.2 hd] at he; cases he)
  have hnil : (emp : T) ⊢ [∗list] m ∈ ([] : List Atom), dead m := BigSepL.bigSepL_nil.2
  iintro ⟨#Ha, #Hw, #Hc, #Hl⟩
  ihave #Ha' := ha $$ [Ha Hw]
  · isplitl []; iexact Ha; iexact Hw
  have hc' := (sep_mono_right (emp_sep.2.trans (sep_mono_left hnil))).trans hc
  ihave H := hc' $$ [Ha' Hc]
  · isplitl []; iexact Ha'; iexact Hc
  isplitl []; iexact Ha'; isplitl [H]; iexact H; iexact Hl

private theorem refPointee_key {C P κ : Share CAtom K B} {e : Slot}
    (h : (Share.life (.edit C P) e κ).RefPointee = true) : ∃ L₀, κ = .none L₀ := by
  cases κ <;> simp_all [Share.RefPointee]

/-- Case (g), a live key (after a reference step: the witness is a key over `none`). -/
theorem look_key [RdrSwitch GF Loc Val K B interpI] {σ : Share CAtom K B} {ℓ : Loc} {C_U P_U : Share CAtom K B}
    {a' : CAtom} {L₁ : Layout B} {ss : List SStepG} (hok : NodeOk w σ) (hT : ¬ Transp w σ)
    (ih : ∀ (C P : Share CAtom K B) (e : Slot) (Lk : Layout B), σ = .life (.edit C P) e (.none Lk) →
      dead w e = false → LookGoal L₀ D₀ n w S (C, ℓ) C_U ss) :
    LookGoal L₀ D₀ n w S (σ, ℓ) (.life (.edit C_U P_U) a' (.none L₁)) (.key :: ss) := by
  intro old u Zs Ds hG hl hE hk hI h0 d0
  cases hG with | key hG' =>
  cases hl with | key ha hl' =>
  have ha' : dead w a' = false := Bool.eq_false_iff.2 fun h => ha (World.dead_iff.1 h)
  refine goal_hD fun hD => ?_
  rcases LookInv.shape_edit (fun a h => hD a h) hok ha' hI with h | ⟨C, P, e, κ, rfl, he, -⟩
  · exact absurd h hT
  have hrp : (Share.life (.edit C P) e κ).RefPointee = true := by
    rcases hk [] ss rfl with h | ⟨-, h⟩
    · cases h
    · exact h
  obtain ⟨Lk, rfl⟩ := refPointee_key hrp
  obtain ⟨-, -, hI'⟩ := LookInv.key ha' hI
  exact goal_map h0 d0 (c' := (C, ℓ)) (u' := u ∪ {e.atom}) (Zs₁ := Zs) (Ds₁ := Ds) (ih C P e Lk rfl he) hG' hl' hE
    (keyRP_step (by intro h; cases h) hk) hI' (upd_frame_cert (content_goal he)) (fun _ _ h => h) (fun _ h => h)
    fun _ _ _ _ _ _ hd hr => ⟨.key he ha' hd, .key hr⟩

/-- Case (g), a live owner (FACE: its continuation is hollow). -/
theorem look_own [RdrSwitch GF Loc Val K B interpI] {σ : Share CAtom K B} {ℓ : Loc} {C_U P_U F : Share CAtom K B}
    {a' m : CAtom} {ss : List SStepG} (hok : NodeOk w σ) (hT : ¬ Transp w σ)
    (ih : ∀ (C P κ : Share CAtom K B) (e : Slot), σ = .life (.edit C P) e κ →
      dead w e = false → LookGoal L₀ D₀ n w S (C, ℓ) C_U ss) :
    LookGoal L₀ D₀ n w S (σ, ℓ) (.life (.edit C_U P_U) a' (.life .none m F)) (.own :: ss) := by
  intro old u Zs Ds hG hl hE hk hI h0 d0
  cases hG with | own hG' =>
  cases hl with | own ha hl' =>
  have ha' : dead w a' = false := Bool.eq_false_iff.2 fun h => ha (World.dead_iff.1 h)
  refine goal_hD fun hD => ?_
  rcases LookInv.shape_edit (fun a h => hD a h) hok ha' hI with h | ⟨C, P, e, κ, rfl, he, hκ⟩
  · exact absurd h hT
  obtain ⟨-, hI'⟩ := LookInv.own (fun a h => hD a h) he hκ ha' hI
  exact goal_map h0 d0 (c' := (C, ℓ)) (u' := u ∪ {e.atom}) (Zs₁ := Zs) (Ds₁ := Ds) (ih C P κ e rfl he) hG' hl' hE
    (keyRP_step (by intro h; cases h) hk) hI' (upd_frame_cert (content_goal he)) (fun _ _ h => h) (fun _ h => h)
    fun _ _ _ _ _ _ hd hr => ⟨.own he ha' hκ hd, .own hr⟩

/-- (NAV-V) with the tag read. -/
theorem nav_con_read [RdrSwitch GF Loc Val K B interpI] {u : Finset Atom} {b : B} {k : Nat}
    {σs : List (Share CAtom K B)} {ℓ : Loc} :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ aliveD u ∗
      CertAtTN (interp := interpI) n u ℓ (.variant b [(k, σs)]) ∗ iprop(now (· = w) ∗ liftI (Mem.state S)) ⊢
    upd (interp := interpI) iprop(⌜∃ (v : Val) (vs : List Val), vs.length = σs.length ∧
        Mem.IsCon (GF := GF) (Loc := Loc) v b k vs ∧ Mem.reads S ℓ v⌝ ∧
      (IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ iprop(now (· = w) ∗ liftI (Mem.state S)))) := by
  refine nav_use (GF := GF) fun g r_c Zs₀ Ds₀ hr hn => ?_
  obtain ⟨σs', e, hlen', -⟩ := nav_con hr hn
  have hrow : stripAt g (rawI (GF := GF) r_c ℓ) ⊢ ∃ x : Nat × List (Share CAtom K B),
      ⌜r_c = .variant b [(x.1, x.2)] ∧ ([(k, σs)] : List (Nat × List (Share CAtom K B))).map Prod.fst = [x.1]⌝ ∧
      (liftI (Mem.cnode ℓ b x.1 x.2.length) ∗ (liftI (Mem.cnode ℓ b x.1 x.2.length) -∗
        stripAt g (rawI (GF := GF) r_c ℓ))) := by
    refine (row_variant (GF := GF) hr hn).trans (exists_elim fun m => exists_elim fun σs_c => ?_)
    exact exists_intro (Ψ := fun x : Nat × List (Share CAtom K B) => iprop(⌜r_c = .variant b [(x.1, x.2)] ∧
      ([(k, σs)] : List (Nat × List (Share CAtom K B))).map Prod.fst = [x.1]⌝ ∧
      (liftI (Mem.cnode ℓ b x.1 x.2.length) ∗ (liftI (Mem.cnode ℓ b x.1 x.2.length) -∗
        stripAt g (rawI (GF := GF) r_c ℓ))))) (m, σs_c)
  iintro ⟨-, ⟨#Hw, HS⟩, HQ⟩
  ihave H := (strip_read (S := S) hrow (fun x _ => Mem.cnode_reads (S := S))) $$ [HS HQ]
  · isplitl [HS]; iexact HS; iexact HQ
  icases H with ⟨%h, HS, HQ⟩
  isplit
  · ipureintro
    obtain ⟨⟨m, σs_c⟩, ⟨e', hm⟩, v, vs, h1, h2, h3⟩ := h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm
    subst hm
    rw [e] at e'
    simp only [Share.variant.injEq, List.cons.injEq, Prod.mk.injEq, and_true, true_and] at e'
    subst e'
    exact ⟨v, vs, h1.trans hlen'.symm, h2, h3⟩
  · isplitl [HS]
    · isplitl []; iexact Hw; iexact HS
    · iexact HQ

private theorem inert_not_variant {h : Head CAtom K B} {b' : B} {alts : List (Nat × List (Share CAtom K B))}
    (hi : Head.Inert h) (m : h.MatchR LeR w (.variant b' alts)) : False := by
  rcases m with ⟨m, -⟩ | m
  · simp [Head.hollow] at m
  · rcases hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
    simp [Head.MatchS] at m

/-- SHAPE at the cell: a realised witness node facing a variant head is a variant, or the look passes it. -/
theorem LookInv.shape_cell {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}
    (hD : ∀ a, D a → a ∈ w.dead) {σ old : Share CAtom K B} {ℓ : Loc} {b' : B}
    {alts : List (Nat × List (Share CAtom K B))} (hok : NodeOk w σ) (hT : ¬ Transp w σ)
    (h : LookInv L D w (σ, ℓ) old) (ho : old.hdR (dead w) = .variant b' alts) :
    ∃ b alts', σ = .variant b alts' := by
  obtain ⟨R, hR, hle⟩ := h
  have m := leR_iff.1 hle w le_rfl
  rw [ho] at m
  rcases res_hdR_cases hD hok hT hR with ⟨_, _, -, e⟩ | ⟨b, n, σs, _, rfl, -⟩ | ⟨_, _, _, _, -, e⟩ |
    ⟨_, _, _, _, _, _, -, -, -, e⟩ | hi
  · rw [e] at m; rcases m with ⟨m, -⟩ | m <;> simp [Head.hollow, Head.MatchS] at m
  · exact ⟨_, _, rfl⟩
  · rw [e] at m; rcases m with ⟨m, -⟩ | m <;> simp [Head.hollow, Head.MatchS] at m
  · rw [e] at m; rcases m with ⟨m, -⟩ | m <;> simp [Head.hollow, Head.MatchS] at m
  · exact (inert_not_variant hi m).elim

/-- Cases (h) and (i), level 1: the end of the path — the cell with its tag, or a pinned pointer (to the stored read
    node) with its pointer read. -/
theorem look_end [RdrSwitch GF Loc Val K B interpI] {σ : Share CAtom K B} {ℓ : Loc} {U : Share CAtom K B}
    (hok : NodeOk w σ) (hT : ¬ Transp w σ) : LookGoal L₀ D₀ n w S (σ, ℓ) U [] := by
  intro old u Zs Ds hG hl hE hk hI h0 d0
  cases hG
  refine goal_read (φ := LookEndS (GF := GF) S (σ, ℓ)) (fun hD => ?_) (fun hD hφ => ?_)
  · rcases hE with ⟨⟨b', alts, ho⟩, -⟩ | ⟨b, T₀, a, L, hb, ha, e⟩
    · obtain ⟨b, alts', rfl⟩ := LookInv.shape_cell (fun a h => hD a h) hok hT hI ho
      obtain ⟨m, σs, rfl⟩ := hok
      exact (nav_con_read (GF := GF)).trans (IslandsG.upd_mono (and_mono_left
        (pure_mono fun ⟨v, vs, h1, h2, h3⟩ => .inl ⟨b, m, σs, v, vs, rfl, h3, h2, h1⟩)))
    · have hh := EndOk.hollow (w := w) (.inr ⟨b, T₀, a, L, hb, ha, e⟩)
      rw [e] at hI hh
      rcases LookInv.shape_ptr (fun a h => hD a h) hok hh hI with h | ⟨y, X, rfl⟩
      · exact absurd h hT
      exact (nav_ptr_read (GF := GF)).trans (IslandsG.upd_mono (and_mono_left
        (pure_mono fun ⟨ℓ', L, v, h1, h2, h3, _, _⟩ => .inr ⟨b, y, X, v, ℓ', L, rfl, h2, h3, h1⟩)))
  · have hv : ∃ v, LookEndV (GF := GF) S v (σ, ℓ) ∧ Mem.reads S ℓ v := by
      rcases hφ with ⟨b, m, σs, v, vs, h⟩ | ⟨b, y, X, v, ℓ', L, h⟩
      · exact ⟨v, .inl ⟨b, m, σs, vs, h⟩, h.2.1⟩
      · exact ⟨v, .inr ⟨b, y, X, ℓ', L, h⟩, h.2.1⟩
    obtain ⟨v, hφ, hv⟩ := hv
    refine (?_ : _ ⊢ _).trans IslandsG.upd_intro
    iintro ⟨HR, -, HS, #Ha, #Hc, #Hl⟩
    isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
    iexists Zs, Ds, v, (σ, ℓ), u
    isplit
    · ipureintro; exact ⟨.stop ⟨rfl, hφ⟩, .nil hv, fun _ _ h => h, fun _ h => h⟩
    · isplitl []; iexact Hl; isplitl []; iexact Ha; iexact Hc

/-- A final code `none` faces no bound the look reads. -/
theorem lookInv_none_false {Lx : Slot → (Share CAtom K B × Loc) → Prop} {Dx : Atom → Prop} {L₀ : Layout B}
    {ℓ₀ : Loc} {U old : Share CAtom K B} {ss : List SStepG} (hG : GetAtG old U ss) (hl : LiveP w U ss)
    (hE : EndOk w old) : ¬ LookInv Lx Dx w (.none L₀, ℓ₀) U := by
  have base : ∀ {V : Share CAtom K B}, LookInv Lx Dx w (.none L₀, ℓ₀) V → (V.hdR (dead w)).hollow (dead w) = true := by
      intro V ⟨R, hR, hle⟩
      rw [ResF.inv_noneLeaf hR] at hle
      rcases leR_iff.1 hle w le_rfl with ⟨h, -⟩ | m
      · exact h
      · revert m; generalize (Share.hdR (dead w) V : Head CAtom K B) = h
        cases h <;> simp [Share.hdR, Head.MatchS, Head.isAbsurd]
  induction hl generalizing old with
  | nil =>
    cases hG
    intro hI
    have h := base hI
    rcases hE with ⟨⟨b', alts, ho⟩, -⟩ | ⟨b, T₀, a, L, hb, ha, rfl⟩
    · rw [ho] at h; simp [Head.hollow] at h
    · simp [Share.hdR, Head.hollow, Share.pinOf, Share.hollow, ha] at h
  | tup => intro hI; have h := base hI; simp [Share.hdR, Head.hollow] at h
  | con => intro hI; have h := base hI; simp [Share.hdR, Head.hollow] at h
  | box hl' ih =>
    cases hG with
    | box hb _ _ => intro hI; have h := base hI; simp [Share.hdR, Head.hollow, hb] at h
  | ref hl' ih =>
    cases hG with
    | ref _ _ hG' =>
      have hu := LiveP.hollow hl' hG' hE.hollow
      intro hI; have h := base hI; simp [Share.hdR, Head.hollow, hu] at h
  | loan hm _ ih =>
    cases hG with
    | loan hG' => exact fun hI => ih hG' hE ((LookInv.dead_right_iff (World.dead_iff.2 hm)).1 hI)
  | shr _ ih =>
    cases hG with
    | shr hG' => exact fun hI => ih hG' hE (LookInv.show_right_iff.1 hI)
  | key ha _ ih =>
    have ha' : dead w _ = false := Bool.eq_false_iff.2 fun h => ha (World.dead_iff.1 h)
    intro hI; have h := base hI
    rw [Share.hdR_life (by simp)] at h
    simp only [ha', Bool.false_eq_true, ↓reduceIte, Access.headR] at h
    split_ifs at h <;> simp [Head.hollow] at h
  | own ha _ ih =>
    have ha' : dead w _ = false := Bool.eq_false_iff.2 fun h => ha (World.dead_iff.1 h)
    intro hI; have h := base hI
    rw [Share.hdR_life (by simp)] at h
    simp only [ha', Bool.false_eq_true, ↓reduceIte, Access.headR] at h
    split_ifs at h <;> simp [Head.hollow] at h

theorem LookInv.end_cell {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop} {z old : Share CAtom K B}
    {ℓz : Loc} {b : B} {alts : List (Nat × List (Share CAtom K B))} (ho : old.hdR (dead w) = .variant b alts)
    (hz : LookInv L D w (z, ℓz) old) (he : LookEndS (GF := GF) S (z, ℓz)) :
    ∃ (b' : B) (m : Nat) (σs : List (Share CAtom K B)) (v : Val) (vs : List Val), z = .variant b' [(m, σs)] ∧
      Mem.reads S ℓz v ∧ Mem.IsCon (GF := GF) (Loc := Loc) v b' m vs ∧ vs.length = σs.length := by
  rcases he with h | ⟨b', y, X, v, ℓ', L', e, -⟩
  · exact h
  · exfalso
    simp only at e; subst e
    obtain ⟨R, hR, hle⟩ := hz
    have m := leR_iff.1 hle w le_rfl
    rw [ho] at m
    cases hR <;> simp [Share.hdR, Head.MatchR, Head.MatchS, Head.hollow] at m

theorem LookInv.end_ref {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop} {z T₀ : Share CAtom K B}
    {ℓz : Loc} {b : B} {a : CAtom} {L₀ : Layout B} (ha : dead w a = false)
    (hz : LookInv L D w (z, ℓz) (.ptr b (.life (.read T₀) a (.none L₀))))
    (he : LookEndS (GF := GF) S (z, ℓz)) :
    ∃ (y : Nat) (X : Share CAtom K B) (v : Val) (ℓ' : Loc) (L' : Layout B), z = .ptr b (.pin y X) ∧
      Mem.reads S ℓz v ∧ Mem.IsPtr (GF := GF) v b ℓ' L' ∧ LocGeom.addr ℓ' = y := by
  obtain ⟨R, hR, hle⟩ := hz
  have m := leR_iff.1 hle w le_rfl
  rcases he with ⟨b', k, σs, v, vs, e, -⟩ | ⟨b', y, X, v, ℓ', L', e, h1, h2, h3⟩
  · exfalso
    simp only at e; subst e
    cases hR <;> simp [Share.hdR, Head.MatchR, Head.MatchS, Head.hollow, Share.hollow, ha] at m
  · simp only at e; subst e
    have hb : b' = b := by
      cases hR <;> simp [Share.hdR, Head.MatchR, Head.MatchS, Head.hollow, Share.hollow, ha] at m <;> exact m.1
    subst hb
    exact ⟨y, X, v, ℓ', L', rfl, h1, h2, h3⟩

/-- The ROOT instance C21 (i): I-1 freezes a root island under a show key in hand, and *root* makes it a certificate
    `CertAt⁺ₙ {s} ℓ X` (or the plain one) of the key's code. -/
theorem look_root [IslandsIdxW GF (LCode Loc K B) interpI] {tol : Bool} {Kc : Cp GF (LCode Loc K B) interpI}
    {s : Slot} {X : Share CAtom K B} {ℓ : Loc} {p : LCode Loc K B} (hK : EpCap n Kc) :
    Kc.tok ∗ alive s.atom ∗ IslandsI.Key (GF := GF) s KMode.show ((X, ℓ) : LCode Loc K B) p ⊢
      upd (interp := interpI) iprop(Kc.tok ∗ IslandsI.Key (GF := GF) s KMode.show ((X, ℓ) : LCode Loc K B) p ∗
        CertAtG (interp := interpI) tol (some n) {s.atom} ℓ X) :=
  (IslandsIdxW.fz_rootK hK).trans (IslandsG.upd_mono (sep_mono_right (sep_mono_right
    (exists_elim fun _ => cert_root))))

end Goal

end BorrowCheck.BL.ResCore
