module

public import BorrowCheck.BL.Sem.LookChaseLoc

@[expose] public noncomputable section

/-! L4, located: the exact lender clause from the switch `hX`. Read as its key at `(X, ℓ)`, a lender at the head of
    an island's content has the show end `show s (X, ℓ)` (`rawI_showExact`, `fzN_exact`); so an island normal at the
    reader's head has there neither a dead claim nor a lender (`normal_noClaim`, `normal_noShow`). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI (LCode LeafI rawI interpI ownerK HeadAt HeadFp liftI_sep_atH pure_sep_pureH ownerK_rawI rawI_owner)
open Islands2 (Codes HeadNormalR)

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]

local notation "T" => tProp GF (LCode Loc K B)

/-- The lender clause (X) at the head: a lender at the head carries its content in its show end. -/
def ShowExact (c : LCode Loc K B) (f : Finset (Islands2.End (LCode Loc K B))) : Prop :=
  ∀ m X, HeadAt c.1 (.life .show m X) → Islands2.End.show m ((X, c.2) : LCode Loc K B) ∈ f

section Exact

variable [IslandsG GF (LCode Loc K B) interpI] [IslandsIdxTok GF (LCode Loc K B) interpI]

theorem rawI_showExact_aux [RdrSwitch GF Loc Val K B interpI] : ∀ (n : Nat) (σ : Share CAtom K B) (ℓ : Loc)
    (w : World) (f : Finset (Islands2.End (LCode Loc K B))), σ.size < n →
    (rawI (GF := GF) (Val := Val) σ ℓ : T) w f ⊢ ⌜ShowExact ((σ, ℓ) : LCode Loc K B) f⌝
  | 0, _, _, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | n + 1, σ, ℓ, w, f, hn => by
    by_cases e2 : ∃ m X, σ = .life .show m X
    · obtain ⟨a, X, rfl⟩ := e2
      rw [RdrSwitch.hX (GF := GF) (Val := Val) (interp := interpI)]
      refine exists_at₂.1.trans (exists_elim fun pk => and_elim_l.trans (pure_mono ?_))
      intro hf
      subst hf
      intro m X' h
      cases h
      exact Finset.mem_singleton_self _
    by_cases e3 : ∃ x σ', σ = .pin x σ'
    · obtain ⟨x, σ', rfl⟩ := e3
      have hn' : σ'.size < n := by simp only [Share.size] at hn; omega
      rw [rawI]
      refine and_elim_r.trans ((rawI_showExact_aux n σ' ℓ w f hn').trans (pure_mono fun h m X h' => ?_))
      cases h' with
      | pin h' => exact h m X h'
    by_cases e4 : ∃ C P a σ', σ = .life (.edit C P) a σ' ∧ ∀ L, σ' ≠ .none L
    · obtain ⟨C, P, a, σ', rfl, hnn⟩ := e4
      have hn' : σ'.size < n := by simp only [Share.size, Access.size] at hn; omega
      rw [rawI_owner hnn]
      refine liftI_sep_atH.trans ?_
      refine Graded.sep_elim_at fun f₁ f₂ hf _ => ?_
      refine (sep_mono and_elim_l ((ownerK_rawI (s := a) w f₂).trans
        (rawI_showExact_aux n σ' ℓ w f₂ hn'))).trans (pure_sep_pureH fun h₁ H => ?_)
      subst h₁ hf
      intro m X h
      cases h with
      | owner _ h => exact Finset.mem_union_right _ (H m X h)
    refine pure_intro fun m X h => ?_
    cases h with
    | here => exact absurd ⟨m, X, rfl⟩ e2
    | pin _ => exact absurd ⟨_, _, rfl⟩ e3
    | owner hnn _ => exact absurd ⟨_, _, _, _, rfl, hnn⟩ e4

theorem strip_showExact [RdrSwitch GF Loc Val K B interpI] {σ : Share CAtom K B} {ℓ : Loc}
    {g : Finset (Islands2.End (LCode Loc K B))} :
    stripAt g (rawI (GF := GF) (Val := Val) σ ℓ) ⊢@{T} ⌜ShowExact ((σ, ℓ) : LCode Loc K B) g⌝ :=
  entails_iff₂.mpr fun w _ => by
    rw [stripAt_at]; exact and_elim_r.trans (rawI_showExact_aux _ σ ℓ w g (Nat.lt_succ_self _))

variable [SeatReads GF (LCode Loc K B) Loc interpI] [IslandsIdx GF (LCode Loc K B) interpI]
  [IslandsFin GF (LCode Loc K B) interpI]

/-- The head footprint of a certified island, exact at a lender. -/
theorem fzN_exact [RdrSwitch GF Loc Val K B interpI] {n : Nat} {t : Slot} {u : Finset Atom} {c : LCode Loc K B}
    {f : Finset (Islands2.End (LCode Loc K B))} :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ aliveD u ∗ FzN (interp := interpI) n t u c f ⊢
      upd (interp := interpI) iprop(⌜HeadFp c f ∧ ShowExact c f⌝ ∧ IslandsIdxTok.RdI (GF := GF) (interp := interpI) n) := by
  obtain ⟨σ, ℓ⟩ := c
  iintro H
  imod (IslandsIdx.isl_open (GF := GF) (interp := interpI) (n := n) (t := t) (u := u) (c := (σ, ℓ)) (f := f)) $$ H
    with ⟨HX, HB⟩
  ihave %hfp := (RawI.strip_headFp (GF := GF) (Val := Val) (σ := σ) (ℓ := ℓ) (g := f)) $$ HX
  ihave %hx := (strip_showExact (GF := GF) (Val := Val) (σ := σ) (ℓ := ℓ) (g := f)) $$ HX
  imod HB $$ HX with HR
  imodintro
  isplit
  · ipureintro; exact ⟨hfp, hx⟩
  · iexact HR

attribute [local instance] IslandsIdxTok.fzN_persistent IslandsG.fin_persistent

/-- The exact head footprint at every island of a chain certified at one index. -/
theorem chain_exact [RdrSwitch GF Loc Val K B interpI] {n : Nat} {d : Finset Atom} :
    ∀ L : SLog Loc K B,
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ aliveD d ∗
      ([∗list] z ∈ L, (liftI (IslandsIdxTok.FzRN (interp := interpI) n z.1 d z.2.1 z.2.2) : T)) ⊢
      upd (interp := interpI) iprop(⌜∀ z ∈ L, HeadFp z.2.1 z.2.2 ∧ ShowExact z.2.1 z.2.2⌝ ∧
        IslandsIdxTok.RdI (GF := GF) (interp := interpI) n)
  | [] => by
    iintro ⟨HR, -, -⟩
    imodintro
    isplit
    · ipureintro; simp
    · iexact HR
  | z :: L => by
    refine (sep_mono_right (sep_mono_right BigSepL.bigSepL_cons.1)).trans ?_
    iintro ⟨HR, #Ha, #Hz, HL⟩
    have hfz : liftI (IslandsIdxTok.FzRN (interp := interpI) n z.1 d z.2.1 z.2.2) ⊢@{T}
        FzN (interp := interpI) n z.1 d z.2.1 z.2.2 := by
      unfold FzN
      iintro #H
      iexists d
      iapply (sep_emp.2.trans (sep_mono_right (coversF_refl (GF := GF) (C := LCode Loc K B) (d := d))))
      iexact H
    ihave #HN := hfz $$ Hz
    imod (fzN_exact (GF := GF) (Val := Val) (n := n) (t := z.1) (u := d) (c := z.2.1) (f := z.2.2)) $$ [HR Ha HN]
      with ⟨%h₁, HR⟩
    · isplitl [HR]; iexact HR; isplitl []; iexact Ha; iexact HN
    imod (chain_exact L) $$ [HR Ha HL] with ⟨%h₂, HR⟩
    · isplitl [HR]; iexact HR; isplitl []; iexact Ha; iexact HL
    imodintro
    isplit
    · ipureintro
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact h₁
      · exact h₂ y hy
    · iexact HR

/-- The dead islands of a certified chain enter the log. -/
theorem chain_log {n : Nat} {w : World} {d : Finset Atom} :
    ∀ L : SLog Loc K B,
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ aliveD d ∗
      ([∗list] z ∈ L, (liftI (IslandsIdxTok.FzRN (interp := interpI) n z.1 d z.2.1 z.2.2) : T)) ⊢
      upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
        ∃ (Zl : SLog Loc K B) (Dl : List Atom), ⌜∀ y ∈ L, y.1.atom ∈ w.dead → finOf Zl y.1 y.2.1⌝ ∧
          evLog (GF := GF) Zl Dl)
  | [] => by
    iintro ⟨HR, -, -, HL⟩
    ihave HE := ((BigSepL.bigSepL_nil (Φ := fun _ (z : Slot × LCode Loc K B × Finset (Islands2.End (LCode Loc K B))) =>
      (liftI (IslandsIdxTok.FzRN (interp := interpI) n z.1 d z.2.1 z.2.2) : T))).1.trans
      (evLog_nil (GF := GF) (C := LCode Loc K B))) $$ HL
    imodintro
    isplitl [HR]
    · iexact HR
    iexists [], []
    isplit
    · ipureintro; simp
    · iexact HE
  | z :: L => by
    refine (sep_mono_right (sep_mono_right (sep_mono_right BigSepL.bigSepL_cons.1))).trans ?_
    iintro ⟨HR, #Hw, #Ha, #Hz, HL⟩
    imod (chain_log L) $$ [HR Hw Ha HL] with ⟨HR, %Zl, %Dl, %hl, #Hl⟩
    · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl []; iexact Ha; iexact HL
    by_cases hd : z.1.atom ∈ w.dead
    · have hdt : now (· = w) ⊢@{T} dead z.1.atom := now_mono fun _ e => e ▸ hd
      ihave #Hd := hdt $$ Hw
      have hf := IslandsIdx.fin_fz (GF := GF) (interp := interpI) (n := n) (K := .rdI n) (t := z.1) (d := d)
        (c := z.2.1) (f := z.2.2) rfl
      simp only [Cap.tok] at hf
      imod hf $$ [HR Hd Ha Hz] with ⟨HR, #HF⟩
      · isplitl [HR]; iexact HR; isplitl []; iexact Hd; isplitl []; iexact Ha; iexact Hz
      have h1 : liftI (IslandsTok.FinR (GF := GF) z.1 z.2.1 z.2.2) ∗ dead z.1.atom ⊢@{T}
          evLog (GF := GF) [z] [z.1.atom] := by
        unfold evLog evFin
        exact sep_mono (BigSepL.bigSepL_singleton (Φ := fun (_ : Nat) (y : Slot × LCode Loc K B ×
          Finset (Islands2.End (LCode Loc K B))) => (liftI (IslandsTok.FinR (GF := GF) y.1 y.2.1 y.2.2) : T))
          (x := z)).2 (BigSepL.bigSepL_singleton (Φ := fun _ m => (dead m : T))).2
      ihave #H1 := h1 $$ [HF Hd]
      · isplitl []; iexact HF; iexact Hd
      ihave #H2 := (evLog_app (GF := GF) (C := LCode Loc K B)) $$ [Hl H1]
      · isplitl []; iexact Hl; iexact H1
      imodintro
      isplitl [HR]
      · iexact HR
      iexists Zl ++ [z], Dl ++ [z.1.atom]
      isplit
      · ipureintro
        intro y hy hyd
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨y.2.2, by simp⟩
        · obtain ⟨f, h⟩ := hl y hy hyd; exact ⟨f, by simp [h]⟩
      · iexact H2
    · imodintro
      isplitl [HR]
      · iexact HR
      iexists Zl, Dl
      isplit
      · ipureintro
        intro y hy hyd
        rcases List.mem_cons.1 hy with rfl | hy
        · exact absurd hyd hd
        · exact hl y hy hyd
      · iexact Hl

end Exact

section Normal

variable {w : World} {c : LCode Loc K B} {f : Finset (Islands2.End (LCode Loc K B))}

/-- At an island normal at the reader's head, a claim at its head is alive. -/
theorem normal_noClaim (hfp : HeadFp c f) (hn : HeadNormalR w c f) {t : Slot} {P : Share CAtom K B}
    (h : IslandsReal.AtHead w c.1 (.claim t P)) : ¬ Islands.IWorld.dead w t.atom := by
  have hh := (RawI.atHead_headAt h).1 t P rfl
  exact (hn _ (hfp.1 t P hh).1 ⟨rfl, h⟩).1 t (P, c.2) rfl

/-- At an island normal at the reader's head, with the exact lender clause, no lender is at its head. -/
theorem normal_noShow (hx : ShowExact c f) (hn : HeadNormalR w c f) {s : Slot} {X : Share CAtom K B}
    (h : IslandsReal.AtHead w c.1 (.show s X)) : False := by
  have hh := (RawI.atHead_headAt h).2 s X rfl
  exact (hn _ (hx s X hh) ⟨rfl, h⟩).2 s (X, c.2) rfl

/-- The silent moves of the look: a pin, a lender, a dead owner's continuation, a dead claim to its log entry. -/
inductive SilR (w : World) (L : Slot → LCode Loc K B → Prop) : LCode Loc K B → LCode Loc K B → Prop
  | pin {σ : Share CAtom K B} {y : Nat} {ℓ : Loc} : SilR w L (σ, ℓ) (.pin y σ, ℓ)
  | lend {X : Share CAtom K B} {s : Slot} {ℓ : Loc} : SilR w L (X, ℓ) (.life .show s X, ℓ)
  | cont {C P σ : Share CAtom K B} {e : Slot} {ℓ : Loc} :
      Worlds.dead w e = true → SilR w L (σ, ℓ) (.life (.edit C P) e σ, ℓ)
  | claim {t : Slot} {P : Share CAtom K B} {c' : LCode Loc K B} {ℓ : Loc} :
      Worlds.dead w t = true → c'.2 = ℓ → (∀ c₀, L t c₀ → c₀ = c') → SilR w L c' (.life .none t P, ℓ)

/-- `ν` is at the reader's head of `σ`: through pins and dead owners. -/
inductive OnHd (w : World) : Share CAtom K B → Share CAtom K B → Prop
  | here {σ : Share CAtom K B} : OnHd w σ σ
  | pin {x : Nat} {σ ν : Share CAtom K B} : OnHd w σ ν → OnHd w (.pin x σ) ν
  | owner {C P σ ν : Share CAtom K B} {a : CAtom} : Islands.IWorld.dead w a.atom → OnHd w σ ν →
      OnHd w (.life (.edit C P) a σ) ν

theorem OnHd.atHead {w : World} {σ ν : Share CAtom K B} {e : Islands2.End (IslandsReal.Code K B)}
    (h : OnHd w σ ν) (he : IslandsReal.AtHead w ν e) : IslandsReal.AtHead w σ e := by
  induction h with
  | here => exact he
  | pin _ ih => exact .pin (ih he)
  | owner hd _ ih => exact .owner hd (ih he)

theorem OnHd.snoc_pin {w : World} {σ ν : Share CAtom K B} {y : Nat} (h : OnHd w σ (.pin y ν)) : OnHd w σ ν := by
  generalize e : (Share.pin y ν : Share CAtom K B) = ρ at h
  induction h with
  | here => subst e; exact .pin .here
  | pin _ ih => exact .pin (ih e)
  | owner hd _ ih => exact .owner hd (ih e)

theorem OnHd.snoc_owner {w : World} {σ ν C P : Share CAtom K B} {a : CAtom} (hd : Islands.IWorld.dead w a.atom)
    (h : OnHd w σ (.life (.edit C P) a ν)) : OnHd w σ ν := by
  generalize e : (Share.life (.edit C P) a ν : Share CAtom K B) = ρ at h
  induction h with
  | here => subst e; exact .owner hd .here
  | pin _ ih => exact .pin (ih e)
  | owner hd' _ ih => exact .owner hd' (ih e)

/-- THE CHASE COVERS THE SILENT RUN: along a chain linked at the reader's head, every island exact at its head, the
    claim-linked islands in the log, the last normal, the silent moves from any node at the head of a member are
    well-founded. -/
theorem chain_silent_acc {w : World} {Lg : Slot → LCode Loc K B → Prop} :
    ∀ (L' : SLog Loc K B) (z : Slot × LCode Loc K B × Finset (Islands2.End (LCode Loc K B))),
      List.IsChain (FzLinkL Lg w) (z :: L') →
      (∀ y ∈ z :: L', HeadFp y.2.1 y.2.2 ∧ ShowExact y.2.1 y.2.2) →
      (∀ y ∈ z :: L', Islands.IWorld.dead w y.1.atom → Lg y.1 y.2.1) →
      (∀ y, (z :: L').getLast? = some y → HeadNormalR w y.2.1 y.2.2) →
      ∀ σ, OnHd w z.2.1.1 σ → Acc (SilR w Lg) (σ, z.2.1.2) := by
  intro L'
  induction L' with
  | nil =>
    intro z _ hx _ hn σ hσ
    have hz := hx z List.mem_cons_self
    have hnz := hn z rfl
    induction σ using (measure (fun σ : Share CAtom K B => σ.size)).wf.induction with
    | h σ ih =>
    refine Acc.intro _ fun c' hs => ?_
    cases hs with
    | pin => exact ih _ (by show Share.size _ < Share.size _; simp only [Share.size]; omega) (hσ.snoc_pin)
    | cont he => exact ih _ (by show Share.size _ < Share.size _; simp only [Share.size, Access.size]; omega) (hσ.snoc_owner (IslandsReal.dead_iff.1 he))
    | lend => exact (normal_noShow hz.2 hnz (hσ.atHead .«show»)).elim
    | claim hd _ _ => exact (normal_noClaim hz.1 hnz (hσ.atHead .claim) (IslandsReal.dead_iff.1 hd)).elim
  | cons z' L'' ih =>
    intro z hch hx hL hn σ hσ
    obtain ⟨hk, hch'⟩ := List.isChain_cons_cons.1 hch
    have hz := hx z List.mem_cons_self
    have ih' := ih z' hch' (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      (fun y hy => hL y (List.mem_cons_of_mem _ hy)) (fun y hy => hn y (by simpa using hy))
    obtain ⟨e, he, hat, hlk⟩ := hk
    have hnk : ∀ t md k p, e ≠ .key t md k p := by
      rcases hlk with ⟨p, rfl, -⟩ | ⟨k, rfl, -⟩ <;> intro _ _ _ _ h <;> cases h
    induction σ using (measure (fun σ : Share CAtom K B => σ.size)).wf.induction with
    | h σ ihσ =>
    refine Acc.intro _ fun c' hs => ?_
    cases hs with
    | pin => exact ihσ _ (by show Share.size _ < Share.size _; simp only [Share.size]; omega) (hσ.snoc_pin)
    | cont he => exact ihσ _ (by show Share.size _ < Share.size _; simp only [Share.size, Access.size]; omega) (hσ.snoc_owner (IslandsReal.dead_iff.1 he))
    | @lend X s ℓ =>
      have hh := (RawI.atHead_headAt (hσ.atHead (e := .show s X) .«show»)).2 s X rfl
      obtain ⟨σ₀, -, -, hu⟩ := hz.1.2 s X hh
      have hX := hu _ (hz.2 s X hh) (fun _ _ _ _ h => by cases h)
      have he' := hu e he hnk
      rcases hlk with ⟨p, rfl, -⟩ | ⟨k, rfl, hk⟩
      · cases he'
      · cases he'
        cases hX
        rw [show ((X, z.2.1.2) : LCode Loc K B) = (z'.2.1.1, z'.2.1.2) from hk.symm]
        exact ih' _ .here
    | @claim t P c' ℓ hd hl hc₀ =>
      have hh := (RawI.atHead_headAt (hσ.atHead (e := .claim t P) .claim)).1 t P rfl
      have hu := (hz.1.1 t P hh).2 e he hnk
      rcases hlk with ⟨p, rfl, hdz, -⟩ | ⟨k, rfl, -⟩
      · cases hu
        have hz' := hc₀ _ (hL z' (List.mem_cons_of_mem _ List.mem_cons_self) hdz)
        subst hz'
        exact ih' _ .here
      · cases hu

end Normal

section Round

variable [IslandsG GF (LCode Loc K B) interpI] [SeatReads GF (LCode Loc K B) Loc interpI]
  [IslandsIdxTok GF (LCode Loc K B) interpI] [IslandsIdx GF (LCode Loc K B) interpI]
  [IslandsFin GF (LCode Loc K B) interpI] [IslandsIdxHead GF (LCode Loc K B) interpI]

attribute [local instance] IslandsIdxTok.fzN_persistent IslandsG.fin_persistent

/-- ONE ROUND at the look's dead claim: the chase, its log and its dead islands in the reader's log, the exact
    head footprint at every member; so the silent moves from the claim's island are well-founded. -/
theorem chase_round [RdrSwitch GF Loc Val K B interpI] {n : Nat} {w : World} {u : Finset Atom} {ℓ : Loc}
    {t : Slot} {P : Share CAtom K B} :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ aliveD u ∗ dead t.atom ∗
      CertAtTN (interp := interpI) n u ℓ (.life .none t P) ⊢
      upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
        ∃ (c_t : LCode Loc K B) (f_t : Finset (Islands2.End (LCode Loc K B))) (Zr : SLog Loc K B) (Dr : List Atom),
          ⌜c_t.2 = ℓ ∧ Acc (SilR w (finOf Zr)) c_t⌝ ∧
          (liftI (IslandsTok.FinR t c_t f_t) ∗ SatF c_t ((P, ℓ) : LCode Loc K B) ∗ evLog (GF := GF) Zr Dr)) := by
  iintro ⟨HR, #Hw, #Ha, #Hd, #Hc⟩
  imod (look_chase (GF := GF) (Val := Val) (n := n) (u := u) (ℓ := ℓ) (t := t) (P := P)) $$ [HR Ha Hd Hc]
    with ⟨HR, %c_t, %f_t, %d, %L, %Zs, %⟨hloc, hh⟩, #HF, HSat, #Had, Hn, #HZ, #HL⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; isplitl []; iexact Hd; iexact Hc
  ihave %hw := ((log_now_sep_now (GF := GF) (C := LCode Loc K B) (ν := (· = w))).trans (now_elim fun w' h => by
      obtain ⟨e', h⟩ := h; exact e' ▸ h)) $$ [Hw Hn]
  · isplitl []; iexact Hw; iexact Hn
  imod (chain_exact (GF := GF) (Val := Val) (n := n) (d := d) L) $$ [HR Had HL] with ⟨%hx, HR⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Had; iexact HL
  imod (chain_log (GF := GF) (n := n) (w := w) (d := d) L) $$ [HR Hw Had HL] with ⟨HR, %Zl, %Dl, %hl, #Hl⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl []; iexact Had; iexact HL
  have h0 : evFin (GF := GF) Zs ⊢@{T} evLog (GF := GF) Zs [] := by
    unfold evLog
    exact sep_emp.2.trans (sep_mono_right (BigSepL.bigSepL_nil (Φ := fun _ m => (dead m : T))).2)
  ihave #H0 := h0 $$ HZ
  ihave #Hr := (evLog_app (GF := GF) (C := LCode Loc K B)) $$ [H0 Hl]
  · isplitl []; iexact H0; iexact Hl
  imodintro
  isplitl [HR]
  · iexact HR
  iexists c_t, f_t, Zs ++ Zl, [] ++ Dl
  isplit
  · ipureintro
    refine ⟨hloc, ?_⟩
    obtain ⟨hch, hn⟩ := hw
    cases L with
    | nil => cases hh
    | cons z L' =>
      cases hh
      have hch' : List.IsChain (FzLinkL (finOf (Zs ++ Zl)) w) ((t, c_t, f_t) :: L') :=
        hch.imp fun _ _ h => FzLinkL.mono (fun _ _ ⟨f, h⟩ => ⟨f, by simp [h]⟩) h
      exact chain_silent_acc L' (t, c_t, f_t) hch' hx
        (fun y hy hyd => let ⟨f, h⟩ := hl y hy hyd; ⟨f, by simp [h]⟩) hn c_t.1 .here
  isplitl []; iexact HF
  isplitl [HSat]; iexact HSat
  iexact Hr

end Round

end BorrowCheck.BL.ResCore
