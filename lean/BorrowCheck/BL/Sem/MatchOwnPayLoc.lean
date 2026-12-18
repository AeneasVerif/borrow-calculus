module

public import BorrowCheck.BL.Sem.RunPayLoc
public import BorrowCheck.BL.Sem.MatchOwnRootLoc

@[expose] public noncomputable section

/-! L4, located: case 3 (A) with the pay pass. The root token is kept; the look's run from `look_goR` goes through
    `run_pay`, and `look_narrow_showS` needs no (DEAD-SELF) hypothesis. -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI
open Islands2 (Codes)
open Worlds (dead dead_mono)

section Root

open BorrowCheck.BC FromBC

variable [Adts] {Δ : DeclCtx} [AdtsDecls Δ] {T₀ : String} {T_d : TypeDecl} {αs : List (Option Lifetime)}
  {τs : List Ty} {ι : Interp CAtom}
variable {GF : BundledGFunctors} {Loc Val : Type} [LocGeom Loc] [Mem GF Loc Val Shape] [DecidableEq Loc]
  [IslandsTok GF (LCode Loc BCK Shape)] [IslandsIdxTok0 GF (LCode Loc BCK Shape)] [IslandsExTok GF] [LeafI GF BCK] [IslandsG GF (LCode Loc BCK Shape) interpI]
  [IslandsO GF (LCode Loc BCK Shape) interpI] [SeatReads GF (LCode Loc BCK Shape) Loc interpI]
  [IslandsIdxTok GF (LCode Loc BCK Shape) interpI] [IslandsIdx GF (LCode Loc BCK Shape) interpI]
  [IslandsFin GF (LCode Loc BCK Shape) interpI] [IslandsIdxW GF (LCode Loc BCK Shape) interpI]
  [IslandsIdxHead GF (LCode Loc BCK Shape) interpI]

attribute [local instance] IslandsIdxTok.fzN_persistent IslandsIdxTok.root_persistent IslandsG.fin_persistent

local notation "TP" => tProp GF (LCode Loc BCK Shape)

/-- C23 (A) with the pay pass: no (DEAD-SELF) hypothesis. -/
theorem matchOwn_rootAS [RdrSwitch GF Loc Val BCK Shape interpI] [IslandsIdxDead GF (LCode Loc BCK Shape) interpI]
    (hΔ : Δ.WellFormed) (hd : Δ.HasTypeDecl T₀ T_d) (hlen : τs.length = T_d.typeVars.length)
    {n : Nat} {w : World} {S : Mem.St GF} {g : Option ℚ} {s A : CAtom} {X U R : Share CAtom BCK Shape} {ℓ : Loc}
    {Zs₀ : SLog Loc BCK Shape} {Ds₀ : List Atom}
    {ss : List SStepG} {U' : Nat → Share CAtom BCK Shape} {dl lv : CAtom → Prop}
    (hS : ∀ k, SetAtG (shareIn ι (.adt T₀ (αs.map LftVar.ofOpt) τs)) (shareIn ι (ctorTy T_d T₀ αs τs k)) U ss (U' k))
    (hne : T_d.constructors ≠ []) (hz : ∀ C ∈ T_d.constructors, C.exists = [])
    (hB : PathAts dl lv U ss) (hdl : ∀ m, dl m → dead w m = true) (hlv : ∀ a, lv a → dead w a = false)
    (hKR : KeyAfterRef ss) (hR : Res (finOf Zs₀) (· ∈ Ds₀) (.life .show s X, ℓ) R) (hle : w ⊩ R ≤ₕ .life .show A U) :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗ alive s.atom ∗
      evLog (GF := GF) Zs₀ Ds₀ ∗ rawO g (.life .show s X) ℓ ⊢
    upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ liftI (Mem.state S) ∗
      ∃ (k : Nat) (b' : Shape) (vs : List Val) (v : Val),
        ⌜ReadsPLG S ℓ U ss v ∧ Mem.IsCon (GF := GF) (Loc := Loc) v b' k vs ∧
          TagAt w (shareIn ι (.adt T₀ (αs.map LftVar.ofOpt) τs)) b' k⌝ ∧
        ownOR g (.life .show A (U' k)) ℓ) := by
  have hG := (hS 0).getAtG
  obtain ⟨b₀, alts₀, hcell⟩ := shareIn_adt_hdR (ι := ι) (αs := αs) (τs := τs) hd hne hz (dead w)
  have hl : LiveP w U ss := hB.liveP hdl hlv
  have hh : (shareIn ι (.adt T₀ (αs.map LftVar.ofOpt) τs)).hollow (dead w) = false := by rw [shareIn_adt']; rfl
  have hEk : EndOk w (shareIn ι (.adt T₀ (αs.map LftVar.ofOpt) τs)) := .inl ⟨⟨b₀, alts₀, hcell⟩, hh⟩
  have hI : LookInv (finOf Zs₀) (· ∈ Ds₀) w (X, ℓ) U := lookInv_start (ys := []) ⟨R, hR, hle⟩
  have hcov : (emp : TP) ⊢ coversF (GF := GF) {s.atom} (insert s.atom ∅) :=
    coversF_intro (GF := GF) (C := LCode Loc BCK Shape) (by simp)
  iintro ⟨HR, #Hw, HS, #Ha, #Hl, HO⟩
  ihave ⟨%pk, HK, HB⟩ := (rawO_showKey (Val := Val) (g := g) (a := s) (R := X) (ℓ := ℓ)) $$ HO
  have r0 := IslandsIdxW.fz_rootK (GF := GF) (interp := interpI) (n := n) (K := .rdI n) (s := s)
    (c := ((X, ℓ) : LCode Loc BCK Shape)) (p := pk) rfl
  simp only [Cap.tok] at r0
  imod r0 $$ [HR HK] with ⟨HR, HK, %f, #Hr⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; iexact HK
  ihave #Hc := (cert_root (interp := interpI) (tol := false) (n := n) (s := s) (X := X) (ℓ := ℓ) (f := f)) $$ Hr
  ihave #Hu := (alive_aliveDR (GF := GF) (Loc := Loc) (K := BCK) (B := Shape) (a := s.atom)) $$ Ha
  ihave #Hcv := hcov $$ []
  · iempintro
  ihave Hg := (look_goR (n := n) (w := w) (S := S) (ss.length + 1) ss (Nat.lt_succ_self _)
    (finOf Zs₀) (· ∈ Ds₀) X ℓ U _ {s.atom} Zs₀ Ds₀ hG hl hEk (hKR.keyRP _) hI
    (fun _ _ h => h) (fun _ h => h)) $$ [HR HS]
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Hu
    isplitl []; iexact Hc; iexact Hl
  imod Hg with ⟨HR, HS, %Zs', %Ds', %v, %ce, %u', %⟨hrun, hrd, hZ1, hD1⟩, #Hl', -, -⟩
  imod (evLog_fun (GF := GF) (interp := interpI) (C := LCode Loc BCK Shape)) $$ Hl' with #Hf
  ihave %hfun := (now_elim (ι := Islands2.End (LCode Loc BCK Shape)) (PROP := IProp GF) fun _ h => h) $$ Hf
  ihave %hD := (hD_of (GF := GF) (w := w) (Zs := Zs') (Ds := Ds')) $$ [Hw Hl']
  · isplitl []; iexact Hw; iexact Hl'
  have hE : ∀ c : Share CAtom BCK Shape × Loc, c = ce ∧ LookEndV (GF := GF) S v c → c.1.isNone = false := by
    rintro c ⟨-, ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, _, e, -⟩⟩ <;> rw [e] <;> rfl
  obtain ⟨R', z, ℓz, -, -, hz, rfl, he⟩ := hrun.look (fun a h => hD a h) hfun hE hG hEk.hollow
    (hI.mono hZ1 hD1)
  obtain ⟨b', m, σs, -, -, rfl, -, -, -⟩ := LookInv.end_cell hcell hz he.endS
  obtain ⟨vs, hc⟩ : ∃ vs, Mem.IsCon (GF := GF) (Loc := Loc) v b' m vs := by
    rcases he with ⟨b'', m', σs', vs, e, -, hc, -⟩ | ⟨_, _, _, _, _, e, -⟩
    · simp only [Share.variant.injEq, List.cons.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, ⟨rfl, rfl⟩, -⟩ := e
      exact ⟨vs, hc⟩
    · cases e
  have hrunE : LookDom w (finOf Zs') (· ∈ Ds') (fun c => ∃ b xs, c.1 = .con b m xs) (X, ℓ) U ss :=
    LookDom.monoE (fun c h => ⟨b', σs, by rw [h.1]⟩) hrun
  have hp := run_pay (GF := GF) (Val := Val) (n := n) (w := w) (s := s) (X := X) (ℓ := ℓ) (f := f) hrunE
    (d₀ := ∅) (u := {s.atom}) .here
  unfold PayOut at hp
  imod hp $$ [HR Hw Hu Hcv Hr Hl'] with ⟨HR, %Zs'', %Ds'', %⟨hZ2, hD2, hpay⟩, #Hl''⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl []; iexact Hu; isplitl []; iexact Hcv
    isplitl []; iexact Hr; iexact Hl'
  imod (evLog_fun (GF := GF) (interp := interpI) (C := LCode Loc BCK Shape)) $$ Hl'' with #Hf''
  ihave %hfun'' := (now_elim (ι := Islands2.End (LCode Loc BCK Shape)) (PROP := IProp GF) fun _ h => h) $$ Hf''
  ihave %hD'' := (hD_of (GF := GF) (w := w) (Zs := Zs'') (Ds := Ds'')) $$ [Hw Hl'']
  · isplitl []; iexact Hw; iexact Hl''
  obtain ⟨R'', hR'', hle''⟩ := look_narrow_showS hΔ hd hlen (fun a h => hD'' a h) hfun'' (hS m)
    (X := .life .show s X) (.lend hpay)
    (hR.mono (fun t c h => hZ2 t c (hZ1 t c h)) (fun a h => hD2 a (hD1 a h))) hle
  imodintro
  isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
  iexists m, b', vs, v
  isplit
  · ipureintro; exact ⟨hrd, hc, hz.tagAt⟩
  · unfold ownOR
    iexists (.life .show s X)
    isplitl []
    · iapply (satFR_of_res (GF := GF) (Loc := Loc) hR'' hle''); isplitl []; iexact Hw; iexact Hl''
    · iapply HB; iexact HK

/-- C23 (A) with the pay pass, for a non-empty set of variants. -/
theorem matchOwn_rootAS_variants [RdrSwitch GF Loc Val BCK Shape interpI] [IslandsIdxDead GF (LCode Loc BCK Shape) interpI]
    {V : List (Option (List Ty))}
    {n : Nat} {w : World} {S : Mem.St GF} {g : Option ℚ} {s A : CAtom} {X U R : Share CAtom BCK Shape} {ℓ : Loc}
    {Zs₀ : SLog Loc BCK Shape} {Ds₀ : List Atom}
    {ss : List SStepG} {U' : Nat → Share CAtom BCK Shape} {dl lv : CAtom → Prop}
    (hS : ∀ k, SetAtG (shareIn ι (.variants T₀ τs V)) (shareIn ι (variantsCtorTy T₀ τs V k)) U ss (U' k))
    (hne : ∃ n υs, Variants.lookup V n = some υs)
    (hB : PathAts dl lv U ss) (hdl : ∀ m, dl m → dead w m = true) (hlv : ∀ a, lv a → dead w a = false)
    (hKR : KeyAfterRef ss) (hR : Res (finOf Zs₀) (· ∈ Ds₀) (.life .show s X, ℓ) R) (hle : w ⊩ R ≤ₕ .life .show A U) :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗ alive s.atom ∗
      evLog (GF := GF) Zs₀ Ds₀ ∗ rawO g (.life .show s X) ℓ ⊢
    upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ liftI (Mem.state S) ∗
      ∃ (k : Nat) (b' : Shape) (vs : List Val) (v : Val),
        ⌜ReadsPLG S ℓ U ss v ∧ Mem.IsCon (GF := GF) (Loc := Loc) v b' k vs ∧
          TagAt w (shareIn ι (.variants T₀ τs V)) b' k⌝ ∧
        ownOR g (.life .show A (U' k)) ℓ) := by
  have hG := (hS 0).getAtG
  obtain ⟨b₀, alts₀, hcell⟩ := shareIn_variants_hdR (T₀ := T₀) (τs := τs) (ι := ι) hne (dead w)
  have hl : LiveP w U ss := hB.liveP hdl hlv
  have hh : (shareIn ι (.variants T₀ τs V)).hollow (dead w) = false := by rw [shareIn_variants]; rfl
  have hEk : EndOk w (shareIn ι (.variants T₀ τs V)) := .inl ⟨⟨b₀, alts₀, hcell⟩, hh⟩
  have hI : LookInv (finOf Zs₀) (· ∈ Ds₀) w (X, ℓ) U := lookInv_start (ys := []) ⟨R, hR, hle⟩
  have hcov : (emp : TP) ⊢ coversF (GF := GF) {s.atom} (insert s.atom ∅) :=
    coversF_intro (GF := GF) (C := LCode Loc BCK Shape) (by simp)
  iintro ⟨HR, #Hw, HS, #Ha, #Hl, HO⟩
  ihave ⟨%pk, HK, HB⟩ := (rawO_showKey (Val := Val) (g := g) (a := s) (R := X) (ℓ := ℓ)) $$ HO
  have r0 := IslandsIdxW.fz_rootK (GF := GF) (interp := interpI) (n := n) (K := .rdI n) (s := s)
    (c := ((X, ℓ) : LCode Loc BCK Shape)) (p := pk) rfl
  simp only [Cap.tok] at r0
  imod r0 $$ [HR HK] with ⟨HR, HK, %f, #Hr⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; iexact HK
  ihave #Hc := (cert_root (interp := interpI) (tol := false) (n := n) (s := s) (X := X) (ℓ := ℓ) (f := f)) $$ Hr
  ihave #Hu := (alive_aliveDR (GF := GF) (Loc := Loc) (K := BCK) (B := Shape) (a := s.atom)) $$ Ha
  ihave #Hcv := hcov $$ []
  · iempintro
  ihave Hg := (look_goR (n := n) (w := w) (S := S) (ss.length + 1) ss (Nat.lt_succ_self _)
    (finOf Zs₀) (· ∈ Ds₀) X ℓ U _ {s.atom} Zs₀ Ds₀ hG hl hEk (hKR.keyRP _) hI
    (fun _ _ h => h) (fun _ h => h)) $$ [HR HS]
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Hu
    isplitl []; iexact Hc; iexact Hl
  imod Hg with ⟨HR, HS, %Zs', %Ds', %v, %ce, %u', %⟨hrun, hrd, hZ1, hD1⟩, #Hl', -, -⟩
  imod (evLog_fun (GF := GF) (interp := interpI) (C := LCode Loc BCK Shape)) $$ Hl' with #Hf
  ihave %hfun := (now_elim (ι := Islands2.End (LCode Loc BCK Shape)) (PROP := IProp GF) fun _ h => h) $$ Hf
  ihave %hD := (hD_of (GF := GF) (w := w) (Zs := Zs') (Ds := Ds')) $$ [Hw Hl']
  · isplitl []; iexact Hw; iexact Hl'
  have hE : ∀ c : Share CAtom BCK Shape × Loc, c = ce ∧ LookEndV (GF := GF) S v c → c.1.isNone = false := by
    rintro c ⟨-, ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, _, e, -⟩⟩ <;> rw [e] <;> rfl
  obtain ⟨R', z, ℓz, -, -, hz, rfl, he⟩ := hrun.look (fun a h => hD a h) hfun hE hG hEk.hollow
    (hI.mono hZ1 hD1)
  obtain ⟨b', m, σs, -, -, rfl, -, -, -⟩ := LookInv.end_cell hcell hz he.endS
  obtain ⟨vs, hc⟩ : ∃ vs, Mem.IsCon (GF := GF) (Loc := Loc) v b' m vs := by
    rcases he with ⟨b'', m', σs', vs, e, -, hc, -⟩ | ⟨_, _, _, _, _, e, -⟩
    · simp only [Share.variant.injEq, List.cons.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, ⟨rfl, rfl⟩, -⟩ := e
      exact ⟨vs, hc⟩
    · cases e
  have hrunE : LookDom w (finOf Zs') (· ∈ Ds') (fun c => ∃ b xs, c.1 = .con b m xs) (X, ℓ) U ss :=
    LookDom.monoE (fun c h => ⟨b', σs, by rw [h.1]⟩) hrun
  have hp := run_pay (GF := GF) (Val := Val) (n := n) (w := w) (s := s) (X := X) (ℓ := ℓ) (f := f) hrunE
    (d₀ := ∅) (u := {s.atom}) .here
  unfold PayOut at hp
  imod hp $$ [HR Hw Hu Hcv Hr Hl'] with ⟨HR, %Zs'', %Ds'', %⟨hZ2, hD2, hpay⟩, #Hl''⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl []; iexact Hu; isplitl []; iexact Hcv
    isplitl []; iexact Hr; iexact Hl'
  imod (evLog_fun (GF := GF) (interp := interpI) (C := LCode Loc BCK Shape)) $$ Hl'' with #Hf''
  ihave %hfun'' := (now_elim (ι := Islands2.End (LCode Loc BCK Shape)) (PROP := IProp GF) fun _ h => h) $$ Hf''
  ihave %hD'' := (hD_of (GF := GF) (w := w) (Zs := Zs'') (Ds := Ds'')) $$ [Hw Hl'']
  · isplitl []; iexact Hw; iexact Hl''
  obtain ⟨R'', hR'', hle''⟩ := look_narrow_showS_variants (fun a h => hD'' a h) hfun'' (hS m)
    (X := .life .show s X) (.lend hpay)
    (hR.mono (fun t c h => hZ2 t c (hZ1 t c h)) (fun a h => hD2 a (hD1 a h))) hle
  imodintro
  isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
  iexists m, b', vs, v
  isplit
  · ipureintro; exact ⟨hrd, hc, hz.tagAt⟩
  · unfold ownOR
    iexists (.life .show s X)
    isplitl []
    · iapply (satFR_of_res (GF := GF) (Loc := Loc) hR'' hle''); isplitl []; iexact Hw; iexact Hl''
    · iapply HB; iexact HK

end Root

end BorrowCheck.BL.ResCore
