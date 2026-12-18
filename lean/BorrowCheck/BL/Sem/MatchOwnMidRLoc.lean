module

public import BorrowCheck.BL.Sem.MatchOwnHandRLoc
public import BorrowCheck.BL.Sem.MatchOwnPayLoc

@[expose] public noncomputable section

/-! L4, located: the middle of case 3 with NO residual: (A) by `matchOwn_rootAS`, (B) by the walk in hand at the
    real unfolding `hand_walkR`. -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI
open Islands2 (Codes)
open Worlds (dead dead_mono)

section MidPay

open BorrowCheck.BC FromBC

variable [Adts] {Δ : DeclCtx} [AdtsDecls Δ] {T₀ : String} {T_d : TypeDecl} {αs : List (Option Lifetime)}
  {τs : List Ty} {ι : Interp CAtom}
variable {GF : BundledGFunctors} {Loc Val : Type} [LocGeom Loc] [Mem GF Loc Val Shape] [DecidableEq Loc]
  [IslandsTok GF (LCode Loc BCK Shape)] [IslandsIdxTok0 GF (LCode Loc BCK Shape)] [IslandsExTok GF]
  [IslandsTokBind GF (LCode Loc BCK Shape)] [LeafI GF BCK] [IslandsG GF (LCode Loc BCK Shape) interpI]
  [IslandsO GF (LCode Loc BCK Shape) interpI] [IslandsEx GF (LCode Loc BCK Shape) interpI]
  [SeatReads GF (LCode Loc BCK Shape) Loc interpI]
  [IslandsIdxTok GF (LCode Loc BCK Shape) interpI] [IslandsIdx GF (LCode Loc BCK Shape) interpI]
  [IslandsFin GF (LCode Loc BCK Shape) interpI] [IslandsIdxW GF (LCode Loc BCK Shape) interpI]
  [IslandsIdxHead GF (LCode Loc BCK Shape) interpI]
  [IslandsOpenTriv GF (LCode Loc BCK Shape) interpI]

attribute [local instance] IslandsIdxTok.fzN_persistent IslandsIdxTok.root_persistent IslandsG.fin_persistent

local notation "TP" => tProp GF (LCode Loc BCK Shape)

/-- Case (B) of case 3 at the stop node: the walk in hand at the real unfolding; no residual. -/
theorem matchOwn_rootBR [RdrSwitch GF Loc Val BCK Shape interpI] [IslandsIdxDead GF (LCode Loc BCK Shape) interpI]
    (hΔ : Δ.WellFormed) (hd : Δ.HasTypeDecl T₀ T_d) (hlen : τs.length = T_d.typeVars.length)
    {n : Nat} {w : World} {S : Mem.St GF} {A : CAtom} {U σ₀ R : Share CAtom BCK Shape} {ℓ : Loc}
    {Zs : SLog Loc BCK Shape} {Ds : List Atom}
    {ss : List SStepG} {U' : Nat → Share CAtom BCK Shape} {dl lv : CAtom → Prop}
    (hS : ∀ k, SetAtG (shareIn ι (.adt T₀ (αs.map LftVar.ofOpt) τs)) (shareIn ι (ctorTy T_d T₀ αs τs k)) U ss (U' k))
    (hne : T_d.constructors ≠ []) (hz : ∀ C ∈ T_d.constructors, C.exists = [])
    (hB : PathAts dl lv U ss) (hdl : ∀ m, dl m → dead w m = true) (hlv : ∀ a, lv a → dead w a = false)
    (hopen : ∀ a, lv a → a.atom ∉ w.hid)
    {g : Option ℚ} (hR : Res (finOf Zs) (· ∈ Ds) (σ₀, ℓ) R) (hle : w ⊩ R ≤ₕ .life .show A U)
    (hKR : KeyAfterRef ss) (hdn : σ₀.dnf (dead w) = true) :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗
      evLog (GF := GF) Zs Ds ∗ rawO g σ₀ ℓ ⊢
    upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ liftI (Mem.state S) ∗
      ∃ (k : Nat) (b' : Shape) (vs : List Val) (v : Val),
        ⌜ReadsPLG S ℓ U ss v ∧ Mem.IsCon (GF := GF) (Loc := Loc) v b' k vs ∧
          TagAt w (shareIn ι (.adt T₀ (αs.map LftVar.ofOpt) τs)) b' k⌝ ∧
        ownOR g (.life .show A (U' k)) ℓ) := by
  have hG := (hS 0).getAtG
  obtain ⟨b₀, alts₀, hcell⟩ := shareIn_adt_hdR (ι := ι) (αs := αs) (τs := τs) hd hne hz (dead w)
  have hl : LiveP w U ss := hB.liveP hdl hlv
  have hop : OpenP w U ss := hB.openP hopen
  have hh : (shareIn ι (.adt T₀ (αs.map LftVar.ofOpt) τs)).hollow (dead w) = false := by rw [shareIn_adt']; rfl
  iintro ⟨HR, #Hw, HS, #Hl, HX⟩
  ihave %hD := (hD_of (GF := GF) (w := w) (Zs := Zs) (Ds := Ds)) $$ [Hw Hl]
  · isplitl []; iexact Hw; iexact Hl
  have hw := hand_walkONR (Val := Val) (g := g) (c := (σ₀, ℓ))
    (hand_walkR (Val := Val) (n := n) (S := S) hcell hh ss σ₀ ℓ U Zs Ds R hG hl hop hD hR
      (leR_show_iff.1 (leHf_leR hle)) hdn (KeyRP.of_keyAfterRef hKR))
  imod hw $$ [HR HS HX] with ⟨HR, HS, %σ₁, -, Ho, HX, HO⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Hl; iexact HX
  unfold HandOutS OutR
  icases HO with ⟨%Zh, %Dh, %b', %m, %v, %vs, %⟨hrun, hr, h1, h2⟩, #Hlh⟩
  icases Ho with ⟨%R₁, %Zo, %Do, %⟨hR₁, hle₁⟩, #Hlo⟩
  ihave #Hlm := (evLog_app (GF := GF) (C := LCode Loc BCK Shape)) $$ [Hlh Hlo]
  · isplitl []; iexact Hlh; iexact Hlo
  imod (evLog_fun (GF := GF) (interp := interpI) (C := LCode Loc BCK Shape)) $$ Hlm with #Hf
  ihave %hfun := (now_elim (ι := Islands2.End (LCode Loc BCK Shape)) (PROP := IProp GF) fun _ h => h) $$ Hf
  ihave %hDm := (hD_of (GF := GF) (w := w) (Zs := Zh ++ Zo) (Ds := Dh ++ Do)) $$ [Hw Hlm]
  · isplitl []; iexact Hw; iexact Hlm
  have hL : ∀ t c, finOf Zh t c → finOf (Zh ++ Zo) t c := fun t c h => by rw [finOf_app]; exact .inl h
  have hL' : ∀ t c, finOf Zo t c → finOf (Zh ++ Zo) t c := fun t c h => by rw [finOf_app]; exact .inr h
  obtain ⟨R'', hR'', hle''⟩ := look_narrow_showS hΔ hd hlen (fun a h => hDm a h) hfun (hS m)
    (X := σ₁) (hrun.mono hL (fun e h => List.mem_append_left _ h))
    (hR₁.mono hL' (fun e h => List.mem_append_right _ h)) (leHf_trans hle₁ hle)
  imodintro
  isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
  iexists m, b', vs, v
  isplit
  · ipureintro; exact ⟨hr, h1, h2⟩
  · unfold ownOR
    iexists σ₁
    isplitl []
    · iapply (satFR_of_res (GF := GF) (Loc := Loc) hR'' hle''); isplitl []; iexact Hw; iexact Hlm
    · iexact HX

/-- The root of case 3 at one world, with no residual: the split at the real unfolding, (A) by
    `matchOwn_rootAS`, (B) by `matchOwn_rootBR`. -/
theorem matchOwn_rootHR [RdrSwitch GF Loc Val BCK Shape interpI] [IslandsIdxDead GF (LCode Loc BCK Shape) interpI]
    (hΔ : Δ.WellFormed) (hd : Δ.HasTypeDecl T₀ T_d) (hlen : τs.length = T_d.typeVars.length)
    {n : Nat} {w : World} {S : Mem.St GF} {g : Option ℚ} {A : CAtom} {U : Share CAtom BCK Shape} {ℓ : Loc}
    {ss : List SStepG} {U' : Nat → Share CAtom BCK Shape} {dl lv : CAtom → Prop}
    (hS : ∀ k, SetAtG (shareIn ι (.adt T₀ (αs.map LftVar.ofOpt) τs)) (shareIn ι (ctorTy T_d T₀ αs τs k)) U ss (U' k))
    (hne : T_d.constructors ≠ []) (hz : ∀ C ∈ T_d.constructors, C.exists = [])
    (hB : PathAts dl lv U ss) (hdl : ∀ m, dl m → dead w m = true) (hlv : ∀ a, lv a → dead w a = false)
    (hopen : ∀ a, lv a → a.atom ∉ w.hid)
    (hKR : KeyAfterRef ss) :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗
      ownO g (.life .show A U) ℓ ⊢
    upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ liftI (Mem.state S) ∗
      ∃ (k : Nat) (b' : Shape) (vs : List Val) (v : Val),
        ⌜ReadsPLG S ℓ U ss v ∧ Mem.IsCon (GF := GF) (Loc := Loc) v b' k vs ∧
          TagAt w (shareIn ι (.adt T₀ (αs.map LftVar.ofOpt) τs)) b' k⌝ ∧
        ownOR g (.life .show A (U' k)) ℓ) := by
  have hG := (hS 0).getAtG
  have hl : LiveP w U ss := hB.liveP hdl hlv
  have hh : (shareIn ι (.adt T₀ (αs.map LftVar.ofOpt) τs)).hollow (dead w) = false := by rw [shareIn_adt']; rfl
  have hU := LiveP.hollow hl hG hh
  iintro ⟨HR, #Hw, HS, HO⟩
  imod (matchOwn_split (GF := GF) (g := g) (A := A) (ℓ := ℓ) hU) $$ [HO] with
    (⟨%s, %X, %R, %Zs, %Ds, %⟨-, hR, hle⟩, #Hl, Ha, HX⟩ | ⟨%σ₀, %R, %Zs, %Ds, %⟨-, hdn, hR, hle⟩, #Hl, HX⟩)
  · isplitl []; iexact Hw; iexact HO
  · iapply (matchOwn_rootAS (Val := Val) (n := n) (S := S) (g := g) hΔ hd hlen (hS := hS) (hne := hne) (hz := hz) (hB := hB)
      (hdl := hdl) (hlv := hlv) (hKR := hKR) (hR := hR) (hle := hle))
    isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl [Ha]; iexact Ha
    isplitl []; iexact Hl; iexact HX
  · iapply (matchOwn_rootBR (Val := Val) (n := n) (S := S) (g := g) hΔ hd hlen hS hne hz hB hdl hlv hopen hR hle hKR hdn)
    isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Hl; iexact HX

/-- The middle of case 3 with no residual. -/
theorem matchOwn_midR [RdrSwitch GF Loc Val BCK Shape interpI] [IslandsIdxDead GF (LCode Loc BCK Shape) interpI]
    (hΔ : Δ.WellFormed) (hd : Δ.HasTypeDecl T₀ T_d) (hlen : τs.length = T_d.typeVars.length)
    {n : Nat} {S : Mem.St GF} {g : Option ℚ} {A : CAtom} {U : Share CAtom BCK Shape} {ℓ : Loc}
    {ss : List SStepG} {dl lv : CAtom → Prop}
    (hG : GetAtG (shareIn ι (.adt T₀ (αs.map LftVar.ofOpt) τs)) U ss)
    (hne : T_d.constructors ≠ []) (hz : ∀ C ∈ T_d.constructors, C.exists = [])
    (hB : PathAts dl lv U ss) (hKR : KeyAfterRef ss) :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ DeadAll (GF := GF) (Loc := Loc) dl ∗
      OpenableAll (GF := GF) (Loc := Loc) lv ∗ liftI (Mem.state S) ∗ ownO g (.life .show A U) ℓ ⊢
    upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ liftI (Mem.state S) ∗
      ∃ (k : Nat) (vs : List Val) (v : Val), ⌜k < T_d.constructors.length ∧ ReadsPLG S ℓ U ss v ∧
        Mem.IsCon (GF := GF) (Loc := Loc) v (.adt T₀ (τs.map ι.shapeOf)) k vs⌝ ∧
        ∃ U', ⌜SetAtG (shareIn ι (.adt T₀ (αs.map LftVar.ofOpt) τs)) (shareIn ι (ctorTy T_d T₀ αs τs k)) U ss U'⌝ ∧
          ownOR g (.life .show A U') ℓ) := by
  have hS := fun k => Classical.choose_spec (hG.setAtG (shareIn ι (ctorTy T_d T₀ αs τs k)))
  unfold DeadAll OpenableAll
  iintro ⟨HR, #Hd, #Hl, HS, HO⟩
  ihave ⟨%w, %⟨hdl, hlv⟩, #Hw⟩ := (facts_at_open (GF := GF) (Loc := Loc) (dl := dl) (lv := lv)) $$ [Hd Hl]
  · isplitl []; iexact Hd; iexact Hl
  imod (matchOwn_rootHR (Val := Val) (n := n) (S := S) (g := g) hΔ hd hlen hS hne hz hB hdl
      (fun a h => (hlv a h).1) (fun a h => (hlv a h).2) hKR)
    $$ [HR HS HO] with ⟨HR, HS, %k, %b', %vs, %v, %⟨hr, hc, ht⟩, HO⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; iexact HO
  obtain ⟨rfl, hk⟩ := tagAt_adt hd hne hz ht
  imodintro
  isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
  iexists k, vs, v
  isplit
  · ipureintro; exact ⟨hk, hr, hc⟩
  · iexists _
    isplit
    · ipureintro; exact hS k
    · iexact HO

/-- Case (B) of case 3 at the stop node, for a non-empty set of variants. -/
theorem matchOwn_rootBR_variants [RdrSwitch GF Loc Val BCK Shape interpI]
    [IslandsIdxDead GF (LCode Loc BCK Shape) interpI]
    {V : List (Option (List Ty))}
    {n : Nat} {w : World} {S : Mem.St GF} {A : CAtom} {U σ₀ R : Share CAtom BCK Shape} {ℓ : Loc}
    {Zs : SLog Loc BCK Shape} {Ds : List Atom}
    {ss : List SStepG} {U' : Nat → Share CAtom BCK Shape} {dl lv : CAtom → Prop}
    (hS : ∀ k, SetAtG (shareIn ι (.variants T₀ τs V)) (shareIn ι (variantsCtorTy T₀ τs V k)) U ss (U' k))
    (hne : ∃ n υs, Variants.lookup V n = some υs)
    (hB : PathAts dl lv U ss) (hdl : ∀ m, dl m → dead w m = true) (hlv : ∀ a, lv a → dead w a = false)
    (hopen : ∀ a, lv a → a.atom ∉ w.hid)
    {g : Option ℚ} (hR : Res (finOf Zs) (· ∈ Ds) (σ₀, ℓ) R) (hle : w ⊩ R ≤ₕ .life .show A U)
    (hKR : KeyAfterRef ss) (hdn : σ₀.dnf (dead w) = true) :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗
      evLog (GF := GF) Zs Ds ∗ rawO g σ₀ ℓ ⊢
    upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ liftI (Mem.state S) ∗
      ∃ (k : Nat) (b' : Shape) (vs : List Val) (v : Val),
        ⌜ReadsPLG S ℓ U ss v ∧ Mem.IsCon (GF := GF) (Loc := Loc) v b' k vs ∧
          TagAt w (shareIn ι (.variants T₀ τs V)) b' k⌝ ∧
        ownOR g (.life .show A (U' k)) ℓ) := by
  have hG := (hS 0).getAtG
  obtain ⟨b₀, alts₀, hcell⟩ := shareIn_variants_hdR (T₀ := T₀) (τs := τs) (ι := ι) hne (dead w)
  have hl : LiveP w U ss := hB.liveP hdl hlv
  have hop : OpenP w U ss := hB.openP hopen
  have hh : (shareIn ι (.variants T₀ τs V)).hollow (dead w) = false := by rw [shareIn_variants]; rfl
  iintro ⟨HR, #Hw, HS, #Hl, HX⟩
  ihave %hD := (hD_of (GF := GF) (w := w) (Zs := Zs) (Ds := Ds)) $$ [Hw Hl]
  · isplitl []; iexact Hw; iexact Hl
  have hw := hand_walkONR (Val := Val) (g := g) (c := (σ₀, ℓ))
    (hand_walkR (Val := Val) (n := n) (S := S) hcell hh ss σ₀ ℓ U Zs Ds R hG hl hop hD hR
      (leR_show_iff.1 (leHf_leR hle)) hdn (KeyRP.of_keyAfterRef hKR))
  imod hw $$ [HR HS HX] with ⟨HR, HS, %σ₁, -, Ho, HX, HO⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Hl; iexact HX
  unfold HandOutS OutR
  icases HO with ⟨%Zh, %Dh, %b', %m, %v, %vs, %⟨hrun, hr, h1, h2⟩, #Hlh⟩
  icases Ho with ⟨%R₁, %Zo, %Do, %⟨hR₁, hle₁⟩, #Hlo⟩
  ihave #Hlm := (evLog_app (GF := GF) (C := LCode Loc BCK Shape)) $$ [Hlh Hlo]
  · isplitl []; iexact Hlh; iexact Hlo
  imod (evLog_fun (GF := GF) (interp := interpI) (C := LCode Loc BCK Shape)) $$ Hlm with #Hf
  ihave %hfun := (now_elim (ι := Islands2.End (LCode Loc BCK Shape)) (PROP := IProp GF) fun _ h => h) $$ Hf
  ihave %hDm := (hD_of (GF := GF) (w := w) (Zs := Zh ++ Zo) (Ds := Dh ++ Do)) $$ [Hw Hlm]
  · isplitl []; iexact Hw; iexact Hlm
  have hL : ∀ t c, finOf Zh t c → finOf (Zh ++ Zo) t c := fun t c h => by rw [finOf_app]; exact .inl h
  have hL' : ∀ t c, finOf Zo t c → finOf (Zh ++ Zo) t c := fun t c h => by rw [finOf_app]; exact .inr h
  obtain ⟨R'', hR'', hle''⟩ := look_narrow_showS_variants (fun a h => hDm a h) hfun (hS m)
    (X := σ₁) (hrun.mono hL (fun e h => List.mem_append_left _ h))
    (hR₁.mono hL' (fun e h => List.mem_append_right _ h)) (leHf_trans hle₁ hle)
  imodintro
  isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
  iexists m, b', vs, v
  isplit
  · ipureintro; exact ⟨hr, h1, h2⟩
  · unfold ownOR
    iexists σ₁
    isplitl []
    · iapply (satFR_of_res (GF := GF) (Loc := Loc) hR'' hle''); isplitl []; iexact Hw; iexact Hlm
    · iexact HX

/-- The root of case 3 at one world, for a non-empty set of variants. -/
theorem matchOwn_rootHR_variants [RdrSwitch GF Loc Val BCK Shape interpI]
    [IslandsIdxDead GF (LCode Loc BCK Shape) interpI]
    {V : List (Option (List Ty))}
    {n : Nat} {w : World} {S : Mem.St GF} {g : Option ℚ} {A : CAtom} {U : Share CAtom BCK Shape} {ℓ : Loc}
    {ss : List SStepG} {U' : Nat → Share CAtom BCK Shape} {dl lv : CAtom → Prop}
    (hS : ∀ k, SetAtG (shareIn ι (.variants T₀ τs V)) (shareIn ι (variantsCtorTy T₀ τs V k)) U ss (U' k))
    (hne : ∃ n υs, Variants.lookup V n = some υs)
    (hB : PathAts dl lv U ss) (hdl : ∀ m, dl m → dead w m = true) (hlv : ∀ a, lv a → dead w a = false)
    (hopen : ∀ a, lv a → a.atom ∉ w.hid)
    (hKR : KeyAfterRef ss) :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗
      ownO g (.life .show A U) ℓ ⊢
    upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ liftI (Mem.state S) ∗
      ∃ (k : Nat) (b' : Shape) (vs : List Val) (v : Val),
        ⌜ReadsPLG S ℓ U ss v ∧ Mem.IsCon (GF := GF) (Loc := Loc) v b' k vs ∧
          TagAt w (shareIn ι (.variants T₀ τs V)) b' k⌝ ∧
        ownOR g (.life .show A (U' k)) ℓ) := by
  have hG := (hS 0).getAtG
  have hl : LiveP w U ss := hB.liveP hdl hlv
  have hh : (shareIn ι (.variants T₀ τs V)).hollow (dead w) = false := by rw [shareIn_variants]; rfl
  have hU := LiveP.hollow hl hG hh
  iintro ⟨HR, #Hw, HS, HO⟩
  imod (matchOwn_split (GF := GF) (g := g) (A := A) (ℓ := ℓ) hU) $$ [HO] with
    (⟨%s, %X, %R, %Zs, %Ds, %⟨-, hR, hle⟩, #Hl, Ha, HX⟩ | ⟨%σ₀, %R, %Zs, %Ds, %⟨-, hdn, hR, hle⟩, #Hl, HX⟩)
  · isplitl []; iexact Hw; iexact HO
  · iapply (matchOwn_rootAS_variants (Val := Val) (n := n) (S := S) (g := g) (hS := hS) (hne := hne) (hB := hB)
      (hdl := hdl) (hlv := hlv) (hKR := hKR) (hR := hR) (hle := hle))
    isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl [Ha]; iexact Ha
    isplitl []; iexact Hl; iexact HX
  · iapply (matchOwn_rootBR_variants (Val := Val) (n := n) (S := S) (g := g) hS hne hB hdl hlv hopen hR hle hKR hdn)
    isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Hl; iexact HX

/-- The middle of case 3 with no residual, for a non-empty set of variants. -/
theorem matchOwn_midR_variants [RdrSwitch GF Loc Val BCK Shape interpI]
    [IslandsIdxDead GF (LCode Loc BCK Shape) interpI]
    {V : List (Option (List Ty))}
    {n : Nat} {S : Mem.St GF} {g : Option ℚ} {A : CAtom} {U : Share CAtom BCK Shape} {ℓ : Loc}
    {ss : List SStepG} {dl lv : CAtom → Prop}
    (hG : GetAtG (shareIn ι (.variants T₀ τs V)) U ss)
    (hne : ∃ n υs, Variants.lookup V n = some υs) (hB : PathAts dl lv U ss) (hKR : KeyAfterRef ss) :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ DeadAll (GF := GF) (Loc := Loc) dl ∗
      OpenableAll (GF := GF) (Loc := Loc) lv ∗ liftI (Mem.state S) ∗ ownO g (.life .show A U) ℓ ⊢
    upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ liftI (Mem.state S) ∗
      ∃ (k : Nat) (υs : List Ty) (vs : List Val) (v : Val), ⌜Variants.lookup V k = some υs ∧ ReadsPLG S ℓ U ss v ∧
        Mem.IsCon (GF := GF) (Loc := Loc) v (.adt T₀ (τs.map ι.shapeOf)) k vs⌝ ∧
        ∃ U', ⌜SetAtG (shareIn ι (.variants T₀ τs V)) (shareIn ι (.cons T₀ k τs υs)) U ss U'⌝ ∧
          ownOR g (.life .show A U') ℓ) := by
  let Uf : Nat → Share CAtom BCK Shape := fun k => Classical.choose (hG.setAtG (shareIn ι (variantsCtorTy T₀ τs V k)))
  have hS : ∀ k, SetAtG (shareIn ι (.variants T₀ τs V)) (shareIn ι (variantsCtorTy T₀ τs V k)) U ss (Uf k) :=
    fun k => Classical.choose_spec (hG.setAtG (shareIn ι (variantsCtorTy T₀ τs V k)))
  unfold DeadAll OpenableAll
  iintro ⟨HR, #Hd, #Hl, HS, HO⟩
  ihave ⟨%w, %⟨hdl, hlv⟩, #Hw⟩ := (facts_at_open (GF := GF) (Loc := Loc) (dl := dl) (lv := lv)) $$ [Hd Hl]
  · isplitl []; iexact Hd; iexact Hl
  imod (matchOwn_rootHR_variants (Val := Val) (n := n) (S := S) (g := g) hS hne hB hdl
      (fun a h => (hlv a h).1) (fun a h => (hlv a h).2) hKR)
    $$ [HR HS HO] with ⟨HR, HS, %k, %b', %vs, %v, %⟨hr, hc, ht⟩, HO⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; iexact HO
  obtain ⟨rfl, υs, hlu⟩ := tagAt_variants (T₀ := T₀) (τs := τs) (ι := ι) hne ht
  have heq : variantsCtorTy T₀ τs V k = .cons T₀ k τs υs := by simp [variantsCtorTy, hlu]
  have hSk : SetAtG (shareIn ι (.variants T₀ τs V)) (shareIn ι (.cons T₀ k τs υs)) U ss (Uf k) := heq ▸ hS k
  imodintro
  isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
  iexists k, υs, vs, v
  isplit
  · ipureintro; exact ⟨hlu, hr, hc⟩
  · iexists Uf k
    isplit
    · ipureintro; exact hSk
    · iexact HO

end MidPay

end BorrowCheck.BL.ResCore
