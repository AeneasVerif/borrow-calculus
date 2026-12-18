module

public import BorrowCheck.BL.Sem.LdWalkNLoc
public import BorrowCheck.BL.Sem.LdTyCLSLoc
public import BorrowCheck.BL.Sem.LdFreshEnvLoc
public import BorrowCheck.BL.Sem.LdFreshFactsAtLoc
public import BorrowCheck.BL.Sem.SeatLoc

@[expose] public noncomputable section

/-! L4, located: at BC's place, at the level of an environment, the root's unfolding read off its `SatF`, walked by
    the segmented walk (`walkTyCLS`) and landed at the type BC writes (`ResN.lands`). No hypothesis on the root's
    witness nor on the place type. -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open ResCore
open BorrowCheck.BC FromBC
open Islands2 (Codes)

variable [Adts]

variable {GF : BundledGFunctors} {Loc Val : Type} [LocGeom Loc] [Mem GF Loc Val BC.Shape]
  [DecidableEq Loc]
  [IslandsTok GF (LCode Loc BCK BC.Shape)] [IslandsIdxTok0 GF (LCode Loc BCK BC.Shape)] [IslandsExTok GF] [LeafI GF BCK]
  [IslandsG GF (LCode Loc BCK BC.Shape) interpI] [IslandsO GF (LCode Loc BCK BC.Shape) interpI]
  [IslandsFin GF (LCode Loc BCK BC.Shape) interpI]
  [IslandsIdxTok GF (LCode Loc BCK BC.Shape) interpI] [IslandsIdx GF (LCode Loc BCK BC.Shape) interpI]
  [IslandsIdxW GF (LCode Loc BCK BC.Shape) interpI] [RdrSwitch GF Loc Val BCK BC.Shape interpI]
  [IslandsIdxA GF (LCode Loc BCK BC.Shape) interpI] [IslandsIdxUA GF (LCode Loc BCK BC.Shape) interpI]
  [IslandsIdxLA GF (LCode Loc BCK BC.Shape) interpI]
  [IslandsOpenTriv GF (LCode Loc BCK BC.Shape) interpI]

local notation "T" => tProp GF (LCode Loc BCK BC.Shape)

include Val in
theorem ownI_of_res {w : World} {σ R τ : Share CAtom BCK BC.Shape} {ℓ : Loc} {Zs : SLog Loc BCK BC.Shape}
    {Ds : List Atom} (hR : ResCore.Res (finOf Zs) (· ∈ Ds) (σ, ℓ) R) (h : w ⊩ R ≤ₕ τ) :
    now (· = w) ∗ evLog Zs Ds ∗ rawI σ ℓ ⊢@{T} ownI τ ℓ := by
  unfold ownI SatF
  iintro ⟨#Hw, #HE, HP⟩
  iexists σ
  isplitr [HP]
  · iexists (R, ℓ), Zs, Ds
    isplit
    · ipureintro; exact (RdrSwitch.hU (GF := GF) (Val := Val) _ _ _ _).2 ⟨rfl, hR⟩
    · isplitl []; iexact HE
      iapply ((now_mono fun w' (e : w' = w) v hv =>
        (⟨rfl, leHf_mono h (e ▸ hv)⟩ : Codes.le (W := World) v ((R, ℓ) : LCode Loc BCK BC.Shape) (τ, ℓ))).trans
          fact_of_now); iexact Hw
  · iexact HP

include Val in
/-- (1) AT BC'S PLACE, at the level of an environment: no hypothesis on the root's witness nor on the place type. -/
theorem env_walk_at_placeL {ι : Interp CAtom} {D : DeclCtx}
    {Γ : LftCtx} {w : World}
    (hM : Models ι.lft Γ w) (hlv : ∀ a, LftLiveOpt Γ a → Worlds.dead w (ι.lft a) = false)
    (hopen : ∀ a, LftLiveOpt Γ a → (ι.lft a).atom ∉ w.hid)
    {Ω Ω' : Env} {p : Place} {τ : Ty} {π : Path} {α : Lifetime} (hα : Worlds.dead w (ι.lft (some α)) = false)
    (hp : Env.PlaceProj Γ Ω p .noDerefShr τ π) (hw : Env.Write Ω π (.shrLoan (some (LftVar.free α)) τ) Ω')
    (hf : Env.Formed D Ω) (hv : Env.ValidLifetimes Γ Ω) (hs : (shareIn ι τ).silent (fun _ => true) = false)
    (η : String → Loc) {St : Mem.St GF} :
    now (· = w) ∗ (∃ n : Nat, IslandsIdxTok.RdI (interp := interpI) n) ∗ liftI (Mem.state St) ∗ envOwnL η ι Ω ⊢@{T}
      upd iprop(∃ ℓb : Loc, ⌜MLeads St (η p.var) (wpath p.projs) ℓb⌝ ∧
        ((∃ n : Nat, IslandsIdxTok.RdI (interp := interpI) n) ∗ liftI (Mem.state St) ∗ envOwnL η ι Ω' ∗
          shrI (shareIn ι τ) (ι.lft (some α)).atom ℓb)) := by
  have : ∀ (Z : SLog Loc BCK BC.Shape) (D : List Atom), Persistent (evLog (GF := GF) Z D : T) := fun _ _ => by
    unfold evLog evFin; infer_instance
  obtain ⟨hpv, hπ, hx, hl, htp⟩ := id hp
  rename_i x P i τx Pi
  subst hpv
  have hvx := hv x τx (List.mem_of_getElem? (env_binding hx hl))
  obtain ⟨τx', ix, hΩ', c⟩ := tyCLS_of_envPlace (ok := fun a => a.atom ∉ w.hid) hM hlv hopen hp hw hf hx hl hvx
  have ha : (ι.lft (some α)).atom ∉ w.dead := fun h => by rw [← World.dead_iff, hα] at h; cases h
  have hW := walkTyCLS (GF := GF) (Val := Val) (St := St) ha hs (c false)
  iintro ⟨#Hn, ⟨%n, HR⟩, HSt, HE⟩
  icases (envOwnL_acc (GF := GF) (Loc := Loc) (η := η) (ι := ι) hx hl) $$ HE with ⟨HO, HB⟩
  ihave ⟨%σ, HS, HP⟩ := (show ownI (shareIn ι τx) (η x) ⊢@{T} ∃ σ, SatF ((σ, η x) : LCode Loc BCK BC.Shape)
    (shareIn ι τx, η x) ∗ rawI σ (η x) from .rfl) $$ HO
  ihave ⟨%Rc, %Zs, %Ds, %hu, #HE0, #Hle⟩ := (show SatF ((σ, η x) : LCode Loc BCK BC.Shape) (shareIn ι τx, η x) ⊢@{T}
    ∃ (R : LCode Loc BCK BC.Shape) (Zs : SLog Loc BCK BC.Shape) (Ds : List Atom),
      ⌜Codes.unf (W := World) (finOf Zs) (· ∈ Ds) ((σ, η x) : LCode Loc BCK BC.Shape) R⌝ ∧
        (evLog Zs Ds ∗ leF R (shareIn ι τx, η x)) from .rfl) $$ HS
  obtain ⟨R, ℓR⟩ := Rc
  obtain ⟨eR, hR⟩ := (RdrSwitch.hU (GF := GF) (Val := Val) _ _ _ _).1 hu
  simp only at eR
  subst eR
  ihave %hle := (leF_atw (GF := GF) (Loc := Loc) (w := w) (c := ((R, η x) : LCode Loc BCK BC.Shape))
    (c' := (shareIn ι τx, η x))) $$ [Hn Hle]
  · isplitl []; iexact Hn; iexact Hle
  ihave %hdd := evLog_deads_at (GF := GF) (Loc := Loc) (K := BCK) (B := BC.Shape) (w := w) $$ [Hn HE0]
  · isplitl []; iexact Hn; iexact HE0
  imod (ResCore.evLog_fun (GF := GF) (interp := interpI) (C := LCode Loc BCK BC.Shape)) $$ HE0 with #Hf
  ihave %hfun := (now_elim (ι := Islands2.End (LCode Loc BCK BC.Shape)) (PROP := IProp GF) fun _ h => h) $$ Hf
  ihave HW := (IslandsIdxTok.rdI_wr (GF := GF) (C := LCode Loc BCK BC.Shape) (interp := interpI) n) $$ HR
  imod (hW σ (η x) R Zs Ds none [] trivial hfun hR hdd (leHf_leF hle.2) (solidLe_of_leHf hle.2) (fun h => by cases h))
    $$ [HW HSt HP] with ⟨%Zs', %Ds', %σ', %R', %ρb, %ℓb, %⟨-, -, -, -, -, hR', hN, hkt, hld, -, -⟩, #HE', ⟨⟨%n', HW⟩, HSt⟩, HP, HZ⟩
  · isplitl []; iexact Hn; isplitl []; iexact HE0; isplitl [HW HSt]
    · isplitl [HW]; iexists n; iexact HW; iexact HSt
    iapply (show rawI σ (η x) ⊢@{T} PosR none σ (η x) from .rfl); iexact HP
  obtain ⟨σ'', hl', hland⟩ := hN.lands (leHf_leF hle.2)
  have hRτ : w ⊩ R' ≤ₕ shareIn ι τx' := leHf_trans (hl' w) (hland w le_rfl hle.2)
  ihave HP := (show PosR none σ' (η x) ⊢@{T} rawI σ' (η x) from .rfl) $$ HP
  ihave HO := (ownI_of_res (GF := GF) (Val := Val) hR' hRτ) $$ [HP]
  · isplitl []; iexact Hn; isplitl []; iexact HE'; iexact HP
  ihave HS := (shrI_of_leF (GF := GF) (Loc := Loc) (a := (ι.lft (some α)).atom) (ℓ := ℓb) hkt) $$ [HZ]
  · isplitl []; iexact Hn; iexact HZ
  ihave HR := (IslandsIdxTok.wr_rdI (GF := GF) (C := LCode Loc BCK BC.Shape) (interp := interpI) n') $$ HW
  imodintro
  iexists ℓb
  isplit; ipureintro; exact hld
  isplitl [HR]; iexists n'; iexact HR
  iframe HSt HS
  rw [hΩ']
  iapply HB; iexact HO

include Val in
/-- `env_walk_at_placeL` on the plain read token. -/
theorem env_walkS
    {ι : Interp CAtom} {D : DeclCtx} {Γ : LftCtx} {w : World}
    (hM : Models ι.lft Γ w) (hlv : ∀ a, LftLiveOpt Γ a → Worlds.dead w (ι.lft a) = false)
    (hopen : ∀ a, LftLiveOpt Γ a → (ι.lft a).atom ∉ w.hid)
    {Ω Ω' : Env} {p : Place} {τ : Ty} {π : Path} {α : Lifetime} (hα : Worlds.dead w (ι.lft (some α)) = false)
    (hp : Env.PlaceProj Γ Ω p .noDerefShr τ π) (hw : Env.Write Ω π (.shrLoan (some (LftVar.free α)) τ) Ω')
    (hf : Env.Formed D Ω) (hv : Env.ValidLifetimes Γ Ω) (hs : (shareIn ι τ).silent (fun _ => true) = false)
    (η : String → Loc) {St : Mem.St GF} :
    now (· = w) ∗ RdI ∗ liftI (Mem.state St) ∗ envOwnL η ι Ω ⊢@{T}
      upd iprop(∃ ℓb : Loc, ⌜MLeads St (η p.var) (wpath p.projs) ℓb⌝ ∧
        (RdI ∗ liftI (Mem.state St) ∗ envOwnL η ι Ω' ∗ shrI (shareIn ι τ) (ι.lft (some α)).atom ℓb)) := by
  have hRd := rdI_switch (GF := GF) (Loc := Loc) (K := BCK) (B := BC.Shape) (Val := Val) (interp := interpI)
  refine (sep_mono_right (sep_mono_left hRd.1)).trans ((env_walk_at_placeL (Val := Val) hM hlv hopen hα hp hw hf hv
    hs η (St := St)).trans (IslandsG.upd_mono ?_))
  exact exists_mono fun _ => and_mono_right (sep_mono_left hRd.2)

include Val in
/-- `env_walkS` on the sealed state at `w`. -/
theorem cl_walkS
    {ι : Interp CAtom} {D : DeclCtx} {Γ : LftCtx} {w : World}
    (hM : Models ι.lft Γ w) (hlv : ∀ a, LftLiveOpt Γ a → Worlds.dead w (ι.lft a) = false)
    (hopen : ∀ a, LftLiveOpt Γ a → (ι.lft a).atom ∉ w.hid)
    {Ω Ω' : Env} {p : Place} {τ : Ty} {π : Path} {α : Lifetime} (hα : Worlds.dead w (ι.lft (some α)) = false)
    (hp : Env.PlaceProj Γ Ω p .noDerefShr τ π) (hw : Env.Write Ω π (.shrLoan (some (LftVar.free α)) τ) Ω')
    (hf : Env.Formed D Ω) (hv : Env.ValidLifetimes Γ Ω) (hs : (shareIn ι τ).silent (fun _ => true) = false)
    (η : String → Loc) {St : Mem.St GF} {J : T} :
    Cl (interp := interpI) w iprop(RdI ∗ envOwnL η ι Ω ∗ J) ∗ Mem.state St ⊢
      |==> ∃ ℓb : Loc, ⌜MLeads St (η p.var) (wpath p.projs) ℓb⌝ ∗ Mem.state St ∗
        Cl (interp := interpI) w iprop(RdI ∗ envOwnL η ι Ω' ∗ shrI (shareIn ι τ) (ι.lft (some α)).atom ℓb ∗ J) := by
  have h1 : iprop(liftI (Mem.state St) ∗ now (· = w) ∗ RdI ∗ envOwnL η ι Ω ∗ J) ⊢@{T}
      upd iprop(∃ ℓb : Loc, ∃ _ : MLeads St (η p.var) (wpath p.projs) ℓb,
        liftI (Mem.state St) ∗ (RdI ∗ envOwnL η ι Ω' ∗ shrI (shareIn ι τ) (ι.lft (some α)).atom ℓb ∗ J)) := by
    have hW := env_walkS (Val := Val) hM hlv hopen hα hp hw hf hv hs η (St := St)
    refine (show _ ⊢@{T} iprop((now (· = w) ∗ RdI ∗ liftI (Mem.state St) ∗ envOwnL η ι Ω) ∗ J) by
      iintro ⟨HS, Hn, HR, HO, HJ⟩; iframe).trans ((sep_mono_left hW).trans
        (IslandsG.upd_frame_r.trans (IslandsG.upd_mono ?_)))
    iintro ⟨⟨%ℓb, %hm, HR, HS, HO, Hs⟩, HJ⟩
    iexists ℓb
    iexists hm
    iframe
  iintro ⟨Hc, HS⟩
  ihave Hc := IslandsG.get (interp := interpI) $$ Hc
  ihave Hc := (IslandsG.cl_embed (interp := interpI) (R := Mem.state St)).mpr $$ [HS Hc]
  · iframe
  ihave Hc := IslandsG.cl_mono (interp := interpI) h1 $$ Hc
  imod IslandsG.run $$ Hc with Hc
  ihave ⟨%ℓb, Hc⟩ := cl_exists $$ Hc
  ihave ⟨%hm, Hc⟩ := cl_exists $$ Hc
  icases (IslandsG.cl_embed (interp := interpI)).mp $$ Hc with ⟨HS, Hc⟩
  imodintro
  iexists ℓb
  iframe
  ipureintro
  exact hm

end BorrowCheck.BL.RawI
