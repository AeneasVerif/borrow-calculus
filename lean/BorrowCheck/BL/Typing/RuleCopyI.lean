module

public import BorrowCheck.BL.Typing.RuleEnvI
public import BorrowCheck.BL.Typing.HeapPL
public import BorrowCheck.BL.Typing.HeapPLSub
public import BorrowCheck.BL.Typing.CopyZI
public import BorrowCheck.BL.Typing.InvFormed
public import BorrowCheck.BL.Typing.ClockCsqI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: the environment-level reading at the capability `immut`, and the copy operand. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS stateInterp curEnv pointsTo)
open Iris Iris.BI

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]
  [IslandsIdx GF CI interpI] [IslandsIdxW GF CI interpI] [IslandsIdxHead GF CI interpI] [IslandsFin GF CI interpI]

/-- What is read at `ℓ'`, in a state whose environment is `E`, is PL's value of the place `p` there. -/
def ReadsAt (D : DeclCtx) (S : PL.State) (E : PL.Env) (p : Place) (ℓ' : PLoc) : Prop :=
  ∀ v, PL.Logic.StateReadC S ℓ'.path ℓ'.kind.tags v → S.env = E → PL.Place D S p v ℓ'.path

/-- The place `p` of the environment at the capability `immut`: it is seen at its type, in a read that gives
    the environment and the reader's token back. -/
theorem env_seenI (O : PlaceOracle GF D) {Γ : LftCtx} {Ω : Env} {p : Place} {τ : Ty} {π : Path}
    (hp : O.ok Γ Ω p .immut τ π) (hok : EnvOk D Γ Ω) {E : PL.Env}
    (hn : ∀ x τ, (x, τ) ∈ Ω.bindings → (E.lookup x).isSome) {ι : Interp CAtom}
    (hbs : EnvSolid ι Ω) {F : Iface} {J : tProp GF CI} (S : PL.State) :
    stateInterp D S ∗ ClG ι F Γ iprop(envOwnI GF D (envLoc E) ι Ω ∗ J) ⊢ |==> (stateInterp D S ∗
      ∃ Bk : tProp GF CI, ClGo ι F Γ iprop((∃ z : {ℓ' : PLoc // ReadsAt D S E p ℓ'},
        RawI.seenI Bk (shareIn ι τ) z.1) ∗ (Bk -∗ iprop(RdI ∗ envOwnI GF D (envLoc E) ι Ω)) ∗ J)) := by
  obtain ⟨x, P, i, τx, Pi, e₁, e₂, hx, hl, htp, hsem⟩ := O.sound hp hok.2
  subst e₁ e₂
  have hb := binding_of_pos hx hl
  obtain ⟨b, hbx⟩ := Option.isSome_iff_exists.1 (hn x τx (List.mem_of_getElem? hb))
  have hv : PathElem.deref ∈ Pi → τx.ValidLifetimes Γ ∧ BoxSolid ι τx := fun _ =>
    ⟨hok.1 x τx (List.mem_of_getElem? hb), hbs x τx (List.mem_of_getElem? hb)⟩
  obtain ⟨l⟩ := Ω
  obtain ⟨hi, hgi⟩ := List.getElem?_eq_some_iff.1 hb
  have hset : l.set i (x, τx) = l := by rw [← hgi, List.set_getElem_self]
  have hacc := BigSepL.bigSepL_insert_acc (PROP := tProp GF CI)
    (Φ := fun _ q => RawI.ownI (GF := GF) (shareIn ι q.2) (envLoc E q.1)) hb
  have he : ([∗list] k ↦ z ∈ l.set i (x, τx), RawI.ownI (GF := GF) (shareIn ι z.2) (envLoc E z.1)) =
      envOwnI GF D (envLoc E) ι ⟨l⟩ := by rw [hset]; rfl
  have hpl := (hsem).rdS ι F (envLoc E x) iprop(RdI ∗ RawI.ownI (GF := GF) (shareIn ι τx) (envLoc E x))
    iprop((∀ y : String × Ty, RawI.ownI (GF := GF) (shareIn ι y.2) (envLoc E y.1) -∗
      [∗list] k ↦ z ∈ l.set i y, RawI.ownI (GF := GF) (shareIn ι z.2) (envLoc E z.1)) ∗ J) S hv
  have h1 : ClG (interpR := interpI) ι F Γ iprop(envOwnI GF D (envLoc E) ι ⟨l⟩ ∗ J) ⊢ ClGo ι F Γ
      iprop(RdI ∗ ((RawI.ownI (GF := GF) (shareIn ι τx) (envLoc E x) ∗ (∀ y : String × Ty,
        RawI.ownI (GF := GF) (shareIn ι y.2) (envLoc E y.1) -∗
        [∗list] k ↦ z ∈ l.set i y, RawI.ownI (GF := GF) (shareIn ι z.2) (envLoc E z.1))) ∗ J)) :=
    clGo_mono (sep_mono_right (sep_mono_left hacc))
  iintro ⟨HS, HCl⟩
  ihave HCl := h1 $$ HCl
  ihave HCl := clGo_mono (sep_assoc.2.trans ((sep_mono_left (sep_assoc.2.trans (sep_mono_left
    (seen_start (GF := GF) (Loc := PLoc) (σ := shareIn ι τx) (ℓ := envLoc E x))))).trans
      (sep_assoc.1.trans IslandsG.upd_frame_r))) $$ HCl
  imod clGo_run $$ HCl with HCl
  imod hpl $$ [HS HCl] with ⟨HS, HCl⟩
  · iframe
  have hk : iprop((∃ z : {ℓ' : PLoc // Leads D S (envLoc E x) P ℓ'},
      RawI.seenI iprop(RdI ∗ RawI.ownI (GF := GF) (shareIn ι τx) (envLoc E x)) (shareIn ι τ) z.1) ∗
      ((∀ y : String × Ty, RawI.ownI (GF := GF) (shareIn ι y.2) (envLoc E y.1) -∗
        [∗list] k ↦ z ∈ l.set i y, RawI.ownI (GF := GF) (shareIn ι z.2) (envLoc E z.1)) ∗ J)) ⊢
      iprop((∃ z : {ℓ' : PLoc // ReadsAt D S E ⟨x, P⟩ ℓ'},
        RawI.seenI iprop(RdI ∗ RawI.ownI (GF := GF) (shareIn ι τx) (envLoc E x)) (shareIn ι τ) z.1) ∗
        (iprop(RdI ∗ RawI.ownI (GF := GF) (shareIn ι τx) (envLoc E x)) -∗
          iprop(RdI ∗ envOwnI GF D (envLoc E) ι ⟨l⟩)) ∗ J) := by
    iintro ⟨⟨%z, Hz⟩, HB, HJ⟩
    iframe HJ
    isplitl [Hz]
    · iexists ⟨z.1, fun v hr hE => by
        obtain ⟨v₀, hr₀, hpe⟩ := z.2 v hr
        have hp0 : (envLoc E x).path = ⟨b, []⟩ := by rw [envLoc_eq hbx]
        rw [hp0] at hr₀ hpe
        exact .base rfl (hE ▸ hbx) hr₀.read hpe⟩
      iexact Hz
    · iintro ⟨HR, Hr⟩
      iframe HR
      rw [← he]
      iapply HB $$ %(x, τx) Hr
  imodintro
  iframe HS
  iexists iprop(RdI ∗ RawI.ownI (GF := GF) (shareIn ι τx) (envLoc E x))
  iapply (clGo_mono hk)
  iexact HCl

/-- `env_seenI` without PL's state, at any location map. -/
theorem env_seenG (O : PlaceOracle GF D) {Γ : LftCtx} {Ω : Env} {p : Place} {τ : Ty} {π : Path}
    (hp : O.ok Γ Ω p .immut τ π) (hok : EnvOk D Γ Ω) (η : String → PLoc) {ι : Interp CAtom}
    (hbs : EnvSolid ι Ω) {F : Iface} {J : tProp GF CI} :
    ClG ι F Γ iprop(envOwnI GF D η ι Ω ∗ J) ⊢ |==> ∃ Bk : tProp GF CI, ClGo ι F Γ
      iprop((∃ ℓ' : PLoc, RawI.seenI Bk (shareIn ι τ) ℓ') ∗ (Bk -∗ iprop(RdI ∗ envOwnI GF D η ι Ω)) ∗ J) := by
  obtain ⟨x, P, i, τx, Pi, e₁, e₂, hx, hl, htp, hsem⟩ := O.sound hp hok.2
  subst e₁ e₂
  have hb := binding_of_pos hx hl
  have hv : PathElem.deref ∈ Pi → τx.ValidLifetimes Γ ∧ BoxSolid ι τx := fun _ =>
    ⟨hok.1 x τx (List.mem_of_getElem? hb), hbs x τx (List.mem_of_getElem? hb)⟩
  obtain ⟨l⟩ := Ω
  obtain ⟨hi, hgi⟩ := List.getElem?_eq_some_iff.1 hb
  have hset : l.set i (x, τx) = l := by rw [← hgi, List.set_getElem_self]
  have hacc := BigSepL.bigSepL_insert_acc (PROP := tProp GF CI)
    (Φ := fun _ q => RawI.ownI (GF := GF) (shareIn ι q.2) (η q.1)) hb
  have he : ([∗list] k ↦ z ∈ l.set i (x, τx), RawI.ownI (GF := GF) (shareIn ι z.2) (η z.1)) =
      envOwnI GF D η ι ⟨l⟩ := by rw [hset]; rfl
  have hpl := (hsem).rdG ι F (η x) iprop(RdI ∗ RawI.ownI (GF := GF) (shareIn ι τx) (η x))
    iprop((∀ y : String × Ty, RawI.ownI (GF := GF) (shareIn ι y.2) (η y.1) -∗
      [∗list] k ↦ z ∈ l.set i y, RawI.ownI (GF := GF) (shareIn ι z.2) (η z.1)) ∗ J) hv
  have h1 : ClG (interpR := interpI) ι F Γ iprop(envOwnI GF D η ι ⟨l⟩ ∗ J) ⊢ ClGo ι F Γ
      iprop(RdI ∗ ((RawI.ownI (GF := GF) (shareIn ι τx) (η x) ∗ (∀ y : String × Ty,
        RawI.ownI (GF := GF) (shareIn ι y.2) (η y.1) -∗
        [∗list] k ↦ z ∈ l.set i y, RawI.ownI (GF := GF) (shareIn ι z.2) (η z.1))) ∗ J)) :=
    clGo_mono (sep_mono_right (sep_mono_left hacc))
  iintro HCl
  ihave HCl := h1 $$ HCl
  ihave HCl := clGo_mono (sep_assoc.2.trans ((sep_mono_left (sep_assoc.2.trans (sep_mono_left
    (seen_start (GF := GF) (Loc := PLoc) (σ := shareIn ι τx) (ℓ := η x))))).trans
      (sep_assoc.1.trans IslandsG.upd_frame_r))) $$ HCl
  imod clGo_run $$ HCl with HCl
  imod hpl $$ HCl with HCl
  have hk : iprop((∃ ℓ' : PLoc, RawI.seenI iprop(RdI ∗ RawI.ownI (GF := GF) (shareIn ι τx) (η x)) (shareIn ι τ) ℓ') ∗
      ((∀ y : String × Ty, RawI.ownI (GF := GF) (shareIn ι y.2) (η y.1) -∗
        [∗list] k ↦ z ∈ l.set i y, RawI.ownI (GF := GF) (shareIn ι z.2) (η z.1)) ∗ J)) ⊢
      iprop((∃ ℓ' : PLoc, RawI.seenI iprop(RdI ∗ RawI.ownI (GF := GF) (shareIn ι τx) (η x)) (shareIn ι τ) ℓ') ∗
        (iprop(RdI ∗ RawI.ownI (GF := GF) (shareIn ι τx) (η x)) -∗ iprop(RdI ∗ envOwnI GF D η ι ⟨l⟩)) ∗ J) := by
    iintro ⟨Hz, HB, HJ⟩
    iframe HJ Hz
    iintro ⟨HR, Hr⟩
    iframe HR
    rw [← he]
    iapply HB $$ %(x, τx) Hr
  imodintro
  iexists iprop(RdI ∗ RawI.ownI (GF := GF) (shareIn ι τx) (η x))
  iapply (clGo_mono hk)
  iexact HCl

/-- Op-Copy at BC's premises: the copy's share is `Dup` and below the place's (`copy_sound_wf`), its copy routes
    alive on the clock; the read goes through `seen_val`. -/
theorem opI_copy (O : PlaceOracle GF D) (hE : ClExists GF CI interpI)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {op : Operand} {τ τ' : Ty} {p : Place} {π : Path}
    (h₁ : op = .copy p) (hp : O.ok Γ Ω p .immut τ π) (hc : Copy D Δ τ τ') :
    SemOpI GF D Δ Γ Ω op τ' Ω := by
  subst h₁
  intro E σ ι F J hA hok hn S
  have hD : D.WellFormed := PLDecls.wf
  have hf := Inv.placeProj_formed hok.2.1 (O.toBC hp)
  have hcs : (shareIn ι τ').Dup :=
    Sound.dup_of_copyable (A := CAtom) hD (copyable_of_copy hc) (Inv.copy_formed hc hf) hA.copy
  have hlv := clG_copyLive (GF := GF) (Loc := PLoc) (interpR := interpI) (P := iprop(envOwnI GF D (envLoc E) ι Ω ∗ J))
    hD hA hc (Inv.envAll_placeProj hok.1 (O.toBC hp)) hf
  iintro ⟨HS, Hc, HCl⟩
  ihave HCl := (hlv.trans (clG_mono (show iprop(copyLiveN (GF := GF) (Loc := PLoc) (shareIn ι τ') ∗
    (envOwnI GF D (envLoc E) ι Ω ∗ J)) ⊢@{tProp GF CI} iprop(envOwnI GF D (envLoc E) ι Ω ∗
      (copyLiveN (GF := GF) (Loc := PLoc) (shareIn ι τ') ∗ J)) from sep_left_comm.1))) $$ HCl
  imod (env_seenI O hp hok.ok hn (envSolid_of_agree hA Ω) S) $$ [HS HCl] with ⟨HS, %Bk, HCl⟩
  · iframe
  imod clGo_updInE hE (X := (z : {ℓ' : PLoc // ReadsAt D S E p ℓ'}) ×
      {v : PL.Value // PL.Logic.StateReadC S z.1.path z.1.kind.tags v}) (Q := fun x => iprop(Timed.liftI (stateInterp D S) ∗
      RdI ∗ RawI.ownVI (GF := GF) (shareIn ι τ') x.2.1 ∗ envOwnI GF D (envLoc E) ι Ω ∗ J)) ?_ $$ HS HCl with ⟨%x, HCl⟩
  · iintro ⟨HS, ⟨%z, Hz⟩, HB, HL, HJ⟩
    imod (seen_val (GF := GF) (Loc := PLoc) (σ := shareIn ι τ) (σc := shareIn ι τ') (Bk := Bk) (ℓ := z.1)
      (S := S) hcs) $$ [HS Hz HL] with ⟨%v, %hr, HS, HV, Hz⟩
    · iframe HS HL Hz
      iapply (ResCore.lerF_allR (GF := GF) (σ := shareIn ι τ) (τ := shareIn ι τ') (x := z.1) (copy_leR hD hA.copy hc hf))
      iempintro
    imod seen_end (GF := GF) (Loc := PLoc) (Bk := Bk) (σ := shareIn ι τ) (ℓ := z.1) $$ Hz with Hbk
    ihave ⟨HR, Henv⟩ := HB $$ Hbk
    imodintro
    iexists ⟨z, v, hr⟩
    iframe
  icases clGo_embed.1 $$ HCl with ⟨HS, HCl⟩
  icases +keep PL.Logic.curEnv_agree (D := D) $$ HS Hc with %hEnv
  imodintro
  iexists x.2.1
  isplitr
  · ipureintro; exact .copy (by simp [Operand.subst]) (x.1.2 _ x.2.2 hEnv)
  iframe HS Hc
  iapply clG_open.2
  iexact HCl

end BorrowCheck.BL.RulesI
