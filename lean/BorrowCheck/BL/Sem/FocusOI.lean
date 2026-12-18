module

public import BorrowCheck.BL.Sem.FocusI
public import BorrowCheck.BL.Sem.CodeLocEv
public import BorrowCheck.BL.Sem.TypedI
public import BorrowCheck.BL.Sem.DnfSeatLoc
public import BorrowCheck.BL.Sem.HoleQLoc

@[expose] public noncomputable section

/-! L4: the focus of a place under the optional guard of an island (`ownO g`): a field, a constructor field or a box
    pointee is focused without guard, the parent rebuilt as a cell under `g`; a dead loan is transparent. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)]
  [IslandsExTok GF] [IslandsTokBind GF (LCode Loc K B)] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]
  [IslandsEx GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

variable {σ τ υ : Share CAtom K B} {ℓ : Loc} {b : B} {a : CAtom} {g : Option ℚ}

theorem ownO_pull_loan : †a.atom ∗ ownO g (.life .none a τ) ℓ ⊢@{T} ownO g τ ℓ :=
  (sep_mono_left (leF_loan_dead (GF := GF) (τ := τ) (ℓ := ℓ))).trans ownO_sub

theorem ownO_into_loan : †a.atom ∗ ownO g τ ℓ ⊢@{T} ownO g (.life .none a τ) ℓ := by
  unfold ownO
  iintro ⟨#Hd, %σ, Hσ, HR⟩
  iexists σ
  isplitl [Hσ]
  · iapply (satF_mono (GF := GF) (c := (σ, ℓ)) (p := (τ, ℓ)) (q := (.life .none a τ, ℓ))); isplitl [Hσ]
    · iexact Hσ
    iapply (leF_into_loan (GF := GF) (a := a) (σ := τ) (P := τ) (ℓ := ℓ)); isplitl []; iexact Hd
    iapply (leF_refl (GF := GF) (c := ((τ, ℓ) : LCode Loc K B))); iempintro
  · iexact HR

theorem focus_tuple_core {τs : List (Share CAtom K B)} {i : Nat} (hi : i < τs.length) (hp : ∀ x υ, σ ≠ .pin x υ) :
    iprop(SatF (σ, ℓ) (.tuple τs, ℓ) ∗ dnfN σ ∗ rawI σ ℓ) ⊢@{T} iprop(liftI (Mem.node ℓ τs.length) ∗
      (ownI τs[i] (Mem.field GF ℓ i) ∗
      ∀ υ, liftI (Mem.node ℓ τs.length) -∗ ownI υ (Mem.field GF ℓ i) -∗ ownO g (.tuple (τs.set i υ)) ℓ)) := by
  iintro ⟨HS, #HD, HR⟩
  by_cases hv : σ.Void
  · iexfalso; iapply (rawI_void (GF := GF) (ℓ := ℓ) hv); iexact HR
  ihave #HW := dnfN_whnfN_np (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := σ) hp hv $$ HD
  ihave ⟨%r, %Zs, %Ds, %hu, #HDs, HE, #Hle, #Hr⟩ := satF_whnf_dnf (GF := GF) (σ := σ) (ℓ := ℓ) hp $$ [HS]
  · isplitl [HS]; iexact HS; isplitl []; iexact HD; iexact HW
  ihave %hd := deaths_dnf (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := σ) (Ds := Ds) $$ [HDs]
  · isplitl []; iexact HDs; iexact HD
  obtain ⟨d, hD, hn⟩ := hd
  ihave %hc := leF_tuple_whnf (GF := GF) (σ := r) (τs := τs) (ℓ := ℓ) $$ [Hle Hr]
  · isplitl [] <;> iassumption
  rcases hc with hv' | ⟨ρs, rfl⟩
  · exact absurd (ResCore.ResLaws.void_dnf (R := ((r, ℓ) : LCode Loc K B)) hD hp hn hu hv') hv
  obtain ⟨σs, rfl⟩ := ResCore.ResLaws.tuple_dnf (R := ((Share.tuple ρs, ℓ) : LCode Loc K B)) hD hp hn hu rfl
  ihave %hl := leF_tuple_len (GF := GF) (σs := ρs) (τs := τs) (ℓ := ℓ) $$ Hle
  obtain ⟨_, e, hl', -⟩ := ResCore.ResLaws.inv_tuple hu
  simp only [Prod.mk.injEq, Share.tuple.injEq, and_true] at e
  subst e
  have hi' : i < σs.length := hl' ▸ hl ▸ hi
  have hs := rawsI_set (GF := GF) (f := Mem.field GF ℓ) (k := 0) hi'
  simp only [Nat.zero_add] at hs
  rw [rawI_tuple, ← hl', hl]
  icases HR with ⟨Hn, HXs⟩
  ihave ⟨HY, HB⟩ := hs $$ HXs
  have := fun t c f => IslandsG.fin_persistent (interp := interpI) (GF := GF) (C := LCode Loc K B) t c f
  have : Persistent (evLog (GF := GF) Zs Ds : T) := by unfold evLog evFin; infer_instance
  have : Affine (evLog (GF := GF) Zs Ds : T) := by unfold evLog; infer_instance
  icases HE with #HE
  isplitl [Hn]
  · iexact Hn
  isplitl [HY]
  · unfold ownI
    iexists σs[i]
    isplitl []
    · iapply (satF_tuple_get (GF := GF) (σs := σs) (ρs := ρs) (τs := τs) (ℓ := ℓ) hi' hi hu)
      isplitl []; iexact HE; iexact Hle
    · iexact HY
  · iintro %υ Hn HU
    ihave ⟨%σ', HF, HS⟩ := ownI_unfold (GF := GF) (τ := υ) (ℓ := Mem.field GF ℓ i) $$ HU
    iapply (ownO_cellS (GF := GF) (g := g) (σ := .tuple (σs.set i σ')) (τ := .tuple (τs.set i υ)) (ℓ := ℓ) (.tuple _))
    isplitl [HF]
    · iapply (satF_tuple_setU (GF := GF) (σs := σs) (ρs := ρs) (τs := τs) (ℓ := ℓ) (i := i) hu)
      isplitl []; iexact HE; isplitl []; iexact Hle; iexact HF
    iapply (rawI_tuple_intro (GF := GF) (σs := σs.set i σ') (ℓ := ℓ) ((List.length_set ..).trans (hl' ▸ hl)))
    isplitl [Hn]
    · iexact Hn
    · iapply HB; iexact HS

/-- A field of a place of a tuple type under `g`: the field unguarded, the tuple rebuilt as a cell under `g` by a way
    back with no busy end. -/
theorem focus_tuple_xQ [IslandsFin GF (LCode Loc K B) interpI] {τs : List (Share CAtom K B)} {i : Nat} (hi : i < τs.length) :
    ownO g (.tuple τs) ℓ ⊢@{T} upd iprop(liftI (Mem.node ℓ τs.length) ∗ ownI τs[i] (Mem.field GF ℓ i) ∗
      IslandsI.noBusyOnly iprop(∀ υ, liftI (Mem.node ℓ τs.length) -∗
        ownI υ (Mem.field GF ℓ i) -∗ ownO g (.tuple (τs.set i υ)) ℓ)) := by
  iintro HO
  ihave HO := ownO_ownI (GF := GF) (g := g) (τ := .tuple τs) (ℓ := ℓ) $$ HO
  imod own_dnfP (GF := GF) (τ := .tuple τs) (ℓ := ℓ) $$ HO with ⟨%σ, %hp, HR⟩
  imodintro
  iapply ((noBusy_split (noBusy_sep noBusy_affine (noBusy_sep noBusy_affine (rawI_noBusy σ ℓ)))
    ((focus_tuple_core (g := g) (σ := σ) (ℓ := ℓ) hi hp).trans sep_assoc.2)).trans sep_assoc.1)
  iexact HR

theorem focus_ptr_box_core (hk : Leaf.isRef (K := K) b = false) (hp : ∀ x υ, σ ≠ .pin x υ) :
    iprop(SatF (σ, ℓ) (.ptr b τ, ℓ) ∗ dnfN σ ∗ rawI σ ℓ) ⊢@{T} iprop(∃ ℓ',
    liftI (Mem.ptr ℓ b ℓ' τ.layout) ∗ boxTok b ℓ' ∗ ownI τ ℓ' ∗
    ∀ υ, ⌜υ.pinOf = Option.none ∧ υ.layout = τ.layout⌝ → liftI (Mem.ptr ℓ b ℓ' τ.layout) -∗ boxTok b ℓ' -∗
      ownI υ ℓ' -∗ ownO g (.ptr b υ) ℓ) := by
  iintro ⟨HS, #HD, HR⟩
  by_cases hv : σ.Void
  · iexfalso; iapply (rawI_void (GF := GF) (ℓ := ℓ) hv); iexact HR
  ihave #HW := dnfN_whnfN_np (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := σ) hp hv $$ HD
  ihave ⟨%r, %Zs, %Ds, %hu, #HDs, HE, #Hle, #Hr⟩ := satF_whnf_dnf (GF := GF) (σ := σ) (ℓ := ℓ) hp $$ [HS]
  · isplitl [HS]; iexact HS; isplitl []; iexact HD; iexact HW
  ihave %hd := deaths_dnf (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := σ) (Ds := Ds) $$ [HDs]
  · isplitl []; iexact HDs; iexact HD
  obtain ⟨d, hD, hn⟩ := hd
  ihave Hi := leF_ptr_whnf_box (GF := GF) (σ := r) (τ := τ) (b := b) (ℓ := ℓ) hk $$ []
  · isplitl [] <;> iassumption
  icases Hi with (HV | ⟨%σr, %e, Hf⟩)
  · iexfalso; icases HV with %hv'
    exact absurd (ResCore.ResLaws.void_dnf (R := ((r, ℓ) : LCode Loc K B)) hD hp hn hu hv') hv
  subst e
  obtain ⟨X, rfl⟩ := ResCore.ResLaws.ptr_dnf (R := ((Share.ptr b σr, ℓ) : LCode Loc K B)) hD hp hn hu rfl
  obtain ⟨hlX, hX⟩ := ResCore.ResLaws.ptr_pointee hu
  rw [rawI_ptr]
  icases HR with ⟨%ℓ', Hp, Htk, HR⟩
  ihave #Hf' := Hf $$ %ℓ'
  ihave %hl := leF_layout (GF := GF) (r := (σr, ℓ')) (q := (τ, ℓ')) $$ Hf'
  simp only at hl
  rw [hlX, hl]
  iexists ℓ'
  isplitl [Hp]
  · iexact Hp
  isplitl [Htk]
  · iexact Htk
  isplitl [HR HE]
  · rcases hX with rfl | ⟨y, X₀, ρ, rfl, rfl, hρ⟩
    · ihave HE := evLog_drop (GF := GF) (Zs := Zs) (Ds := Ds) $$ HE
      iapply (sub (GF := GF) (τ := σr)); isplitl []; iexact Hf'
      iapply (ownI_of_rawI (GF := GF) (σ := σr) (ℓ := ℓ')); iexact HR
    · ihave ⟨%hy, HR⟩ := (show rawI (GF := GF) (.pin y X₀) ℓ' ⊢@{T} iprop(⌜Mem.addr GF ℓ' = y⌝ ∧ rawI X₀ ℓ') by
        rw [rawI]) $$ HR
      unfold ownI
      iexists X₀
      isplitl [HE]
      · unfold SatF
        iexists ((ρ, ℓ') : LCode Loc K B), Zs, Ds
        isplit; ipureintro; exact hρ ℓ' hy
        isplitl [HE]; iexact HE
        iapply (leF_trans (GF := GF) (c' := ((Share.pin y ρ, ℓ') : LCode Loc K B))); isplitl []
        · iapply (leS_leF (GF := GF) (σ := ρ) (τ := .pin y ρ) (ℓ := ℓ')); iapply (leS_pin (GF := GF) (Loc := Loc) (x := y) (σ := ρ)); iempintro
        · iexact Hf'
      · iexact HR
  · iintro %υ %hυ Hp Htk HU
    ihave ⟨%σ'', HF, HS⟩ := ownI_unfold (GF := GF) (τ := υ) (ℓ := ℓ') $$ HU
    ihave ⟨%hl', HF⟩ := satF_layout (GF := GF) (σ := σ'') (τ := υ) (ℓ := ℓ') (ℓ' := ℓ') $$ HF
    iapply (ownO_cellS (GF := GF) (g := g) (σ := .ptr b (.pin (Mem.addr GF ℓ') σ'')) (τ := .ptr b υ) (ℓ := ℓ) (.ptr _ _))
    isplitl [HF]
    · iapply (satF_ptr (GF := GF) (b := b) (ℓ := ℓ) (ℓ' := ℓ') (σ := σ'') (υ := υ) (fun _ => .inl hυ.1)); iexact HF
    iapply (rawI_ptr_pin (GF := GF) (σ := σ'') (ℓ := ℓ) (b := b) (ℓ' := ℓ') (hl'.trans hυ.2)
      fun h => absurd (hk ▸ h : false = true) Bool.false_ne_true)
    isplitl [Hp]; iexact Hp; isplitl [Htk]; iexact Htk; iexact HS

theorem focus_ptr_boxQ [IslandsFin GF (LCode Loc K B) interpI] (hk : Leaf.isRef (K := K) b = false) : ownO g (.ptr b τ) ℓ ⊢@{T} upd iprop(∃ ℓ',
    liftI (Mem.ptr ℓ b ℓ' τ.layout) ∗ boxTok b ℓ' ∗ ownI τ ℓ' ∗
    IslandsI.noBusyOnly iprop(∀ υ, ⌜υ.pinOf = Option.none ∧ υ.layout = τ.layout⌝ →
      liftI (Mem.ptr ℓ b ℓ' τ.layout) -∗ boxTok b ℓ' -∗ ownI υ ℓ' -∗ ownO g (.ptr b υ) ℓ)) := by
  iintro HO
  ihave HO := ownO_ownI (GF := GF) (g := g) (τ := .ptr b τ) (ℓ := ℓ) $$ HO
  imod own_dnfP (GF := GF) (τ := .ptr b τ) (ℓ := ℓ) $$ HO with ⟨%σ, %hp, HR⟩
  imodintro
  iapply ((noBusy_sep noBusy_affine (noBusy_sep noBusy_affine (rawI_noBusy σ ℓ))).trans
    ((only_mono (focus_ptr_box_core (g := g) (σ := σ) (τ := τ) (ℓ := ℓ) hk hp)).trans (only_exists.1.trans
      (exists_mono fun _ => only_peel.trans (sep_mono_right (only_peel.trans (sep_mono_right only_peel)))))))
  iexact HR

theorem con_ownO {alts : List (Nat × List (Share CAtom K B))} {n : Nat} {τs : List (Share CAtom K B)}
    (hm : (n, τs) ∈ alts) :
    liftI (Mem.cnode ℓ b n τs.length) ∗ ownsI τs (Mem.cfield GF ℓ n) ⊢@{T} ownO g (.variant b alts) ℓ := by
  unfold ownsI
  iintro ⟨Hn, %σs, Ht, HF⟩
  ihave ⟨%hl, Ht⟩ := bigSepL2_len $$ Ht
  iapply (ownO_cellS (GF := GF) (g := g) (σ := .variant b [(n, σs)]) (τ := .variant b alts) (ℓ := ℓ) (.variant _ _ _))
  isplitl [Ht]
  · iapply (satF_con (GF := GF) (b := b) (ℓ := ℓ) hm); iexact Ht
  · iapply (rawI_con_intro (GF := GF) (σs := σs) (ℓ := ℓ) (b := b) (n := n)); rw [hl]; isplitl [Hn]; iexact Hn; iexact HF

theorem ownsI_noBusy {τs : List (Share CAtom K B)} {f : Nat → Loc} : NoBusy (ownsI (GF := GF) τs f) := by
  exact noBusy_exists fun σs => noBusy_sep noBusy_affine (rawsI_noBusy σs f 0)

theorem focus_con_core {n : Nat} {σs : List (Share CAtom K B)} {i : Nat} (hi : i < σs.length) :
    iprop(liftI (Mem.cnode ℓ b n σs.length) ∗ ownsI σs (Mem.cfield GF ℓ n)) ⊢@{T}
      iprop(liftI (Mem.cnode ℓ b n σs.length) ∗ (ownI σs[i] (Mem.cfield GF ℓ n i) ∗
      ∀ υ, liftI (Mem.cnode ℓ b n σs.length) -∗ ownI υ (Mem.cfield GF ℓ n i) -∗ ownO g (.con b n (σs.set i υ)) ℓ)) := by
  iintro ⟨Hn, Hs⟩
  ihave ⟨HF, HB⟩ := focus_field (GF := GF) (τs := σs) (f := Mem.cfield GF ℓ n) hi $$ Hs
  iframe Hn
  iframe HF
  iintro %υ Hn HU
  iapply (con_ownO (GF := GF) (g := g) (b := b) (alts := [(n, σs.set i υ)]) (n := n) (τs := σs.set i υ) (ℓ := ℓ)
    (List.mem_singleton_self _))
  rw [List.length_set]
  iframe Hn
  iapply HB; iexact HU

theorem focus_con_xQ [IslandsFin GF (LCode Loc K B) interpI] {n : Nat} {σs : List (Share CAtom K B)} {i : Nat} (hi : i < σs.length) :
    ownO g (.con b n σs) ℓ ⊢@{T} upd iprop(liftI (Mem.cnode ℓ b n σs.length) ∗ ownI σs[i] (Mem.cfield GF ℓ n i) ∗
      IslandsI.noBusyOnly iprop(∀ υ, liftI (Mem.cnode ℓ b n σs.length) -∗
        ownI υ (Mem.cfield GF ℓ n i) -∗ ownO g (.con b n (σs.set i υ)) ℓ)) := by
  iintro HO
  ihave HO := ownO_ownI (GF := GF) (g := g) (τ := .con b n σs) (ℓ := ℓ) $$ HO
  ihave HV := open_variant (GF := GF) (b := b) (alts := [(n, σs)]) (ℓ := ℓ) $$ HO
  imod HV with ⟨%n', %τs', %hm, HR⟩
  simp only [List.mem_singleton, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  imodintro
  iapply ((noBusy_split (noBusy_sep noBusy_liftI ownsI_noBusy)
    ((focus_con_core (g := g) (b := b) (ℓ := ℓ) hi).trans sep_assoc.2)).trans sep_assoc.1)
  iexact HR

theorem focus_ptr_core (hp : ∀ x υ, σ ≠ .pin x υ) :
    iprop(solidN τ ∗ SatF (σ, ℓ) (.ptr b τ, ℓ) ∗ dnfN σ ∗ rawI σ ℓ) ⊢@{T} iprop(∃ ℓ',
    liftI (Mem.ptr ℓ b ℓ' τ.layout) ∗ ownI τ ℓ' ∗
    ∀ υ, ⌜υ.pinOf = Option.none ∧ υ.layout = τ.layout⌝ → liftI (Mem.ptr ℓ b ℓ' τ.layout) -∗
      ownP (Leaf.isRef (K := K) b) υ ℓ' -∗ ownO g (.ptr b υ) ℓ) := by
  iintro ⟨#Hs, HS, #HD, HR⟩
  by_cases hv : σ.Void
  · iexfalso; iapply (rawI_void (GF := GF) (ℓ := ℓ) hv); iexact HR
  ihave #HW := dnfN_whnfN_np (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := σ) hp hv $$ HD
  ihave ⟨%r, %Zs, %Ds, %hu, #HDs, HE, #Hle, #Hr⟩ := satF_whnf_dnf (GF := GF) (σ := σ) (ℓ := ℓ) hp $$ [HS]
  · isplitl [HS]; iexact HS; isplitl []; iexact HD; iexact HW
  ihave %hd := deaths_dnf (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := σ) (Ds := Ds) $$ [HDs]
  · isplitl []; iexact HDs; iexact HD
  obtain ⟨d, hD, hn⟩ := hd
  ihave Hi := leF_ptr_whnf (GF := GF) (σ := r) (τ := τ) (b := b) (ℓ := ℓ) $$ []
  · isplitl []; iexact Hs
    isplitl [] <;> iassumption
  icases Hi with (HV | ⟨%σr, %e, Hf⟩)
  · iexfalso; icases HV with %hv'
    exact absurd (ResCore.ResLaws.void_dnf (R := ((r, ℓ) : LCode Loc K B)) hD hp hn hu hv') hv
  subst e
  obtain ⟨X, rfl⟩ := ResCore.ResLaws.ptr_dnf (R := ((Share.ptr b σr, ℓ) : LCode Loc K B)) hD hp hn hu rfl
  obtain ⟨hlX, hX⟩ := ResCore.ResLaws.ptr_pointee hu
  rw [rawI_ptr]
  icases HR with ⟨%ℓ', Hp, Htk, HR⟩
  ihave #Hf' := Hf $$ %ℓ'
  ihave %hl := leF_layout (GF := GF) (r := (σr, ℓ')) (q := (τ, ℓ')) $$ Hf'
  simp only at hl
  rw [hlX, hl]
  iexists ℓ'
  isplitl [Hp]
  · iexact Hp
  isplitl [HR HE]
  · rcases hX with rfl | ⟨y, X₀, ρ, rfl, rfl, hρ⟩
    · ihave HE := evLog_drop (GF := GF) (Zs := Zs) (Ds := Ds) $$ HE
      iapply (sub (GF := GF) (τ := σr)); isplitl []; iexact Hf'
      iapply (ownI_of_rawI (GF := GF) (σ := σr) (ℓ := ℓ')); iexact HR
    · ihave ⟨%hy, HR⟩ := (show rawI (GF := GF) (.pin y X₀) ℓ' ⊢@{T} iprop(⌜Mem.addr GF ℓ' = y⌝ ∧ rawI X₀ ℓ') by
        rw [rawI]) $$ HR
      unfold ownI
      iexists X₀
      isplitl [HE]
      · unfold SatF
        iexists ((ρ, ℓ') : LCode Loc K B), Zs, Ds
        isplit; ipureintro; exact hρ ℓ' hy
        isplitl [HE]; iexact HE
        iapply (leF_trans (GF := GF) (c' := ((Share.pin y ρ, ℓ') : LCode Loc K B))); isplitl []
        · iapply (leS_leF (GF := GF) (σ := ρ) (τ := .pin y ρ) (ℓ := ℓ')); iapply (leS_pin (GF := GF) (Loc := Loc) (x := y) (σ := ρ)); iempintro
        · iexact Hf'
      · iexact HR
  · iintro %υ %hυ Hp HU
    ihave ⟨%σ'', %hr, HF, HS⟩ := ownP_unfold (GF := GF) (τ := υ) (ℓ := ℓ') $$ HU
    ihave ⟨%hl', HF⟩ := satF_layout (GF := GF) (σ := σ'') (τ := υ) (ℓ := ℓ') (ℓ' := ℓ') $$ HF
    iapply (ownO_cellS (GF := GF) (g := g) (σ := .ptr b (.pin (Mem.addr GF ℓ') σ'')) (τ := .ptr b υ) (ℓ := ℓ) (.ptr _ _))
    isplitl [HF]
    · iapply (satF_ptr (GF := GF) (b := b) (ℓ := ℓ) (ℓ' := ℓ') (σ := σ'') (υ := υ) (fun _ => .inl hυ.1)); iexact HF
    iapply (rawI_ptr_pin (GF := GF) (σ := σ'') (ℓ := ℓ) (b := b) (ℓ' := ℓ') (hl'.trans hυ.2) hr)
    isplitl [Hp]; iexact Hp; isplitl [Htk]; iexact Htk; iexact HS

theorem focus_ptr_xQ [IslandsFin GF (LCode Loc K B) interpI] : solidN τ ∗ ownO g (.ptr b τ) ℓ ⊢@{T} upd iprop(∃ ℓ',
    liftI (Mem.ptr ℓ b ℓ' τ.layout) ∗ ownI τ ℓ' ∗
    IslandsI.noBusyOnly iprop(∀ υ, ⌜υ.pinOf = Option.none ∧ υ.layout = τ.layout⌝ →
      liftI (Mem.ptr ℓ b ℓ' τ.layout) -∗ ownP (Leaf.isRef (K := K) b) υ ℓ' -∗ ownO g (.ptr b υ) ℓ)) := by
  iintro ⟨#Hs, HO⟩
  ihave HO := ownO_ownI (GF := GF) (g := g) (τ := .ptr b τ) (ℓ := ℓ) $$ HO
  imod own_dnfP (GF := GF) (τ := .ptr b τ) (ℓ := ℓ) $$ HO with ⟨%σ, %hp, HR⟩
  imodintro
  iapply ((noBusy_sep noBusy_affine (noBusy_sep noBusy_affine (noBusy_sep noBusy_affine (rawI_noBusy σ ℓ)))).trans
    ((only_mono (focus_ptr_core (g := g) (σ := σ) (τ := τ) (b := b) (ℓ := ℓ) hp)).trans (only_exists.1.trans
      (exists_mono fun _ => only_peel.trans (sep_mono_right only_peel)))))
  iframe HR
  iexact Hs

/-- The pointee of a place of a box type under `g` whose pointee is solid: the pointee unguarded, the pointer cell
    rebuilt under `g`. -/
theorem focus_ptr_xO [IslandsFin GF (LCode Loc K B) interpI] : solidN τ ∗ ownO g (.ptr b τ) ℓ ⊢@{T} upd iprop(∃ ℓ',
    liftI (Mem.ptr ℓ b ℓ' τ.layout) ∗ ownI τ ℓ' ∗
    ∀ υ, ⌜υ.pinOf = Option.none ∧ υ.layout = τ.layout⌝ → liftI (Mem.ptr ℓ b ℓ' τ.layout) -∗
      ownP (Leaf.isRef (K := K) b) υ ℓ' -∗ ownO g (.ptr b υ) ℓ) :=
  focus_ptr_xQ.trans (IslandsG.upd_mono (interp := interpI) (exists_mono fun _ =>
    sep_mono_right (sep_mono_right only_elim)))

/-- `deref_own` with the hole exposed: the way back is quiet at the island's level, at the place. -/
theorem deref_ownQ [IslandsFin GF (LCode Loc K B) interpI] [IslandsOpenTriv GF (LCode Loc K B) interpI]
    {C P : Share CAtom K B} {L : Layout B} : openable a.atom ∗ ownI (.life (.edit C P) a (.none L)) ℓ ⊢@{T}
    upd iprop(∃ l, ownG l C ℓ ∗ HoleQ l ℓ iprop(∀ C', ownG l C' ℓ -∗
      upd (ownP true (.life (.edit C' P) a (.none L)) ℓ))) := by
  iintro ⟨#Ha, HO⟩
  imod (edit_dnf_open (GF := GF) (C := C) (P := P) (a := a) (L := L) (ℓ := ℓ)) $$ [HO]
    with ⟨%C₁, %P₁, %a₁, %σ₁, %hl₁, #Ha₁, HC, #HFc, Hb, HR⟩
  · isplitl []; iexact Ha; iexact HO
  ihave #Hal₁ := (Timed.openable_alive (a := a₁.atom) : _ ⊢@{T} _) $$ Ha₁
  ihave HR := rawI_shed (GF := GF) (a := a₁) (C := C₁) (P := P₁) (ℓ := ℓ) hl₁ $$ [HR]
  · isplitl []; iexact Hal₁; isplitl []; iexact HFc; iexact HR
  imod HR
  ihave HD := deref_raw (GF := GF) (a := a₁) (C := C₁) (P := P₁) (L := L) (ℓ := ℓ) $$ [HR]
  · isplitl []; iexact Ha₁; iexact HR
  imod HD with ⟨%l, HH, HO⟩
  have hW : iprop(HoleB a₁ C₁ P₁ L ℓ l ∗ ∀ C'', leF (.life (.edit C'' P₁) a₁ (.none L), ℓ)
      (.life (.edit C'' P) a (.none L), ℓ)) ⊢@{T}
      iprop(∀ C', ownG l C' ℓ -∗ upd (ownP true (.life (.edit C' P) a (.none L)) ℓ)) := by
    iintro ⟨HH, Hb⟩ %C' HO'
    ihave HK := rerefP (GF := GF) (C' := C') (a := a₁) (C := C₁) (P := P₁) (L := L) (ℓ := ℓ) (l := l) $$ [HH HO']
    · isplitl [HH] <;> iassumption
    imod HK
    imodintro
    iapply (ownP_sub (GF := GF) (τ := .life (.edit C' P₁) a₁ (.none L)))
    isplitl [Hb]; iapply Hb
    iexact HK
  imodintro
  iexists l
  isplitl [HO HC]
  · unfold ownG; iexists C₁; iframe HC; iexact HO
  · iapply (holeQ_holeB (noBusy_forall C fun _ => noBusy_affine) hW)
    isplitl [HH]; iexact HH; iexact Hb

theorem edit_way_back {P : Share CAtom K B} {L : Layout B} {ℓ' : Loc} {l : ℚ} :
    iprop((∀ C', ownG l C' ℓ' -∗ upd (ownP true (.life (.edit C' P) a (.none L)) ℓ')) ∗
      (∀ υ, ⌜υ.pinOf = Option.none ∧ υ.layout = L⌝ → liftI (Mem.ptr ℓ b ℓ' L) -∗
        ownP (Leaf.isRef (K := K) b) υ ℓ' -∗ ownO g (.ptr b υ) ℓ))
    ⊢@{T} iprop(∀ C', liftI (Mem.ptr ℓ b ℓ' L) -∗ ownG l C' ℓ' -∗
        upd (ownO g (.ptr b (.life (.edit C' P) a (.none L))) ℓ)) := by
  iintro ⟨HW, HB⟩ %C' Hp HC'
  ihave HK := HW $$ %C' HC'
  imod HK
  imodintro
  iapply HB $$ %(Share.life (.edit C' P) a (.none L)) %⟨rfl, rfl⟩ Hp
  iapply (ownP_weaken (GF := GF) (τ := Share.life (.edit C' P) a (.none L)) (ℓ := ℓ')); iexact HK

/-- Through the pointer of an openable mutable borrow under `g`: the way back is quiet at the island's level, at the
    pointee. -/
theorem focus_edit_xQ [IslandsFin GF (LCode Loc K B) interpI] [IslandsOpenTriv GF (LCode Loc K B) interpI]
    {C P : Share CAtom K B} {L : Layout B} :
    openable a.atom ∗ ownO g (.ptr b (.life (.edit C P) a (.none L))) ℓ ⊢@{T} upd iprop(∃ ℓ' l,
      liftI (Mem.ptr ℓ b ℓ' L) ∗ ownG l C ℓ' ∗
      HoleQ l ℓ' iprop(∀ C', liftI (Mem.ptr ℓ b ℓ' L) -∗ ownG l C' ℓ' -∗
        upd (ownO g (.ptr b (.life (.edit C' P) a (.none L))) ℓ))) := by
  have hf := focus_ptr_xQ (GF := GF) (g := g) (τ := .life (.edit C P) a (.none L)) (b := b) (ℓ := ℓ)
  rw [show (Share.life (.edit C P) a (.none L)).layout = L by simp [Share.layout]] at hf
  iintro ⟨#Ha, HO⟩
  ihave #Hal := (Timed.openable_alive (a := a.atom) : _ ⊢@{T} _) $$ Ha
  ihave HF := hf $$ [HO]
  · isplitl []
    · iapply (solidN_edit (GF := GF) (Loc := Loc) (C := C) (P := P) (a := a) (L := L)); iexact Hal
    · iexact HO
  imod HF with ⟨%ℓ', Hp, HE, HB⟩
  ihave HD := deref_ownQ (GF := GF) (a := a) (C := C) (P := P) (L := L) (ℓ := ℓ') $$ [HE]
  · isplitl []; iexact Ha; iexact HE
  imod HD with ⟨%l, HC, HW⟩
  imodintro
  iexists ℓ', l
  isplitl [Hp]; iexact Hp
  isplitl [HC]; iexact HC
  iapply ((holeQ_sep_only (l := l) (ℓ := ℓ')).trans (holeQ_mono (edit_way_back (GF := GF) (g := g) (b := b) (ℓ := ℓ))))
  iframe

end BorrowCheck.BL.RawI
