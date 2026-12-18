module

public import BorrowCheck.BL.Typing.ConLayPL
public import BorrowCheck.BL.Typing.FieldsI
public import BorrowCheck.BL.Spec.InterpSubst
public import BorrowCheck.BL.Sem.FocusI
public import BorrowCheck.BL.Sem.CodeLocEv
public import BorrowCheck.BL.Sem.TypedI
public import BorrowCheck.BL.Sem.FocusOI
public import BorrowCheck.BL.Typing.CrossedPL

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: the place projections at the mutable capability on the new stack. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS)
open Iris Iris.BI Timed

section BC

variable {τ τ' τn τo : Ty} {Pi : PathElems}

theorem write_nil_inv (h : Ty.Write τ [] τn τo) : τo = τn := by
  cases h <;> simp_all

theorem write_mutLoan_inv' {α : Option LftVar} (h : Ty.Write (.mutLoan α τ) (.loan :: Pi) τn τo) :
    ∃ τ₁, τo = .mutLoan α τ₁ ∧ Ty.Write τ Pi τn τ₁ := by
  cases h <;> simp_all

theorem write_tuple_inv {v : Ty} {ps : PathElems} {τs : List Ty} {i : Nat} (h : Ty.Write v ps τn τo)
    (hv : v = .tuple τs) (hp : ps = .field i :: Pi) :
    ∃ τ₁, ∃ hi : i < τs.length, τo = .tuple (τs.set i τ₁) ∧ Ty.Write τs[i] Pi τn τ₁ := by
  cases h with
  | fieldTuple e₁ e₂ e₃ e₄ e₅ =>
    subst e₃ e₄
    simp only [List.cons.injEq, PathElem.field.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    rw [e₁] at hv
    simp only [Ty.tuple.injEq] at hv
    subst hv
    obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp e₂
    exact ⟨_, hi, rfl, e ▸ e₅⟩
  | _ => simp_all

theorem write_shape_proj {Γ : LftCtx} {τ υ υ' τ₁ : Ty} {P : List Proj} {k : Capa} {Pi : PathElems}
    (hp : Ty.PlaceProj Γ τ P k υ Pi) (hw : Ty.Write τ Pi υ' τ₁) (hs : υ'.shape = υ.shape) : τ₁.shape = τ.shape := by
  induction hp using Ty.PlaceProj.rec generalizing τ₁ with
  | base _ hps' => subst hps'; rw [write_nil_inv hw]; exact hs
  | derefBox hv _ hps' _ ih =>
    subst hv hps'
    obtain ⟨τ₁, rfl, hw'⟩ := write_box_inv' hw
    simp [Ty.shape, ih hw' hs]
  | derefMutBorrow hv _ hps' _ _ ih =>
    subst hv hps'
    obtain ⟨τ₁, rfl, hw'⟩ := write_mutBorrow_inv' hw
    simp [Ty.shape, ih hw' hs]
  | derefShrBorrow hv _ hps' _ _ ih =>
    subst hv hps'
    obtain ⟨τ₁, rfl, hw'⟩ := write_shrBorrow_inv hw
    simp [Ty.shape, ih hw' hs]
  | enterMutLoan hv hps' _ _ ih =>
    subst hv hps'
    obtain ⟨τ₁, rfl, hw'⟩ := write_mutLoan_inv hw
    simp [Ty.shape, ih hw' hs]
  | enterShrLoan hv hps' _ _ ih =>
    subst hv hps'
    obtain ⟨τ₁, rfl, hw'⟩ := write_shrLoan_inv hw
    simp [Ty.shape, ih hw' hs]
  | enterResLoan hv hps' _ _ _ ih =>
    subst hv hps'
    obtain ⟨τ₁, rfl, hw'⟩ := write_resLoan_inv' hw
    simp [Ty.shape, ih hw' hs]
  | fieldTuple hv _ hps' hi _ ih =>
    subst hv hps'
    obtain ⟨τ₁, rfl, hw'⟩ := BorrowCheck.BL.write_tuple_inv hi hw
    simp only [Ty.shape, List.map_set, ih hw' hs]
    congr 1
    exact List.ext_getElem (by simp) fun j _ _ => by rw [List.getElem_set]; split <;> simp_all
  | fieldCons hv _ hps' hf _ ih =>
    subst hv hps'
    obtain ⟨υ₁, rfl, hw'⟩ := write_cons_inv hf hw
    simp [Ty.shape]

end BC

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]
  [IslandsIdx GF CI interpI] [IslandsIdxW GF CI interpI] [IslandsIdxHead GF CI interpI] [IslandsFin GF CI interpI]
  {Γ : LftCtx} {v τ τ' : Ty} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}

theorem liftI_sepT {A B : IProp GF} : Timed.liftI iprop(A ∗ B) ⊣⊢@{tProp GF CI} Timed.liftI A ∗ Timed.liftI B :=
  Timed.liftI_sep

theorem leads_nil {S : PL.State} {ℓ : PLoc} : Leads D S ℓ [] ℓ := fun v h => ⟨v, h, .base rfl rfl rfl⟩

theorem rdBy_sep {X Y : IProp GF} {ℓ : PLoc} (h : RdBy GF D X ℓ) : RdBy GF D iprop(Y ∗ X) ℓ := by
  intro S
  iintro HS ⟨-, HX⟩
  iapply (h S) $$ HS HX

theorem rdBy_head {X : IProp GF} {ℓ ℓ' : PLoc} {q : Proj} {P : List Proj}
    (hX : X ⊢ crossed (GF := GF) ℓ (q :: P) ℓ') : RdBy GF D X ℓ := by
  intro S
  cases q with
  | deref =>
    rw [crossed_deref] at hX
    iintro HS HX
    icases hX $$ HX with ⟨%b, %ℓ₁, %L, Hp, -, -⟩
    icases ptr_deref (D := D) (ℓ := ℓ) $$ HS Hp with %hptr
    ipureintro
    obtain ⟨τ, τ', hr, -, -⟩ := hptr
    exact ⟨_, hr⟩
  | tupleField i =>
    rw [crossed_tuple] at hX
    iintro HS HX
    icases hX $$ HX with ⟨%n, %hi, Hn, -⟩
    icases BorrowCheck.PL.Logic.shapeAt_readC (D := D) (S := S) (k := ℓ.kind) (π := ℓ.path) (s := .tuple n) $$ HS Hn
      with %hsh
    ipureintro
    obtain ⟨u, hu, -⟩ := hsh
    exact ⟨u, hu⟩
  | consField T c i =>
    rw [crossed] at hX
    iintro HS HX
    icases hX $$ HX with ⟨%ss, %m, %hi, Hn, -⟩
    icases (show Mem.cnode (GF := GF) ℓ (.adt T ss) c m ⊢ iprop(∃ T' τs, ⌜IsConOf D (.adt T ss) c T' τs⌝ ∗
        BorrowCheck.PL.Logic.shapeAt ℓ.kind ℓ.path (.adt T' c τs m)) from .rfl) $$ Hn with ⟨%T', %τs, -, Hn⟩
    icases BorrowCheck.PL.Logic.shapeAt_readC (D := D) (S := S) (k := ℓ.kind) (π := ℓ.path) (s := .adt T' c τs m)
      $$ HS Hn with %hsh
    ipureintro
    obtain ⟨u, hu, -⟩ := hsh
    exact ⟨u, hu⟩

theorem layout_mutLoan_eq {ι : Interp CAtom} {α : Option LftVar} {τ : Ty} :
    ι.layoutOf (.mutLoan α τ) = ι.layoutOf τ := by
  rw [← layout_shareIn, ← layout_shareIn, shareIn_mutLoan]; rfl

theorem leads_tuple {S : PL.State} {ℓ ℓ' : PLoc} {n i : Nat} {P : List Proj}
    (hsh : ∃ u, PL.Logic.StateReadC S ℓ.path ℓ.kind.tags u ∧ BorrowCheck.PL.Logic.shapeOf u = some (.tuple n))
    (hi : i < n)
    (h : Leads D S (Mem.field GF ℓ i) P ℓ') : Leads D S ℓ (.tupleField i :: P) ℓ' := by
  intro v' hv'
  obtain ⟨v₁, hv₁, he⟩ := h v' hv'
  obtain ⟨u, hu, hs⟩ := hsh
  obtain ⟨vs, rfl, hl⟩ := BorrowCheck.PL.Logic.shapeOf_eq_some hs
  simp only [BorrowCheck.PL.Logic.Shape.build, BorrowCheck.PL.Logic.Shape.arity] at hu hl
  subst hl
  obtain rfl := (PL.Logic.StateReadC.deterministic hv₁ (stateReadC_field hu hi)).2
  exact ⟨_, hu, .fieldTuple rfl hi rfl he⟩

theorem placeI_base (h₁ : ps = []) (h₂ : ps' = []) (hd : ∀ β, k ≠ .deref β) : SemPlaceI GF D Γ τ ps k τ ps' := by
  subst h₁ h₂
  cases k with
  | «mut» | noDerefShr =>
    intro ι F ℓ R g _ _
    refine (clG_mono ?_).trans BIUpdate.intro
    iintro ⟨HO, HR⟩
    iframe HR
    iexists ℓ, iprop(emp), g
    rw [Timed.liftI_emp]
    iapply (pure_andI ⟨by rw [crossed_nil]; exact pure_intro rfl, sep_elim_right,
      .inl fun l₀ h => ⟨l₀, h, le_rfl⟩⟩)
    isplitr
    · iempintro
    isplitl [HO]
    · iexact HO
    iapply (quietBy_of_emp ?_)
    iintro - %τn %τo %⟨hw, -, -⟩ - HN
    rw [write_nil_inv hw]
    imodintro
    iexact HN
    iempintro
  | immut =>
    refine SemPlaceI.mkRd (fun ι F ℓ Bk R S _ => ?_) (fun ι F ℓ Bk R _ => ?_)
    · have h : RawI.seenI Bk (shareIn ι τ) ℓ ∗ R ⊢
          iprop((∃ z : {ℓ' : PLoc // Leads D S ℓ [] ℓ'}, RawI.seenI Bk (shareIn ι τ) z.1) ∗ R) :=
        sep_mono_left (exists_intro (Ψ := fun z : {ℓ' : PLoc // Leads D S ℓ [] ℓ'} =>
          RawI.seenI Bk (shareIn ι τ) z.1) ⟨ℓ, leads_nil⟩)
      iintro ⟨HS, HCl⟩
      imodintro
      iframe HS
      iapply (clGo_mono h)
      iexact HCl
    · exact (clGo_mono (sep_mono_left (exists_intro (Ψ := fun ℓ' : PLoc => RawI.seenI Bk (shareIn ι τ) ℓ') ℓ))).trans
        BIUpdate.intro
  | deref β => exact (hd β rfl).elim

theorem placeI_enterMutLoan {α : Option Lifetime} (h₁ : v = .mutLoan α τ) (h₂ : ps' = PathElem.loan :: Pi)
    (hdd : LftDead Γ α) (_ : Ty.PlaceProj Γ τ P k τ' Pi) (ih : SemPlaceI GF D Γ τ P k τ' Pi)
    (hd : ∀ β, k ≠ .deref β) : SemPlaceI GF D Γ v P k τ' ps' := by
  subst h₁ h₂
  cases k with
  | «mut» | noDerefShr =>
    intro ι F ℓ R g hsa hv
    have hsa' : ShapeAgree D ι τ := hsa.mono D fun _ h => (Ty.WellFormed.mutLoan_iff.mp h).1
    have hv' : PathElem.deref ∈ Pi → τ.ValidLifetimes Γ ∧ BoxSolid ι τ := fun h => by
      obtain ⟨hl, hb⟩ := hv (List.mem_cons_of_mem _ h)
      simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hl
      cases hb with | mutLoan hb => exact ⟨hl.2, hb⟩
    have e : ∀ τ₁ : Ty, shareIn ι (.mutLoan (↑α) τ₁) = .life .none (ι.lft α) (shareIn ι τ₁) := fun τ₁ => by
      rw [shareIn_mutLoan, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt]
    rw [e]
    refine (clG_dead hdd).trans <| (clG_mono ?_).trans <|
      ((ih ι F ℓ iprop(†(ι.lft α).atom ∗ R) g hsa' hv').trans (BIUpdate.mono (clG_mono ?_)))
    · iintro ⟨#Hd, HO, HR⟩
      isplitl [HO]
      · iapply (ownO_pull_loan (GF := GF) (g := g) (a := ι.lft α) (τ := shareIn ι τ) (ℓ := ℓ)); isplitl []; iexact Hd; iexact HO
      · isplitl []; iexact Hd; iexact HR
    · iintro ⟨H, #Hd, HR⟩
      icases H with ⟨%ℓ', %X, %g', %hX, HX, HO, HB⟩
      iframe HR
      iexists ℓ', X, g'
      iapply (pure_andI ⟨hX.1, by rw [layout_mutLoan_eq]; exact hX.2.1, hX.2.2⟩)
      isplitl [HX]
      · iexact HX
      isplitl [HO]
      · iexact HO
      iapply (quietBy_close_aff (fun _ h => h) ?_) $$ HB Hd
      iintro ⟨HB, #Hd⟩ %τn %τo %⟨hw, hl, hs⟩ HX HN
      obtain ⟨τ₁, rfl, hw'⟩ := write_mutLoan_inv' hw
      ihave HB := HB $$ %τn %τ₁ %⟨hw', hl, hs⟩ HX HN
      imod HB
      imodintro
      rw [e]
      iapply (ownO_into_loan (GF := GF) (g := g) (a := ι.lft α) (τ := shareIn ι τ₁) (ℓ := ℓ)); isplitl []; iexact Hd; iexact HB
  | immut =>
    have pre : ∀ ι : Interp CAtom, (PathElem.deref ∈ PathElem.loan :: Pi → (Ty.mutLoan (↑α) τ).ValidLifetimes Γ ∧
        BoxSolid ι (.mutLoan (↑α) τ)) → (PathElem.deref ∈ Pi → τ.ValidLifetimes Γ ∧ BoxSolid ι τ) ∧
        shareIn ι (.mutLoan (↑α) τ) = .life .none (ι.lft α) (shareIn ι τ) := fun ι hv => by
      refine ⟨fun h => ?_, by rw [shareIn_mutLoan, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt]⟩
      obtain ⟨hl, hb⟩ := hv (List.mem_cons_of_mem _ h)
      simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hl
      cases hb with | mutLoan hb => exact ⟨hl.2, hb⟩
    refine SemPlaceI.mkRd (fun ι F ℓ Bk R S hv => ?_) (fun ι F ℓ Bk R hv => ?_)
    · obtain ⟨hv', e⟩ := pre ι hv
      rw [e]
      refine (sep_mono_right ((clGo_dead hdd).trans (clGo_mono ?_))).trans (ih.rdS ι F ℓ Bk R S hv')
      exact sep_assoc.mpr.trans (sep_mono_left (seen_loan (GF := GF)))
    · obtain ⟨hv', e⟩ := pre ι hv
      rw [e]
      refine ((clGo_dead hdd).trans (clGo_mono ?_)).trans (ih.rdG ι F ℓ Bk R hv')
      exact sep_assoc.mpr.trans (sep_mono_left (seen_loan (GF := GF)))
  | deref β => exact (hd β rfl).elim

theorem placeI_fieldTuple {τs : List Ty} {i : Nat} (h₁ : v = .tuple τs) (h₂ : ps = Proj.tupleField i :: P)
    (h₃ : ps' = PathElem.field i :: Pi) (hi : i < τs.length) (_ : Ty.PlaceProj Γ τs[i] P k τ' Pi)
    (ih : SemPlaceI GF D Γ τs[i] P k τ' Pi) (hd : ∀ β, k ≠ .deref β) : SemPlaceI GF D Γ v ps k τ' ps' := by
  subst h₁ h₂ h₃
  cases k with
  | «mut» | noDerefShr =>
    intro ι F ℓ R g hsa hv
    have hsa' : ShapeAgree D ι τs[i] := hsa.mono D fun _ h => Ty.WellFormed.tuple_iff.mp h _ (List.getElem_mem hi)
    have hv' : PathElem.deref ∈ Pi → τs[i].ValidLifetimes Γ ∧ BoxSolid ι τs[i] := fun h => by
      obtain ⟨hl, hb⟩ := hv (List.mem_cons_of_mem _ h)
      simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hl
      cases hb with | tuple hb => exact ⟨hl _ (List.getElem_mem hi), hb _ (List.getElem_mem hi)⟩
    have hi' : i < (τs.map (shareIn ι)).length := by simpa using hi
    have hget : (τs.map (shareIn ι))[i] = shareIn ι τs[i] := List.getElem_map ..
    rw [shareIn_tuple]
    refine (clG_mono ((sep_mono_left (focus_tuple_xQ (GF := GF) (g := g) (ℓ := ℓ) hi')).trans
      (IslandsG.upd_frame_r (interp := interpI)))).trans <| clG_run.trans <| BIUpdate.mono ?_ |>.trans BIUpdate.trans
    rw [hget]
    refine (clG_mono ?_).trans <| (ih ι F (Mem.field GF ℓ i) iprop(Timed.liftI (Mem.node ℓ (τs.map (shareIn ι)).length) ∗
      IslandsI.noBusyOnly iprop(∀ υ, Timed.liftI (Mem.node ℓ (τs.map (shareIn ι)).length) -∗ RawI.ownI υ (Mem.field GF ℓ i) -∗
        RawI.ownO g (.tuple ((τs.map (shareIn ι)).set i υ)) ℓ) ∗ R) none hsa' hv').trans (BIUpdate.mono (clG_mono ?_))
    · rw [ownO_none]
      iintro ⟨⟨Hn, HO, HB⟩, HR⟩
      isplitl [HO]
      · iexact HO
      · iframe HR
        iframe Hn
        iexact HB
    · iintro ⟨H, Hn, HB, HR⟩
      icases H with ⟨%ℓ', %X, %g', %hX, HX, HO, HBi⟩
      iframe HR
      iexists ℓ', iprop(Mem.node ℓ (τs.map (shareIn ι)).length ∗ X), g'
      have hc : iprop(Mem.node ℓ (τs.map (shareIn ι)).length ∗ X) ⊢
          crossed (GF := GF) ℓ (Proj.tupleField i :: P) ℓ' := by
        rw [crossed_tuple]
        iintro ⟨Hn, HX⟩
        iexists (τs.map (shareIn ι)).length
        isplitr
        · ipureintro; exact hi'
        iframe Hn
        iapply hX.1; iexact HX
      iapply (pure_andI ⟨hc, by
            have hL : ι.layoutOf (.tuple τs) = .tuple (τs.map (shareIn ι) |>.map Share.layout) := by
              rw [← layout_shareIn, shareIn_tuple, Share.layout_tuple]
            have hLi : (τs.map (shareIn ι) |>.map Share.layout)[i]'(by simpa using hi) = ι.layoutOf τs[i] := by
              simp [layout_shareIn]
            iintro ⟨⟨-, HX⟩, HL⟩
            rw [hL]
            ihave HL := (Mem.laid_field (GF := GF) (Loc := PLoc) (ℓ := ℓ) (by simpa using hi)) $$ HL
            rw [hLi]
            iapply hX.2.1
            iframe, .inr (rdBy_head (D := D) hc)⟩)
      isplitl [Hn HX]
      · iapply (liftI_sepT (GF := GF)).mpr; iframe Hn; iexact HX
      isplitl [HO]
      · iexact HO
      iapply (quietBy_close_only (fun _ => rdBy_sep) ?_) $$ HBi HB
      iintro ⟨HBi, HB⟩ %τn %τo %⟨hw, hl, hs⟩ HNX HN
      ihave ⟨Hn, HX⟩ := (liftI_sepT (GF := GF)).mp $$ HNX
      obtain ⟨τ₁, hi₁, rfl, hw'⟩ := write_tuple_inv hw rfl rfl
      ihave HBi := HBi $$ %τn %τ₁ %⟨hw', hl, hs⟩ HX HN
      imod HBi
      imodintro
      rw [ownO_none]
      rw [shareIn_tuple, List.map_set]
      ispecialize HB $$ %(shareIn ι τ₁) Hn HBi
      iexact HB
  | immut =>
    have pre : ∀ ι : Interp CAtom, (PathElem.deref ∈ PathElem.field i :: Pi → (Ty.tuple τs).ValidLifetimes Γ ∧
        BoxSolid ι (.tuple τs)) → PathElem.deref ∈ Pi → τs[i].ValidLifetimes Γ ∧ BoxSolid ι τs[i] := fun ι hv h => by
      obtain ⟨hl, hb⟩ := hv (List.mem_cons_of_mem _ h)
      simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hl
      cases hb with | tuple hb => exact ⟨hl _ (List.getElem_mem hi), hb _ (List.getElem_mem hi)⟩
    refine SemPlaceI.mkRd (fun ι F ℓ Bk R S hv => ?_) (fun ι F ℓ Bk R hv => ?_)
    rotate_left
    · have hv' := pre ι hv
      have hi' : i < (τs.map (shareIn ι)).length := by simpa using hi
      have hget : (τs.map (shareIn ι))[i] = shareIn ι τs[i] := List.getElem_map ..
      rw [shareIn_tuple]
      iintro HCl
      ihave HCl := (clGo_mono ((sep_mono_left (seen_field (GF := GF) (Bk := Bk) (ℓ := ℓ) hi')).trans
        (IslandsG.upd_frame_r (interp := interpI)))) $$ HCl
      imod clGo_run $$ HCl with HCl
      ihave HCl := (clGo_mono sep_assoc.mp) $$ HCl
      rw [hget]
      ihave HCl := clGo_mono (Q := iprop(RawI.seenI Bk (shareIn ι τs[i]) (Mem.field GF ℓ i) ∗ R)) (by
        iintro ⟨Hn, HW, HR⟩
        iframe HR
        iapply HW; iexact Hn) $$ HCl
      iapply (ih.rdG ι F (Mem.field GF ℓ i) Bk R hv')
      iexact HCl
    have hv' := pre ι hv
    have hi' : i < (τs.map (shareIn ι)).length := by simpa using hi
    have hget : (τs.map (shareIn ι))[i] = shareIn ι τs[i] := List.getElem_map ..
    rw [shareIn_tuple]
    iintro ⟨HS, HCl⟩
    ihave HCl := (clGo_mono ((sep_mono_left (seen_field (GF := GF) (Bk := Bk) (ℓ := ℓ) hi')).trans
      (IslandsG.upd_frame_r (interp := interpI)))) $$ HCl
    imod clGo_run $$ HCl with HCl
    ihave HCl := (clGo_mono sep_assoc.mp) $$ HCl
    icases clGo_embed.mp $$ HCl with ⟨Hn, HCl⟩
    icases +keep BorrowCheck.PL.Logic.shapeAt_readC (D := D) (S := S) (k := ℓ.kind) (π := ℓ.path)
      (s := .tuple (τs.map (shareIn ι)).length) $$ HS Hn with %hsh
    ihave HCl := clGo_embed.mpr $$ [Hn HCl]
    · isplitl [Hn]; iexact Hn; iexact HCl
    rw [hget]
    ihave HCl := clGo_mono (Q := iprop(RawI.seenI Bk (shareIn ι τs[i]) (Mem.field GF ℓ i) ∗ R)) (by
      iintro ⟨Hn, HW, HR⟩
      iframe HR
      iapply HW; iexact Hn) $$ HCl
    imod (ih.rdS ι F (Mem.field GF ℓ i) Bk R S hv') $$ [HS HCl] with ⟨HS, HCl⟩
    · iframe HS HCl
    imodintro
    iframe HS
    iapply (clGo_mono (sep_mono_left (exists_elim fun (z : {ℓ' : PLoc // Leads D S (Mem.field GF ℓ i) P ℓ'}) => exists_intro
      (Ψ := fun z : {ℓ' : PLoc // Leads D S ℓ (Proj.tupleField i :: P) ℓ'} => RawI.seenI Bk (shareIn ι τ') z.1)
      ⟨z.1, leads_tuple (by simpa using hsh) hi z.2⟩)))
    iexact HCl
  | deref β => exact (hd β rfl).elim

end BorrowCheck.BL.RulesI

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS)
open Iris Iris.BI Timed

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]
  [IslandsIdx GF CI interpI] [IslandsIdxW GF CI interpI] [IslandsIdxHead GF CI interpI] [IslandsFin GF CI interpI]
  {Γ : LftCtx} {v τ τ' : Ty} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}

omit [WpGS GF] [AdtsDecls D] [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsO GF CI interpI] [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]
  [IslandsFin GF CI interpI] in
theorem boxTok_mem {b : BC.Shape} {ℓ' : PLoc} :
    RawI.boxTok (GF := GF) (Loc := PLoc) (K := BCK) b ℓ' ⊣⊢ Timed.liftI (Mem.boxTok (GF := GF) b ℓ') := by
  unfold RawI.boxTok Mem.boxTok
  rw [plMem_isBox]
  cases Leaf.isRef (K := BCK) b <;> simp [liftI_emp]

theorem placeI_derefBox (hE : ClExists GF CI interpI) (hk' : k ≠ .immut) (h₁ : v = .box τ) (h₂ : ps = Proj.deref :: P)
    (h₃ : ps' = PathElem.deref :: Pi) (hp : Ty.PlaceProj Γ τ P k τ' Pi) (ih : SemPlaceI GF D Γ τ P k τ' Pi)
    (hd : ∀ β, k ≠ .deref β) : SemPlaceI GF D Γ v ps k τ' ps' := by
  subst h₁ h₂ h₃
  cases k with
  | «mut» | noDerefShr =>
    intro ι F ℓ R g hsa hv
    have hsa' : ShapeAgree D ι τ := hsa.mono D fun _ h => Ty.WellFormed.box_iff.mp h
    obtain ⟨hvl, hbs⟩ := hv List.mem_cons_self
    obtain ⟨hsol, hbs'⟩ : (shareIn ι τ).silent (fun _ => true) = false ∧ BoxSolid ι τ := by
      cases hbs with | box h₁ h₂ => exact ⟨h₁, h₂⟩
    have hv' : PathElem.deref ∈ Pi → τ.ValidLifetimes Γ ∧ BoxSolid ι τ := fun _ =>
      ⟨by simpa only [Ty.ValidLifetimes, Ty.allLifetimes] using hvl, hbs'⟩
    rw [shareIn_box]
    have hfoc := (sep_mono_left (focus_ptr_boxQ (GF := GF) (g := g) (b := BC.Shape.box (ι.shapeOf τ)) (ℓ := ℓ)
      (τ := shareIn ι τ) (FromBC.isRef_box _))).trans (IslandsG.upd_frame_r (interp := interpI) (Q := R))
    refine (clG_mono hfoc).trans <| clG_run.trans <| (BIUpdate.mono ((clG_mono sep_exists_right.mp).trans
      (clG_exists hE))).trans <| (BIUpdate.mono (exists_elim fun ℓ' => ?_)).trans BIUpdate.trans
    refine (clG_mono ?_).trans <| (ih ι F ℓ' iprop(Timed.liftI (Mem.ptr ℓ (BC.Shape.box (ι.shapeOf τ)) ℓ'
      (shareIn ι τ).layout) ∗ RawI.boxTok (BC.Shape.box (ι.shapeOf τ)) ℓ' ∗
      IslandsI.noBusyOnly iprop(∀ υ, ⌜υ.pinOf = Option.none ∧ υ.layout = (shareIn ι τ).layout⌝ →
        Timed.liftI (Mem.ptr ℓ (BC.Shape.box (ι.shapeOf τ)) ℓ' (shareIn ι τ).layout) -∗
        RawI.boxTok (BC.Shape.box (ι.shapeOf τ)) ℓ' -∗ RawI.ownI υ ℓ' -∗
        RawI.ownO g (.ptr (BC.Shape.box (ι.shapeOf τ)) υ) ℓ) ∗ R) none hsa' hv').trans (BIUpdate.mono (clG_mono ?_))
    · rw [ownO_none]
      iintro ⟨⟨Hp, Htk, HO, HB⟩, HR⟩
      isplitl [HO]
      · iexact HO
      · iframe HR; iframe Hp; iframe Htk; iexact HB
    · iintro ⟨H, Hp, Htk, HB, HR⟩
      icases H with ⟨%ℓ'', %X, %g', %hX, HX, HO, HBi⟩
      iframe HR
      iexists ℓ'', iprop(Mem.ptr ℓ (BC.Shape.box (ι.shapeOf τ)) ℓ' (shareIn ι τ).layout ∗
        Mem.boxTok (BC.Shape.box (ι.shapeOf τ)) ℓ' ∗ X), g'
      have hc : iprop(Mem.ptr ℓ (BC.Shape.box (ι.shapeOf τ)) ℓ' (shareIn ι τ).layout ∗
          Mem.boxTok (BC.Shape.box (ι.shapeOf τ)) ℓ' ∗ X) ⊢ crossed (GF := GF) ℓ (Proj.deref :: P) ℓ'' := by
        rw [crossed_deref]
        iintro ⟨Hp, Htk, HX⟩
        iexists BC.Shape.box (ι.shapeOf τ), ℓ', (shareIn ι τ).layout
        iframe Hp
        iframe Htk
        iapply hX.1; iexact HX
      iapply (pure_andI ⟨hc, by
            iintro ⟨⟨Hp, -, HX⟩, -⟩
            ihave HL := (Mem.ptr_laid (GF := GF)) $$ Hp
            rw [layout_shareIn] at *
            iapply hX.2.1
            iframe, .inr (rdBy_head (D := D) hc)⟩)
      isplitl [Hp Htk HX]
      · iapply (liftI_sepT (GF := GF)).mpr; iframe Hp
        iapply (liftI_sepT (GF := GF)).mpr
        isplitl [Htk]
        · iapply (boxTok_mem (GF := GF) (D := D)).mp; iexact Htk
        · iexact HX
      isplitl [HO]
      · iexact HO
      iapply (quietBy_close_only (fun _ h => rdBy_sep (rdBy_sep h)) ?_) $$ HBi HB
      iintro ⟨HBi, HB⟩ %τn %τo %⟨hw, hl, hs⟩ HPX HN
      ihave ⟨Hp, HTX⟩ := (liftI_sepT (GF := GF)).mp $$ HPX
      ihave ⟨Htk, HX⟩ := (liftI_sepT (GF := GF)).mp $$ HTX
      ihave Htk := (boxTok_mem (GF := GF) (D := D)).mpr $$ Htk
      obtain ⟨τ₁, rfl, hw'⟩ := write_box_inv' hw
      have hsh : τ₁.shape = τ.shape := write_shape_proj hp hw' hs
      have hsh' : ι.shapeOf τ₁ = ι.shapeOf τ := by simp [Interp.shapeOf, hsh]
      ihave HBi := HBi $$ %τn %τ₁ %⟨hw', hl, hs⟩ HX HN
      imod HBi
      imodintro
      rw [ownO_none]
      rw [shareIn_box, hsh']
      iapply HB $$ %(shareIn ι τ₁) %⟨pinOf_shareIn ι τ₁, by
        rw [layout_shareIn, layout_shareIn]; simp [Interp.layoutOf, hsh']⟩ Hp Htk HBi
  | immut => exact (hk' rfl).elim
  | deref β => exact (hd β rfl).elim

theorem placeI_fieldCons {T : String} {n : Nat} {τs υs : List Ty} {f : Nat} (h₁ : v = .cons T n τs υs)
    (h₂ : ps = Proj.consField T n f :: P) (h₃ : ps' = PathElem.field f :: Pi) (hf : f < υs.length)
    (hp : Ty.PlaceProj Γ υs[f] P k τ' Pi) (ih : SemPlaceI GF D Γ υs[f] P k τ' Pi) (hk' : k ≠ .immut)
    (hd : ∀ β, k ≠ .deref β) : SemPlaceI GF D Γ v ps k τ' ps' := by
  subst h₁ h₂ h₃
  cases k with
  | «mut» | noDerefShr =>
    intro ι F ℓ R g hsa hv
    have hsa' : ShapeAgree D ι υs[f] :=
      hsa.mono D fun _ h => (Ty.WellFormed.cons_iff.mp h).2.2 _ (List.getElem_mem hf)
    have hv' : PathElem.deref ∈ Pi → υs[f].ValidLifetimes Γ ∧ BoxSolid ι υs[f] := fun h => by
      obtain ⟨hl, hb⟩ := hv (List.mem_cons_of_mem _ h)
      simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hl
      cases hb with | cons hb => exact ⟨hl _ (List.getElem_mem hf), hb _ (List.getElem_mem hf)⟩
    have hf' : f < (υs.map (shareIn ι)).length := by simpa using hf
    have hget : (υs.map (shareIn ι))[f] = shareIn ι υs[f] := List.getElem_map ..
    rw [shareIn_cons]
    refine (clG_mono ((sep_mono_left (focus_con_xQ (GF := GF) (g := g) (ℓ := ℓ) (b := BC.Shape.adt T (τs.map ι.shapeOf)) (n := n)
      (σs := υs.map (shareIn ι)) (i := f) hf')).trans (IslandsG.upd_frame_r (interp := interpI)))).trans <| clG_run.trans <|
      BIUpdate.mono ?_ |>.trans BIUpdate.trans
    rw [hget]
    refine (clG_mono ?_).trans <| (ih ι F (Mem.cfield GF ℓ n f) iprop(Timed.liftI (Mem.cnode ℓ
      (.adt T (τs.map ι.shapeOf)) n (υs.map (shareIn ι)).length) ∗
      IslandsI.noBusyOnly iprop(∀ υ, Timed.liftI (Mem.cnode ℓ (.adt T (τs.map ι.shapeOf)) n (υs.map (shareIn ι)).length) -∗
        RawI.ownI υ (Mem.cfield GF ℓ n f) -∗
        RawI.ownO g (.con (.adt T (τs.map ι.shapeOf)) n ((υs.map (shareIn ι)).set f υ)) ℓ) ∗ R) none hsa' hv').trans
      (BIUpdate.mono (clG_mono ?_))
    · rw [ownO_none]
      iintro ⟨⟨Hn, HO, HB⟩, HR⟩
      isplitl [HO]
      · iexact HO
      · iframe HR; iframe Hn; iexact HB
    · iintro ⟨H, Hn, HB, HR⟩
      icases H with ⟨%ℓ', %X, %g', %hX, HX, HO, HBi⟩
      iframe HR
      iexists ℓ', iprop(Mem.cnode ℓ (.adt T (τs.map ι.shapeOf)) n (υs.map (shareIn ι)).length ∗ X), g'
      have hc : iprop(Mem.cnode ℓ (.adt T (τs.map ι.shapeOf)) n (υs.map (shareIn ι)).length ∗ X) ⊢
          crossed (GF := GF) ℓ (Proj.consField T n f :: P) ℓ' := by
        rw [crossed]
        iintro ⟨Hn, HX⟩
        iexists τs.map ι.shapeOf, (υs.map (shareIn ι)).length
        isplitr
        · ipureintro; exact hf'
        iframe Hn
        iapply hX.1; iexact HX
      iapply (pure_andI ⟨hc, by
            obtain ⟨Δ, σ, hw, hsh⟩ := hsa
            have hL : ι.layoutOf (.cons T n τs υs) = .base (BC.Shape.adt T (τs.map ι.shapeOf)) := by
              rw [← layout_shareIn, shareIn_cons]; rfl
            iintro ⟨⟨-, HX⟩, HL⟩
            rw [hL]
            ihave HL := (Mem.laid_cfield (GF := GF) (Loc := PLoc) (ℓ := ℓ)
              (conLay_cons (GF := GF) (D := D) hw hsh hf)) $$ HL
            iapply hX.2.1
            iframe, .inr (rdBy_head (D := D) hc)⟩)
      isplitl [Hn HX]
      · iapply (liftI_sepT (GF := GF)).mpr; iframe Hn; iexact HX
      isplitl [HO]
      · iexact HO
      iapply (quietBy_close_only (fun _ => rdBy_sep) ?_) $$ HBi HB
      iintro ⟨HBi, HB⟩ %τn %τo %⟨hw, hl, hs⟩ HNX HN
      ihave ⟨Hn, HX⟩ := (liftI_sepT (GF := GF)).mp $$ HNX
      obtain ⟨υ₁, rfl, hw'⟩ := write_cons_inv hf hw
      ihave HBi := HBi $$ %τn %υ₁ %⟨hw', hl, hs⟩ HX HN
      imod HBi
      imodintro
      rw [ownO_none]
      rw [shareIn_cons, List.map_set]
      ispecialize HB $$ %(shareIn ι υ₁) Hn HBi
      iexact HB
  | immut => exact (hk' rfl).elim
  | deref β => exact (hd β rfl).elim

theorem leads_deref {S : PL.State} {ℓ ℓ₁ ℓ' : PLoc} {P : List Proj}
    (hptr : ∃ τ τ', PL.Logic.StateReadC S ℓ.path ℓ.kind.tags (.ptr ℓ₁.path τ) ∧ PL.IsPointerOf D τ τ' ∧
      ∀ v_b, PL.Logic.StateReadC S ℓ₁.path ℓ₁.kind.tags v_b → v_b.Compatible D τ')
    (h : Leads D S ℓ₁ P ℓ') : Leads D S ℓ (.deref :: P) ℓ' := by
  intro v' hv'
  obtain ⟨v₁, hv₁, he⟩ := h v' hv'
  obtain ⟨τ, τ', hr, hp, hc⟩ := hptr
  exact ⟨_, hr, .deref rfl rfl hv₁.read hp (hc v₁ hv₁) he⟩

theorem leads_cons {S : PL.State} {ℓ ℓ' : PLoc} {T : String} {c m i : Nat} {P : List Proj}
    (hsh : ∃ u τs, PL.Logic.StateReadC S ℓ.path ℓ.kind.tags u ∧ BorrowCheck.PL.Logic.shapeOf u = some (.adt T c τs m))
    (hi : i < m)
    (h : Leads D S (Mem.cfield GF ℓ c i) P ℓ') : Leads D S ℓ (.consField T c i :: P) ℓ' := by
  intro v' hv'
  obtain ⟨v₁, hv₁, he⟩ := h v' hv'
  obtain ⟨u, τs, hu, hs⟩ := hsh
  obtain ⟨vs, rfl, hl⟩ := BorrowCheck.PL.Logic.shapeOf_eq_some hs
  simp only [BorrowCheck.PL.Logic.Shape.build, BorrowCheck.PL.Logic.Shape.arity] at hu hl
  subst hl
  obtain rfl := (PL.Logic.StateReadC.deterministic hv₁ (stateReadC_cfield hu hi)).2
  exact ⟨_, hu, .fieldAdt rfl hi rfl he⟩

/-- The head of a constructor is read against PL's state. -/
theorem cnode_shape {S : PL.State} {ℓ : PLoc} {T : String} {ss : List BC.Shape} {c m : Nat} :
    BorrowCheck.PL.Logic.stateInterp D S ∗ Mem.cnode (GF := GF) ℓ (.adt T ss) c m ⊢
      BorrowCheck.PL.Logic.stateInterp D S ∗ Mem.cnode (GF := GF) ℓ (.adt T ss) c m ∗
        ⌜∃ u τs, PL.Logic.StateReadC S ℓ.path ℓ.kind.tags u ∧ BorrowCheck.PL.Logic.shapeOf u = some (.adt T c τs m)⌝ := by
  iintro ⟨HS, Hn⟩
  icases (show Mem.cnode (GF := GF) ℓ (.adt T ss) c m ⊢
      iprop(∃ T' τs, ⌜IsConOf D (.adt T ss) c T' τs⌝ ∗ BorrowCheck.PL.Logic.shapeAt ℓ.kind ℓ.path (.adt T' c τs m))
      from .rfl) $$ Hn with ⟨%T', %τs, %hcon, Hn⟩
  icases +keep BorrowCheck.PL.Logic.shapeAt_readC (D := D) (S := S) (k := ℓ.kind) (π := ℓ.path)
    (s := .adt T' c τs m) $$ HS Hn with %hsh
  obtain rfl : T = T' := (isConOf_name hcon).symm
  iframe HS
  isplitl [Hn]
  · iapply (show iprop(∃ T'' τs', ⌜IsConOf D (.adt T ss) c T'' τs'⌝ ∗
        BorrowCheck.PL.Logic.shapeAt ℓ.kind ℓ.path (.adt T'' c τs' m)) ⊢ Mem.cnode (GF := GF) ℓ (.adt T ss) c m
      from .rfl)
    iexists T, τs
    iframe Hn
    ipureintro; exact hcon
  · ipureintro
    obtain ⟨u, hu, hs⟩ := hsh
    exact ⟨u, τs, hu, hs⟩

/-- `derefBox` at the capability `immut`. -/
theorem placeI_derefBox_immut (hE : ClExists GF CI interpI) (h₁ : v = .box τ) (h₂ : ps = Proj.deref :: P)
    (h₃ : ps' = PathElem.deref :: Pi) (_ : Ty.PlaceProj Γ τ P .immut τ' Pi)
    (ih : SemPlaceI GF D Γ τ P .immut τ' Pi) : SemPlaceI GF D Γ v ps .immut τ' ps' := by
  subst h₁ h₂ h₃
  have pre : ∀ ι : Interp CAtom, (PathElem.deref ∈ PathElem.deref :: Pi → (Ty.box τ).ValidLifetimes Γ ∧
      BoxSolid ι (.box τ)) → (shareIn ι τ).silent (fun _ => true) = false ∧
      (PathElem.deref ∈ Pi → τ.ValidLifetimes Γ ∧ BoxSolid ι τ) := fun ι hv => by
    obtain ⟨hvl, hbs⟩ := hv List.mem_cons_self
    obtain ⟨hsol, hbs'⟩ : (shareIn ι τ).silent (fun _ => true) = false ∧ BoxSolid ι τ := by
      cases hbs with | box h₁ h₂ => exact ⟨h₁, h₂⟩
    exact ⟨hsol, fun _ => ⟨by simpa only [Ty.ValidLifetimes, Ty.allLifetimes] using hvl, hbs'⟩⟩
  refine SemPlaceI.mkRd (fun ι F ℓ Bk R S hv => ?_) (fun ι F ℓ Bk R hv => ?_)
  rotate_left
  · obtain ⟨hsol, hv'⟩ := pre ι hv
    rw [shareIn_box]
    have hX := (seen_ptr_box (GF := GF) (Bk := Bk) (b := BC.Shape.box (ι.shapeOf τ)) (ℓ := ℓ) (τ := shareIn ι τ)
      (FromBC.isRef_box _))
    iintro HCl
    ihave HCl := (clGo_mono ((sep_mono_left hX).trans (IslandsG.upd_frame_r (interp := interpI)))) $$ HCl
    imod clGo_run $$ HCl with HCl
    ihave HCl := (clGo_mono sep_exists_right.mp) $$ HCl
    ihave ⟨%ℓ₁, HCl⟩ := (clGo_exists hE) $$ HCl
    ihave HCl := (clGo_mono sep_assoc.mp) $$ HCl
    ihave HCl := clGo_mono (Q := iprop(RawI.seenI Bk (shareIn ι τ) ℓ₁ ∗ R)) (by
      iintro ⟨Hp, HW, HR⟩
      iframe HR
      iapply HW; iexact Hp) $$ HCl
    iapply (ih.rdG ι F ℓ₁ Bk R hv')
    iexact HCl
  obtain ⟨hsol, hv'⟩ := pre ι hv
  rw [shareIn_box]
  have hX := (seen_ptr_box (GF := GF) (Bk := Bk) (b := BC.Shape.box (ι.shapeOf τ)) (ℓ := ℓ) (τ := shareIn ι τ)
    (FromBC.isRef_box _))
  iintro ⟨HS, HCl⟩
  ihave HCl := (clGo_mono ((sep_mono_left hX).trans (IslandsG.upd_frame_r (interp := interpI)))) $$ HCl
  imod clGo_run $$ HCl with HCl
  ihave HCl := (clGo_mono sep_exists_right.mp) $$ HCl
  ihave ⟨%ℓ₁, HCl⟩ := (clGo_exists hE) $$ HCl
  ihave HCl := (clGo_mono sep_assoc.mp) $$ HCl
  icases clGo_embed.mp $$ HCl with ⟨Hp, HCl⟩
  icases +keep (ptr_deref (D := D) (S := S)) $$ HS Hp with %hptr
  ihave HCl := clGo_embed.mpr $$ [Hp HCl]
  · isplitl [Hp]; iexact Hp; iexact HCl
  ihave HCl := clGo_mono (Q := iprop(RawI.seenI Bk (shareIn ι τ) ℓ₁ ∗ R)) (by
    iintro ⟨Hp, HW, HR⟩
    iframe HR
    iapply HW; iexact Hp) $$ HCl
  imod (ih.rdS ι F ℓ₁ Bk R S hv') $$ [HS HCl] with ⟨HS, HCl⟩
  · iframe HS HCl
  imodintro
  iframe HS
  iapply (clGo_mono (sep_mono_left (exists_elim fun (z : {ℓ' : PLoc // Leads D S ℓ₁ P ℓ'}) => exists_intro
    (Ψ := fun z : {ℓ' : PLoc // Leads D S ℓ (Proj.deref :: P) ℓ'} => RawI.seenI Bk (shareIn ι τ') z.1)
    ⟨z.1, leads_deref hptr z.2⟩)))
  iexact HCl

/-- `fieldCons` at the capability `immut`. -/
theorem placeI_fieldCons_immut {T : String} {n : Nat} {τs υs : List Ty} {f : Nat} (h₁ : v = .cons T n τs υs)
    (h₂ : ps = Proj.consField T n f :: P) (h₃ : ps' = PathElem.field f :: Pi) (hf : f < υs.length)
    (_ : Ty.PlaceProj Γ υs[f] P .immut τ' Pi) (ih : SemPlaceI GF D Γ υs[f] P .immut τ' Pi) :
    SemPlaceI GF D Γ v ps .immut τ' ps' := by
  subst h₁ h₂ h₃
  have pre : ∀ ι : Interp CAtom, (PathElem.deref ∈ PathElem.field f :: Pi → (Ty.cons T n τs υs).ValidLifetimes Γ ∧
      BoxSolid ι (.cons T n τs υs)) → PathElem.deref ∈ Pi → υs[f].ValidLifetimes Γ ∧ BoxSolid ι υs[f] :=
    fun ι hv h => by
      obtain ⟨hl, hb⟩ := hv (List.mem_cons_of_mem _ h)
      simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hl
      cases hb with | cons hb => exact ⟨hl _ (List.getElem_mem hf), hb _ (List.getElem_mem hf)⟩
  refine SemPlaceI.mkRd (fun ι F ℓ Bk R S hv => ?_) (fun ι F ℓ Bk R hv => ?_)
  rotate_left
  · have hv' := pre ι hv
    have hf' : f < (υs.map (shareIn ι)).length := by simpa using hf
    have hget : (υs.map (shareIn ι))[f] = shareIn ι υs[f] := List.getElem_map ..
    rw [shareIn_cons]
    iintro HCl
    ihave HCl := (clGo_mono ((sep_mono_left (seen_cfield (GF := GF) (Bk := Bk) (ℓ := ℓ)
      (b := BC.Shape.adt T (τs.map ι.shapeOf)) (n := n) hf')).trans
      (IslandsG.upd_frame_r (interp := interpI)))) $$ HCl
    imod clGo_run $$ HCl with HCl
    ihave HCl := (clGo_mono sep_assoc.mp) $$ HCl
    rw [hget]
    ihave HCl := clGo_mono (Q := iprop(RawI.seenI Bk (shareIn ι υs[f]) (Mem.cfield GF ℓ n f) ∗ R)) (by
      iintro ⟨Hn, HW, HR⟩
      iframe HR
      iapply HW; iexact Hn) $$ HCl
    iapply (ih.rdG ι F (Mem.cfield GF ℓ n f) Bk R hv')
    iexact HCl
  have hv' := pre ι hv
  have hf' : f < (υs.map (shareIn ι)).length := by simpa using hf
  have hget : (υs.map (shareIn ι))[f] = shareIn ι υs[f] := List.getElem_map ..
  rw [shareIn_cons]
  iintro ⟨HS, HCl⟩
  ihave HCl := (clGo_mono ((sep_mono_left (seen_cfield (GF := GF) (Bk := Bk) (ℓ := ℓ)
    (b := BC.Shape.adt T (τs.map ι.shapeOf)) (n := n) hf')).trans
    (IslandsG.upd_frame_r (interp := interpI)))) $$ HCl
  imod clGo_run $$ HCl with HCl
  ihave HCl := (clGo_mono sep_assoc.mp) $$ HCl
  icases clGo_embed.mp $$ HCl with ⟨Hn, HCl⟩
  icases (cnode_shape (D := D) (S := S)) $$ [HS Hn] with ⟨HS, Hn, %hsh⟩
  · iframe
  ihave HCl := clGo_embed.mpr $$ [Hn HCl]
  · isplitl [Hn]; iexact Hn; iexact HCl
  rw [hget]
  ihave HCl := clGo_mono (Q := iprop(RawI.seenI Bk (shareIn ι υs[f]) (Mem.cfield GF ℓ n f) ∗ R)) (by
    iintro ⟨Hn, HW, HR⟩
    iframe HR
    iapply HW; iexact Hn) $$ HCl
  imod (ih.rdS ι F (Mem.cfield GF ℓ n f) Bk R S hv') $$ [HS HCl] with ⟨HS, HCl⟩
  · iframe HS HCl
  imodintro
  iframe HS
  iapply (clGo_mono (sep_mono_left (exists_elim fun (z : {ℓ' : PLoc // Leads D S (Mem.cfield GF ℓ n f) P ℓ'}) =>
    exists_intro (Ψ := fun z : {ℓ' : PLoc // Leads D S ℓ (Proj.consField T n f :: P) ℓ'} =>
      RawI.seenI Bk (shareIn ι τ') z.1) ⟨z.1, leads_cons hsh (by simpa using hf) z.2⟩)))
  iexact HCl

end BorrowCheck.BL.RulesI
