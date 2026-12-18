module

public import BorrowCheck.BL.Typing.RuleOpI
public import BorrowCheck.BL.Typing.RuleConsI
public import BorrowCheck.BL.Typing.RuleEntryI
public import BorrowCheck.BL.Typing.RuleAssignI
public import BorrowCheck.BL.Typing.RuleReorgI
public import BorrowCheck.BL.Typing.CallStep

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: Eval-Call, what its pieces share: the callee's naming and what a callee returns. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS wp wpB curEnv stateInterp pointsTo)
open Iris Iris.BI

theorem callAct_mem {f_d : FunDecl} {αs : List Lifetime} (hα : αs.length = f_d.lifetimes.length) {α : Lifetime}
    (h : α ∈ f_d.lifetimes) : ∃ i, ∃ hi : i < αs.length, callAct f_d αs α = αs[i] := by
  obtain ⟨j, hj⟩ : ∃ j, f_d.lifetimes.findIdx? (fun β => decide (β = α)) = some j :=
    Option.isSome_iff_exists.1 (by rw [List.findIdx?_isSome]; exact List.any_eq_true.2 ⟨α, h, by simp⟩)
  have hjl : j < αs.length := hα ▸ (List.findIdx?_eq_some_iff_getElem.1 hj).1
  exact ⟨j, hjl, by simp [callAct, hj, List.getElem?_eq_getElem hjl]⟩

/-- The callee's naming is the clock's naming of a call. -/
theorem subst_call_lft_eq {ι : Interp CAtom} {f_d : FunDecl} (hc : LftOk f_d) {αs : List Lifetime} {τs : List Ty}
    (hα : αs.length = f_d.lifetimes.length) :
    (ι.subst (f_d.substParams (αs.map some) τs)).lft = callLft ι (callAct f_d αs) (f_d.lftCtx hc).live := by
  funext a
  rcases a with _ | γ
  · rfl
  · rw [subst_call_lft hα]
    simp [callLft, callNaming, FunDecl.lftCtx]

section EnvExHalf

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]

local notation "T" => tProp GF CI

private theorem bigSepL_exAtom_emp_true {P : T} :
    P ⊢@{T} ([∗list] a ∈ ([] : List Atom), Timed.liftI (IslandsExTok.ExAtom a)) ∗ True :=
  emp_sep.2.trans (sep_mono (BigSepL.bigSepL_nil (Φ := fun _ a => (Timed.liftI (IslandsExTok.ExAtom a) : T))).2 true_intro)

private theorem sep_exAtom_append_true {l₁ l₂ : List Atom} :
    (([∗list] a ∈ l₁, (Timed.liftI (IslandsExTok.ExAtom a) : T)) ∗ True) ∗
      (([∗list] a ∈ l₂, (Timed.liftI (IslandsExTok.ExAtom a) : T)) ∗ True) ⊢@{T}
      ([∗list] a ∈ (l₁ ++ l₂), (Timed.liftI (IslandsExTok.ExAtom a) : T)) ∗ True :=
  sep_sep_sep_comm.1.trans (sep_mono
    (BigSepL.bigSepL_append (Φ := fun _ a => (Timed.liftI (IslandsExTok.ExAtom a) : T))).2 true_intro)

private theorem bigSepL_exAtom_map : ∀ (xs : List CAtom),
    ([∗list] x ∈ xs, (Timed.liftI (IslandsExTok.ExAtom x.atom) : T)) ⊢@{T}
      ([∗list] a ∈ xs.map (fun x => x.atom), (Timed.liftI (IslandsExTok.ExAtom a) : T)) ∗ True
  | [] => by simp only [List.map_nil]; exact bigSepL_exAtom_emp_true
  | x :: xs => by
    simp only [List.map_cons]
    have h1 : ([∗list] y ∈ x :: xs, (Timed.liftI (IslandsExTok.ExAtom y.atom) : T)) ⊣⊢@{T}
        Timed.liftI (IslandsExTok.ExAtom x.atom) ∗ [∗list] y ∈ xs, (Timed.liftI (IslandsExTok.ExAtom y.atom) : T) :=
      BigSepL.bigSepL_cons
    have h2 : ([∗list] a ∈ x.atom :: xs.map (fun y => y.atom), (Timed.liftI (IslandsExTok.ExAtom a) : T)) ⊣⊢@{T}
        Timed.liftI (IslandsExTok.ExAtom x.atom) ∗
          [∗list] a ∈ xs.map (fun y => y.atom), (Timed.liftI (IslandsExTok.ExAtom a) : T) :=
      BigSepL.bigSepL_cons
    exact h1.1.trans <| (sep_mono_right (bigSepL_exAtom_map xs)).trans <| sep_assoc.2.trans (sep_mono_left h2.2)

mutual
private theorem rawI_at_exAtoms : ∀ (B₀ : Finset Atom) (σ : Share CAtom BCK BC.Shape) (ℓ : PLoc),
    rawI_at (GF := GF) B₀ σ ℓ ⊢@{T}
      ([∗list] a ∈ exAtoms σ, Timed.liftI (IslandsExTok.ExAtom a)) ∗ True
  | _, .val _, _ => by simp only [exAtoms]; exact bigSepL_exAtom_emp_true
  | _, .empty _, _ => by simp only [exAtoms]; exact bigSepL_exAtom_emp_true
  | _, .none _, _ => by simp only [exAtoms]; exact bigSepL_exAtom_emp_true
  | _, .fn _ _ _, _ => by simp only [exAtoms]; exact bigSepL_exAtom_emp_true
  | _, .nom _ _ _ _, _ => by simp only [exAtoms]; exact bigSepL_exAtom_emp_true
  | B₀, .tuple σs, ℓ => by
    rw [rawI_at, exAtoms]
    exact sep_elim_right.trans (rawsI_at_exAtoms B₀ σs _ 0)
  | B₀, .variant b alts, ℓ => by
    rw [rawI_at, exAtoms]
    exact rawAltsI_at_exAtoms B₀ alts b ℓ
  | B₀, .ptr b σ, ℓ => by
    rw [rawI_at, exAtoms]
    exact exists_elim fun ℓ' => sep_elim_right.trans (sep_elim_right.trans (and_elim_r.trans (rawI_at_exAtoms B₀ σ ℓ')))
  | B₀, .pin _ σ, ℓ => by
    rw [rawI_at, exAtoms]
    exact and_elim_r.trans (rawI_at_exAtoms B₀ σ ℓ)
  | B₀, .ex xs σ, ℓ => by
    cases σ with
    | variant b alts =>
      rw [rawI_at_ex_variant, exAtoms, exAtoms]
      refine Entails.trans ?_ sep_exAtom_append_true
      exact sep_mono (bigSepL_exAtom_map xs) (rawAltsI_at_exAtoms _ alts b ℓ)
    | _ =>
      rw [rawI_at_ex_other (by intro _ _ e; cases e)]
      exact false_elim
  | _, .life .none _ _, _ => by simp only [exAtoms]; exact bigSepL_exAtom_emp_true
  | _, .life .show _ _, _ => by simp only [exAtoms]; exact bigSepL_exAtom_emp_true
  | B₀, .life (.read U) a σ, ℓ => by
    cases σ with
    | none _ => simp only [exAtoms]; exact bigSepL_exAtom_emp_true
    | _ =>
      rw [rawI_at]
      · exact false_elim
      · intro _ e; cases e
  | B₀, .life (.edit C P) s σ, ℓ => by
    by_cases hn : ∃ L, σ = .none L
    · obtain ⟨L, rfl⟩ := hn
      simp only [exAtoms]; exact bigSepL_exAtom_emp_true
    · have hne : ∀ L, σ ≠ Share.none L := fun L e => hn ⟨L, e⟩
      rw [rawI_at_owner hne, exAtoms]
      have hdisj : ownerK_at (GF := GF) B₀ s.atom s P σ ℓ ⊢@{T}
          ([∗list] a ∈ exAtoms σ, Timed.liftI (IslandsExTok.ExAtom a)) ∗ True := by
        unfold ownerK_at
        refine or_elim (sep_elim_right.trans (rawI_at_exAtoms B₀ σ ℓ)) ?_
        refine exists_elim fun _ => exists_elim fun _ => exists_elim fun _ => exists_elim fun _ =>
          pure_elim_left fun ⟨heq, _⟩ => ?_
        rw [heq]; simp only [exAtoms]; exact bigSepL_exAtom_emp_true
      exact sep_elim_right.trans <| (sep_mono true_intro hdisj).trans <|
        sep_comm.1.trans (sep_assoc.1.trans (sep_mono_right true_intro))
termination_by _ σ _ => 3 * σ.size
decreasing_by all_goals simp only [Share.size]; omega

private theorem rawsI_at_exAtoms : ∀ (B₀ : Finset Atom) (σs : List (Share CAtom BCK BC.Shape)) (f : Nat → PLoc) (k : Nat),
    rawsI_at (GF := GF) B₀ σs f k ⊢@{T}
      ([∗list] a ∈ exAtomsList σs, Timed.liftI (IslandsExTok.ExAtom a)) ∗ True
  | _, [], _, _ => by rw [exAtomsList]; exact bigSepL_exAtom_emp_true
  | B₀, σ :: σs, f, k => by
    rw [rawsI_at, exAtomsList]
    exact (sep_mono (rawI_at_exAtoms B₀ σ (f k)) (rawsI_at_exAtoms B₀ σs f (k + 1))).trans sep_exAtom_append_true
termination_by _ σs _ _ => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega

private theorem rawAltsI_at_exAtoms : ∀ (B₀ : Finset Atom) (alts : List (Nat × List (Share CAtom BCK BC.Shape)))
    (b : BC.Shape) (ℓ : PLoc),
    rawAltsI_at (GF := GF) B₀ alts b ℓ ⊢@{T}
      ([∗list] a ∈ exAtomsAlts alts, Timed.liftI (IslandsExTok.ExAtom a)) ∗ True
  | _, [], _, _ => by rw [rawAltsI_at]; exact false_elim
  | B₀, [(n, σs)], b, ℓ => by
    rw [rawAltsI_at, exAtomsAlts, exAtomsAlts, List.append_nil]
    exact sep_elim_right.trans (rawsI_at_exAtoms B₀ σs _ 0)
  | _, _ :: _ :: _, _, _ => by rw [rawAltsI_at]; exact false_elim
termination_by _ alts _ _ => 3 * Share.altsSize alts + 2
decreasing_by simp only [Share.altsSize]; omega
end

private theorem rawI_exAtoms (σ : Share CAtom BCK BC.Shape) (ℓ : PLoc) :
    rawI (GF := GF) σ ℓ ⊢@{T} ([∗list] a ∈ exAtoms σ, Timed.liftI (IslandsExTok.ExAtom a)) ∗ True := by
  rw [← rawI_at_empty]; exact rawI_at_exAtoms ∅ σ ℓ

private theorem bigSepL_exAtom_nodup : ∀ (l : List Atom),
    ([∗list] a ∈ l, (Timed.liftI (IslandsExTok.ExAtom a) : T)) ⊢@{T} ⌜l.Nodup⌝
  | [] => pure_intro List.nodup_nil
  | a :: l => by
    by_cases h : a ∈ l
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
      have hget : l[i]? = some l[i] := List.getElem?_eq_getElem hi
      have hfalse : iprop((Timed.liftI (IslandsExTok.ExAtom l[i]) : T) ∗ Timed.liftI (IslandsExTok.ExAtom l[i])) ⊢@{T} False :=
        Timed.liftI_sep.2.trans <| (Timed.liftI_mono (IslandsExTok.exAtom_excl l[i])).trans <|
          (Timed.lift_mono Graded.embed_pure).trans Timed.lift_pure.1
      refine BigSepL.bigSepL_cons.1.trans ?_
      refine (sep_mono_right (BigSepL.bigSepL_lookup_acc hget).1).trans ?_
      refine sep_assoc.2.trans ?_
      exact (sep_mono_left hfalse).trans (sep_elim_left.trans false_elim)
    · refine BigSepL.bigSepL_cons.1.trans (sep_elim_right.trans ?_)
      exact (bigSepL_exAtom_nodup l).trans (pure_mono fun hnd => List.nodup_cons.2 ⟨h, hnd⟩)

private theorem list_perm_toFinset_toList {l : List Atom} (hnd : l.Nodup) :
    l.Perm l.toFinset.toList :=
  (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).2 fun a => by simp

/-- The finite set of directly owned existential atoms lent across a call frame from witness shares `σs`. -/
def envExAtoms (σs : List (Share CAtom BCK BC.Shape)) : Finset Atom :=
  (σs.flatMap exAtoms).toFinset

/-- Caller's remaining environment with half of every directly owned `ExAtom` lent out, wrapped in `noBusyOnly`. -/
def envHalfI (η : String → PLoc) (ι : Interp CAtom) (Ω : Env) (σs : List (Share CAtom BCK BC.Shape)) : T :=
  IslandsI.noBusyOnly
    ([∗list] p;σ ∈ Ω.bindings;σs,
      iprop(SatF (GF := GF) (σ, η p.1) (shareIn ι p.2, η p.1) ∗ rawI_half (GF := GF) σ (η p.1)))

private theorem stable_noBusyOnly {P : T} (h : Timed.Stable P) : Timed.Stable (IslandsI.noBusyOnly P) :=
  fun w f => Timed.hence_intro_at fun _ hv =>
    and_intro and_elim_l (and_elim_r.trans ((Timed.at₂ h w f).trans (Timed.hence_at_le hv)))

private theorem bigSepL2_half_stable {η : String → PLoc} {ι : Interp CAtom} :
    ∀ {l : List (String × Ty)} {σs : List (Share CAtom BCK BC.Shape)},
    Timed.Stable ([∗list] p;σ ∈ l;σs,
      iprop(SatF (GF := GF) (σ, η p.1) (shareIn ι p.2, η p.1) ∗ rawI_half (GF := GF) σ (η p.1)))
  | [], [] => by
    have e : ([∗list] p;σ ∈ ([] : List (String × Ty));([] : List (Share CAtom BCK BC.Shape)),
        iprop(SatF (GF := GF) (σ, η p.1) (shareIn ι p.2, η p.1) ∗ rawI_half (GF := GF) σ (η p.1))) = iprop(emp) := rfl
    rw [e]; exact Timed.stable_emp
  | [], _ :: _ => Timed.stable_pure
  | _ :: _, [] => Timed.stable_pure
  | p :: l, σ :: σs => by
    have hcons : ([∗list] q;τ ∈ (p :: l);(σ :: σs),
        iprop(SatF (GF := GF) (τ, η q.1) (shareIn ι q.2, η q.1) ∗ rawI_half (GF := GF) τ (η q.1))) ⊣⊢@{T}
        iprop((SatF (GF := GF) (σ, η p.1) (shareIn ι p.2, η p.1) ∗ rawI_half (GF := GF) σ (η p.1)) ∗
          [∗list] q;τ ∈ l;σs,
            iprop(SatF (GF := GF) (τ, η q.1) (shareIn ι q.2, η q.1) ∗ rawI_half (GF := GF) τ (η q.1))) :=
      BigSepL2.bigSepL2_cons
    have hst : Timed.Stable iprop((SatF (GF := GF) (σ, η p.1) (shareIn ι p.2, η p.1) ∗
          rawI_half (GF := GF) σ (η p.1)) ∗
        [∗list] q;τ ∈ l;σs,
          iprop(SatF (GF := GF) (τ, η q.1) (shareIn ι q.2, η q.1) ∗ rawI_half (GF := GF) τ (η q.1))) :=
      Timed.stable_sep (Timed.stable_sep satF_stable (rawI_half_stable σ (η p.1)))
        (bigSepL2_half_stable (η := η) (ι := ι) (l := l) (σs := σs))
    exact hcons.1.trans (hst.trans (Timed.hence_mono hcons.2))

theorem envHalfI_stable {η : String → PLoc} {ι : Interp CAtom} {Ω : Env} {σs : List (Share CAtom BCK BC.Shape)} :
    Timed.Stable (envHalfI (GF := GF) η ι Ω σs) :=
  stable_noBusyOnly (bigSepL2_half_stable (η := η) (ι := ι))

theorem envHalfI_noBusy {η : String → PLoc} {ι : Interp CAtom} {Ω : Env} {σs : List (Share CAtom BCK BC.Shape)} :
    NoBusyT (envHalfI (GF := GF) η ι Ω σs) :=
  Timed.only_idem.2

private theorem bigSepL2_half_bindsSub {η : String → PLoc} {ι : Interp CAtom} :
    ∀ {l : List (String × Ty)} {σs : List (Share CAtom BCK BC.Shape)},
    IslandsI.BindsSub (envExAtoms σs) ([∗list] p;σ ∈ l;σs,
      iprop(SatF (GF := GF) (σ, η p.1) (shareIn ι p.2, η p.1) ∗ rawI_half (GF := GF) σ (η p.1)))
  | [], [] => bindsSub_emp
  | [], _ :: _ => fun _ _ => false_elim
  | _ :: _, [] => fun _ _ => false_elim
  | p :: l, σ :: σs => by
    have hcons : ([∗list] q;τ ∈ (p :: l);(σ :: σs),
        iprop(SatF (GF := GF) (τ, η q.1) (shareIn ι q.2, η q.1) ∗ rawI_half (GF := GF) τ (η q.1))) ⊣⊢@{T}
        iprop((SatF (GF := GF) (σ, η p.1) (shareIn ι p.2, η p.1) ∗ rawI_half (GF := GF) σ (η p.1)) ∗
          [∗list] q;τ ∈ l;σs,
            iprop(SatF (GF := GF) (τ, η q.1) (shareIn ι q.2, η q.1) ∗ rawI_half (GF := GF) τ (η q.1))) :=
      BigSepL2.bigSepL2_cons
    have h1 : IslandsI.BindsSub (exAtoms σ).toFinset
        iprop(SatF (GF := GF) (σ, η p.1) (shareIn ι p.2, η p.1) ∗ rawI_half (GF := GF) σ (η p.1)) := by
      have hsat : IslandsI.BindsSub (∅ : Finset Atom) (SatF (GF := GF) (σ, η p.1) (shareIn ι p.2, η p.1)) :=
        only_zero_bindsSub Timed.only_affine
      exact bindsSub_mono (by simp) (bindsSub_sep hsat (rawI_half_bindsSub σ (η p.1)))
    have h2 : IslandsI.BindsSub (envExAtoms σs) ([∗list] q;τ ∈ l;σs,
        iprop(SatF (GF := GF) (τ, η q.1) (shareIn ι q.2, η q.1) ∗ rawI_half (GF := GF) τ (η q.1))) :=
      bigSepL2_half_bindsSub (η := η) (ι := ι) (l := l) (σs := σs)
    have hsub : (exAtoms σ).toFinset ∪ envExAtoms σs ⊆ envExAtoms (σ :: σs) := by
      simp [envExAtoms, List.flatMap_cons, List.toFinset_append]
    intro w f
    exact (hcons.1 w f).trans ((bindsSub_mono hsub (bindsSub_sep h1 h2)) w f)

theorem envHalfI_bindsSub {η : String → PLoc} {ι : Interp CAtom} {Ω : Env} {σs : List (Share CAtom BCK BC.Shape)} :
    IslandsI.BindsSub (envExAtoms σs) (envHalfI (GF := GF) η ι Ω σs) := by
  unfold envHalfI
  intro w f
  exact (Timed.only_elim w f).trans (bigSepL2_half_bindsSub (η := η) (ι := ι) w f)

private theorem envOwnI_open_witnesses {η : String → PLoc} {ι : Interp CAtom} :
    ∀ (l : List (String × Ty)),
    ([∗list] p ∈ l, RawI.ownI (GF := GF) (shareIn ι p.2) (η p.1)) ⊢@{T}
      ∃ σs : List (Share CAtom BCK BC.Shape),
        [∗list] p;σ ∈ l;σs, iprop(SatF (GF := GF) (σ, η p.1) (shareIn ι p.2, η p.1) ∗ rawI (GF := GF) σ (η p.1))
  | [] => by
    iintro _
    iexists []
    iempintro
  | p :: l => by
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨%σ, Hsat, Hraw⟩, Hrest⟩
    icases envOwnI_open_witnesses l $$ Hrest with ⟨%σs, Hrest⟩
    iexists σ :: σs
    iapply BigSepL2.bigSepL2_cons.2
    iframe Hsat Hraw Hrest

private theorem bigSepL2_raw_exAtoms {η : String → PLoc} {ι : Interp CAtom} :
    ∀ {l : List (String × Ty)} {σs : List (Share CAtom BCK BC.Shape)},
    ([∗list] p;σ ∈ l;σs, iprop(SatF (GF := GF) (σ, η p.1) (shareIn ι p.2, η p.1) ∗ rawI (GF := GF) σ (η p.1))) ⊢@{T}
      ([∗list] a ∈ σs.flatMap exAtoms, Timed.liftI (IslandsExTok.ExAtom a)) ∗ True
  | [], [] => bigSepL_exAtom_emp_true
  | [], _ :: _ => false_elim
  | _ :: _, [] => false_elim
  | p :: l, σ :: σs => by
    rw [List.flatMap_cons]
    refine BigSepL2.bigSepL2_cons.1.trans ?_
    exact (sep_mono (sep_elim_right.trans (rawI_exAtoms σ (η p.1)))
      (bigSepL2_raw_exAtoms (η := η) (ι := ι) (l := l) (σs := σs))).trans sep_exAtom_append_true

private theorem bigSepL2_raw_lend_exHalf {η : String → PLoc} {ι : Interp CAtom} :
    ∀ {l : List (String × Ty)} {σs : List (Share CAtom BCK BC.Shape)},
    ([∗list] p;σ ∈ l;σs, iprop(SatF (GF := GF) (σ, η p.1) (shareIn ι p.2, η p.1) ∗ rawI (GF := GF) σ (η p.1))) ⊣⊢@{T}
      ([∗list] a ∈ σs.flatMap exAtoms, Timed.liftI (IslandsExTok.ExHalf a)) ∗
        ([∗list] p;σ ∈ l;σs, iprop(SatF (GF := GF) (σ, η p.1) (shareIn ι p.2, η p.1) ∗ rawI_half (GF := GF) σ (η p.1)))
  | [], [] => by
    simp only [List.flatMap_nil]
    exact emp_sep.symm.trans (sep_congr (BigSepL.bigSepL_nil (Φ := fun _ a => (Timed.liftI (IslandsExTok.ExHalf a) : T))).symm .rfl)
  | [], _ :: _ => ⟨false_elim, sep_elim_right⟩
  | _ :: _, [] => ⟨false_elim, sep_elim_right⟩
  | p :: l, σ :: σs => by
    rw [List.flatMap_cons]
    have hcons₁ : ([∗list] q;τ ∈ (p :: l);(σ :: σs),
        iprop(SatF (GF := GF) (τ, η q.1) (shareIn ι q.2, η q.1) ∗ rawI (GF := GF) τ (η q.1))) ⊣⊢@{T}
        iprop((SatF (GF := GF) (σ, η p.1) (shareIn ι p.2, η p.1) ∗ rawI (GF := GF) σ (η p.1)) ∗
          [∗list] q;τ ∈ l;σs,
            iprop(SatF (GF := GF) (τ, η q.1) (shareIn ι q.2, η q.1) ∗ rawI (GF := GF) τ (η q.1))) :=
      BigSepL2.bigSepL2_cons
    have hcons₂ : ([∗list] q;τ ∈ (p :: l);(σ :: σs),
        iprop(SatF (GF := GF) (τ, η q.1) (shareIn ι q.2, η q.1) ∗ rawI_half (GF := GF) τ (η q.1))) ⊣⊢@{T}
        iprop((SatF (GF := GF) (σ, η p.1) (shareIn ι p.2, η p.1) ∗ rawI_half (GF := GF) σ (η p.1)) ∗
          [∗list] q;τ ∈ l;σs,
            iprop(SatF (GF := GF) (τ, η q.1) (shareIn ι q.2, η q.1) ∗ rawI_half (GF := GF) τ (η q.1))) :=
      BigSepL2.bigSepL2_cons
    have hhead : iprop(SatF (GF := GF) (σ, η p.1) (shareIn ι p.2, η p.1) ∗ rawI (GF := GF) σ (η p.1)) ⊣⊢@{T}
        iprop(([∗list] a ∈ exAtoms σ, Timed.liftI (IslandsExTok.ExHalf a)) ∗
          (SatF (GF := GF) (σ, η p.1) (shareIn ι p.2, η p.1) ∗ rawI_half (GF := GF) σ (η p.1))) :=
      (sep_congr .rfl (rawI_lend_exHalf σ (η p.1))).trans sep_left_comm
    have hrest := bigSepL2_raw_lend_exHalf (η := η) (ι := ι) (l := l) (σs := σs)
    exact hcons₁.trans <| (sep_congr hhead hrest).trans <|
      sep_sep_sep_comm.trans <| sep_congr
        (BigSepL.bigSepL_append (Φ := fun _ a => (Timed.liftI (IslandsExTok.ExHalf a) : T))).symm
        hcons₂.symm

private theorem bigSepL2_raw_noBusy {η : String → PLoc} {ι : Interp CAtom} :
    ∀ {l : List (String × Ty)} {σs : List (Share CAtom BCK BC.Shape)},
    NoBusyT ([∗list] p;σ ∈ l;σs, iprop(SatF (GF := GF) (σ, η p.1) (shareIn ι p.2, η p.1) ∗ rawI (GF := GF) σ (η p.1)))
  | [], [] => Timed.only_emp.2
  | [], _ :: _ => false_elim
  | _ :: _, [] => false_elim
  | p :: l, σ :: σs => by
    have hcons : ([∗list] q;τ ∈ (p :: l);(σ :: σs),
        iprop(SatF (GF := GF) (τ, η q.1) (shareIn ι q.2, η q.1) ∗ rawI (GF := GF) τ (η q.1))) ⊣⊢@{T}
        iprop((SatF (GF := GF) (σ, η p.1) (shareIn ι p.2, η p.1) ∗ rawI (GF := GF) σ (η p.1)) ∗
          [∗list] q;τ ∈ l;σs,
            iprop(SatF (GF := GF) (τ, η q.1) (shareIn ι q.2, η q.1) ∗ rawI (GF := GF) τ (η q.1))) :=
      BigSepL2.bigSepL2_cons
    exact hcons.1.trans <|
      (noBusyT_sep (noBusyT_sep Timed.only_affine (rawI_noBusy σ (η p.1)))
        (bigSepL2_raw_noBusy (η := η) (ι := ι) (l := l) (σs := σs))).trans (Timed.only_mono hcons.2)

private theorem bigSepL2_raw_close_ownI {η : String → PLoc} {ι : Interp CAtom} :
    ∀ {l : List (String × Ty)} {σs : List (Share CAtom BCK BC.Shape)},
    ([∗list] p;σ ∈ l;σs, iprop(SatF (GF := GF) (σ, η p.1) (shareIn ι p.2, η p.1) ∗ rawI (GF := GF) σ (η p.1))) ⊢@{T}
      ([∗list] p ∈ l, RawI.ownI (GF := GF) (shareIn ι p.2) (η p.1))
  | [], [] => .rfl
  | [], _ :: _ => false_elim
  | _ :: _, [] => false_elim
  | p :: l, σ :: σs => by
    have hcons : ([∗list] q;τ ∈ (p :: l);(σ :: σs),
        iprop(SatF (GF := GF) (τ, η q.1) (shareIn ι q.2, η q.1) ∗ rawI (GF := GF) τ (η q.1))) ⊣⊢@{T}
        iprop((SatF (GF := GF) (σ, η p.1) (shareIn ι p.2, η p.1) ∗ rawI (GF := GF) σ (η p.1)) ∗
          [∗list] q;τ ∈ l;σs,
            iprop(SatF (GF := GF) (τ, η q.1) (shareIn ι q.2, η q.1) ∗ rawI (GF := GF) τ (η q.1))) :=
      BigSepL2.bigSepL2_cons
    have hcons1 : ([∗list] q ∈ p :: l, RawI.ownI (GF := GF) (shareIn ι q.2) (η q.1)) ⊣⊢@{T}
        iprop(RawI.ownI (GF := GF) (shareIn ι p.2) (η p.1) ∗
          [∗list] q ∈ l, RawI.ownI (GF := GF) (shareIn ι q.2) (η q.1)) :=
      BigSepL.bigSepL_cons
    refine hcons.1.trans ?_
    refine (sep_mono ?_ (bigSepL2_raw_close_ownI (η := η) (ι := ι) (l := l) (σs := σs))).trans hcons1.2
    exact exists_intro (Ψ := fun σ => iprop(SatF (GF := GF) (σ, η p.1) (shareIn ι p.2, η p.1) ∗ rawI (GF := GF) σ (η p.1))) σ

private theorem sep_true_pure {P : T} {φ : Prop} (h : P ⊢@{T} ⌜φ⌝) : iprop(P ∗ True) ⊢@{T} ⌜φ⌝ :=
  fun w _ => Graded.sep_elim_at fun f₁ _ _ _ => (sep_mono_left (h w f₁)).trans sep_elim_left

/-- Split `ExHalf` tokens off caller's remaining environment `envOwnI Ω`, leaving `Stable` / `NoBusyT` /
    `BindsSub (envExAtoms σs)` remainder `envHalfI Ω σs`. -/
theorem envOwnI_lend_exHalf (η : String → PLoc) (ι : Interp CAtom) (Ω : Env) :
    envOwnI GF D η ι Ω ⊢@{T}
      ∃ σs : List (Share CAtom BCK BC.Shape),
        ⌜(σs.flatMap exAtoms).Nodup⌝ ∧
        (([∗list] a ∈ (envExAtoms σs).toList, Timed.liftI (IslandsExTok.ExHalf a)) ∗
          envHalfI (GF := GF) η ι Ω σs) := by
  unfold envOwnI envHalfI
  refine (envOwnI_open_witnesses Ω.bindings).trans (exists_mono fun σs => ?_)
  have hnd : ([∗list] p;σ ∈ Ω.bindings;σs,
      iprop(SatF (GF := GF) (σ, η p.1) (shareIn ι p.2, η p.1) ∗ rawI (GF := GF) σ (η p.1))) ⊢@{T}
      ⌜(σs.flatMap exAtoms).Nodup⌝ :=
    (bigSepL2_raw_exAtoms (η := η) (ι := ι)).trans (sep_true_pure (bigSepL_exAtom_nodup _))
  refine (and_intro hnd .rfl).trans (pure_elim_left fun hnodup => ?_)
  refine and_intro (pure_intro hnodup) ?_
  refine (bigSepL2_raw_noBusy (η := η) (ι := ι)).trans ?_
  refine (Timed.only_mono (bigSepL2_raw_lend_exHalf (η := η) (ι := ι)).1).trans ?_
  refine Timed.only_sep.1.trans ?_
  refine sep_mono_left (Timed.only_elim.trans ?_)
  exact (BigSepL.bigSepL_perm (list_perm_toFinset_toList hnodup)).1

/-- Restore `envOwnI Ω` from returned `ExHalf` tokens and `envHalfI Ω σs`. -/
theorem envOwnI_restore_exHalf {η : String → PLoc} {ι : Interp CAtom} {Ω : Env}
    {σs : List (Share CAtom BCK BC.Shape)} (hnd : (σs.flatMap exAtoms).Nodup) :
    iprop(([∗list] a ∈ (envExAtoms σs).toList, Timed.liftI (IslandsExTok.ExHalf a)) ∗
      envHalfI (GF := GF) η ι Ω σs) ⊢@{T} envOwnI GF D η ι Ω := by
  unfold envOwnI envHalfI
  refine (sep_mono (BigSepL.bigSepL_perm (list_perm_toFinset_toList hnd)).2 Timed.only_elim).trans ?_
  exact (bigSepL2_raw_lend_exHalf (η := η) (ι := ι)).2.trans (bigSepL2_raw_close_ownI (η := η) (ι := ι))

end EnvExHalf

variable (GF : BundledGFunctors) [PLHeapGS GF] [WpGS GF] (D : DeclCtx) [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]

/-- What a callee entered through the bracket returns: the interfaces of the bracket, and its postcondition, whose
    frame carries the parked caller's rest (`envHalfI` + `J_base`) and any post-call fact `J_post`. -/
def callRetAt (E : PL.Env) (ι : Interp CAtom) (F : Iface) (Γ Γf : LftCtx) (ιf : Interp CAtom) (Ωm : Env)
    (J : tProp GF CI) (f_d : FunDecl) (hc : LftOk f_d) (E_f : PL.Env) : IProp GF :=
  iprop(∃ (F' : Iface) (bd : CallBracketData (interp := interpI) ι F Γ) (σf : Subst)
      (σs : List (Share CAtom BCK BC.Shape)) (J_post J_base : tProp GF CI),
    ⌜ReturnsAt (interp := interpI) ι Γ F Γf ιf F' bd ∧ AgreeI D f_d.tyVarCtx ιf σf F' ∧
      bd.H_halves = envExAtoms σs ∧ (σs.flatMap exAtoms).Nodup ∧
      Timed.Stable J_base ∧ (iprop(J_post ∗ J_base) ⊢@{tProp GF CI} J)⌝ ∗
    postI GF D σf E_f F' ιf
      iprop(J_post ∗ callParked (interp := interpI) bd iprop(envHalfI (GF := GF) (envLoc E) ι Ωm σs ∗ J_base))
      (retOutB D f_d hc) .return)

end BorrowCheck.BL.RulesI
