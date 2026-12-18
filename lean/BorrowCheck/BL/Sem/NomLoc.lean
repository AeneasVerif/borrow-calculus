module

public import BorrowCheck.BL.Sem.CodeLoc
public import BorrowCheck.BL.Spec.NomUnfold
public import BorrowCheck.BL.Spec.HerMap
public import BorrowCheck.BL.Spec.HerBudget

@[expose] public noncomputable section

/-! Located codes below a declared type: a head-normal witness below `T⟨αs, τs⟩` is a variant (or existential
    variant) of its shape, and one alternative of it is below the constructor type of its tag. -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open BorrowCheck.BC FromBC

variable {Loc : Type} [LocGeom Loc] [DecidableEq Loc] [Adts] {GF : BundledGFunctors} [IslandsTok GF (LCode Loc BCK Shape)]
  {D : DeclCtx} [AdtsDecls D] (hD : D.WellFormed) {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d)
  {αs : List (Option Lifetime)} {τs : List Ty} (hlen : τs.length = T_d.typeVars.length)
  {ι : Interp CAtom} {σ : Share CAtom BCK Shape} {ℓ : Loc}

local notation "TP" => tProp GF (LCode Loc BCK Shape)

section Adt

include hD hd hlen

/-- Below a declared type (with no existential constructors) is below the variant of its instantiated constructors. -/
theorem leF_adt_inst (hz : ∀ C ∈ T_d.constructors, C.exists = []) :
    leF (σ, ℓ) (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs), ℓ) ⊢@{TP}
      leF (σ, ℓ) (.variant (.adt T (τs.map ι.shapeOf)) (instAlts ι T_d αs τs), ℓ) := by
  have h : emp ⊢@{TP} leF ((shareIn ι (.adt T (αs.map LftVar.ofOpt) τs), ℓ) : LCode Loc BCK Shape)
      (.variant (.adt T (τs.map ι.shapeOf)) (instAlts ι T_d αs τs), ℓ) :=
    leF_of_spec (fun w => shareIn_adt_leHf_inst (w := w) hD hd hlen hz) rfl
  iintro #H
  iapply (leF_trans (GF := GF) (c' := ((shareIn ι (.adt T (αs.map LftVar.ofOpt) τs), ℓ) : LCode Loc BCK Shape)))
  isplitl []
  · iexact H
  · iapply h; iempintro

/-- Below a declared type with no existential constructors, a head-normal share is a variant of its shape or void. -/
theorem leF_adt_whnf (hz : ∀ C ∈ T_d.constructors, C.exists = []) :
    leF (σ, ℓ) (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs), ℓ) ∗ whnfN σ ⊢@{TP}
      ⌜σ.Void ∨ ∃ alts, σ = .variant (.adt T (τs.map ι.shapeOf)) alts⌝ :=
  (sep_mono_left (leF_adt_inst hD hd hlen hz)).trans leF_variant_whnf

omit hD hd hlen in
private theorem surface_ex {d : CAtom → Bool} {σ : Share CAtom BCK Shape} {ats : List CAtom} {b : Shape}
    {alts : List (Nat × List (Share CAtom BCK Shape))} (hs : σ.Surface d) (h : σ.hd d = .ex ats b alts) :
    σ = .ex ats (.variant b alts) ∨ σ.Void := by
  cases σ with
  | ex ats' τ =>
    cases τ with
    | variant b' alts' =>
      cases alts' with
      | nil => simp [Share.hd, Head.ofEx] at h
      | cons x xs =>
        simp only [Share.hd, Head.ofEx, Head.ex.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .inl rfl
    | _ => exact .inr trivial
  | pin => exact hs.elim
  | life π a τ =>
    simp only [Share.Surface] at hs
    rw [Share.hd_alive hs] at h
    cases π <;> simp only [Access.head] at h <;> (try split at h) <;> cases h
  | variant b' alts' => cases alts' <;> simp [Share.hd] at h
  | nom b' kc ats' σs =>
    simp only [Share.hd] at h
    cases eh : Leaf.unfoldEx b' kc ats' σs with
    | nil => rw [eh] at h; simp [Head.ofNomAlts] at h
    | cons _ _ => rw [eh] at h; simp only [Head.ofNomAlts] at h; split_ifs at h
  | _ => simp [Share.hd] at h

omit hD hd hlen in
private theorem surface_nom {d : CAtom → Bool} {σ : Share CAtom BCK Shape} {b : Shape}
    {nalts : List (NomAlt CAtom BCK Shape)} (hs : σ.Surface d) (h : σ.hd d = .nom b nalts) : σ.Void := by
  cases σ with
  | nom => trivial
  | pin => exact hs.elim
  | life π a τ =>
    simp only [Share.Surface] at hs
    rw [Share.hd_alive hs] at h
    cases π <;> simp only [Access.head] at h <;> (try split at h) <;> cases h
  | variant b' alts' => cases alts' <;> simp [Share.hd] at h
  | ex ats' τ =>
    simp only [Share.hd] at h
    cases eh : τ.hd d <;> rw [eh] at h <;> simp only [Head.ofEx] at h <;> cases h
  | _ => simp [Share.hd] at h

omit hD hd hlen in
/-- Below any declared type (with or without existential constructors), a head-normal share is void, a variant
    of its shape, or an existential variant of its shape. -/
theorem leF_adt_whnf_ex :
    leF (σ, ℓ) (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs), ℓ) ∗ whnfN σ ⊢@{TP}
      ⌜σ.Void ∨ (∃ alts, σ = .variant (.adt T (τs.map ι.shapeOf)) alts) ∨
        (∃ ats alts, σ = .ex ats (.variant (.adt T (τs.map ι.shapeOf)) alts))⌝ := by
  refine (sep_mono_left fact_elim).trans <| now_sep_now.trans <| now_elim fun w ⟨hle, hw⟩ => ?_
  have h := hle.2
  rw [shareIn_adt'] at h
  have m := ((leHf_iff.1 h).1 w le_rfl).1
  simp only [Share.hd] at m
  have hh : (∃ alts, σ.hd (Worlds.dead w) = .variant (.adt T (τs.map ι.shapeOf)) alts) ∨
      (∃ ats alts, σ.hd (Worlds.dead w) = .ex ats (.adt T (τs.map ι.shapeOf)) alts) ∨
      (∃ nalts, σ.hd (Worlds.dead w) = .nom (.adt T (τs.map ι.shapeOf)) nalts) ∨
      (∃ L, σ.hd (Worlds.dead w) = .absurd L) := by
    cases eh : Leaf.unfoldEx (Shape.adt T (τs.map ι.shapeOf)) (BCLeaf.args (ι.argSks τs))
        (ι.lft none :: αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι)) with
    | nil =>
      rw [eh] at m; simp only [Head.ofNomAlts] at m
      exact .inr (.inr (.inr (Head.isAbsurd_iff.1 (by cases e : σ.hd (Worlds.dead w) <;> simp_all [Head.Match, Head.isAbsurd]))))
    | cons x xs =>
      rw [eh] at m; simp only [Head.ofNomAlts] at m
      split_ifs at m with hz
      · rcases Head.match_variant.1 m with ⟨alts, e, -⟩ | ⟨L, e, -⟩
        · exact .inl ⟨alts, e⟩
        · exact .inr (.inr (.inr ⟨L, e⟩))
      · cases hab : (σ.hd (Worlds.dead w)).isAbsurd
        · rcases (Head.match_nom' hab).1 m with ⟨ats, alts, e, -⟩ | ⟨alts, e, -⟩ | ⟨nalts, e, -⟩
          · exact .inr (.inl ⟨ats, alts, e⟩)
          · exact .inl ⟨alts, e⟩
          · exact .inr (.inr (.inl ⟨nalts, e⟩))
        · exact .inr (.inr (.inr (Head.isAbsurd_iff.1 hab)))
  rcases hw.1 with hs | hs
  · rcases hh with ⟨alts, e⟩ | ⟨ats, alts, e⟩ | ⟨nalts, e⟩ | ⟨L, e⟩
    · exact (Share.surface_variant hs e).elim (fun e' => .inr (.inl ⟨alts, e'⟩)) .inl
    · exact (surface_ex hs e).elim (fun e' => .inr (.inr ⟨ats, alts, e'⟩)) .inl
    · exact .inl (surface_nom hs e)
    · exact .inl (Share.void_of_absurd hs hw.2 e)
  · have hσ : (σ.hd (Worlds.dead w)).silent (Worlds.dead w) = true := by rw [Share.hd_silent]; exact hs
    rcases hh with ⟨alts, e⟩ | ⟨ats, alts, e⟩ | ⟨nalts, e⟩ | ⟨L, e⟩ <;> simp [e, Head.silent] at hσ

/-- One plain alternative below any declared type (including mixed existential enums): its tag is a
    non-existential constructor, and it is below that constructor's type. -/
theorem leF_con_adt0 {n : Nat} {σs : List (Share CAtom BCK Shape)} :
    leF (.variant (.adt T (τs.map ι.shapeOf)) [(n, σs)], ℓ) (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs), ℓ) ⊢@{TP}
      ⌜n < T_d.constructors.length ∧ T_d.ctorExists n = []⌝ ∧
        leF (.variant (.adt T (τs.map ι.shapeOf)) [(n, σs)], ℓ)
          (shareIn ι (.cons T n τs ((T_d.ctor n).types.map (Ty.subst (T_d.substParams αs τs)))), ℓ) := by
  have key : ∀ w : World, w ⊩ .variant (.adt T (τs.map ι.shapeOf)) [(n, σs)] ≤ₕ
      shareIn ι (.adt T (αs.map LftVar.ofOpt) τs) →
      (n < T_d.constructors.length ∧ T_d.ctorExists n = []) ∧
        w ⊩ .variant (.adt T (τs.map ι.shapeOf)) [(n, σs)] ≤ₕ
          shareIn ι (.cons T n τs ((T_d.ctor n).types.map (Ty.subst (T_d.substParams αs τs)))) := by
    intro w h
    rw [shareIn_adt'] at h
    have m := ((leHf_iff.1 h).1 w le_rfl).1
    simp only [Share.hd] at m
    have halt : ∃ (alt : NomAlt CAtom BCK Shape) (h0 : alt.exCount = 0),
        alt ∈ Leaf.unfoldEx (Shape.adt T (τs.map ι.shapeOf)) (BCLeaf.args (ι.argSks τs))
          (ι.lft none :: αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι)) ∧
        alt.tag = n ∧ List.Forall₂ (LeHf w) σs (alt.inst0 h0) := by
      cases eh : Leaf.unfoldEx (Shape.adt T (τs.map ι.shapeOf)) (BCLeaf.args (ι.argSks τs))
          (ι.lft none :: αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι)) with
      | nil => rw [eh] at m; simp [Head.ofNomAlts, Head.Match] at m
      | cons x xs =>
        rw [eh] at m; simp only [Head.ofNomAlts] at m
        split_ifs at m with hz
        · obtain ⟨-, hv⟩ := m
          obtain ⟨a', ha', en, hf⟩ := hv (n, σs) (List.mem_singleton_self _)
          obtain ⟨alt, halt', h0, rfl⟩ := NomAlt.mem_toPlain_iff.1 ha'
          exact ⟨alt, h0, eh ▸ halt', en.symm, hf⟩
        · obtain ⟨-, hv⟩ := m
          obtain ⟨alt, halt', en, h0, hf⟩ := hv (n, σs) (List.mem_singleton_self _)
          exact ⟨alt, h0, eh ▸ halt', en.symm, hf⟩
    obtain ⟨alt, h0, hmem, htag, hf⟩ := halt
    rw [unfoldEx_shareIn_adt hd] at hmem
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.1 hmem
    have hi' : i < T_d.constructors.length := by simpa [declAltsEx] using hi
    have hge := declAltsEx_getElem T_d (τs.map ι.shapeOf) (ι.argSks τs) (ι.lft none)
      (αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι)) hi'
    rw [hge] at heq
    have hin : i = n := by rw [← htag, ← heq]
    subst hin
    have hc : T_d.constructors[i] = T_d.ctor i := by simp [TypeDecl.ctor, List.getElem?_eq_getElem hi']
    have h0' : T_d.constructors[i].exists.length = 0 := by rw [← h0, ← heq]
    have hex0 : T_d.ctorExists i = [] := by
      simp only [TypeDecl.ctorExists, ← hc]
      exact List.eq_nil_of_length_eq_zero h0'
    refine ⟨⟨hi', hex0⟩, ?_⟩
    have hinst : alt.inst0 h0 = (T_d.ctor i).types.map fun υ => shareIn ι (υ.subst (T_d.substParams αs τs)) := by
      obtain ⟨alt', h0', halt', htag', hinst'⟩ := unfoldEx_shareIn_adt_inst0 (ι := ι) hD hd hi' hlen hex0
      rw [unfoldEx_shareIn_adt hd] at halt'
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 halt'
      have hj' : j < T_d.constructors.length := by simpa [declAltsEx] using hj
      have hge' := declAltsEx_getElem T_d (τs.map ι.shapeOf) (ι.argSks τs) (ι.lft none)
        (αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι)) hj'
      have hji : j = i := by rw [← htag', hge']
      subst hji
      have heq' : alt = (declAltsEx T_d (τs.map ι.shapeOf) (ι.argSks τs) (ι.lft none)
          (αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι)))[j]'hj := by
        rw [hge']; exact heq.symm
      subst heq'
      exact hinst'
    rw [hinst] at hf
    rw [shareIn_cons, List.map_map]
    exact con_leHf_variant (List.mem_singleton_self _) hf
  refine and_intro (fact_elim.trans (now_elim fun w h => (key w h.2).1)) ?_
  exact fact_mono fun w h => ⟨rfl, (key w h.2).2⟩

/-- One alternative below a declared type: its tag is a constructor, and it is below that constructor's type. -/
theorem leF_con_adt {n : Nat} {σs : List (Share CAtom BCK Shape)} :
    leF (.variant (.adt T (τs.map ι.shapeOf)) [(n, σs)], ℓ) (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs), ℓ) ⊢@{TP}
      ⌜n < T_d.constructors.length⌝ ∧ leF (.variant (.adt T (τs.map ι.shapeOf)) [(n, σs)], ℓ)
        (shareIn ι (.cons T n τs ((T_d.ctor n).types.map (Ty.subst (T_d.substParams αs τs)))), ℓ) :=
  (leF_con_adt0 hD hd hlen).trans (and_mono_left (pure_mono And.left))

/-- One existential alternative below a declared type: its tag is an existential constructor whose arity
    matches `ats`, and its fields are below the constructor's fields instantiated at witness atoms `ats`. -/
theorem leF_ex_con_adt {ats : List CAtom} {n : Nat} {σs : List (Share CAtom BCK Shape)} :
    leF (.ex ats (.variant (.adt T (τs.map ι.shapeOf)) [(n, σs)]), ℓ)
        (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs), ℓ) ⊢@{TP}
      ⌜n < T_d.constructors.length ∧ 0 < (T_d.ctorExists n).length ∧ ats.length = (T_d.ctorExists n).length⌝ ∧
        ∀ (hlen_ats : ats.length = (T_d.ctorExists n).length),
          leF (.variant (.adt T (τs.map ι.shapeOf)) [(n, σs)], ℓ)
            (.variant (.adt T (τs.map ι.shapeOf))
              [(n, (T_d.ctor n).types.map
                (shareIn (declInterpExists ι T_d (T_d.ctor n) αs τs
                  (fun i => ats[i.1]'(hlen_ats.symm ▸ i.2)))))], ℓ) := by
  have key : ∀ w : World, w ⊩ .ex ats (.variant (.adt T (τs.map ι.shapeOf)) [(n, σs)]) ≤ₕ
      shareIn ι (.adt T (αs.map LftVar.ofOpt) τs) →
      (n < T_d.constructors.length ∧ 0 < (T_d.ctorExists n).length ∧ ats.length = (T_d.ctorExists n).length) ∧
        ∀ (hlen_ats : ats.length = (T_d.ctorExists n).length),
          w ⊩ .variant (.adt T (τs.map ι.shapeOf)) [(n, σs)] ≤ₕ
            .variant (.adt T (τs.map ι.shapeOf))
              [(n, (T_d.ctor n).types.map
                (shareIn (declInterpExists ι T_d (T_d.ctor n) αs τs
                  (fun i => ats[i.1]'(hlen_ats.symm ▸ i.2)))))] := by
    intro w h
    rw [shareIn_adt'] at h
    have m := ((leHf_iff.1 h).1 w le_rfl).1
    simp only [Share.hd, Head.ofEx] at m
    have halt : ∃ (alt : NomAlt CAtom BCK Shape) (hlen_alt : ats.length = alt.exCount),
        alt ∈ Leaf.unfoldEx (Shape.adt T (τs.map ι.shapeOf)) (BCLeaf.args (ι.argSks τs))
          (ι.lft none :: αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι)) ∧
        alt.tag = n ∧ 0 < alt.exCount ∧
        List.Forall₂ (LeHf w) σs (alt.instList ats hlen_alt) := by
      cases eh : Leaf.unfoldEx (Shape.adt T (τs.map ι.shapeOf)) (BCLeaf.args (ι.argSks τs))
          (ι.lft none :: αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι)) with
      | nil => rw [eh] at m; simp [Head.ofNomAlts, Head.Match] at m
      | cons x xs =>
        rw [eh] at m; simp only [Head.ofNomAlts] at m
        split_ifs at m with hz
        · simp [Head.Match] at m
        · obtain ⟨-, hv⟩ := m
          obtain ⟨alt, halt', en, hlen_alt, hpos, γs, has, hf⟩ := hv (n, σs) (List.mem_singleton_self _)
          refine ⟨alt, hlen_alt, eh ▸ halt', en.symm, hpos, ?_⟩
          have hmap : List.Forall₂ (LeHf w) (alt.inst γs) (alt.instList ats hlen_alt) := by
            simp only [NomAlt.inst, NomAlt.instList, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
            refine List.forall₂_same.2 fun t _ => map_leHf_map fun u hu x => ?_
            cases x with
            | inl i =>
              have hget := (List.forall₂_iff_get.1 has).2 i.1 (by simp [hlen_alt]) (by simp)
              have hdead := hget u hu
              simpa [Sum.elim] using hdead.symm
            | inr a => rfl
          exact List.forall₂_iff_get.2 ⟨hf.length_eq.trans hmap.length_eq, fun j h₁ h₂ =>
            leHf_trans ((List.forall₂_iff_get.1 hf).2 j h₁ (hf.length_eq ▸ h₁))
              ((List.forall₂_iff_get.1 hmap).2 j (hf.length_eq ▸ h₁) h₂)⟩
    obtain ⟨alt, hlen_alt, hmem, htag, hpos, hf⟩ := halt
    rw [unfoldEx_shareIn_adt hd] at hmem
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.1 hmem
    have hi' : i < T_d.constructors.length := by simpa [declAltsEx] using hi
    have hge := declAltsEx_getElem T_d (τs.map ι.shapeOf) (ι.argSks τs) (ι.lft none)
      (αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι)) hi'
    rw [hge] at heq
    have hin : i = n := by rw [← htag, ← heq]
    subst hin
    have hc : T_d.constructors[i] = T_d.ctor i := by simp [TypeDecl.ctor, List.getElem?_eq_getElem hi']
    have hlen_c : ats.length = (T_d.ctorExists i).length := by
      simp only [TypeDecl.ctorExists, ← hc]
      rw [hlen_alt, ← heq]
    have hpos_c : 0 < (T_d.ctorExists i).length := hlen_c ▸ hlen_alt ▸ hpos
    refine ⟨⟨hi', hpos_c, hlen_c⟩, fun hlen_ats => ?_⟩
    have hinst : alt.instList ats hlen_alt =
        (T_d.ctor i).types.map (shareIn (declInterpExists ι T_d (T_d.ctor i) αs τs
          (fun j => ats[j.1]'(hlen_ats.symm ▸ j.2)))) := by
      have hsub : ∀ (alt' : NomAlt CAtom BCK Shape) (e : alt' = ⟨i, T_d.constructors[i].exists.length,
          T_d.constructors[i].types.map (shareR
            (declLftEx T_d T_d.constructors[i] (ι.lft none)
              ((αs.map ι.lft ++ ι.argAtoms τs).take
                ((αs.map ι.lft ++ ι.argAtoms τs).length - declCodeLen (ι.argSks τs))))
            (declShp T_d (τs.map ι.shapeOf)) (declCk T_d (ι.argSks τs))
            (fun a => (declCa T_d (ι.argSks τs) (αs.map ι.lft ++ ι.argAtoms τs) a).map Sum.inr)
            (fun a => (declTy T_d (τs.map ι.shapeOf) (τs.map (shareIn ι)) a).map Sum.inr)
            fun _ _ => default)⟩) (hl' : ats.length = alt'.exCount),
          alt'.instList ats hl' = (T_d.ctor i).types.map
            (shareIn (declInterpExists ι T_d (T_d.ctor i) αs τs (fun j => ats[j.1]'(hlen_ats.symm ▸ j.2)))) := by
        intro alt' e hl'
        subst e
        unfold NomAlt.instList
        rw [declAltsEx_inst T_d (τs.map ι.shapeOf) (ι.argSks τs) (ι.lft none)
          (αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι)) hi' (fun j => ats[j.1]'(hl'.symm ▸ j.2))]
        have hEqC : ∀ (C : Constructor) (eC : C = T_d.ctor i) (hC : ats.length = C.exists.length),
            C.types.map (fun υ => shareR (declLftExists T_d C (ι.lft none)
              ((αs.map ι.lft ++ ι.argAtoms τs).take ((αs.map ι.lft ++ ι.argAtoms τs).length - declCodeLen (ι.argSks τs)))
              (fun j => ats[j.1]'(hC.symm ▸ j.2)))
              (declShp T_d (τs.map ι.shapeOf)) (declCk T_d (ι.argSks τs))
              (declCa T_d (ι.argSks τs) (αs.map ι.lft ++ ι.argAtoms τs))
              (declTy T_d (τs.map ι.shapeOf) (τs.map (shareIn ι))) (fun _ _ => default) υ) =
            (T_d.ctor i).types.map (shareIn (declInterpExists ι T_d (T_d.ctor i) αs τs
              (fun j => ats[j.1]'(hlen_ats.symm ▸ j.2)))) := by
          rintro C rfl hC
          exact List.map_congr_left fun υ hυ => declFieldExists_interp hD hd hlen _ hυ
        exact hEqC T_d.constructors[i] hc hl'
      exact hsub alt heq.symm hlen_alt
    rw [hinst] at hf
    exact con_leHf_variant (List.mem_singleton_self _) hf
  refine and_intro (fact_elim.trans (now_elim fun w h => (key w h.2).1)) ?_
  exact forall_intro fun hlen_ats => fact_mono fun w h => ⟨rfl, (key w h.2).2 hlen_ats⟩

/-- Instantiating existential witnesses `γs` with `γs.map ι.lft = ats` turns `declInterpExists` into
    `shareIn ι (υ.subst (T_d.substParamsExists n αs τs γs))`. -/
theorem declInterpExists_eq_subst {n : Nat} {ats : List CAtom} {γs : List (Option Lifetime)}
    (hlenα : αs.length = T_d.lifetimes.length) (hlen_ats : ats.length = (T_d.ctorExists n).length)
    (hγ : γs.map ι.lft = ats) {υ : Ty} (hυ : υ ∈ (T_d.ctor n).types) :
    shareIn (declInterpExists ι T_d (T_d.ctor n) αs τs (fun i => ats[i.1]'(hlen_ats.symm ▸ i.2))) υ =
      shareIn ι (υ.subst (T_d.substParamsExists n αs τs γs)) := by
  have hlenγ : γs.length = (T_d.ctor n).exists.length := by
    have := congrArg List.length hγ
    simp only [List.length_map] at this
    exact this.trans hlen_ats
  rw [← declFieldExists_interp hD hd hlen (fun i => ats[i.1]'(hlen_ats.symm ▸ i.2)) hυ]
  have hfun : (fun i : Fin (T_d.ctor n).exists.length => ats[i.1]'(hlen_ats.symm ▸ i.2)) =
      (fun i : Fin (T_d.ctor n).exists.length => ι.lft (γs[i.1]'(hlenγ.symm ▸ i.2))) := by
    funext i
    have hi : i.1 < (γs.map ι.lft).length := by simp [hlenγ, i.2]
    have h1 : i.1 < ats.length := by have := i.2; simp only [TypeDecl.ctorExists] at hlen_ats; omega
    have := congrArg (fun l => l[i.1]?) hγ
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem h1, List.getElem_map] at this
    exact (Option.some.inj this).symm
  rw [hfun]
  exact declFieldExists_eq hD hd hlenα hlen hlenγ hυ

/-- Existential constructor below a declared type, directly in terms of `T_d.fieldTypesExists` when `γs.map ι.lft = ats`. -/
theorem leF_ex_con_adt_subst {ats : List CAtom} {n : Nat} {σs : List (Share CAtom BCK Shape)}
    {γs : List (Option Lifetime)} (hlenα : αs.length = T_d.lifetimes.length) (hγ : γs.map ι.lft = ats) :
    leF (.ex ats (.variant (.adt T (τs.map ι.shapeOf)) [(n, σs)]), ℓ)
        (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs), ℓ) ⊢@{TP}
      ⌜n < T_d.constructors.length ∧ 0 < (T_d.ctorExists n).length ∧ ats.length = (T_d.ctorExists n).length⌝ ∧
        leF (.variant (.adt T (τs.map ι.shapeOf)) [(n, σs)], ℓ)
          (shareIn ι (.cons T n τs (T_d.fieldTypesExists n αs τs γs)), ℓ) := by
  iintro H
  ihave ⟨%⟨hn, hpos, hlen_ats⟩, Hle⟩ :=
    leF_ex_con_adt (GF := GF) (Loc := Loc) (ats := ats) (n := n) (σs := σs) (ℓ := ℓ) hD hd hlen $$ H
  isplit
  · ipureintro; exact ⟨hn, hpos, hlen_ats⟩
  · ihave H' := Hle $$ %hlen_ats
    have heq : (T_d.ctor n).types.map
        (shareIn (declInterpExists ι T_d (T_d.ctor n) αs τs (fun i => ats[i.1]'(hlen_ats.symm ▸ i.2)))) =
        (T_d.fieldTypesExists n αs τs γs).map (shareIn ι) := by
      simp only [TypeDecl.fieldTypesExists, List.map_map, Function.comp_def]
      exact List.map_congr_left fun υ hυ => declInterpExists_eq_subst hD hd hlen hlenα hlen_ats hγ hυ
    rw [shareIn_cons, ← heq]
    iexact H'

/-- Pack an existential constructor with witness lifetimes `γs` (`0 < (T_d.ctorExists n).length`) into its ADT. -/
theorem leF_pack_ex_adt {n : Nat} {γs : List (Option Lifetime)}
    (hn : n < T_d.constructors.length) (hlenα : αs.length = T_d.lifetimes.length)
    (hlenγ : γs.length = (T_d.ctorExists n).length) (hpos : 0 < (T_d.ctorExists n).length) :
    emp ⊢@{TP} leF (.ex (γs.map ι.lft) (shareIn ι (.cons T n τs (T_d.fieldTypesExists n αs τs γs))), ℓ)
        (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs), ℓ) := by
  refine leF_of_spec (fun w => ?_) rfl
  rw [shareIn_cons, shareIn_adt']
  obtain ⟨alt, hlen_alt, halt, htag, hinst⟩ := unfoldEx_shareIn_adt_instList (ι := ι) hD hd hn hlenα hlen hlenγ
  have hpos' : 0 < alt.exCount := by rw [← hlen_alt, List.length_map, hlenγ]; exact hpos
  exact ex_con_leHf_nom halt htag hlen_alt hpos' (hinst ▸ List.forall₂_same.2 fun _ _ => leHf_refl w _)

/-- Pack a non-existential constructor (`T_d.ctorExists n = []`) into its ADT (even for mixed enums). -/
theorem leF_pack_con_adt0 {n : Nat} (hn : n < T_d.constructors.length) (hex0 : T_d.ctorExists n = []) :
    emp ⊢@{TP} leF (shareIn ι (.cons T n τs ((T_d.ctor n).types.map (Ty.subst (T_d.substParams αs τs)))), ℓ)
        (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs), ℓ) := by
  refine leF_of_spec (fun w => ?_) rfl
  rw [shareIn_cons, List.map_map]
  exact Sound.con_leHf_shareIn_adt0 hD hd hn hlen hex0

end Adt

/-- Below a set of variants, a head-normal share is a variant of its shape or made as nobody. -/
theorem leF_variants_whnf {V : List (Option (List Ty))} :
    leF (σ, ℓ) (shareIn ι (.variants T τs V), ℓ) ∗ whnfN σ ⊢@{TP}
      ⌜σ.Void ∨ ∃ alts, σ = .variant (.adt T (τs.map ι.shapeOf)) alts⌝ := by
  rw [shareIn_variants]
  exact leF_variant_whnf

/-- One alternative below a set of variants: its tag is present in `V`, and it is below that constructor's type. -/
theorem leF_con_variants {V : List (Option (List Ty))} {n : Nat} {σs : List (Share CAtom BCK Shape)} :
    leF (.variant (.adt T (τs.map ι.shapeOf)) [(n, σs)], ℓ) (shareIn ι (.variants T τs V), ℓ) ⊢@{TP}
      ∃ υs, ⌜Variants.lookup V n = some υs⌝ ∧
        leF (.variant (.adt T (τs.map ι.shapeOf)) [(n, σs)], ℓ) (shareIn ι (.cons T n τs υs), ℓ) := by
  rw [shareIn_variants]
  refine (leF_variant_alt (ℓ' := ℓ) List.mem_cons_self).trans <|
    exists_elim fun τs' => pure_elim_left fun hm => ?_
  obtain ⟨υs, hlu, rfl⟩ := mem_shareVariants_iff.mp hm
  have h1 : leF ((.tuple σs : Share CAtom BCK Shape), ℓ)
      (.tuple (υs.map (shareR ι.lft ι.args.shp ι.args.codeSk ι.args.codeAtoms ι.args.ty ι.sym)), ℓ) ⊢@{TP}
      leF (.variant (.adt T (τs.map ι.shapeOf)) [(n, σs)], ℓ) (shareIn ι (.cons T n τs υs), ℓ) := by
    rw [shareIn_cons]
    exact leF_con_variant (List.mem_singleton.2 rfl)
  iintro H
  iexists υs
  isplit
  · ipureintro; exact hlu
  · iapply h1; iexact H

end BorrowCheck.BL.RawI
