module

public import BorrowCheck.BL.Sem.ResWhnfLoc

@[expose] public noncomputable section

/-! L4, located: what a reader of `SatF` / `SatV` learns, over any unfolding with the laws `ResLaws`. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open Islands2 (Codes Laws)
open ResCore (ResLaws)

variable {GF : BundledGFunctors} {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)]

local notation "T" => tProp GF (LCode Loc K B)

/-- `σ` unfolds to `R` at every place, through some log. -/
def UnfV (Loc : Type) {K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K] [DecidableEq Loc] [DecidableEq K] [DecidableEq B]
    (σ R : Share CAtom K B) : Prop :=
  ∃ (L : Slot → LCode Loc K B → Prop) (D : Atom → Prop),
    ∀ ℓ : Loc, Codes.unf (W := World) L D ((σ, ℓ) : LCode Loc K B) (R, ℓ)

variable {σ τ τ' R : Share CAtom K B} {ℓ : Loc}

theorem satV_open : SatV (GF := GF) (Loc := Loc) σ τ ⊢@{T} ∃ R, ⌜UnfV Loc σ R⌝ ∧ leS R τ :=
  exists_elim fun R => exists_elim fun _ => exists_elim fun _ => pure_elim_left fun h =>
    ((sep_mono_left evLog_drop).trans emp_sep.1).trans
      ((and_intro (pure_intro ⟨_, _, h⟩) .rfl).trans (exists_intro (Ψ := fun R => iprop(⌜UnfV Loc σ R⌝ ∧ leS R τ)) R))

theorem satV_mono : SatV (GF := GF) (Loc := Loc) σ τ ∗ leS τ τ' ⊢@{T} SatV σ τ' := by
  unfold SatV
  iintro ⟨⟨%R, %Zs, %Ds, %h, HE, H⟩, H'⟩
  iexists R, Zs, Ds
  isplit
  · ipureintro; exact h
  isplitl [HE]
  · iexact HE
  · iapply (show leS R τ ∗ leS τ τ' ⊢@{T} leS R τ' from leS_trans); isplitl [H] <;> iassumption

theorem satF_mono {c p q : LCode Loc K B} : SatF (GF := GF) c p ∗ leF p q ⊢@{T} SatF c q := by
  unfold SatF
  iintro ⟨⟨%R, %Zs, %Ds, %h, HE, H⟩, H'⟩
  iexists R, Zs, Ds
  isplit
  · ipureintro; exact h
  isplitl [HE]
  · iexact HE
  · iapply (show leF R p ∗ leF p q ⊢@{T} leF R q from leF_trans); isplitl [H] <;> iassumption

theorem satV_satF : SatV (GF := GF) (Loc := Loc) σ τ ⊢@{T} SatF (σ, ℓ) (τ, ℓ) :=
  exists_elim fun R => exists_elim fun Zs => exists_elim fun Ds => pure_elim_left fun h =>
    exists3_intro' (R, ℓ) Zs Ds (and_intro (pure_intro (h ℓ)) (sep_mono_right leS_leF))

theorem satVs_refl : ∀ {σs : List (Share CAtom K B)}, emp ⊢@{T} [∗list] σ;τ ∈ σs;σs, SatV (GF := GF) (Loc := Loc) σ τ
  | [] => BigSepL2.bigSepL2_nil.2
  | σ :: σs => by
    refine (emp_sep.2.trans (sep_mono ((leS_refl (σ := σ)).trans leS_satV) (satVs_refl (σs := σs)))).trans ?_
    exact (BigSepL2.bigSepL2_cons (Φ := fun _ ρ τ => SatV (GF := GF) (Loc := Loc) ρ τ)).2

theorem bigSepL2_len {PROP : Type _} [BI PROP] {A B : Type _} {Φ : Nat → A → B → PROP} {l1 : List A} {l2 : List B} :
    ([∗list] k ↦ x;y ∈ l1;l2, Φ k x y) ⊢ ⌜l1.length = l2.length⌝ ∧ [∗list] k ↦ x;y ∈ l1;l2, Φ k x y :=
  and_intro BigSepL2.bigSepL2_length .rfl

/-- The logs of an unfolding. -/
abbrev LogL (Loc K B : Type) [Leaf K B] [LeafLe World K] [DecidableEq Loc] [DecidableEq K] [DecidableEq B] :=
  List (Slot × LCode Loc K B × Finset (Islands2.End (LCode Loc K B)))

theorem evLog_app {Zs₁ Zs₂ : LogL Loc K B} {Ds₁ Ds₂ : List Atom} :
    evLog (GF := GF) Zs₁ Ds₁ ∗ evLog Zs₂ Ds₂ ⊢@{T} evLog (Zs₁ ++ Zs₂) (Ds₁ ++ Ds₂) := by
  unfold evLog evFin
  exact sep_sep_sep_comm.1.trans (sep_mono BigSepL.bigSepL_append.2 BigSepL.bigSepL_append.2)

theorem finOf_left {Zs₁ Zs₂ : LogL Loc K B} : ∀ t c, finOf Zs₁ t c → finOf (Zs₁ ++ Zs₂) t c :=
  fun _ _ ⟨f, h⟩ => ⟨f, List.mem_append_left _ h⟩

theorem finOf_right {Zs₁ Zs₂ : LogL Loc K B} : ∀ t c, finOf Zs₂ t c → finOf (Zs₁ ++ Zs₂) t c :=
  fun _ _ ⟨f, h⟩ => ⟨f, List.mem_append_right _ h⟩

/-- Fresh fields of a tuple, read through one log, are below `τs` field by field. -/
theorem satVs_open : ∀ {σs τs : List (Share CAtom K B)},
    ([∗list] σ;τ ∈ σs;τs, SatV (GF := GF) (Loc := Loc) σ τ) ⊢@{T}
      ∃ (ρs : List (Share CAtom K B)) (Zs : LogL Loc K B) (Ds : List Atom),
        ⌜ρs.length = σs.length ∧ ∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length) (ℓ : Loc),
          Codes.unf (W := World) (finOf Zs) (· ∈ Ds) ((σs[i], ℓ) : LCode Loc K B) (ρs[i], ℓ)⌝ ∧
        (evLog Zs Ds ∗ [∗list] ρ;τ ∈ ρs;τs, leS ρ τ)
  | [], [] => exists3_intro' [] [] [] (and_intro (pure_intro ⟨rfl, fun _ h => absurd h (by simp)⟩)
      (evLog_nil.trans sep_emp.2))
  | [], _ :: _ => false_elim
  | _ :: _, [] => false_elim
  | σ :: σs, τ :: τs => by
    refine BigSepL2.bigSepL2_cons.1.trans ((sep_mono_right (satVs_open (σs := σs) (τs := τs))).trans ?_)
    unfold SatV
    iintro ⟨⟨%r, %Zs, %Ds, %h, HE, HL⟩, ⟨%ρs, %Zs', %Ds', %hs, HE', HLs⟩⟩
    iexists r :: ρs, Zs ++ Zs', Ds ++ Ds'
    isplit
    · ipureintro
      refine ⟨by simp [hs.1], fun i h₁ h₂ ℓ => ?_⟩
      cases i with
      | zero => exact ResLaws.mono finOf_left (fun _ ha => List.mem_append_left _ ha) (h ℓ)
      | succ i =>
        exact ResLaws.mono finOf_right (fun _ ha => List.mem_append_right _ ha)
          (hs.2 i (by simpa using h₁) (by simpa using h₂) ℓ)
    · isplitl [HE HE']
      · iapply (evLog_app (GF := GF) (Zs₁ := Zs) (Zs₂ := Zs') (Ds₁ := Ds) (Ds₂ := Ds')); isplitl [HE] <;> iassumption
      · iapply (BigSepL2.bigSepL2_cons (Φ := fun _ ρ τ => leS (GF := GF) (Loc := Loc) ρ τ)).2
        isplitl [HL] <;> iassumption

private theorem stable_bigSepL₀ {A : Type _} {Φ : A → T} (h : ∀ a, Stable (Φ a)) : ∀ l : List A, Stable ([∗list] a ∈ l, Φ a)
  | [] => stable_emp
  | a :: l => stable_sep (h a) (stable_bigSepL₀ h l)

theorem evLog_stable {Zs : LogL Loc K B} {Ds : List Atom} : Stable (evLog (GF := GF) Zs Ds) := by
  unfold evLog evFin
  exact stable_sep (stable_bigSepL₀ (fun _ => stable_liftI) _) (stable_bigSepL₀ (fun _ => stable_dead) _)

/-- N: `SatF` asks nothing of the future: its tokens are `liftI` and deaths, its order a `fact`. -/
theorem satF_stable {c p : LCode Loc K B} : Stable (SatF (GF := GF) c p) := by
  unfold SatF
  exact stable_exists fun _ => stable_exists fun _ => stable_exists fun _ =>
    stable_and stable_pure (stable_sep evLog_stable stable_fact)

variable [ResLaws (Codes.unf (W := World) (C := LCode Loc K B))]

/-- `SatF` at a located source, with the place of the unfolding fixed. -/
theorem satF_openAt {σ : Share CAtom K B} {ℓ : Loc} {p : LCode Loc K B} :
    SatF (GF := GF) ((σ, ℓ) : LCode Loc K B) p ⊢@{T} ∃ (r : Share CAtom K B) (Zs : LogL Loc K B) (Ds : List Atom),
      ⌜Codes.unf (W := World) (finOf Zs) (· ∈ Ds) ((σ, ℓ) : LCode Loc K B) (r, ℓ)⌝ ∧
        (evLog Zs Ds ∗ leF ((r, ℓ) : LCode Loc K B) p) := by
  unfold SatF
  refine exists_elim fun R => exists_elim fun Zs => exists_elim fun Ds => pure_elim_left fun h => ?_
  obtain ⟨r, ℓ'⟩ := R
  have e : ℓ' = ℓ := ResLaws.loc h
  subst e
  exact exists3_intro' (Φ := fun (r : Share CAtom K B) (Zs : LogL Loc K B) (Ds : List Atom) =>
    iprop(⌜Codes.unf (W := World) (finOf Zs) (· ∈ Ds) ((σ, ℓ') : LCode Loc K B) (r, ℓ')⌝ ∧
      (evLog Zs Ds ∗ leF ((r, ℓ') : LCode Loc K B) p))) r Zs Ds (and_intro (pure_intro h) .rfl)

/-- Located fields, each below its type through its own log, are below their types through one log. -/
theorem satFs_open : ∀ {σs τs : List (Share CAtom K B)} {f : Nat → Loc},
    ([∗list] i ↦ σ;τ ∈ σs;τs, SatF (GF := GF) ((σ, f i) : LCode Loc K B) (τ, f i)) ⊢@{T}
      ∃ (ρs : List (Share CAtom K B)) (Zs : LogL Loc K B) (Ds : List Atom),
        ⌜ρs.length = σs.length ∧ ∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length),
          Codes.unf (W := World) (finOf Zs) (· ∈ Ds) ((σs[i], f i) : LCode Loc K B) (ρs[i], f i)⌝ ∧
        (evLog Zs Ds ∗ [∗list] i ↦ ρ;τ ∈ ρs;τs, leF ((ρ, f i) : LCode Loc K B) (τ, f i))
  | [], [], _ => exists3_intro' [] [] [] (and_intro (pure_intro ⟨rfl, fun _ h => absurd h (by simp)⟩)
      (evLog_nil.trans sep_emp.2))
  | [], _ :: _, _ => false_elim
  | _ :: _, [], _ => false_elim
  | σ :: σs, τ :: τs, f => by
    refine BigSepL2.bigSepL2_cons.1.trans ((sep_mono satF_openAt (satFs_open (σs := σs) (τs := τs)
      (f := fun i => f (i + 1)))).trans ?_)
    iintro ⟨⟨%r, %Zs, %Ds, %h, HE, HL⟩, ⟨%ρs, %Zs', %Ds', %hs, HE', HLs⟩⟩
    iexists r :: ρs, Zs ++ Zs', Ds ++ Ds'
    isplit
    · ipureintro
      refine ⟨by simp [hs.1], fun i h₁ h₂ => ?_⟩
      cases i with
      | zero => exact ResLaws.mono finOf_left (fun _ ha => List.mem_append_left _ ha) h
      | succ i =>
        exact ResLaws.mono finOf_right (fun _ ha => List.mem_append_right _ ha)
          (hs.2 i (by simpa using h₁) (by simpa using h₂))
    · isplitl [HE HE']
      · iapply (evLog_app (GF := GF) (Zs₁ := Zs) (Zs₂ := Zs') (Ds₁ := Ds) (Ds₂ := Ds')); isplitl [HE] <;> iassumption
      · iapply (BigSepL2.bigSepL2_cons (Φ := fun i ρ τ => leF (GF := GF) ((ρ, f i) : LCode Loc K B) (τ, f i))).2
        isplitl [HL] <;> iassumption

/-- P′: a tuple re-packed from its fields, no merge of logs. -/
theorem satF_tuple {σs τs : List (Share CAtom K B)} {ℓ : Loc} :
    ([∗list] i ↦ σ;τ ∈ σs;τs, SatF (GF := GF) ((σ, LocGeom.field ℓ i) : LCode Loc K B) (τ, LocGeom.field ℓ i)) ⊢@{T}
      SatF ((.tuple σs, ℓ) : LCode Loc K B) (.tuple τs, ℓ) := by
  refine satFs_open.trans (exists_elim fun ρs => exists_elim fun Zs => exists_elim fun Ds =>
    pure_elim_left fun ⟨hl, hs⟩ => ?_)
  unfold SatF
  exact exists3_intro' ((.tuple ρs, ℓ) : LCode Loc K B) Zs Ds (and_intro (pure_intro (ResLaws.con_tuple hl hs))
    (sep_mono_right (leF_tuple_fields (ℓ := ℓ) (LocGeom.field ℓ)).2))

/-- P′: a constructor re-packed from its fields. -/
theorem satF_con {σs τs : List (Share CAtom K B)} {b : B} {n : Nat} {alts : List (Nat × List (Share CAtom K B))}
    {ℓ : Loc} (hm : (n, τs) ∈ alts) :
    ([∗list] i ↦ σ;τ ∈ σs;τs, SatF (GF := GF) ((σ, LocGeom.cfield ℓ n i) : LCode Loc K B) (τ, LocGeom.cfield ℓ n i))
      ⊢@{T} SatF ((.variant b [(n, σs)], ℓ) : LCode Loc K B) (.variant b alts, ℓ) := by
  refine satFs_open.trans (exists_elim fun ρs => exists_elim fun Zs => exists_elim fun Ds =>
    pure_elim_left fun ⟨hl, hs⟩ => ?_)
  unfold SatF
  exact exists3_intro' ((.variant b [(n, ρs)], ℓ) : LCode Loc K B) Zs Ds
    (and_intro (pure_intro (ResLaws.con_con hl hs)) (sep_mono_right
      (((leF_tuple_fields (ℓ := LocGeom.cfield ℓ n 0) (LocGeom.cfield ℓ n)).2).trans (leF_con_variant hm))))

/-- P′: a tuple value re-packed from its fields. -/
theorem satV_tuple {σs τs : List (Share CAtom K B)} :
    ([∗list] σ;τ ∈ σs;τs, SatV (GF := GF) (Loc := Loc) σ τ) ⊢@{T} SatV (.tuple σs) (.tuple τs) := by
  refine satVs_open.trans (exists_elim fun ρs => exists_elim fun Zs => exists_elim fun Ds =>
    pure_elim_left fun ⟨hl, hs⟩ => ?_)
  unfold SatV
  exact exists3_intro' (.tuple ρs) Zs Ds (and_intro
    (pure_intro fun ℓ => ResLaws.con_tuple hl fun i h₁ h₂ => hs i h₁ h₂ (LocGeom.field ℓ i))
    (sep_mono_right leS_tuple_fields.2))

/-- P′: a constructor value re-packed from its fields. -/
theorem satV_con {σs τs : List (Share CAtom K B)} {b : B} {n : Nat} {alts : List (Nat × List (Share CAtom K B))}
    (hm : (n, τs) ∈ alts) :
    ([∗list] σ;τ ∈ σs;τs, SatV (GF := GF) (Loc := Loc) σ τ) ⊢@{T} SatV (.variant b [(n, σs)]) (.variant b alts) := by
  refine satVs_open.trans (exists_elim fun ρs => exists_elim fun Zs => exists_elim fun Ds =>
    pure_elim_left fun ⟨hl, hs⟩ => ?_)
  unfold SatV
  exact exists3_intro' (.variant b [(n, ρs)]) Zs Ds (and_intro
    (pure_intro fun ℓ => ResLaws.con_con hl fun i h₁ h₂ => hs i h₁ h₂ (LocGeom.cfield ℓ n i))
    (sep_mono_right (leS_tuple_fields.2.trans (leS_con_variant hm))))

/-- P′: an existential constructor re-packed from its fields. -/
theorem satF_exCon {ats : List CAtom} {σs τs : List (Share CAtom K B)} {b : B} {n : Nat} {ℓ : Loc} :
    ([∗list] i ↦ σ;τ ∈ σs;τs, SatF (GF := GF) ((σ, LocGeom.cfield ℓ n i) : LCode Loc K B) (τ, LocGeom.cfield ℓ n i))
      ⊢@{T} SatF ((.ex ats (.variant b [(n, σs)]), ℓ) : LCode Loc K B) (.ex ats (.variant b [(n, τs)]), ℓ) := by
  refine satFs_open.trans (exists_elim fun ρs => exists_elim fun Zs => exists_elim fun Ds =>
    pure_elim_left fun ⟨hl, hs⟩ => ?_)
  unfold SatF
  exact exists3_intro' ((.ex ats (.variant b [(n, ρs)]), ℓ) : LCode Loc K B) Zs Ds
    (and_intro (pure_intro (ResLaws.con_ex hl hs)) (sep_mono_right
      (((leF_tuple_fields (ℓ := LocGeom.cfield ℓ n 0) (LocGeom.cfield ℓ n)).2).trans leF_ex_con)))

/-- P′: an existential constructor value re-packed from its fields. -/
theorem satV_exCon {ats : List CAtom} {σs τs : List (Share CAtom K B)} {b : B} {n : Nat} :
    ([∗list] σ;τ ∈ σs;τs, SatV (GF := GF) (Loc := Loc) σ τ) ⊢@{T}
      SatV (.ex ats (.variant b [(n, σs)])) (.ex ats (.variant b [(n, τs)])) := by
  refine satVs_open.trans (exists_elim fun ρs => exists_elim fun Zs => exists_elim fun Ds =>
    pure_elim_left fun ⟨hl, hs⟩ => ?_)
  unfold SatV
  exact exists3_intro' (.ex ats (.variant b [(n, ρs)])) Zs Ds (and_intro
    (pure_intro fun ℓ => ResLaws.con_ex hl fun i h₁ h₂ => hs i h₁ h₂ (LocGeom.cfield ℓ n i))
    (sep_mono_right (leS_tuple_fields.2.trans leS_ex_con)))

/-- Packing a constructor's `SatF` under an existential wrapper. -/
theorem satF_pack_ex {ats : List CAtom} {σs τs : List (Share CAtom K B)} {b : B} {n : Nat} {ℓ : Loc} :
    SatF (GF := GF) ((.variant b [(n, σs)], ℓ) : LCode Loc K B) (.variant b [(n, τs)], ℓ) ⊢@{T}
      SatF ((.ex ats (.variant b [(n, σs)]), ℓ) : LCode Loc K B) (.ex ats (.variant b [(n, τs)]), ℓ) := by
  refine satF_openAt.trans (exists_elim fun r => exists_elim fun Zs => exists_elim fun Ds =>
    pure_elim_left fun hu => ?_)
  obtain ⟨ρs, e, hl, hs⟩ := ResLaws.inv_con hu
  simp only [Prod.mk.injEq, and_true] at e
  subst e
  unfold SatF
  refine exists3_intro' ((.ex ats (.variant b [(n, ρs)]), ℓ) : LCode Loc K B) Zs Ds
    (and_intro (pure_intro (ResLaws.con_ex hl hs)) (sep_mono_right ?_))
  exact fact_mono fun _ h => ⟨rfl, leHf_ex_con (by
    obtain ⟨-, τs', hmem, hf⟩ := con_leHf_variant_iff.1 h.2
    rw [List.mem_singleton] at hmem
    cases hmem
    exact hf)⟩

/-- Unpacking a constructor's `SatF` from an existential wrapper. -/
theorem satF_unpack_ex {ats ats' : List CAtom} {σs τs : List (Share CAtom K B)} {b : B} {n : Nat} {ℓ : Loc} :
    SatF (GF := GF) ((.ex ats (.variant b [(n, σs)]), ℓ) : LCode Loc K B) (.ex ats' (.variant b [(n, τs)]), ℓ) ⊢@{T}
      SatF ((.variant b [(n, σs)], ℓ) : LCode Loc K B) (.variant b [(n, τs)], ℓ) := by
  refine satF_openAt.trans (exists_elim fun r => exists_elim fun Zs => exists_elim fun Ds =>
    pure_elim_left fun hu => ?_)
  obtain ⟨ρs, e, hl, hs⟩ := ResLaws.inv_exCon hu
  simp only [Prod.mk.injEq, and_true] at e
  subst e
  unfold SatF
  exact exists3_intro' ((.variant b [(n, ρs)], ℓ) : LCode Loc K B) Zs Ds
    (and_intro (pure_intro (ResLaws.con_con hl hs)) (sep_mono_right leF_ex_con_inv))

/-- A reader moves `SatF` along a map of unfoldings that keeps the order. -/
theorem satF_map {c c' p q : LCode Loc K B} (F : Share CAtom K B → LCode Loc K B)
    (hF : ∀ L D r, Codes.unf (W := World) L D c (r, c.2) → Codes.unf (W := World) L D c' (F r))
    (hle : ∀ r, leF (r, c.2) p ⊢@{T} leF (F r) q) : SatF (GF := GF) c p ⊢@{T} SatF c' q := by
  unfold SatF
  refine exists_elim fun R => exists_elim fun Zs => exists_elim fun Ds => pure_elim_left fun h => ?_
  obtain ⟨r, ℓ'⟩ := R
  have e : ℓ' = c.2 := ResLaws.loc h
  subst e
  exact exists3_intro' (F r) Zs Ds (and_intro (pure_intro (hF _ _ r h)) (sep_mono_right (hle r)))

/-- P′: the content of a mutable borrow replaced by one below. -/
theorem satF_edit_content {a : CAtom} {σ C P τ : Share CAtom K B} {ℓ : Loc} :
    SatF (GF := GF) ((σ, ℓ) : LCode Loc K B) (C, ℓ) ⊢@{T}
      SatF ((.life (.edit σ P) a τ, ℓ) : LCode Loc K B) (.life (.edit C P) a τ, ℓ) :=
  satF_map (c := ((σ, ℓ) : LCode Loc K B)) (fun r => ((.life (.edit r P) a τ, ℓ) : LCode Loc K B))
    (fun _ _ _ h => ResLaws.con_edit h) (fun _ => leF_edit_content)

/-- A reader moves `SatF` to a value's `SatV` along a map of unfoldings that keeps the order. -/
theorem satF_mapV {c p : LCode Loc K B} {σ' τ' : Share CAtom K B} (F : Share CAtom K B → Share CAtom K B)
    (hF : ∀ L D r, Codes.unf (W := World) L D c (r, c.2) → ∀ ℓ : Loc, Codes.unf (W := World) L D (σ', ℓ) (F r, ℓ))
    (hle : ∀ r, leF (r, c.2) p ⊢@{T} leS (F r) τ') : SatF (GF := GF) c p ⊢@{T} SatV σ' τ' := by
  unfold SatF SatV
  refine exists_elim fun R => exists_elim fun Zs => exists_elim fun Ds => pure_elim_left fun h => ?_
  obtain ⟨r, ℓ'⟩ := R
  have e : ℓ' = c.2 := ResLaws.loc h
  subst e
  exact exists3_intro' (F r) Zs Ds (and_intro (pure_intro (hF _ _ r h)) (sep_mono_right (hle r)))

/-- The layouts of `SatF`'s two sides agree. -/
theorem satF_layout {σ τ : Share CAtom K B} {ℓ ℓ' : Loc} :
    SatF (GF := GF) ((σ, ℓ) : LCode Loc K B) (τ, ℓ') ⊢@{T} ⌜σ.layout = τ.layout⌝ ∧ SatF (σ, ℓ) (τ, ℓ') := by
  unfold SatF
  iintro ⟨%R, %Zs, %Ds, %h, HE, #H⟩
  ihave %hl := (leF_layout (GF := GF) (r := R) (q := ((τ, ℓ') : LCode Loc K B))) $$ H
  isplit
  · ipureintro; exact (ResLaws.layout h).trans hl
  · iexists R, Zs, Ds
    isplit
    · ipureintro; exact h
    · isplitl [HE]
      · iexact HE
      · iexact H

namespace UnfV

theorem layout (h : UnfV Loc σ R) : σ.layout = R.layout := by
  obtain ⟨ℓ⟩ := (LocGeom.nonempty : Nonempty Loc)
  obtain ⟨_, _, h⟩ := h
  exact ResLaws.layout (h ℓ)

theorem rigid (hr : ResCore.Share.Rigid σ) (h : UnfV Loc σ R) : R = σ := by
  obtain ⟨ℓ⟩ := (LocGeom.nonempty : Nonempty Loc)
  obtain ⟨_, _, h⟩ := h
  exact congrArg Prod.fst (ResLaws.inv_rigid hr (h ℓ))

theorem tuple {σs : List (Share CAtom K B)} (h : UnfV Loc (.tuple σs) R) :
    ∃ ρs, R = .tuple ρs ∧ ρs.length = σs.length := by
  obtain ⟨ℓ⟩ := (LocGeom.nonempty : Nonempty Loc)
  obtain ⟨_, _, h⟩ := h
  obtain ⟨ρs, e, hl, -⟩ := ResLaws.inv_tuple (h ℓ)
  exact ⟨ρs, congrArg Prod.fst e, hl⟩

theorem variant {b : B} {alts : List (Nat × List (Share CAtom K B))} (h : UnfV Loc (.variant b alts) R) :
    R = .variant b alts ∨ ∃ n σs ρs, alts = [(n, σs)] ∧ R = .variant b [(n, ρs)] ∧ ρs.length = σs.length := by
  obtain ⟨ℓ⟩ := (LocGeom.nonempty : Nonempty Loc)
  obtain ⟨_, _, h⟩ := h
  rcases ResLaws.inv_variant (h ℓ) with e | ⟨n, σs, ρs, ea, e, hl, -⟩
  · exact .inl (congrArg Prod.fst e)
  · exact .inr ⟨n, σs, ρs, ea, congrArg Prod.fst e, hl⟩

theorem ptr {b : B} {σ₀ : Share CAtom K B} (h : UnfV Loc (.ptr b σ₀) R) :
    ∃ ρ, R = .ptr b ρ ∧ (ρ = σ₀ ∨ ∃ y X ρ', σ₀ = .pin y X ∧ ρ = .pin y ρ' ∧ X.layout = ρ'.layout) := by
  obtain ⟨ℓ⟩ := (LocGeom.nonempty : Nonempty Loc)
  obtain ⟨_, _, h⟩ := h
  rcases ResLaws.inv_ptr (h ℓ) with e | ⟨y, X, ℓ', ρ, rfl, -, e, h'⟩
  · exact ⟨σ₀, congrArg Prod.fst e, .inl rfl⟩
  · exact ⟨.pin y ρ, congrArg Prod.fst e, .inr ⟨y, X, ρ, rfl, rfl, ResLaws.layout h'⟩⟩

theorem ex {ats : List CAtom} {σ₀ : Share CAtom K B} (h : UnfV Loc (.ex ats σ₀) R) :
    R = .ex ats σ₀ ∨ ∃ b n σs ρs, σ₀ = .variant b [(n, σs)] ∧ R = .ex ats (.variant b [(n, ρs)]) ∧
      ρs.length = σs.length := by
  obtain ⟨ℓ⟩ := (LocGeom.nonempty : Nonempty Loc)
  obtain ⟨_, _, h⟩ := h
  rcases ResLaws.inv_ex (h ℓ) with e | ⟨b, n, σs, ρs, eσ, e, hl, -⟩
  · exact .inl (congrArg Prod.fst e)
  · exact .inr ⟨b, n, σs, ρs, eσ, congrArg Prod.fst e, hl⟩

/-- The heads a value can have. -/
def _root_.BorrowCheck.BL.RawI.ValHead {K B : Type} : Share CAtom K B → Prop
  | .val _ | .empty _ | .tuple _ | .variant .. | .ptr .. | .fn .. | .ex .. => True
  | _ => False

theorem valHead (h : UnfV Loc σ R) (hv : ValHead σ) :
    ValHead R ∧ (R.Void → σ.Void) ∧ (∀ k, R = .val k → σ = .val k) ∧
      (∀ n xs b, R = .fn n xs b → σ = .fn n xs b) := by
  cases σ with
  | val k => obtain rfl := h.rigid (by exact trivial); exact ⟨hv, id, fun _ e => e, fun _ _ _ e => e⟩
  | empty L => obtain rfl := h.rigid (by exact trivial); exact ⟨hv, id, fun _ e => e, fun _ _ _ e => e⟩
  | fn n xs b => obtain rfl := h.rigid (by exact trivial); exact ⟨hv, id, fun _ e => e, fun _ _ _ e => e⟩
  | tuple σs =>
    obtain ⟨ρs, rfl, -⟩ := h.tuple
    refine ⟨by exact trivial, by simp [Share.Void], ?_, ?_⟩ <;> intros <;> contradiction
  | variant b alts =>
    rcases h.variant with rfl | ⟨n, σs, ρs, rfl, rfl, -⟩
    · refine ⟨hv, id, ?_, ?_⟩ <;> intros <;> contradiction
    · refine ⟨by exact trivial, by simp [Share.Void], ?_, ?_⟩ <;> intros <;> contradiction
  | ptr b σ₀ =>
    obtain ⟨ρ, rfl, -⟩ := h.ptr
    refine ⟨by exact trivial, by simp [Share.Void], ?_, ?_⟩ <;> intros <;> contradiction
  | ex ats σ₀ =>
    rcases h.ex with rfl | ⟨b, n, σs, ρs, rfl, rfl, -⟩
    · refine ⟨hv, id, ?_, ?_⟩ <;> intros <;> contradiction
    · refine ⟨by exact trivial, by simp [Share.Void], ?_, ?_⟩ <;> intros <;> contradiction
  | _ => exact hv.elim

end UnfV

theorem satV_layout : SatV (GF := GF) (Loc := Loc) σ τ ⊢@{T} ⌜σ.layout = τ.layout⌝ :=
  satV_open.trans <| exists_elim fun _ => pure_elim_left fun h =>
    leS_layout.trans (pure_mono fun hl => h.layout.trans hl)

theorem satV_rigid (hr : ResCore.Share.Rigid σ) : SatV (GF := GF) (Loc := Loc) σ τ ⊢@{T} leS σ τ :=
  satV_open.trans <| exists_elim fun _ => pure_elim_left fun h => by rw [h.rigid hr]

theorem satVs_layout : ∀ {ρs τs : List (Share CAtom K B)},
    ([∗list] ρ;τ ∈ ρs;τs, SatV (GF := GF) (Loc := Loc) ρ τ) ⊢@{T} ⌜ρs.map Share.layout = τs.map Share.layout⌝
  | [], [] => pure_intro rfl
  | [], _ :: _ => false_elim
  | _ :: _, [] => false_elim
  | _ :: _, _ :: _ => by
    refine BigSepL2.bigSepL2_cons.1.trans ((sep_mono satV_layout satVs_layout).trans ?_)
    exact pure_sep.1.trans (pure_mono fun ⟨h, hs⟩ => by simp [h, hs])

/-- P: a pinned pointer re-packed from its pointee. -/
theorem satF_ptr {σ υ : Share CAtom K B} {b : B} {ℓ ℓ' : Loc}
    (hp : ∀ r : Share CAtom K B, υ.pinOf = Option.none ∨ (Share.pin (LocGeom.addr ℓ') r).pinOf = υ.pinOf) :
    SatF (GF := GF) ((σ, ℓ') : LCode Loc K B) (υ, ℓ') ⊢@{T}
      SatF ((.ptr b (.pin (LocGeom.addr ℓ') σ), ℓ) : LCode Loc K B) (.ptr b υ, ℓ) :=
  satF_map (fun r => ((.ptr b (.pin (LocGeom.addr ℓ') r), ℓ) : LCode Loc K B))
    (fun _ _ _ hu => ResLaws.con_ptr hu rfl ℓ)
    (fun r => (leF_pin_l (GF := GF) (Loc := Loc) (x := LocGeom.addr ℓ') (σ₁ := r) (τ₁ := υ) (ℓ := ℓ')).trans
      (leF_ptr (GF := GF) (b := b) (ℓ := ℓ) (ℓ' := ℓ') (σ := .pin (LocGeom.addr ℓ') r) (τ := υ) (hp r)))

/-- `σ'` is the value moved out of the stored `σ`: top pins dropped, fields moved, pointers kept. -/
inductive Moved : Share CAtom K B → Share CAtom K B → Prop
  | val (k : K) : Moved (.val k) (.val k)
  | empty (L : Layout B) : Moved (.empty L) (.empty L)
  | ptr (b : B) (σ : Share CAtom K B) : Moved (.ptr b σ) (.ptr b σ)
  | fn (n : FnNode K) (ats : List CAtom) (b : B) : Moved (.fn n ats b) (.fn n ats b)
  | tuple {σs' σs : List (Share CAtom K B)} (hl : σs'.length = σs.length)
      (h : ∀ i (h₁ : i < σs'.length) (h₂ : i < σs.length), Moved σs'[i] σs[i]) : Moved (.tuple σs') (.tuple σs)
  | con {b : B} {n : Nat} {σs' σs : List (Share CAtom K B)} (hl : σs'.length = σs.length)
      (h : ∀ i (h₁ : i < σs'.length) (h₂ : i < σs.length), Moved σs'[i] σs[i]) :
      Moved (.variant b [(n, σs')]) (.variant b [(n, σs)])
  | ex {ats : List CAtom} {b : B} {n : Nat} {σs' σs : List (Share CAtom K B)} (hl : σs'.length = σs.length)
      (h : ∀ i (h₁ : i < σs'.length) (h₂ : i < σs.length), Moved σs'[i] σs[i]) :
      Moved (.ex ats (.variant b [(n, σs')])) (.ex ats (.variant b [(n, σs)]))
  | pin {x : Nat} {σ' σ : Share CAtom K B} : Moved σ' σ → Moved σ' (.pin x σ)

theorem Moved.nil : Moved (K := K) (B := B) (.tuple []) (.tuple []) := .tuple rfl fun _ h => absurd h (by simp)

theorem Moved.cons {σ' σ : Share CAtom K B} {σs' σs : List (Share CAtom K B)} (h : Moved σ' σ)
    (hs : Moved (.tuple σs') (.tuple σs)) : Moved (.tuple (σ' :: σs')) (.tuple (σ :: σs)) := by
  cases hs with
  | tuple hl hs =>
    refine .tuple (by simp [hl]) fun i h₁ h₂ => ?_
    cases i with
    | zero => exact h
    | succ i => exact hs i (by simpa using h₁) (by simpa using h₂)

theorem Moved.toCon {σs' σs : List (Share CAtom K B)} {b : B} {n : Nat} (h : Moved (.tuple σs') (.tuple σs)) :
    Moved (.variant b [(n, σs')]) (.variant b [(n, σs)]) := by
  cases h with
  | tuple hl hs => exact .con hl hs

theorem Moved.toEx {ats : List CAtom} {σs' σs : List (Share CAtom K B)} {b : B} {n : Nat}
    (h : Moved (.tuple σs') (.tuple σs)) :
    Moved (.ex ats (.variant b [(n, σs')])) (.ex ats (.variant b [(n, σs)])) := by
  cases h with
  | tuple hl hs => exact .ex hl hs

theorem forall₂_of_getElem {α β : Type _} {r : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.length = l₂.length →
      (∀ i (h₁ : i < l₁.length) (h₂ : i < l₂.length), r l₁[i] l₂[i]) → List.Forall₂ r l₁ l₂
  | [], [], _, _ => .nil
  | _ :: _, [], hl, _ => absurd hl (by simp)
  | [], _ :: _, hl, _ => absurd hl (by simp)
  | a :: l₁, b :: l₂, hl, h => .cons (h 0 (by simp) (by simp))
      (forall₂_of_getElem (by simpa using hl) fun i h₁ h₂ => h (i + 1) (by simpa using h₁) (by simpa using h₂))

theorem Moved.le {σ' σ : Share CAtom K B} (h : Moved σ' σ) (w : World) : w ⊩ σ' ≤ₕ σ := by
  induction h with
  | val | empty | ptr | fn => exact leHf_refl w _
  | tuple hl _ ih => exact leHf_tuple (forall₂_of_getElem hl ih)
  | con hl _ ih => exact con_leHf_variant List.mem_cons_self (forall₂_of_getElem hl ih)
  | ex hl _ ih => exact leHf_ex_con (forall₂_of_getElem hl ih)
  | pin _ ih => exact leHf_trans ih leHf_pin

theorem moved_unf {L : Slot → LCode Loc K B → Prop} {D : Atom → Prop} {σ' σ : Share CAtom K B} (h : Moved σ' σ) :
    ∀ {ℓ : Loc} {R : LCode Loc K B}, Codes.unf (W := World) L D ((σ, ℓ) : LCode Loc K B) R →
      ∃ R' : Share CAtom K B, Moved R' R.1 ∧ ∀ ℓ₂ : Loc, Codes.unf (W := World) L D ((σ', ℓ₂) : LCode Loc K B) (R', ℓ₂) := by
  induction h with
  | val k =>
    intro ℓ R hu; obtain rfl := ResLaws.inv_rigid (σ := .val k) trivial hu; exact ⟨_, .val k, fun _ => ResLaws.refl _⟩
  | empty L₀ =>
    intro ℓ R hu; obtain rfl := ResLaws.inv_rigid (σ := .empty L₀) trivial hu; exact ⟨_, .empty L₀, fun _ => ResLaws.refl _⟩
  | fn n ats b =>
    intro ℓ R hu; obtain rfl := ResLaws.inv_rigid (σ := .fn n ats b) trivial hu; exact ⟨_, .fn n ats b, fun _ => ResLaws.refl _⟩
  | ptr b X =>
    intro ℓ R hu
    rcases ResLaws.inv_ptr hu with rfl | ⟨y, X₀, ℓ', ρ, rfl, hy, rfl, h'⟩
    · exact ⟨_, .ptr b X, fun _ => ResLaws.refl _⟩
    · exact ⟨_, .ptr b _, fun ℓ₂ => ResLaws.con_ptr h' hy ℓ₂⟩
  | @tuple σs' σs hl _ ih =>
    intro ℓ R hu
    obtain ⟨ρs, rfl, hlρ, hs⟩ := ResLaws.inv_tuple hu
    have hf : ∀ i (hi : i < σs.length), ∃ R' : Share CAtom K B, Moved R' (ρs[i]'(hlρ ▸ hi)) ∧
        ∀ ℓ₂ : Loc, Codes.unf (W := World) L D (((σs'[i]'(hl ▸ hi)), ℓ₂) : LCode Loc K B) (R', ℓ₂) :=
      fun i hi => ih i (hl ▸ hi) hi (hs i hi (hlρ ▸ hi))
    choose f hf₁ hf₂ using hf
    refine ⟨.tuple (List.ofFn fun i : Fin σs.length => f i i.2), .tuple (by simp [hlρ]) fun i h₁ h₂ => ?_,
      fun ℓ₂ => ResLaws.con_tuple (by simp [hl]) fun i h₁ h₂ => ?_⟩
    · simpa using hf₁ i (by simpa using h₁)
    · simpa using hf₂ i (hl ▸ h₁) (LocGeom.field ℓ₂ i)
  | @con b n σs' σs hl _ ih =>
    intro ℓ R hu
    obtain ⟨ρs, rfl, hlρ, hs⟩ := ResLaws.inv_con hu
    have hf : ∀ i (hi : i < σs.length), ∃ R' : Share CAtom K B, Moved R' (ρs[i]'(hlρ ▸ hi)) ∧
        ∀ ℓ₂ : Loc, Codes.unf (W := World) L D (((σs'[i]'(hl ▸ hi)), ℓ₂) : LCode Loc K B) (R', ℓ₂) :=
      fun i hi => ih i (hl ▸ hi) hi (hs i hi (hlρ ▸ hi))
    choose f hf₁ hf₂ using hf
    refine ⟨.variant b [(n, List.ofFn fun i : Fin σs.length => f i i.2)], .con (by simp [hlρ]) fun i h₁ h₂ => ?_,
      fun ℓ₂ => ResLaws.con_con (by simp [hl]) fun i h₁ h₂ => ?_⟩
    · simpa using hf₁ i (by simpa using h₁)
    · simpa using hf₂ i (hl ▸ h₁) (LocGeom.cfield ℓ₂ n i)
  | @ex ats b n σs' σs hl _ ih =>
    intro ℓ R hu
    obtain ⟨ρs, rfl, hlρ, hs⟩ := ResLaws.inv_exCon hu
    have hf : ∀ i (hi : i < σs.length), ∃ R' : Share CAtom K B, Moved R' (ρs[i]'(hlρ ▸ hi)) ∧
        ∀ ℓ₂ : Loc, Codes.unf (W := World) L D (((σs'[i]'(hl ▸ hi)), ℓ₂) : LCode Loc K B) (R', ℓ₂) :=
      fun i hi => ih i (hl ▸ hi) hi (hs i hi (hlρ ▸ hi))
    choose f hf₁ hf₂ using hf
    refine ⟨.ex ats (.variant b [(n, List.ofFn fun i : Fin σs.length => f i i.2)]),
      .ex (by simp [hlρ]) fun i h₁ h₂ => ?_,
      fun ℓ₂ => ResLaws.con_ex (by simp [hl]) fun i h₁ h₂ => ?_⟩
    · simpa using hf₁ i (by simpa using h₁)
    · simpa using hf₂ i (hl ▸ h₁) (LocGeom.cfield ℓ₂ n i)
  | pin _ ih =>
    intro ℓ R hu
    obtain ⟨ρ, rfl, h'⟩ := ResLaws.inv_pin hu
    obtain ⟨R', hm, hu'⟩ := ih h'
    exact ⟨R', .pin hm, hu'⟩

/-- The deaths of a log, now. -/
theorem deaths_now : ∀ {Ds : List Atom}, ([∗list] m ∈ Ds, dead m) ⊢@{T} now fun w => ∀ m ∈ Ds, m ∈ w.dead
  | [] => Affine.affine.trans (now_intro fun _ _ h => absurd h (by simp))
  | m :: Ds => BigSepL.bigSepL_cons.1.trans <| (sep_mono_right (deaths_now (Ds := Ds))).trans <|
      now_sep_now.trans <| now_mono fun _ h m' hm' => (List.mem_cons.1 hm').elim (· ▸ h.1) (h.2 m')

theorem evLog_deaths {Zs : LogL Loc K B} {Ds : List Atom} :
    evLog (GF := GF) Zs Ds ⊢@{T} (now fun w => ∀ m ∈ Ds, m ∈ w.dead) ∗ evLog Zs Ds := by
  unfold evLog
  iintro ⟨HF, #HD⟩
  isplitl []
  · iapply (deaths_now (GF := GF) (Loc := Loc) (K := K) (B := B) (Ds := Ds)); iexact HD
  isplitl [HF]; iexact HF; iexact HD

/-- Completeness of the unfolding carried back to a deeply normal stored code (`Res.gap`). -/
theorem satF_complete {σ τ : Share CAtom K B} {ℓ : Loc} :
    SatF (GF := GF) ((σ, ℓ) : LCode Loc K B) (τ, ℓ) ∗ dnfN σ ∗ completeN τ ⊢@{T}
      completeN σ ∗ SatF ((σ, ℓ) : LCode Loc K B) (τ, ℓ) := by
  iintro ⟨Hs, #HD, #HC⟩
  ihave ⟨%r, %Zs, %Ds, %hu, HE, #Hle⟩ := satF_openAt (GF := GF) (σ := σ) (ℓ := ℓ) (p := ((τ, ℓ) : LCode Loc K B)) $$ Hs
  ihave #Hr := completeN_le (GF := GF) (Loc := Loc) (σ := r) (τ := τ) $$ [Hle HC]
  · isplitl []; iapply (leF_leS (GF := GF) (σ := r) (τ := τ) (ℓ := ℓ)); iexact Hle; iexact HC
  ihave ⟨HDs, HE⟩ := evLog_deaths (GF := GF) (Zs := Zs) (Ds := Ds) $$ HE
  have key : ∀ w : World, ((∀ m ∈ Ds, m ∈ w.dead) ∧ (σ.dnf (Worlds.dead w) = true ∧
      r.complete (Worlds.dead w))) → σ.complete (Worlds.dead w) := fun w ⟨hDs, hd, hc⟩ hg =>
    hc (ResLaws.gap (c := ((σ, ℓ) : LCode Loc K B)) (R := (r, ℓ))
      (fun e he => IslandsReal.dead_iff.2 (hDs _ he)) hu hd hg)
  have hK : (now fun w : World => ∀ m ∈ Ds, m ∈ w.dead) ∗ (dnfN σ ∗ completeN r) ⊢@{T} completeN σ := by
    unfold dnfN completeN; exact ((sep_mono_right now_sep_now).trans now_sep_now).trans (now_mono key)
  isplitl [HDs]
  · iapply hK
    isplitl [HDs]; iexact HDs; isplitl []; iexact HD; iexact Hr
  · unfold SatF
    iexists (r, ℓ), Zs, Ds
    isplit; ipureintro; exact hu
    isplitl [HE]; iexact HE; iexact Hle

/-- The pins on top of a deeply normal stored code dropped, its `SatF` kept (`Res.unpin`). -/
theorem satF_unpin {σ τ : Share CAtom K B} {ℓ : Loc} :
    SatF (GF := GF) ((σ, ℓ) : LCode Loc K B) (τ, ℓ) ∗ dnfN σ ⊢@{T} SatF ((σ.unpin, ℓ) : LCode Loc K B) (τ, ℓ) := by
  iintro ⟨Hs, #HD⟩
  ihave ⟨%r, %Zs, %Ds, %hu, HE, #Hle⟩ := satF_openAt (GF := GF) (σ := σ) (ℓ := ℓ) (p := ((τ, ℓ) : LCode Loc K B)) $$ Hs
  ihave ⟨HDs, HE⟩ := evLog_deaths (GF := GF) (Zs := Zs) (Ds := Ds) $$ HE
  have hK : (now fun w : World => ∀ m ∈ Ds, m ∈ w.dead) ∗ dnfN σ ⊢@{T}
      ⌜Codes.unf (W := World) (finOf Zs) (· ∈ Ds) ((σ.unpin, ℓ) : LCode Loc K B) (r.unpin, ℓ)⌝ := by
    unfold dnfN
    exact now_sep_now.trans (now_elim fun w ⟨hDs, hd⟩ =>
      ResLaws.unpin (c := ((σ, ℓ) : LCode Loc K B)) (R := (r, ℓ)) (d := Worlds.dead w)
        (fun e he => IslandsReal.dead_iff.2 (hDs _ he)) hu (ResCore.ResLaws.dnf_not_loanTopU hd))
  ihave %hu' := hK $$ [HDs]
  · isplitl [HDs]; iexact HDs; iexact HD
  unfold SatF
  iexists (r.unpin, ℓ), Zs, Ds
  isplit; ipureintro; exact hu'
  isplitl [HE]; iexact HE
  iapply (leF_trans (GF := GF) (c' := ((r, ℓ) : LCode Loc K B))); isplitl []
  · iapply (leF_unpin (GF := GF) (σ := r) (ℓ := ℓ)); iempintro
  · iexact Hle

/-- UNF-FLAT at a deeply normal witness with no pin on top: its unfolding is head-normal now, below the type. -/
theorem satF_whnf_dnf {σ τ : Share CAtom K B} {ℓ : Loc} (hp : ∀ x υ, σ ≠ .pin x υ) :
    SatF (GF := GF) ((σ, ℓ) : LCode Loc K B) (τ, ℓ) ∗ dnfN σ ∗ whnfN σ ⊢@{T}
      ∃ (r : Share CAtom K B) (Zs : LogL Loc K B) (Ds : List Atom),
        ⌜Codes.unf (W := World) (finOf Zs) (· ∈ Ds) ((σ, ℓ) : LCode Loc K B) (r, ℓ)⌝ ∧
          (now (fun w : World => ∀ m ∈ Ds, m ∈ w.dead) ∗ evLog Zs Ds ∗ leF ((r, ℓ) : LCode Loc K B) (τ, ℓ) ∗
            whnfN r) := by
  iintro ⟨Hs, #HD, #HW⟩
  ihave ⟨%r, %Zs, %Ds, %hu, HE, #Hle⟩ := satF_openAt (GF := GF) (σ := σ) (ℓ := ℓ) (p := ((τ, ℓ) : LCode Loc K B)) $$ Hs
  ihave ⟨#HDs, HE⟩ := evLog_deaths (GF := GF) (Zs := Zs) (Ds := Ds) $$ HE
  have hK : (now fun w : World => ∀ m ∈ Ds, m ∈ w.dead) ∗ (dnfN σ ∗ whnfN σ) ⊢@{T} whnfN r := by
    unfold dnfN whnfN
    exact ((sep_mono_right now_sep_now).trans now_sep_now).trans (now_mono fun w ⟨hDs, hd, hw⟩ =>
      ResLaws.whnf_dnf (σ := σ) (ℓ := ℓ) (R := (r, ℓ))
        (fun e he => IslandsReal.dead_iff.2 (hDs _ he)) hp hd hw hu)
  ihave #Hr := hK $$ []
  · isplitl []; iexact HDs; isplitl []; iexact HD; iexact HW
  iexists r, Zs, Ds
  isplit; ipureintro; exact hu
  isplitl []; iexact HDs
  isplitl [HE]; iexact HE
  isplitl []; iexact Hle; iexact Hr

theorem deaths_dnf {σ : Share CAtom K B} {Ds : List Atom} :
    (now fun w : World => ∀ m ∈ Ds, m ∈ w.dead) ∗ dnfN σ ⊢@{T}
      ⌜∃ d : CAtom → Bool, (∀ e : Slot, e.atom ∈ Ds → d e = true) ∧ σ.dnf d = true⌝ := by
  unfold dnfN
  exact now_sep_now.trans (now_elim fun w ⟨h₁, h₂⟩ =>
    ⟨Worlds.dead w, fun e he => IslandsReal.dead_iff.2 (h₁ _ he), h₂⟩)

theorem alive_not_mem {a : Atom} {Ds : List Atom} :
    alive a ∗ (now fun w : World => ∀ m ∈ Ds, m ∈ w.dead) ⊢@{T} ⌜a ∉ Ds⌝ := by
  unfold alive
  exact now_sep_now.trans (now_elim fun w ⟨h₁, h₂⟩ hm => h₁ (h₂ _ hm))

theorem dnfN_unpinU {σ : Share CAtom K B} : dnfN (GF := GF) (Loc := Loc) σ ⊢@{T} dnfN σ.unpin := by
  unfold dnfN; exact now_mono fun _ h => by rw [ResCore.ResLaws.dnf_unpinU]; exact h

/-- H: a field of a tuple read at the tuple's unfolding, with the same log. -/
theorem satF_tuple_get {σs ρs τs : List (Share CAtom K B)} {ℓ : Loc} {i : Nat} {Zs : LogL Loc K B}
    {Ds : List Atom} (h₁ : i < σs.length) (h₂ : i < τs.length)
    (hu : Codes.unf (W := World) (finOf Zs) (· ∈ Ds) ((.tuple σs, ℓ) : LCode Loc K B) (.tuple ρs, ℓ)) :
    evLog (GF := GF) Zs Ds ∗ leF ((.tuple ρs, ℓ) : LCode Loc K B) (.tuple τs, ℓ) ⊢@{T}
      SatF ((σs[i], LocGeom.field ℓ i) : LCode Loc K B) (τs[i], LocGeom.field ℓ i) := by
  obtain ⟨ρs', e, hl, hs⟩ := ResLaws.inv_tuple hu
  simp only [Prod.mk.injEq, Share.tuple.injEq, and_true] at e
  subst e
  have h₃ : i < ρs.length := hl ▸ h₁
  iintro ⟨HE, #Hle⟩
  unfold SatF
  iexists ((ρs[i], LocGeom.field ℓ i) : LCode Loc K B), Zs, Ds
  isplit; ipureintro; exact hs i h₁ h₃
  isplitl [HE]; iexact HE
  iapply (leF_tuple_get (GF := GF) (ℓ := ℓ) (ℓ' := LocGeom.field ℓ i) h₃ h₂); iexact Hle

/-- P′: one field of a tuple replaced, at the tuple's unfolding; the field's log appended. -/
theorem satF_tuple_setU {σs ρs τs : List (Share CAtom K B)} {σ' υ : Share CAtom K B} {ℓ : Loc} {i : Nat}
    {Zs : LogL Loc K B} {Ds : List Atom}
    (hu : Codes.unf (W := World) (finOf Zs) (· ∈ Ds) ((.tuple σs, ℓ) : LCode Loc K B) (.tuple ρs, ℓ)) :
    evLog (GF := GF) Zs Ds ∗ leF ((.tuple ρs, ℓ) : LCode Loc K B) (.tuple τs, ℓ) ∗
      SatF ((σ', LocGeom.field ℓ i) : LCode Loc K B) (υ, LocGeom.field ℓ i) ⊢@{T}
      SatF ((.tuple (σs.set i σ'), ℓ) : LCode Loc K B) (.tuple (τs.set i υ), ℓ) := by
  obtain ⟨ρs', e, hl, hs⟩ := ResLaws.inv_tuple hu
  simp only [Prod.mk.injEq, Share.tuple.injEq, and_true] at e
  subst e
  iintro ⟨HE, #Hle, HF⟩
  ihave ⟨%R', %Zs', %Ds', %hu', HE', #HF'⟩ := satF_openAt (GF := GF) (σ := σ') (ℓ := LocGeom.field ℓ i)
    (p := ((υ, LocGeom.field ℓ i) : LCode Loc K B)) $$ HF
  unfold SatF
  iexists ((.tuple (ρs.set i R'), ℓ) : LCode Loc K B), Zs ++ Zs', Ds ++ Ds'
  isplit
  · ipureintro
    refine ResLaws.con_tuple (by simpa using hl) fun j h₁ h₂ => ?_
    by_cases e : i = j
    · subst e
      simpa using ResLaws.mono finOf_right (fun _ ha => List.mem_append_right _ ha) hu'
    · simpa [List.getElem_set, e] using ResLaws.mono finOf_left (fun _ ha => List.mem_append_left _ ha)
        (hs j (by simpa using h₁) (by simpa using h₂))
  isplitl [HE HE']
  · iapply (evLog_app (GF := GF) (Zs₁ := Zs) (Zs₂ := Zs') (Ds₁ := Ds) (Ds₂ := Ds')); isplitl [HE] <;> iassumption
  iapply (leF_trans (GF := GF) (c' := ((.tuple (ρs.set i υ), ℓ) : LCode Loc K B))); isplitl []
  · iapply (leF_tuple_set (GF := GF) (σs := ρs) (i := i) (ℓ := ℓ) (ℓ' := LocGeom.field ℓ i)); iexact HF'
  · iapply (leF_tuple_set₂ (GF := GF) (σs := ρs) (τs := τs) (i := i) (ℓ := ℓ)); iexact Hle

/-- The log of an unfolding, with its settling once `A` is dead (for `ready_ownX`). -/
theorem satF_settledOnX (A : Finset Atom) {c p : LCode Loc K B} :
    settledAfter A p ∗ SatF (GF := GF) c p ⊢@{T} ∃ Zs : LogL Loc K B, evFin Zs ∗ settledOnX A Zs c := by
  iintro ⟨HA, HS⟩
  ihave ⟨%R, %Zs, %Ds, %h, HE, HL⟩ := (show SatF (GF := GF) c p ⊢@{T}
    ∃ (R : LCode Loc K B) (Zs : LogL Loc K B) (Ds : List Atom),
      ⌜Codes.unf (W := World) (finOf Zs) (· ∈ Ds) c R⌝ ∧ (evLog Zs Ds ∗ leF R p) from .rfl) $$ HS
  ihave ⟨HN, HE⟩ := evLog_deaths (GF := GF) (Zs := Zs) (Ds := Ds) $$ HE
  ihave HO := settledAfter_on (GF := GF) (A := A) (c := R) $$ [HL HA]
  · iapply (settledAfter_antitone (GF := GF) (A := A) (c' := p)); isplitl [HL]; iexact HL; iexact HA
  have hX : (now fun w => ∀ m ∈ Ds, m ∈ w.dead) ∗ settledOnF A R ⊢@{T} settledOnX A Zs c :=
    log_now_sep_now.trans <| (now_mono (μ := fun w => Codes.unf (W := World) (finOf Zs) (Islands.IWorld.dead w ·)
      c R ∧ Codes.settlesOn (killT A w) (Islands.Newly w (killT A w)) R)
      fun _ h' => ⟨ResLaws.mono (fun _ _ h => h) (fun a ha => h'.1 a ha) h, h'.2⟩).trans <|
      exists_intro (Ψ := fun R => now fun w => Codes.unf (W := World) (finOf Zs) (Islands.IWorld.dead w ·)
        c R ∧ Codes.settlesOn (killT A w) (Islands.Newly w (killT A w)) R) R
  iexists Zs
  isplitl [HE]
  · iapply (show evLog (GF := GF) Zs Ds ⊢@{T} evFin Zs from sep_elim_left); iexact HE
  · iapply hX; isplitl [HN]; iexact HN; iexact HO

end BorrowCheck.BL.RawI
