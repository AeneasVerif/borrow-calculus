module

public import BorrowCheck.BL.Sem.NormSplitYLoc
public import BorrowCheck.BL.Sem.DnfLoc

@[expose] public noncomputable section

/-! L4, located: the split asked by `normY` for deep normality and the strip of the dead keys, with every answer
    below in `NLe` form (NLe-CONG); no `Laws.unf_eq`. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open Islands2 (Codes Laws)
open ResCore (ResLaws)

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)]
  [IslandsExTok GF] [IslandsTokBind GF (LCode Loc K B)] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]
  [IslandsEx GF (LCode Loc K B) interpI]
  [ResLaws (Codes.unf (W := World) (C := LCode Loc K B))]

local notation "T" => tProp GF (LCode Loc K B)

attribute [local instance] IslandsG.fin_persistent

instance nle_affine {c' c : LCode Loc K B} : Affine (NLe (GF := GF) c' c) := by unfold NLe evLog; infer_instance

theorem nleU_nle {c' c : LCode Loc K B} : nleU (GF := GF) c' c ⊢@{T} NLe c' c := .rfl

/-- Fieldwise `NLe` of two lists of places, of the same layouts. -/
def NLs : List (Share CAtom K B) → List (Share CAtom K B) → (Nat → Loc) → Nat → T
  | [], [], _, _ => iprop(emp)
  | σ' :: σs', σ :: σs, f, k => iprop(⌜σ'.layout = σ.layout⌝ ∧
      (NLe ((σ', f k) : LCode Loc K B) (σ, f k) ∗ NLs σs' σs f (k + 1)))
  | [], _ :: _, _, _ => iprop(False)
  | _ :: _, [], _, _ => iprop(False)

theorem nls_refl : ∀ (σs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat), emp ⊢@{T} NLs σs σs f k
  | [], _, _ => by simp only [NLs]; exact .rfl
  | σ :: σs, f, k => by
    simp only [NLs]
    exact and_intro (pure_intro (by simp)) (sep_emp.2.trans (sep_mono nle_refl (nls_refl σs f (k + 1))))

theorem nls_lay : ∀ (σs' σs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat),
    NLs σs' σs f k ⊢@{T} ⌜σs'.length = σs.length ∧ Share.layouts σs' = Share.layouts σs⌝
  | [], [], _, _ => pure_intro ⟨rfl, rfl⟩
  | σ' :: σs', σ :: σs, f, k => by
    simp only [NLs]
    refine (and_intro and_elim_l (and_elim_r.trans (sep_elim_right.trans (nls_lay σs' σs f (k + 1))))).trans ?_
    exact pure_and.1.trans (pure_mono fun ⟨h, h₁, h₂⟩ => ⟨by simp [h₁], by simp only [Share.layouts]; rw [h, h₂]⟩)
  | [], _ :: _, _, _ => by simp only [NLs]; exact false_elim
  | _ :: _, [], _, _ => by simp only [NLs]; exact false_elim

theorem nls_layK {σs' σs : List (Share CAtom K B)} {f : Nat → Loc} {k : Nat} :
    NLs σs' σs f k ⊢@{T} ⌜σs'.length = σs.length ∧ Share.layouts σs' = Share.layouts σs⌝ ∧ NLs σs' σs f k :=
  and_intro (nls_lay σs' σs f k) .rfl

theorem nls_tuple {ℓ : Loc} : ∀ (pre σs' σs : List (Share CAtom K B)),
    NLs σs' σs (LocGeom.field ℓ) pre.length ⊢@{T}
      NLe ((.tuple (pre ++ σs'), ℓ) : LCode Loc K B) (.tuple (pre ++ σs), ℓ)
  | pre, [], [] => by simp only [NLs]; exact nle_refl
  | pre, σ' :: σs', σ :: σs => by
    simp only [NLs]
    have hi : pre.length < (pre ++ σ :: σs).length := by simp
    have h1 := nle_tupleSet (GF := GF) (ℓ := ℓ) (σ' := σ') hi
    have e1 : (pre ++ σ :: σs)[pre.length] = σ := by simp
    have e2 : (pre ++ σ :: σs).set pre.length σ' = pre ++ σ' :: σs := by simp
    rw [e1, e2] at h1
    have h2 := nls_tuple (ℓ := ℓ) (pre ++ [σ']) σs' σs
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at h2
    exact and_elim_r.trans (sep_comm.1.trans ((sep_mono h2 h1).trans nle_trans))
  | _, [], _ :: _ => by simp only [NLs]; exact false_elim
  | _, _ :: _, [] => by simp only [NLs]; exact false_elim

theorem nls_con {ℓ : Loc} {b : B} {n : Nat} : ∀ (pre σs' σs : List (Share CAtom K B)),
    NLs σs' σs (LocGeom.cfield ℓ n) pre.length ⊢@{T}
      NLe ((.variant b [(n, pre ++ σs')], ℓ) : LCode Loc K B) (.variant b [(n, pre ++ σs)], ℓ)
  | pre, [], [] => by simp only [NLs]; exact nle_refl
  | pre, σ' :: σs', σ :: σs => by
    simp only [NLs]
    have hi : pre.length < (pre ++ σ :: σs).length := by simp
    have h1 := nle_conSet (GF := GF) (ℓ := ℓ) (b := b) (n := n) (σ' := σ') hi
    have e1 : (pre ++ σ :: σs)[pre.length] = σ := by simp
    have e2 : (pre ++ σ :: σs).set pre.length σ' = pre ++ σ' :: σs := by simp
    rw [e1, e2] at h1
    have h2 := nls_con (ℓ := ℓ) (b := b) (n := n) (pre ++ [σ']) σs' σs
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at h2
    exact and_elim_r.trans (sep_comm.1.trans ((sep_mono h2 h1).trans nle_trans))
  | _, [], _ :: _ => by simp only [NLs]; exact false_elim
  | _, _ :: _, [] => by simp only [NLs]; exact false_elim

theorem nls_tuple0 {ℓ : Loc} {σs' σs : List (Share CAtom K B)} :
    NLs σs' σs (Mem.field GF ℓ) 0 ⊢@{T} NLe ((.tuple σs', ℓ) : LCode Loc K B) (.tuple σs, ℓ) :=
  nls_tuple (GF := GF) (ℓ := ℓ) [] σs' σs

theorem nls_con0 {ℓ : Loc} {b : B} {n : Nat} {σs' σs : List (Share CAtom K B)} :
    NLs σs' σs (Mem.cfield GF ℓ n) 0 ⊢@{T}
      NLe ((.variant b [(n, σs')], ℓ) : LCode Loc K B) (.variant b [(n, σs)], ℓ) :=
  nls_con (GF := GF) (ℓ := ℓ) (b := b) (n := n) [] σs' σs

theorem nls_exCon {ℓ : Loc} {ats : List CAtom} {b : B} {n : Nat} : ∀ (pre σs' σs : List (Share CAtom K B)),
    NLs σs' σs (LocGeom.cfield ℓ n) pre.length ⊢@{T}
      NLe ((.ex ats (.variant b [(n, pre ++ σs')]), ℓ) : LCode Loc K B) (.ex ats (.variant b [(n, pre ++ σs)]), ℓ)
  | pre, [], [] => by simp only [NLs]; exact nle_refl
  | pre, σ' :: σs', σ :: σs => by
    simp only [NLs]
    have hi : pre.length < (pre ++ σ :: σs).length := by simp
    have h1 := nle_exConSet (GF := GF) (ℓ := ℓ) (ats := ats) (b := b) (n := n) (σ' := σ') hi
    have e1 : (pre ++ σ :: σs)[pre.length] = σ := by simp
    have e2 : (pre ++ σ :: σs).set pre.length σ' = pre ++ σ' :: σs := by simp
    rw [e1, e2] at h1
    have h2 := nls_exCon (ℓ := ℓ) (ats := ats) (b := b) (n := n) (pre ++ [σ']) σs' σs
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at h2
    exact and_elim_r.trans (sep_comm.1.trans ((sep_mono h2 h1).trans nle_trans))
  | _, [], _ :: _ => by simp only [NLs]; exact false_elim
  | _, _ :: _, [] => by simp only [NLs]; exact false_elim

theorem nls_exCon0 {ℓ : Loc} {ats : List CAtom} {b : B} {n : Nat} {σs' σs : List (Share CAtom K B)} :
    NLs σs' σs (Mem.cfield GF ℓ n) 0 ⊢@{T}
      NLe ((.ex ats (.variant b [(n, σs')]), ℓ) : LCode Loc K B) (.ex ats (.variant b [(n, σs)]), ℓ) :=
  nls_exCon (GF := GF) (ℓ := ℓ) (ats := ats) (b := b) (n := n) [] σs' σs

theorem pinOf_some {σ : Share CAtom K B} {y : Nat} (h : σ.pinOf = some y) : ∃ X, σ = .pin y X := by
  cases σ <;> simp_all [Share.pinOf]

theorem nle_ptrP {b : B} {σ' σ : Share CAtom K B} {ℓ ℓ' : Loc} (hx : σ.pinOf = some (LocGeom.addr ℓ'))
    (hp : σ.pinOf = Option.none ∨ σ'.pinOf = σ.pinOf) :
    NLe (GF := GF) ((σ', ℓ') : LCode Loc K B) (σ, ℓ') ⊢@{T} NLe (.ptr b σ', ℓ) (.ptr b σ, ℓ) := by
  have hp' : σ'.pinOf = σ.pinOf := hp.resolve_left (by rw [hx]; simp)
  obtain ⟨X, rfl⟩ := pinOf_some hx
  obtain ⟨X', rfl⟩ := pinOf_some (hp'.trans hx)
  exact nle_unpin.trans (nle_ptr rfl)

theorem satF_locEq {σ τ : Share CAtom K B} {ℓ ℓ' : Loc} :
    SatF (GF := GF) ((σ, ℓ') : LCode Loc K B) (τ, ℓ) ⊢@{T} ⌜ℓ' = ℓ⌝ ∧ SatF (σ, ℓ') (τ, ℓ) := by
  unfold SatF
  iintro ⟨%R, %Zs, %Ds, %h, HE, #H⟩
  ihave %hl := (leF_loc (GF := GF) (r := R) (q := ((τ, ℓ) : LCode Loc K B))) $$ H
  isplit
  · ipureintro; exact (ResLaws.loc h).symm.trans hl
  · iexists R, Zs, Ds
    isplit
    · ipureintro; exact h
    · isplitl [HE]
      · iexact HE
      · iexact H

variable {σ τ : Share CAtom K B} {ℓ : Loc}

omit [IslandsTokBind GF (LCode Loc K B)] [IslandsEx GF (LCode Loc K B) interpI] in
/-- Enclosed dead-end exhaustion at binding set `B₁`: claim or show key carrying `B₁`, receiving `rawI_at B₁`. -/
def ExhYEx (B₁ : Finset Atom) (t : Slot) (q : LCode Loc K B) (A : T) : T :=
  iprop((ClaimIn B₁ t q ∗ (∀ c₀ f₀, liftI (IslandsTok.FinR t c₀ f₀) ∗ leU c₀ q ∗ rawI_at B₁ c₀.1 c₀.2 -∗ A)) ∨
    (∃ p, KeyIn B₁ t .show q p ∗ (rawI_at B₁ q.1 q.2 -∗ A)))

omit [IslandsTokBind GF (LCode Loc K B)] [IslandsEx GF (LCode Loc K B) interpI] in
theorem exhYEx_mono {B₁ : Finset Atom} {t : Slot} {q : LCode Loc K B} {A X : T} :
    ExhYEx (GF := GF) B₁ t q A ∗ (A -∗ X) ⊢@{T} ExhYEx B₁ t q X := by
  unfold ExhYEx
  iintro ⟨(⟨HC, HW⟩ | ⟨%p, HK, HW⟩), HAX⟩
  · ileft; iframe HC
    iintro %c₀ %f₀ H0; iapply HAX; iapply HW; iexact H0
  · iright; iexists p; iframe HK
    iintro HR; iapply HAX; iapply HW; iexact HR

/-- What a dead end inside the place `ℓ` made as `σ` (under enclosing binding `B₀`) yields back. -/
abbrev AnsD_at (B₀ : Finset Atom) (σ : Share CAtom K B) (ℓ : Loc) : T :=
  iprop(∃ σ', ⌜(σ.pinOf = Option.none ∨ σ'.pinOf = σ.pinOf) ∧ (CellHead σ → CellHead σ') ∧
      (σ.RefPointee = true → σ'.RefPointee = true) ∧ σ'.layout = σ.layout⌝ ∧
    (NLe ((σ', ℓ) : LCode Loc K B) (σ, ℓ) ∗ rawI_at B₀ σ' ℓ))

/-- What a dead end inside the fields `σs` (under enclosing binding `B₀`) yields back. -/
abbrev AnsDs_at (B₀ : Finset Atom) (σs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat) : T :=
  iprop(∃ σs', NLs σs' σs f k ∗ rawsI_at B₀ σs' f k)

abbrev DeadD_at (B₀ : Finset Atom) (σ : Share CAtom K B) (ℓ : Loc) : T :=
  iprop(∃ B₁ t q, †t.atom ∗ ExhYEx B₁ t q (AnsD_at B₀ σ ℓ))

abbrev DeadDs_at (B₀ : Finset Atom) (σs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat) : T :=
  iprop(∃ B₁ t q, †t.atom ∗ ExhYEx B₁ t q (AnsDs_at B₀ σs f k))

abbrev AnsD (σ : Share CAtom K B) (ℓ : Loc) : T := AnsD_at ∅ σ ℓ
abbrev DeadD (σ : Share CAtom K B) (ℓ : Loc) : T := DeadD_at ∅ σ ℓ

theorem splitY_at_left {B₀ : Finset Atom} (h : ∀ d, σ.dnfG d = true) :
    rawI_at B₀ σ ℓ ⊢@{T} (dnfGN σ ∗ rawI_at B₀ σ ℓ) ∨ DeadD_at B₀ σ ℓ :=
  (emp_sep.mpr.trans (sep_mono_left (dnfGN_of h))).trans or_intro_l

mutual
theorem splitWY_at : ∀ (B₀ : Finset Atom) (σ : Share CAtom K B) (ℓ : Loc),
    rawI_at B₀ σ ℓ ⊢@{T} (dnfGN σ ∗ rawI_at B₀ σ ℓ) ∨ DeadD_at B₀ σ ℓ
  | _, .val _, _ => splitY_at_left fun _ => rfl
  | _, .empty _, _ => splitY_at_left fun _ => rfl
  | _, .none _, _ => splitY_at_left fun _ => rfl
  | _, .nom _ _ _ _, _ | _, .fn _ _ _, _ => splitY_at_left fun _ => rfl
  | B₀, .life (.edit C P) a σ', ℓ => by
    by_cases h : ∃ L, σ' = .none L
    · obtain ⟨L, rfl⟩ := h; exact splitY_at_left fun _ => by simp [Share.dnfG]
    have hnn : σ'.isNone = false := isNone_eq_false fun L e => h ⟨L, e⟩
    rw [rawI_at_owner (fun L e => h ⟨L, e⟩)]
    iintro HR
    ihave Hal := (Timed.dead_or_alive (a := a.atom) : emp ⊢@{T} _) $$ []
    · iempintro
    icases Hal with (#Ha | #Ha)
    rotate_left
    · ileft; isplitl []
      · iapply (dnfGN_edit_alive (GF := GF) (Loc := Loc) (C := C) (P := P) (σ := σ')); iexact Ha
      · iexact HR
    icases HR with ⟨#HL, HK, HO⟩
    ihave ⟨#HG, HR⟩ := ownerK_at_split (GF := GF) (Loc := Loc) (K := K) (B := B) $$ HO
    ihave Hs := splitWY_at B₀ σ' ℓ $$ HR
    icases Hs with (⟨#HD, HR⟩ | ⟨%B₁, %t, %q, #Hd, HC⟩)
    · ileft; isplitl []
      · iapply (dnfGN_edit_cont (GF := GF) (Loc := Loc) (C := C) (P := P) (a := a)); iexact HD
      isplitl []; iexact HL
      isplitl [HK]; iexact HK
      iapply (ownerK_at_dead (GF := GF) (B₀ := B₀) (a := a.atom) (s := a) (P := P) (σ := σ') (ℓ := ℓ))
      isplitl []; iexact Ha; iexact HR
    iright; iexists B₁, t, q
    isplitl []; iexact Hd
    iapply (exhYEx_mono (GF := GF) (B₁ := B₁) (t := t) (q := q) (A := AnsD_at B₀ σ' ℓ))
    isplitl [HC]; iexact HC
    iintro ⟨%σ'', %hp, Hle, HR'⟩
    iexists .life (.edit C P) a (.pin (Mem.addr GF ℓ) σ'')
    isplit
    · ipureintro
      exact ⟨.inl rfl, fun h => by cases h with | edit h => exact .edit (.pin (hp.2.1 h)),
        fun hr => absurd (Share.refPointee_edit_cont hr rfl) h, by simp only [Share.layout]; exact hp.2.2.2⟩
    isplitl [Hle]
    · iapply (nle_editK (GF := GF) (C := C) (P := P) (e := a) (X' := .pin (Mem.addr GF ℓ) σ'') (X := σ') (ℓ := ℓ) hnn)
      isplitl []; iexact Ha
      iapply (nle_pinL (GF := GF) (y := Mem.addr GF ℓ) (σ' := σ'') (σ := σ') (ℓ := ℓ)); iexact Hle
    iapply (rawI_at_owner_introD (GF := GF) (B₀ := B₀) (C := C) (P := P) (σ := .pin (Mem.addr GF ℓ) σ'') rfl
      (fun _ e => by cases e))
    isplitl []; iexact Ha
    isplitl []; simp only [Share.layout_pin]; rw [hp.2.2.2]; iexact HL
    isplitl [HK]; iexact HK
    rw [rawI_at]; isplit; ipureintro; rfl; iexact HR'
  | _, .life (.read _) _ _, _ => splitY_at_left fun _ => rfl
  | B₀, .tuple σs, ℓ => by
    rw [rawI_at_tuple]
    iintro ⟨Hn, HR⟩
    ihave Hs := splitsWY_at B₀ σs (Mem.field GF ℓ) 0 $$ HR
    icases Hs with (⟨#HD, HR⟩ | ⟨%B₁, %t, %q, #Hd, HC⟩)
    · ileft; isplitl []
      · iapply (dnfGN_tuple (GF := GF) (Loc := Loc) (K := K) (B := B)).2; iexact HD
      · isplitl [Hn] <;> iassumption
    iright; iexists B₁, t, q
    isplitl []; iexact Hd
    iapply (exhYEx_mono (GF := GF) (B₁ := B₁) (t := t) (q := q) (A := AnsDs_at B₀ σs (Mem.field GF ℓ) 0))
    isplitl [HC]; iexact HC
    iintro ⟨%σs', Hle, HR'⟩
    ihave ⟨%hl, Hle⟩ := nls_layK (GF := GF) (σs' := σs') (σs := σs) (f := Mem.field GF ℓ) (k := 0) $$ Hle
    iexists .tuple σs'
    isplit
    · ipureintro; exact ⟨.inl rfl, fun _ => .tuple _, fun h => by simp [Share.RefPointee] at h,
        by simp only [Share.layout]; rw [hl.2]⟩
    isplitl [Hle]
    · iapply (nls_tuple0 (GF := GF) (ℓ := ℓ) (σs' := σs') (σs := σs)); iexact Hle
    iapply (rawI_at_tuple_intro (GF := GF) (B₀ := B₀) (σs := σs') (ℓ := ℓ) hl.1)
    isplitl [Hn] <;> iassumption
  | _, .variant b [], ℓ => by rw [rawI_at, rawAltsI_at]; exact false_elim
  | _, .variant b (_ :: _ :: _), ℓ => by rw [rawI_at, rawAltsI_at]; exact false_elim
  | B₀, .variant b [(n, σs)], ℓ => by
    rw [rawI_at, rawAltsI_at]
    iintro ⟨Hn, HR⟩
    ihave Hs := splitsWY_at B₀ σs (Mem.cfield GF ℓ n) 0 $$ HR
    icases Hs with (⟨#HD, HR⟩ | ⟨%B₁, %t, %q, #Hd, HC⟩)
    · ileft; isplitl []
      · iapply (dnfGN_variant1 (GF := GF) (Loc := Loc) (K := K) (B := B)).2; iexact HD
      · isplitl [Hn] <;> iassumption
    iright; iexists B₁, t, q
    isplitl []; iexact Hd
    iapply (exhYEx_mono (GF := GF) (B₁ := B₁) (t := t) (q := q) (A := AnsDs_at B₀ σs (Mem.cfield GF ℓ n) 0))
    isplitl [HC]; iexact HC
    iintro ⟨%σs', Hle, HR'⟩
    ihave ⟨%hl, Hle⟩ := nls_layK (GF := GF) (σs' := σs') (σs := σs) (f := Mem.cfield GF ℓ n) (k := 0) $$ Hle
    iexists .variant b [(n, σs')]
    isplit
    · ipureintro; exact ⟨.inl rfl, fun _ => .variant _ _ _, fun h => by simp [Share.RefPointee] at h, rfl⟩
    isplitl [Hle]
    · iapply (nls_con0 (GF := GF) (ℓ := ℓ) (b := b) (n := n) (σs' := σs') (σs := σs)); iexact Hle
    iapply (rawI_at_con_intro (GF := GF) (B₀ := B₀) (σs := σs') (ℓ := ℓ) (b := b) (n := n))
    rw [hl.1]
    isplitl [Hn] <;> iassumption
  | B₀, .ptr b σ, ℓ => by
    rw [rawI_at_ptr]
    iintro ⟨%ℓ', Hp, Htk, %hx, HR⟩
    ihave Hs := splitWY_at B₀ σ ℓ' $$ HR
    icases Hs with (⟨#HD, HR⟩ | ⟨%B₁, %t, %q, #Hd, HC⟩)
    · ileft; isplitl []
      · iapply (dnfGN_ptr (GF := GF) (Loc := Loc) (K := K) (B := B)).2; iexact HD
      · iexists ℓ'; isplitl [Hp]; iexact Hp; isplitl [Htk]; iexact Htk; isplit; ipureintro; exact hx; iexact HR
    iright; iexists B₁, t, q
    isplitl []; iexact Hd
    iapply (exhYEx_mono (GF := GF) (B₁ := B₁) (t := t) (q := q) (A := AnsD_at B₀ σ ℓ'))
    isplitl [HC]; iexact HC
    iintro ⟨%σ', %hp, Hle, HR'⟩
    iexists .ptr b σ'
    isplit
    · ipureintro; exact ⟨.inl rfl, fun _ => .ptr _ _, fun h => by simp [Share.RefPointee] at h,
        by simp only [Share.layout]; rw [hp.2.2.2]⟩
    isplitl [Hle]
    · iapply (nle_ptrP (GF := GF) (b := b) (ℓ := ℓ) hx.1 hp.1); iexact Hle
    iapply (rawI_at_ptr_intro (GF := GF) (B₀ := B₀) (σ := σ') (ℓ := ℓ) (b := b) (ℓ' := ℓ') hp.2.2.2
      (by rcases hp.1 with h | h; · rw [hx.1] at h; cases h
          · rw [h, hx.1]) fun hk => hp.2.2.1 (hx.2 hk))
    isplitl [Hp]; iexact Hp; isplitl [Htk]; iexact Htk; iexact HR'
  | B₀, .pin x σ, ℓ => by
    rw [rawI_at]
    iintro ⟨%hx, HR⟩
    ihave Hs := splitWY_at B₀ σ ℓ $$ HR
    icases Hs with (⟨#HD, HR⟩ | ⟨%B₁, %t, %q, #Hd, HC⟩)
    · ileft; isplitl []
      · iapply (dnfGN_pin (GF := GF) (Loc := Loc) (K := K) (B := B)).2; iexact HD
      · isplit; ipureintro; exact hx; iexact HR
    iright; iexists B₁, t, q
    isplitl []; iexact Hd
    iapply (exhYEx_mono (GF := GF) (B₁ := B₁) (t := t) (q := q) (A := AnsD_at B₀ σ ℓ))
    isplitl [HC]; iexact HC
    iintro ⟨%σ', %hp, Hle, HR'⟩
    iexists .pin x σ'
    isplit
    · ipureintro; exact ⟨.inr rfl, fun h => by cases h with | pin h => exact .pin (hp.2.1 h), hp.2.2.1,
        by simp only [Share.layout]; exact hp.2.2.2⟩
    isplitl [Hle]
    · iapply (nle_pin (GF := GF) (y := x) (σ' := σ') (σ := σ) (ℓ := ℓ)); iexact Hle
    rw [rawI_at]; isplit; ipureintro; exact hx; iexact HR'
  | B₀, .ex xs σ, ℓ => by
    cases σ with
    | variant b alts =>
      cases alts with
      | nil => rw [rawI_at_ex_variant, rawAltsI_at]; exact sep_elim_right.trans false_elim
      | cons p rest =>
        cases rest with
        | cons _ _ => rw [rawI_at_ex_variant, rawAltsI_at]; exact sep_elim_right.trans false_elim
        | nil =>
          rcases p with ⟨n, σs⟩
          rw [rawI_at_ex_variant, rawAltsI_at]
          iintro ⟨Hx, Hn, HR⟩
          ihave Hs := splitsWY_at (B₀ ∪ (xs.map (·.atom)).toFinset) σs (Mem.cfield GF ℓ n) 0 $$ HR
          icases Hs with (⟨#HD, HR⟩ | ⟨%B₁, %t, %q, #Hd, HC⟩)
          · ileft; isplitl []
            · iapply (dnfGN_ex (GF := GF) (Loc := Loc) (K := K) (B := B)).2
              iapply (dnfGN_variant1 (GF := GF) (Loc := Loc) (K := K) (B := B)).2; iexact HD
            · isplitl [Hx]; iexact Hx; isplitl [Hn] <;> iassumption
          iright; iexists B₁, t, q
          isplitl []; iexact Hd
          iapply (exhYEx_mono (GF := GF) (B₁ := B₁) (t := t) (q := q)
            (A := AnsDs_at (B₀ ∪ (xs.map (·.atom)).toFinset) σs (Mem.cfield GF ℓ n) 0))
          isplitl [HC]; iexact HC
          iintro ⟨%σs', Hle, HR'⟩
          ihave ⟨%hl, Hle⟩ := nls_layK (GF := GF) (σs' := σs') (σs := σs) (f := Mem.cfield GF ℓ n) (k := 0) $$ Hle
          iexists .ex xs (.variant b [(n, σs')])
          isplit
          · ipureintro; exact ⟨.inl rfl, fun _ => .ex (.variant _ _ _), fun h => by simp [Share.RefPointee] at h, rfl⟩
          isplitl [Hle]
          · iapply (nls_exCon0 (GF := GF) (ℓ := ℓ) (ats := xs) (b := b) (n := n) (σs' := σs') (σs := σs)); iexact Hle
          rw [rawI_at_ex_variant, rawAltsI_at, hl.1]
          isplitl [Hx]; iexact Hx; isplitl [Hn] <;> iassumption
    | _ => rw [rawI_at_ex_other (by intro _ _ e; cases e)]; exact false_elim
  | B₀, .life .none a P, ℓ => by
    rw [rawI_at_loan, rawClaimIn_eq]
    iintro ⟨#HL, HC⟩
    ihave Hc := (dead_or_alive (a := a.atom) : emp ⊢@{T} †a.atom ∨ alive a.atom) $$ []
    · iempintro
    icases Hc with (#Hd | #Ha)
    · iright; iexists B₀, a, (P, ℓ)
      isplitl []; iexact Hd
      unfold ExhYEx; ileft; iframe HC
      iintro %c₀ %f₀ ⟨#HF, H0, HI⟩
      ihave ⟨%hc, H0⟩ := leU_locLay (GF := GF) (c₀ := c₀) (P := P) (ℓ := ℓ) $$ H0
      obtain ⟨σc, ℓc⟩ := c₀
      obtain ⟨hcl, hcy⟩ := hc
      simp only at hcl hcy
      subst hcl
      iexists σc
      isplit
      · ipureintro; exact ⟨.inl rfl, (fun h => by cases h), fun h => by simp [Share.RefPointee] at h,
          by simp only [Share.layout]; exact hcy⟩
      isplitl [H0]
      · iapply (nle_pull (GF := GF) (t := a) (P := P) (ℓ := ℓc) (c₀ := (σc, ℓc)) (f := f₀)); iframe Hd HF H0
      · iexact HI
    · ileft; isplitl []
      · iapply (dnfGN_loan (GF := GF) (Loc := Loc) (K := K) (B := B)).2; iexact Ha
      · isplitl []; iexact HL; iexact HC
  | B₀, .life .show a R, ℓ => by
    rw [rawI_at_show]
    iintro ⟨%pk, HK⟩
    ihave Hc := (dead_or_alive (a := a.atom) : emp ⊢@{T} †a.atom ∨ alive a.atom) $$ []
    · iempintro
    icases Hc with (#Hd | #Ha)
    · iright; iexists B₀, a, (R, ℓ)
      isplitl []; iexact Hd
      unfold ExhYEx; iright; iexists pk
      rw [rawKeyIn_eq]
      iframe HK
      iintro HR
      iexists R
      isplit
      · ipureintro; exact ⟨.inl rfl, (fun h => by cases h), fun h => by simp [Share.RefPointee] at h, rfl⟩
      isplitl []
      · iapply (nle_lendDead (GF := GF) (s := a) (X := R) (ℓ := ℓ)); iexact Hd
      · iexact HR
    · ileft; isplitl []
      · iapply (dnfGN_show (GF := GF) (Loc := Loc) (K := K) (B := B)).2; iexact Ha
      · iexists pk
        iexact HK
termination_by _ σ _ => 3 * σ.size
decreasing_by all_goals simp only [Share.size, Share.altsSize]; omega

theorem splitsWY_at : ∀ (B₀ : Finset Atom) (σs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat),
    rawsI_at B₀ σs f k ⊢@{T} (dnfGsN σs ∗ rawsI_at B₀ σs f k) ∨ DeadDs_at B₀ σs f k
  | _, [], _, _ => (emp_sep.mpr.trans (sep_mono_left dnfGsN_nil)).trans or_intro_l
  | B₀, σ :: σs, f, k => by
    rw [rawsI_at_cons]
    iintro ⟨HR, HRs⟩
    ihave Hs := splitWY_at B₀ σ (f k) $$ HR
    icases Hs with (⟨#HD, HR⟩ | ⟨%B₁, %t, %q, #Hd, HC⟩)
    · ihave Hs := splitsWY_at B₀ σs f (k + 1) $$ HRs
      icases Hs with (⟨#HDs, HRs⟩ | ⟨%B₁, %t, %q, #Hd, HC⟩)
      · ileft; isplitl []
        · iapply (dnfGsN_cons_intro (GF := GF) (Loc := Loc) (K := K) (B := B)); isplitl [] <;> iassumption
        · isplitl [HR] <;> iassumption
      iright; iexists B₁, t, q
      isplitl []; iexact Hd
      iapply (exhYEx_mono (GF := GF) (B₁ := B₁) (t := t) (q := q) (A := AnsDs_at B₀ σs f (k + 1)))
      isplitl [HC]; iexact HC
      iintro ⟨%σs', Hle, HRs'⟩
      iexists σ :: σs'
      isplitl [Hle]
      · simp only [NLs]
        isplit; ipureintro; simp
        isplitl []; iapply (nle_refl (GF := GF) (c := ((σ, f k) : LCode Loc K B))); iempintro
        iexact Hle
      rw [rawsI_at_cons]; isplitl [HR] <;> iassumption
    iright; iexists B₁, t, q
    isplitl []; iexact Hd
    iapply (exhYEx_mono (GF := GF) (B₁ := B₁) (t := t) (q := q) (A := AnsD_at B₀ σ (f k)))
    isplitl [HC]; iexact HC
    iintro ⟨%σ', %hp, Hle, HR'⟩
    iexists σ' :: σs
    isplitl [Hle]
    · simp only [NLs]
      isplit; ipureintro; exact hp.2.2.2
      isplitl [Hle]; iexact Hle
      iapply (nls_refl (GF := GF) σs f (k + 1)); iempintro
    rw [rawsI_at_cons]; isplitl [HR'] <;> iassumption
termination_by _ σs _ _ => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega
end

theorem splitWY (σ : Share CAtom K B) (ℓ : Loc) :
    rawI σ ℓ ⊢@{T} (dnfGN σ ∗ rawI σ ℓ) ∨ DeadD σ ℓ := by
  rw [← rawI_at_empty]; exact splitWY_at ∅ σ ℓ

/-- The split `normY_ex` asks for deep normality (supporting dead claims/shows under `.ex`). -/
theorem rawI_dnf_splitYEx :
    NormSplitYEx (GF := GF) (fun B₀ (c : LCode Loc K B) => rawI_at (GF := GF) (Loc := Loc) (K := K) (B := B) B₀ c.1 c.2) dnfT := by
  rintro ⟨σ, ℓ⟩
  iintro HR
  ihave Hs := splitWY_at ∅ σ ℓ $$ HR
  iexists (σ, ℓ)
  isplitl []
  · rw [← nle_eq_nleU]; iapply (nle_refl (GF := GF) (c := ((σ, ℓ) : LCode Loc K B))); iempintro
  icases Hs with (H | ⟨%B₁, %t, %q, #Hd, HC⟩)
  · ileft; unfold dnfGN dnfT; iexact H
  iright; iexists B₁, t, q
  isplitl []; iexact Hd
  unfold ExhYEx
  icases HC with (⟨HC, HW⟩ | ⟨%p, HK, HW⟩)
  · ileft; iframe HC
    iintro %c₀ %f₀ H0
    ihave ⟨%σ', -, Hle, HR'⟩ := HW $$ %c₀ %f₀ H0
    iexists (σ', ℓ)
    isplitl [Hle]; rw [← nle_eq_nleU]; iexact Hle; iexact HR'
  · iright; iexists p; iframe HK
    iintro HRq
    ihave ⟨%σ', -, Hle, HR'⟩ := HW $$ HRq
    iexists (σ', ℓ)
    isplitl [Hle]; rw [← nle_eq_nleU]; iexact Hle; iexact HR'

private theorem owner_drop_dead_at {B₀ : Finset Atom} {s : SlotL} {C P : Share CAtom K B} :
    †s.atom ∗ rawKeyOIn B₀ s (C, ℓ) (P, ℓ) ⊢@{T} upd emp := by
  rw [rawKeyOIn_eq]
  exact (IslandsEx.own_inertX_in (interp := interpI)).trans (upd_bind (IslandsEx.dropX_in (interp := interpI)))

theorem keepY_at_dnf {B₀ : Finset Atom} (h : ∀ d, σ.dnf d = true) :
    dnfGN σ ∗ rawI_at B₀ σ ℓ ⊢@{T}
      upd iprop(∃ σ₀, ⌜(σ.pinOf = Option.none ∨ σ₀.pinOf = σ.pinOf) ∧ (CellHead σ → CellHead σ₀) ∧
        (σ.RefPointee = true → σ₀.RefPointee = true) ∧ σ₀.layout = σ.layout⌝ ∧
        (NLe ((σ₀, ℓ) : LCode Loc K B) (σ, ℓ) ∗ dnfN σ₀ ∗ rawI_at B₀ σ₀ ℓ)) := by
  iintro ⟨-, HR⟩
  imodintro; iexists σ
  isplit; ipureintro; exact ⟨.inr rfl, id, id, rfl⟩
  isplitl []; iapply (nle_refl (GF := GF) (c := ((σ, ℓ) : LCode Loc K B))); iempintro
  isplitl []; iapply (dnfN_of (GF := GF) (Loc := Loc) h); iempintro
  iexact HR

mutual
theorem stripWY_at : ∀ (B₀ : Finset Atom) (σ : Share CAtom K B) (ℓ : Loc),
    dnfGN σ ∗ rawI_at B₀ σ ℓ ⊢@{T}
      upd iprop(∃ σ₀, ⌜(σ.pinOf = Option.none ∨ σ₀.pinOf = σ.pinOf) ∧ (CellHead σ → CellHead σ₀) ∧
        (σ.RefPointee = true → σ₀.RefPointee = true) ∧ σ₀.layout = σ.layout⌝ ∧
        (NLe ((σ₀, ℓ) : LCode Loc K B) (σ, ℓ) ∗ dnfN σ₀ ∗ rawI_at B₀ σ₀ ℓ))
  | _, .val _, _ => keepY_at_dnf fun _ => rfl
  | _, .empty _, _ => keepY_at_dnf fun _ => rfl
  | _, .none _, _ => keepY_at_dnf fun _ => rfl
  | _, .nom _ _ _ _, _ | _, .fn _ _ _, _ => keepY_at_dnf fun _ => rfl
  | _, .life (.read _) _ _, _ => keepY_at_dnf fun _ => rfl
  | B₀, .tuple σs, ℓ => by
    rw [rawI_at_tuple]
    iintro ⟨#HD, Hn, HR⟩
    ihave HS := stripsWY_at B₀ σs (Mem.field GF ℓ) 0 $$ [HR]
    · isplitl []; iapply (dnfGN_tuple (GF := GF) (Loc := Loc) (K := K) (B := B)).1; iexact HD
      iexact HR
    imod HS with ⟨%σs', Hle, #HD', HR⟩
    ihave ⟨%hl, Hle⟩ := nls_layK (GF := GF) (σs' := σs') (σs := σs) (f := Mem.field GF ℓ) (k := 0) $$ Hle
    imodintro; iexists .tuple σs'
    isplit; ipureintro; exact ⟨.inl rfl, fun _ => .tuple _, fun h => by simp [Share.RefPointee] at h,
      by simp only [Share.layout]; rw [hl.2]⟩
    isplitl [Hle]; iapply (nls_tuple0 (GF := GF) (ℓ := ℓ) (σs' := σs') (σs := σs)); iexact Hle
    isplitl []; iapply (dnfN_tuple (GF := GF) (Loc := Loc) (K := K) (B := B)).2; iexact HD'
    iapply (rawI_at_tuple_intro (GF := GF) (B₀ := B₀) (σs := σs') (ℓ := ℓ) hl.1)
    isplitl [Hn] <;> iassumption
  | _, .variant b [], ℓ => by rw [rawI_at, rawAltsI_at]; exact sep_elim_right.trans false_elim
  | _, .variant b (_ :: _ :: _), ℓ => by rw [rawI_at, rawAltsI_at]; exact sep_elim_right.trans false_elim
  | B₀, .variant b [(n, σs)], ℓ => by
    rw [rawI_at, rawAltsI_at]
    iintro ⟨#HD, Hn, HR⟩
    ihave HS := stripsWY_at B₀ σs (Mem.cfield GF ℓ n) 0 $$ [HR]
    · isplitl []; iapply (dnfGN_variant1 (GF := GF) (Loc := Loc) (K := K) (B := B)).1; iexact HD
      iexact HR
    imod HS with ⟨%σs', Hle, #HD', HR⟩
    ihave ⟨%hl, Hle⟩ := nls_layK (GF := GF) (σs' := σs') (σs := σs) (f := Mem.cfield GF ℓ n) (k := 0) $$ Hle
    imodintro; iexists .variant b [(n, σs')]
    isplit; ipureintro; exact ⟨.inl rfl, fun _ => .variant _ _ _, fun h => by simp [Share.RefPointee] at h, rfl⟩
    isplitl [Hle]; iapply (nls_con0 (GF := GF) (ℓ := ℓ) (b := b) (n := n) (σs' := σs') (σs := σs)); iexact Hle
    isplitl []; iapply (dnfN_variant1 (GF := GF) (Loc := Loc) (K := K) (B := B)).2; iexact HD'
    iapply (rawI_at_con_intro (GF := GF) (B₀ := B₀) (σs := σs') (ℓ := ℓ) (b := b) (n := n))
    rw [hl.1]
    isplitl [Hn] <;> iassumption
  | B₀, .ptr b σ, ℓ => by
    rw [rawI_at_ptr]
    iintro ⟨#HD, %ℓ', Hp, Htk, %hx, HR⟩
    ihave HS := stripWY_at B₀ σ ℓ' $$ [HR]
    · isplitl []; iapply (dnfGN_ptr (GF := GF) (Loc := Loc) (K := K) (B := B)).1; iexact HD
      iexact HR
    imod HS with ⟨%σ₀, %hp, Hle, #HD', HR⟩
    imodintro; iexists .ptr b σ₀
    isplit; ipureintro; exact ⟨.inl rfl, fun _ => .ptr _ _, fun h => by simp [Share.RefPointee] at h,
      by simp only [Share.layout]; rw [hp.2.2.2]⟩
    isplitl [Hle]; iapply (nle_ptrP (GF := GF) (b := b) (ℓ := ℓ) hx.1 hp.1); iexact Hle
    isplitl []; iapply (dnfN_ptr (GF := GF) (Loc := Loc) (K := K) (B := B)).2; iexact HD'
    iapply (rawI_at_ptr_intro (GF := GF) (B₀ := B₀) (σ := σ₀) (ℓ := ℓ) (b := b) (ℓ' := ℓ') hp.2.2.2
      (by rcases hp.1 with h | h; · rw [hx.1] at h; cases h
          · rw [h, hx.1]) fun hk => hp.2.2.1 (hx.2 hk))
    isplitl [Hp]; iexact Hp; isplitl [Htk]; iexact Htk; iexact HR
  | B₀, .pin x σ, ℓ => by
    rw [rawI_at]
    iintro ⟨#HD, %hx, HR⟩
    ihave HS := stripWY_at B₀ σ ℓ $$ [HR]
    · isplitl []; iapply (dnfGN_pin (GF := GF) (Loc := Loc) (K := K) (B := B)).1; iexact HD
      iexact HR
    imod HS with ⟨%σ₀, %hp, Hle, #HD', HR⟩
    imodintro; iexists .pin x σ₀
    isplit; ipureintro; exact ⟨.inr rfl, fun h => by cases h with | pin h => exact .pin (hp.2.1 h), hp.2.2.1,
      by simp only [Share.layout]; exact hp.2.2.2⟩
    isplitl [Hle]; iapply (nle_pin (GF := GF) (y := x) (σ' := σ₀) (σ := σ) (ℓ := ℓ)); iexact Hle
    isplitl []; iapply (dnfN_pin (GF := GF) (Loc := Loc) (K := K) (B := B)).2; iexact HD'
    rw [rawI_at]; isplit; ipureintro; exact hx; iexact HR
  | B₀, .ex xs σ, ℓ => by
    cases σ with
    | variant b alts =>
      cases alts with
      | nil => rw [rawI_at_ex_variant, rawAltsI_at]; exact sep_elim_right.trans (sep_elim_right.trans false_elim)
      | cons p rest =>
        cases rest with
        | cons _ _ => rw [rawI_at_ex_variant, rawAltsI_at]; exact sep_elim_right.trans (sep_elim_right.trans false_elim)
        | nil =>
          rcases p with ⟨n, σs⟩
          rw [rawI_at_ex_variant, rawAltsI_at]
          iintro ⟨#HD, Hx, Hn, HR⟩
          ihave HS := stripsWY_at (B₀ ∪ (xs.map (·.atom)).toFinset) σs (Mem.cfield GF ℓ n) 0 $$ [HR]
          · isplitl []
            · iapply (dnfGN_variant1 (GF := GF) (Loc := Loc) (K := K) (B := B)).1
              iapply (dnfGN_ex (GF := GF) (Loc := Loc) (K := K) (B := B)).1; iexact HD
            · iexact HR
          imod HS with ⟨%σs', Hle, #HD', HR⟩
          ihave ⟨%hl, Hle⟩ := nls_layK (GF := GF) (σs' := σs') (σs := σs) (f := Mem.cfield GF ℓ n) (k := 0) $$ Hle
          imodintro; iexists .ex xs (.variant b [(n, σs')])
          isplit; ipureintro; exact ⟨.inl rfl, fun _ => .ex (.variant _ _ _), fun h => by simp [Share.RefPointee] at h, rfl⟩
          isplitl [Hle]; iapply (nls_exCon0 (GF := GF) (ℓ := ℓ) (ats := xs) (b := b) (n := n) (σs' := σs') (σs := σs)); iexact Hle
          isplitl []
          · iapply (dnfN_ex (GF := GF) (Loc := Loc) (K := K) (B := B)).2
            iapply (dnfN_variant1 (GF := GF) (Loc := Loc) (K := K) (B := B)).2; iexact HD'
          rw [rawI_at_ex_variant, rawAltsI_at, hl.1]
          isplitl [Hx]; iexact Hx; isplitl [Hn] <;> iassumption
    | _ => rw [rawI_at_ex_other (by intro _ _ e; cases e)]; exact sep_elim_right.trans false_elim
  | B₀, .life .none a P, ℓ => by
    iintro ⟨#HD, HR⟩
    imodintro; iexists .life .none a P
    isplit; ipureintro; exact ⟨.inr rfl, id, id, rfl⟩
    isplitl []; iapply (nle_refl (GF := GF) (c := ((Share.life .none a P, ℓ) : LCode Loc K B))); iempintro
    isplitl []
    · iapply (dnfN_loan (GF := GF) (Loc := Loc) (K := K) (B := B)).2
      iapply (dnfGN_loan (GF := GF) (Loc := Loc) (K := K) (B := B)).1; iexact HD
    iexact HR
  | B₀, .life .show a P, ℓ => by
    iintro ⟨#HD, HR⟩
    imodintro; iexists .life .show a P
    isplit; ipureintro; exact ⟨.inr rfl, id, id, rfl⟩
    isplitl []; iapply (nle_refl (GF := GF) (c := ((Share.life .show a P, ℓ) : LCode Loc K B))); iempintro
    isplitl []
    · iapply (dnfN_show (GF := GF) (Loc := Loc) (K := K) (B := B)).2
      iapply (dnfGN_show (GF := GF) (Loc := Loc) (K := K) (B := B)).1; iexact HD
    iexact HR
  | B₀, .life (.edit C P) a σ', ℓ => by
    by_cases h : ∃ L, σ' = .none L
    · obtain ⟨L, rfl⟩ := h; exact keepY_at_dnf fun _ => by simp [Share.dnf]
    rw [rawI_at_owner (fun L e => h ⟨L, e⟩)]
    iintro ⟨#HD, #HL, HK, HO⟩
    ihave ⟨#HG, HO⟩ := ownerK_at_guard (GF := GF) (Loc := Loc) (K := K) (B := B) $$ HO
    ihave Hal := (Timed.dead_or_alive (a := a.atom) : emp ⊢@{T} _) $$ []
    · iempintro
    icases Hal with (#Ha | #Ha)
    rotate_left
    · ihave #Hv := owner_vacant (GF := GF) (Loc := Loc) (a := a.atom) (σ' := σ') $$ []
      · isplitl []; iexact Ha; iexact HG
      imodintro; iexists .life (.edit C P) a σ'
      isplit; ipureintro; exact ⟨.inr rfl, id, id, rfl⟩
      isplitl []; iapply (nle_refl (GF := GF) (c := ((Share.life (.edit C P) a σ', ℓ) : LCode Loc K B))); iempintro
      isplitl []
      · iapply (dnfN_edit_alive (GF := GF) (Loc := Loc) (C := C) (P := P) (σ := σ')); isplitl []; iexact Ha; iexact Hv
      iapply (rawI_at_owner_intro (GF := GF) (B₀ := B₀) (C := C) (P := P) (σ := σ') rfl (fun L e => h ⟨L, e⟩))
      isplitl []; iexact HL
      isplitl [HK]; iexact HK; iexact HO
    ihave ⟨-, HR⟩ := ownerK_at_split (GF := GF) (Loc := Loc) (K := K) (B := B) $$ HO
    ihave HX := owner_drop_dead_at (GF := GF) (B₀ := B₀) (s := a) (C := C) (P := P) (ℓ := ℓ) $$ [HK]
    · isplitl []; iexact Ha; iexact HK
    ihave HS := stripWY_at B₀ σ' ℓ $$ [HR]
    · isplitl []
      · iapply (dnfGN_edit_dead (GF := GF) (Loc := Loc) (C := C) (P := P) (a := a) (σ := σ')); isplitl []; iexact HD; iexact Ha
      iexact HR
    imod HX
    imod HS with ⟨%σ₀, %hp, Hle, #HD', HR⟩
    imodintro; iexists σ₀
    isplit; ipureintro; exact ⟨.inl rfl, fun h => by cases h with | edit h => exact hp.2.1 h,
      fun hr => absurd (Share.refPointee_edit_cont hr rfl) h, by simp only [Share.layout]; exact hp.2.2.2⟩
    isplitl [Hle]
    · iapply (nle_trans (GF := GF) (c' := ((σ', ℓ) : LCode Loc K B))); isplitl [Hle]; iexact Hle
      iapply (nle_editDead (GF := GF) (C := C) (P := P) (e := a) (X := σ') (ℓ := ℓ)); iexact Ha
    isplitl []; iexact HD'; iexact HR
termination_by _ σ _ => 3 * σ.size
decreasing_by all_goals simp only [Share.size, Share.altsSize, Access.size]; omega

theorem stripsWY_at : ∀ (B₀ : Finset Atom) (σs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat),
    dnfGsN σs ∗ rawsI_at B₀ σs f k ⊢@{T} upd iprop(∃ σs', NLs σs' σs f k ∗ dnfsN σs' ∗ rawsI_at B₀ σs' f k)
  | _, [], _, _ => by
    iintro ⟨-, HR⟩
    imodintro; iexists []
    isplitl []; simp only [NLs]; iempintro
    isplitl []; iapply (dnfsN_nil (GF := GF) (Loc := Loc) (K := K) (B := B)); iempintro
    iexact HR
  | B₀, σ :: σs, f, k => by
    rw [rawsI_at_cons]
    iintro ⟨#HD, HR, HRs⟩
    ihave H₁ := stripWY_at B₀ σ (f k) $$ [HR]
    · isplitl []; iapply (dnfGsN_head (GF := GF) (Loc := Loc) (K := K) (B := B)); iexact HD; iexact HR
    ihave H₂ := stripsWY_at B₀ σs f (k + 1) $$ [HRs]
    · isplitl []; iapply (dnfGsN_tail (GF := GF) (Loc := Loc) (K := K) (B := B)); iexact HD; iexact HRs
    imod H₁ with ⟨%σ₀, %hp, H0, #HD0, HR⟩
    imod H₂ with ⟨%σs', Hle, #HDs, HRs⟩
    imodintro; iexists σ₀ :: σs'
    isplitl [H0 Hle]
    · simp only [NLs]
      isplit; ipureintro; exact hp.2.2.2
      isplitl [H0]; iexact H0; iexact Hle
    isplitl []; iapply (dnfsN_cons_intro (GF := GF) (Loc := Loc) (K := K) (B := B)); isplitl [] <;> iassumption
    rw [rawsI_at_cons]; isplitl [HR] <;> iassumption
termination_by _ σs _ _ => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega
end

theorem stripWY (σ : Share CAtom K B) (ℓ : Loc) : dnfGN σ ∗ rawI σ ℓ ⊢@{T}
    upd iprop(∃ σ₀, ⌜(σ.pinOf = Option.none ∨ σ₀.pinOf = σ.pinOf) ∧ (CellHead σ → CellHead σ₀) ∧
      (σ.RefPointee = true → σ₀.RefPointee = true) ∧ σ₀.layout = σ.layout⌝ ∧
      (NLe ((σ₀, ℓ) : LCode Loc K B) (σ, ℓ) ∗ dnfN σ₀ ∗ rawI σ₀ ℓ)) := by
  simp only [← rawI_at_empty]; exact stripWY_at ∅ σ ℓ

end BorrowCheck.BL.RawI
