module

public import BorrowCheck.BL.Sem.TypedI
public import BorrowCheck.BL.Sem.NomLoc
public import BorrowCheck.BL.Sem.DnfSeatLoc
public import BorrowCheck.BL.Sem.StableI
public import BorrowCheck.BL.Sem.NoBusyLoc

@[expose] public noncomputable section

/-! L4: declared-type narrowing (`own_adt_narrowO_ex`, `own_adt_narrowO`, `own_variants_narrowO`),
    existential constructor packing (`ownO_pack_ex`, `own_ex_pack`), and borrow-free path packing
    (`rawI_packAtPath`, `own_packAtPath`). -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open BorrowCheck.BC FromBC

section General

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B]
  [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF]
  [IslandsTokBind GF (LCode Loc K B)] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]
  [IslandsEx GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

/-- A cell-headed place of type `τ` at enclosing existential-atom binding `B₀` (returned by
    `own_adt_narrowO_ex` before `unhide`, and converted to `ownO g τ ℓ` via `ownO_unbind_ex`). -/
def ownCell_at (B₀ : Finset Atom) (τ : Share CAtom K B) (ℓ : Loc) : T :=
  iprop(∃ σ, ⌜CellHead σ⌝ ∧ (SatF (σ, ℓ) (τ, ℓ) ∗ rawI_at B₀ σ ℓ))

theorem ownCell_at_stable {B₀ : Finset Atom} {τ : Share CAtom K B} {ℓ : Loc} :
    Stable (ownCell_at (GF := GF) B₀ τ ℓ) :=
  stable_exists fun _ => stable_and stable_pure (stable_sep satF_stable (rawI_at_stable B₀ _ ℓ))

theorem ownCell_at_noBusy {B₀ : Finset Atom} {τ : Share CAtom K B} {ℓ : Loc} :
    NoBusy (ownCell_at (GF := GF) B₀ τ ℓ) :=
  noBusy_exists fun _ => noBusy_pure_and fun _ => noBusy_sep noBusy_affine (rawI_at_noBusy B₀ _ ℓ)

theorem ownCell_at_ownO {g : Option ℚ} {τ : Share CAtom K B} {ℓ : Loc} :
    ownCell_at (GF := GF) ∅ τ ℓ ⊢@{T} ownO g τ ℓ := by
  unfold ownCell_at
  iintro ⟨%σ, %hc, HS, HR⟩
  rw [rawI_at_empty]
  iapply (ownO_cellS (GF := GF) (g := g) hc)
  iframe HS HR

/-- Post-`unhide` existential unbinding: strips `A` from all enclosed tokens in `ownCell_at A τ ℓ`,
    yielding `ownO g τ ℓ` for any guard `g`. -/
theorem ownO_unbind_ex {A H : Finset Atom} (hdis : Disjoint A H) {g : Option ℚ}
    {τ : Share CAtom K B} {ℓ : Loc} :
    ([∗list] a ∈ A.toList, Timed.openable a) ∗ liftI (HiddenHalf H) ∗
      ([∗list] a ∈ A.toList, liftI (IslandsExTok.ExAtom a)) ∗ ownCell_at (GF := GF) A τ ℓ ⊢@{T}
      upd iprop(liftI (HiddenHalf H) ∗
        ([∗list] a ∈ A.toList, liftI (IslandsExTok.ExAtom a)) ∗ ownO g τ ℓ) := by
  unfold ownCell_at
  iintro ⟨#HOp, HH, Hx, %σ, %hc, HS, HR⟩
  imod rawI_at_bind_sub (GF := GF) hdis A σ ℓ $$ [HH Hx HR] with ⟨HH, Hx, HR⟩
  · iframe HOp HH Hx HR
  rw [Finset.sdiff_self, rawI_at_empty]
  imodintro
  iframe HH Hx
  iapply (ownO_cellS (GF := GF) (g := g) hc)
  iframe HS HR

/-- Pack a concrete constructor place under an existential wrapper `.ex ats`, and weaken via `leF`. -/
theorem ownO_pack_ex [IslandsFin GF (LCode Loc K B) interpI] {g : Option ℚ}
    {ats : List CAtom} {b : B} {n : Nat} {τs_f : List (Share CAtom K B)} {τ_target : Share CAtom K B} {ℓ : Loc} :
    leF (.ex ats (.variant b [(n, τs_f)]), ℓ) (τ_target, ℓ) ∗
      ([∗list] a ∈ ats, liftI (IslandsExTok.ExAtom a.atom)) ∗
      ownO g (.variant b [(n, τs_f)]) ℓ ⊢@{T} upd (ownO g τ_target ℓ) := by
  iintro ⟨#Hsub, Hx, HO⟩
  ihave HO := ownO_ownI (GF := GF) (g := g) (τ := .variant b [(n, τs_f)]) (ℓ := ℓ) $$ HO
  imod own_dnfP (GF := GF) (τ := .variant b [(n, τs_f)]) (ℓ := ℓ) $$ HO with ⟨%σ, %hp, Hs, #HD, HR⟩
  by_cases hv : σ.Void
  · iexfalso; iapply (rawI_void (GF := GF) (ℓ := ℓ) hv); iexact HR
  have hu0 : σ.unpin = σ := ResCore.unpin_of_not_pin hp
  have hW : dnfN σ ⊢@{T} whnfN σ := by
    have := dnfN_whnfN_unpin (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := σ) (by rwa [hu0])
    rwa [hu0] at this
  ihave #HW := hW $$ HD
  ihave ⟨%r, %Zs, %Ds, %hu, #HDs, HE, #Hle, #Hr⟩ := satF_whnf_dnf (GF := GF) (σ := σ) (ℓ := ℓ) hp $$ [Hs]
  · isplitl [Hs]; iexact Hs; isplitl []; iexact HD; iexact HW
  ihave %hd := deaths_dnf (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := σ) (Ds := Ds) $$ [HDs]
  · isplitl []; iexact HDs; iexact HD
  obtain ⟨d, hD', hn⟩ := hd
  ihave %hc := leF_variant_whnf (GF := GF) (σ := r) (b := b) (alts' := [(n, τs_f)]) (ℓ := ℓ) $$ [Hle Hr]
  · isplitl [] <;> iassumption
  rcases hc with hv' | ⟨alts, e⟩
  · exact absurd (ResCore.ResLaws.void_dnf (R := ((r, ℓ) : LCode Loc K B)) hD' hp hn hu hv') hv
  obtain ⟨alts', rfl⟩ := ResCore.ResLaws.variant_dnf (R := ((r, ℓ) : LCode Loc K B)) hD' hp hn hu e
  subst e
  rcases alts' with _ | ⟨⟨n', σs⟩, _ | ⟨_, _⟩⟩
  · iexfalso; rw [rawI, rawAltsI]; iexact HR
  · obtain ⟨ρs, e, hl, hfs⟩ := ResCore.ResLaws.inv_con hu
    simp only [Prod.mk.injEq, Share.variant.injEq, true_and, and_true] at e
    subst e
    ihave ⟨%υs, %hmem, #Htup⟩ := leF_variant_alt (GF := GF) (b := b) (alts := [(n', ρs)]) (alts' := [(n, τs_f)])
      (n := n') (σs := ρs) (ℓ := ℓ) (ℓ' := ℓ) List.mem_cons_self $$ Hle
    rw [List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨rfl, eυ⟩ := hmem
    subst υs
    ihave HR : rawI_at (GF := GF) ∅ (.variant b [(n', σs)]) ℓ $$ [HR]
    · rw [rawI_at_empty]; iexact HR
    imod rawI_at_bind_add (GF := GF) (ats.map (·.atom)).toFinset ∅ (.variant b [(n', σs)]) ℓ $$ HR with HR
    rw [Finset.empty_union]
    imodintro
    iapply (ownO_cellS (GF := GF) (g := g) (σ := .ex ats (.variant b [(n', σs)])) (τ := τ_target) (ℓ := ℓ)
      (.ex (.variant _ _ _)))
    isplitl [HE]
    · iapply (satF_mono (GF := GF) (c := (.ex ats (.variant b [(n', σs)]), ℓ))
        (p := (.ex ats (.variant b [(n', τs_f)]), ℓ)) (q := (τ_target, ℓ)))
      isplitl [HE]
      · iapply (satF_pack_ex (GF := GF) (ats := ats) (σs := σs) (τs := τs_f) (b := b) (n := n') (ℓ := ℓ))
        unfold SatF
        iexists ((.variant b [(n', ρs)], ℓ) : LCode Loc K B), Zs, Ds
        isplit; ipureintro; exact hu
        isplitl [HE]; iexact HE; iexact Hle
      · iexact Hsub
    · rw [rawI_ex_con]; isplitl [Hx]; iexact Hx; iexact HR
  · iexfalso; rw [rawI, rawAltsI]; iexact HR

/-- A borrow-free path is well-formed for packing `.ex` when `.ex` never directly wraps `.empty`. -/
def validEx : SharePath → Bool
  | .ex .empty => false
  | .ex p => validEx p
  | .ptr p | .pin p | .tup _ p | .con _ p => validEx p
  | .empty => true

private theorem replaceAt_variant_not_refPointee {p : SharePath} {b : B} {n : Nat}
    {σs : List (Share CAtom K B)} {τ_sub σ σ' : Share CAtom K B}
    (h : Share.ReplaceAt (.variant b [(n, σs)]) τ_sub p σ σ') : σ.RefPointee = false := by
  induction h with
  | empty => rfl
  | ptr _ _ | tup _ _ _ _ _ _ _ | con _ _ _ _ _ _ _ | ex _ _ => rfl
  | pin _ ih => simpa [Share.RefPointee] using ih

/-- Pack `[∗list] a ∈ ats, liftI (ExAtom a.atom)` directly into `rawI_at B₀ σ ℓ` at a borrow-free `SharePath` `p`
    pointing to a concrete constructor `.variant b [(n, σs)]`. -/
theorem rawI_at_packAtPath {p : SharePath} {ats : List CAtom} {b : B} {n : Nat}
    {σs : List (Share CAtom K B)} {σ σ' : Share CAtom K B} {ℓ : Loc}
    (hv : validEx p = true)
    (h : Share.ReplaceAt (.variant b [(n, σs)]) (.ex ats (.variant b [(n, σs)])) p σ σ') :
    ∀ B₀ : Finset Atom,
      ([∗list] a ∈ ats, liftI (IslandsExTok.ExAtom a.atom)) ∗ rawI_at B₀ σ ℓ ⊢@{T} upd (rawI_at B₀ σ' ℓ) := by
  induction h generalizing ℓ with
  | empty =>
    intro B₀
    rw [rawI_at_ex_con]
    iintro ⟨Hx, HR⟩
    imod rawI_at_bind_add (GF := GF) (ats.map (·.atom)).toFinset B₀ (.variant b [(n, σs)]) ℓ $$ HR with HR
    imodintro; iframe Hx HR
  | @ptr p' b' σ₁ τ₁ h' ih =>
    intro B₀
    have hv' : validEx p' = true := by simpa [validEx] using hv
    have hlay : σ₁.layout = τ₁.layout := h'.layout_eq rfl
    have hnr : σ₁.RefPointee = false := replaceAt_variant_not_refPointee h'
    rw [rawI_at_ptr, rawI_at_ptr]
    iintro ⟨Hx, %ℓ', Hp, Htk, %⟨hpin, href⟩, HR⟩
    have hne : p' ≠ .empty := by
      intro e; subst e; cases h'; simp [Share.pinOf] at hpin
    have hpin' : τ₁.pinOf = some (Mem.addr GF ℓ') := (h'.pinOf_eq hne).symm.trans hpin
    have href' : Leaf.isRef (K := K) b' = true → τ₁.RefPointee = true := fun hk => by
      have := href hk; rw [hnr] at this; cases this
    imod ih hv' (ℓ := ℓ') B₀ $$ [Hx HR] with HR
    · isplitl [Hx]; iexact Hx; iexact HR
    imodintro
    iexists ℓ'
    rw [← hlay]
    isplitl [Hp]; iexact Hp
    isplitl [Htk]; iexact Htk
    isplit; ipureintro; exact ⟨hpin', href'⟩; iexact HR
  | @pin p' x σ₁ τ₁ _ ih =>
    intro B₀
    have hv' : validEx p' = true := by simpa [validEx] using hv
    rw [rawI_at, rawI_at]
    iintro ⟨Hx, %hx, HR⟩
    imod ih hv' (ℓ := ℓ) B₀ $$ [Hx HR] with HR
    · isplitl [Hx]; iexact Hx; iexact HR
    imodintro
    isplit; ipureintro; exact hx; iexact HR
  | @tup p' i υs υs' σ₁ τ₁ hlen hi hσ hτ hother _ ih =>
    intro B₀
    have hv' : validEx p' = true := by simpa [validEx] using hv
    have eσ : υs[i] = σ₁ := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hσ)
    have eτ : υs' = υs.set i τ₁ := by
      refine List.ext_getElem (by simp [hlen]) fun j h₁ h₂ => ?_
      have hj : j < υs.length := by simpa using h₂
      by_cases hj' : j = i
      · subst hj'
        rw [List.getElem_set_self]
        exact Option.some.inj ((List.getElem?_eq_getElem h₁).symm.trans hτ)
      · rw [List.getElem_set_ne (Ne.symm hj')]
        have he := hother j hj'
        rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem h₁] at he
        exact (Option.some.inj he).symm
    subst eτ
    rw [rawI_at_tuple, rawI_at_tuple, List.length_set]
    iintro ⟨Hx, Hn, HR⟩
    have hs := rawsI_at_set (GF := GF) (B₀ := B₀) (f := Mem.field GF ℓ) (k := 0) hi
    simp only [Nat.zero_add, eσ] at hs
    ihave ⟨H1, Hback⟩ := hs $$ HR
    imod ih hv' (ℓ := Mem.field GF ℓ i) B₀ $$ [Hx H1] with H1
    · isplitl [Hx]; iexact Hx; iexact H1
    imodintro
    isplitl [Hn]; iexact Hn
    iapply Hback; iexact H1
  | @con p' b' n' f υs υs' σ₁ τ₁ hlen hf hσ hτ hother _ ih =>
    intro B₀
    have hv' : validEx p' = true := by simpa [validEx] using hv
    have eσ : υs[f] = σ₁ := Option.some.inj ((List.getElem?_eq_getElem hf).symm.trans hσ)
    have eτ : υs' = υs.set f τ₁ := by
      refine List.ext_getElem (by simp [hlen]) fun j h₁ h₂ => ?_
      have hj : j < υs.length := by simpa using h₂
      by_cases hj' : j = f
      · subst hj'
        rw [List.getElem_set_self]
        exact Option.some.inj ((List.getElem?_eq_getElem h₁).symm.trans hτ)
      · rw [List.getElem_set_ne (Ne.symm hj')]
        have he := hother j hj'
        rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem h₁] at he
        exact (Option.some.inj he).symm
    subst eτ
    rw [rawI_at, rawAltsI_at, rawI_at, rawAltsI_at, List.length_set]
    iintro ⟨Hx, Hn, HR⟩
    have hs := rawsI_at_set (GF := GF) (B₀ := B₀) (f := Mem.cfield GF ℓ n') (k := 0) hf
    simp only [Nat.zero_add, eσ] at hs
    ihave ⟨H1, Hback⟩ := hs $$ HR
    imod ih hv' (ℓ := Mem.cfield GF ℓ n' f) B₀ $$ [Hx H1] with H1
    · isplitl [Hx]; iexact Hx; iexact H1
    imodintro
    isplitl [Hn]; iexact Hn
    iapply Hback; iexact H1
  | @ex p' bs σ₁ τ₁ h' ih =>
    intro B₀
    cases p' with
    | empty => simp [validEx] at hv
    | con f p'' =>
      have hv' : validEx (.con f p'') = true := by simpa [validEx] using hv
      obtain ⟨b', n', υs, υs', rfl, rfl⟩ : ∃ b' n' υs υs', σ₁ = .variant b' [(n', υs)] ∧ τ₁ = .variant b' [(n', υs')] := by
        cases h'; exact ⟨_, _, _, _, rfl, rfl⟩
      rw [rawI_at_ex_con, rawI_at_ex_con]
      iintro ⟨Hx, Hbs, HR⟩
      imod ih hv' (ℓ := ℓ) (B₀ ∪ (bs.map (·.atom)).toFinset) $$ [Hx HR] with HR
      · isplitl [Hx]; iexact Hx; iexact HR
      imodintro; isplitl [Hbs]; iexact Hbs; iexact HR
    | ptr _ | pin _ | tup _ _ | ex _ =>
      cases h'; rw [rawI_at_ex_other (by intro _ _ e; cases e)]; exact sep_elim_right.trans false_elim

theorem rawI_packAtPath {p : SharePath} {ats : List CAtom} {b : B} {n : Nat}
    {σs : List (Share CAtom K B)} {σ σ' : Share CAtom K B} {ℓ : Loc}
    (hv : validEx p = true)
    (h : Share.ReplaceAt (.variant b [(n, σs)]) (.ex ats (.variant b [(n, σs)])) p σ σ') :
    ([∗list] a ∈ ats, liftI (IslandsExTok.ExAtom a.atom)) ∗ rawI σ ℓ ⊢@{T} upd (rawI σ' ℓ) := by
  simp only [← rawI_at_empty]; exact rawI_at_packAtPath hv h ∅

/-- Borrow-free path predicate ensuring every crossed `.ptr` is an owning box (`Leaf.isRef b = false`)
    and every crossed pointee is unpinned (`τ₁.pinOf = none`). -/
def BoxPath : SharePath → Share CAtom K B → Prop
  | .empty, _ => True
  | .pin p, .pin _ σ => BoxPath p σ
  | .ptr p, .ptr b σ => Leaf.isRef (K := K) b = false ∧ σ.pinOf = Option.none ∧ BoxPath p σ
  | .tup i p, .tuple σs => ∀ h : i < σs.length, BoxPath p σs[i]
  | .con f p, .variant _ [(_, υs)] => ∀ h : f < υs.length, BoxPath p υs[f]
  | _, _ => False

/-- Pack `[∗list] a ∈ ats, liftI (ExAtom a.atom)` into an owned place `ownI τ ℓ` at a borrow-free
    box-only `SharePath` `p` (`p.noEx = true`), returning the packed witness `C_packed` with
    `∀ a ∈ ats, ExInOwn (·.atom = a.atom) C_packed`, `SatF (C_packed, ℓ) (τ', ℓ)`, and `rawI C_packed ℓ`. -/
theorem own_packAtPath [IslandsFin GF (LCode Loc K B) interpI]
    {p : SharePath} {ats : List CAtom} {b : B} {n : Nat}
    {τs_f : List (Share CAtom K B)} {τ τ' : Share CAtom K B} {ℓ : Loc}
    (hno : p.noEx = true) (hbox : BoxPath p τ)
    (h : Share.ReplaceAt (.variant b [(n, τs_f)]) (.ex ats (.variant b [(n, τs_f)])) p τ τ') :
    ([∗list] a ∈ ats, liftI (IslandsExTok.ExAtom a.atom)) ∗ ownI τ ℓ ⊢@{T}
      upd iprop(∃ C_packed, ⌜∀ a ∈ ats, ExInOwn (fun s => s.atom = a.atom) C_packed⌝ ∧
        (SatF (C_packed, ℓ) (τ', ℓ) ∗ rawI C_packed ℓ)) := by
  induction h generalizing ℓ with
  | empty =>
    iintro ⟨Hx, HO⟩
    imod own_dnfP (GF := GF) (τ := .variant b [(n, τs_f)]) (ℓ := ℓ) $$ HO with ⟨%σ, %hp, Hs, #HD, HR⟩
    by_cases hv : σ.Void
    · iexfalso; iapply (rawI_void (GF := GF) (ℓ := ℓ) hv); iexact HR
    have hu0 : σ.unpin = σ := ResCore.unpin_of_not_pin hp
    have hW : dnfN σ ⊢@{T} whnfN σ := by
      have := dnfN_whnfN_unpin (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := σ) (by rwa [hu0])
      rwa [hu0] at this
    ihave #HW := hW $$ HD
    ihave ⟨%r, %Zs, %Ds, %hu, #HDs, HE, #Hle, #Hr⟩ := satF_whnf_dnf (GF := GF) (σ := σ) (ℓ := ℓ) hp $$ [Hs]
    · isplitl [Hs]; iexact Hs; isplitl []; iexact HD; iexact HW
    ihave %hd := deaths_dnf (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := σ) (Ds := Ds) $$ [HDs]
    · isplitl []; iexact HDs; iexact HD
    obtain ⟨d, hD', hn⟩ := hd
    ihave %hc := leF_variant_whnf (GF := GF) (σ := r) (b := b) (alts' := [(n, τs_f)]) (ℓ := ℓ) $$ [Hle Hr]
    · isplitl [] <;> iassumption
    rcases hc with hv' | ⟨alts, e⟩
    · exact absurd (ResCore.ResLaws.void_dnf (R := ((r, ℓ) : LCode Loc K B)) hD' hp hn hu hv') hv
    obtain ⟨alts', rfl⟩ := ResCore.ResLaws.variant_dnf (R := ((r, ℓ) : LCode Loc K B)) hD' hp hn hu e
    subst e
    rcases alts' with _ | ⟨⟨n', σs⟩, _ | ⟨_, _⟩⟩
    · iexfalso; rw [rawI, rawAltsI]; iexact HR
    · obtain ⟨ρs, e, -, -⟩ := ResCore.ResLaws.inv_con hu
      simp only [Prod.mk.injEq, Share.variant.injEq, true_and, and_true] at e
      subst e
      ihave ⟨%υs, %hmem, -⟩ := leF_variant_alt (GF := GF) (b := b) (alts := [(n', ρs)]) (alts' := [(n, τs_f)])
        (n := n') (σs := ρs) (ℓ := ℓ) (ℓ' := ℓ) List.mem_cons_self $$ Hle
      rw [List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, eυ⟩ := hmem
      subst υs
      ihave HR : rawI_at (GF := GF) ∅ (.variant b [(n', σs)]) ℓ $$ [HR]
      · rw [rawI_at_empty]; iexact HR
      imod rawI_at_bind_add (GF := GF) (ats.map (·.atom)).toFinset ∅ (.variant b [(n', σs)]) ℓ $$ HR with HR
      rw [Finset.empty_union]
      imodintro
      iexists .ex ats (.variant b [(n', σs)])
      isplit
      · ipureintro; exact fun a ha => .here ⟨a, ha, rfl⟩
      isplitl [HE]
      · iapply (satF_pack_ex (GF := GF) (ats := ats) (σs := σs) (τs := τs_f) (b := b) (n := n') (ℓ := ℓ))
        unfold SatF
        iexists ((.variant b [(n', ρs)], ℓ) : LCode Loc K B), Zs, Ds
        isplit; ipureintro; exact hu
        isplitl [HE]; iexact HE; iexact Hle
      · rw [rawI_ex_con]; isplitl [Hx]; iexact Hx; iexact HR
    · iexfalso; rw [rawI, rawAltsI]; iexact HR
  | @pin p' x σ₁ τ₁ _ ih =>
    have hno' : p'.noEx = true := by simpa [SharePath.noEx] using hno
    iintro ⟨Hx, HO⟩
    ihave HO := sub (GF := GF) (τ := .pin x σ₁) (τ' := σ₁) (ℓ := ℓ) $$ [HO]
    · isplitr [HO]
      · iapply (leF_pin_l (GF := GF) (x := x) (σ₁ := σ₁) (τ₁ := σ₁) (ℓ := ℓ))
        iapply (leF_refl (GF := GF) (c := (σ₁, ℓ))); iempintro
      · iexact HO
    imod ih hno' hbox $$ [Hx HO] with ⟨%C', %hEx, HS, HR⟩
    · isplitl [Hx]; iexact Hx; iexact HO
    imodintro
    iexists C'
    isplit; ipureintro; exact hEx
    isplitl [HS]
    · iapply (satF_mono (GF := GF) (c := (C', ℓ)) (p := (τ₁, ℓ)) (q := (.pin x τ₁, ℓ)))
      isplitl [HS]; iexact HS
      iapply (leS_leF (GF := GF) (σ := τ₁) (τ := .pin x τ₁) (ℓ := ℓ))
      iapply (leS_pin (GF := GF) (Loc := Loc) (x := x) (σ := τ₁)); iempintro
    · iexact HR
  | @ptr p' b' σ₁ τ₁ h' ih =>
    have hno' : p'.noEx = true := by simpa [SharePath.noEx] using hno
    obtain ⟨hk, hpin, hbox'⟩ := hbox
    have hpin' : τ₁.pinOf = Option.none := by
      cases p' with
      | empty => cases h'; rfl
      | _ => exact (h'.pinOf_eq (by simp)).symm.trans hpin
    iintro ⟨Hx, HO⟩
    imod own_dnfP (GF := GF) (τ := .ptr b' σ₁) (ℓ := ℓ) $$ HO with ⟨%σ, %hp, Hs, #HD, HR⟩
    by_cases hv : σ.Void
    · iexfalso; iapply (rawI_void (GF := GF) (ℓ := ℓ) hv); iexact HR
    have hu0 : σ.unpin = σ := ResCore.unpin_of_not_pin hp
    have hW : dnfN σ ⊢@{T} whnfN σ := by
      have := dnfN_whnfN_unpin (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := σ) (by rwa [hu0])
      rwa [hu0] at this
    ihave #HW := hW $$ HD
    ihave ⟨%r, %Zs, %Ds, %hu, #HDs, HE, #Hle, #Hr⟩ := satF_whnf_dnf (GF := GF) (σ := σ) (ℓ := ℓ) hp $$ [Hs]
    · isplitl [Hs]; iexact Hs; isplitl []; iexact HD; iexact HW
    ihave %hd := deaths_dnf (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := σ) (Ds := Ds) $$ [HDs]
    · isplitl []; iexact HDs; iexact HD
    obtain ⟨d, hD', hn⟩ := hd
    ihave Hptr := leF_ptr_whnf_box (GF := GF) (σ := r) (τ := σ₁) (b := b') (ℓ := ℓ) hk $$ [Hle Hr]
    · isplitl [] <;> iassumption
    icases Hptr with (HV | ⟨%r', %e, Hle'⟩)
    · iexfalso; icases HV with %hv'
      exact absurd (ResCore.ResLaws.void_dnf (R := ((r, ℓ) : LCode Loc K B)) hD' hp hn hu hv') hv
    obtain ⟨X, rfl⟩ := ResCore.ResLaws.ptr_dnf (R := ((r, ℓ) : LCode Loc K B)) hD' hp hn hu e
    subst e
    rw [rawI_ptr]
    icases HR with ⟨%ℓ', Hp, Htk, %⟨hXpin, hXref⟩, HR⟩
    ihave #Hle' := Hle' $$ %ℓ'
    obtain ⟨X₀, rfl⟩ := pinOf_some hXpin
    rw [rawI]
    icases HR with ⟨%haddr, HR⟩
    obtain ⟨hlayX, hpt | ⟨y, X₁, ρ₁, e1, e2, hpt⟩⟩ := ResCore.ResLaws.ptr_pointee hu
    · subst hpt
      ihave HO₁ : ownI (GF := GF) σ₁ ℓ' $$ [HR]
      · unfold ownI; iexists X₀
        isplitl []
        · iapply (leF_satF (GF := GF) (c := (X₀, ℓ')) (p := (σ₁, ℓ')))
          iapply (leF_trans (GF := GF) (c := (X₀, ℓ')) (c' := (.pin (Mem.addr GF ℓ') X₀, ℓ')) (c'' := (σ₁, ℓ')))
          isplitl []
          · iapply (leS_leF (GF := GF) (σ := X₀) (τ := .pin (Mem.addr GF ℓ') X₀) (ℓ := ℓ'))
            iapply (leS_pin (GF := GF) (Loc := Loc) (x := Mem.addr GF ℓ') (σ := X₀)); iempintro
          · iexact Hle'
        · iexact HR
      imod ih hno' hbox' $$ [Hx HO₁] with ⟨%C', %hEx, HS', HR'⟩
      · isplitl [Hx]; iexact Hx; iexact HO₁
      ihave ⟨%hlayC, HS'⟩ := satF_layout (GF := GF) (σ := C') (τ := τ₁) (ℓ := ℓ') (ℓ' := ℓ') $$ HS'
      ihave %hlayXσ := leF_layout (GF := GF) (r := (.pin (Mem.addr GF ℓ') X₀, ℓ')) (q := (σ₁, ℓ')) $$ Hle'
      have hlayEq' : C'.layout = (Share.pin (Mem.addr GF ℓ') X₀).layout :=
        hlayC.trans ((h'.layout_eq rfl).symm.trans hlayXσ.symm)
      imodintro
      iexists .ptr b' (.pin (Mem.addr GF ℓ') C')
      isplit
      · ipureintro; exact fun a ha => .ptr (.pin (hEx a ha))
      isplitl [HS']
      · iapply (satF_ptr (GF := GF) (σ := C') (υ := τ₁) (b := b') (ℓ := ℓ) (ℓ' := ℓ') (fun _ => .inl hpin'))
        iexact HS'
      · iapply (rawI_ptr_pin (GF := GF) (σ := C') (b := b') (ℓ := ℓ) (ℓ' := ℓ') hlayEq'
          (fun h => by rw [hk] at h; cases h))
        iframe Hp Htk HR'
    · cases e1; subst e2
      ihave %hlayRσ := leF_layout (GF := GF) (r := (.pin (Mem.addr GF ℓ') ρ₁, ℓ')) (q := (σ₁, ℓ')) $$ Hle'
      ihave HO₁ : ownI (GF := GF) σ₁ ℓ' $$ [HE HR]
      · unfold ownI; iexists X₀
        isplitl [HE]
        · unfold SatF
          iexists (ρ₁, ℓ'), Zs, Ds
          isplit; ipureintro; exact hpt ℓ' rfl
          isplitl [HE]; iexact HE
          iapply (leF_trans (GF := GF) (c := (ρ₁, ℓ')) (c' := (.pin (Mem.addr GF ℓ') ρ₁, ℓ')) (c'' := (σ₁, ℓ')))
          isplitl []
          · iapply (leS_leF (GF := GF) (σ := ρ₁) (τ := .pin (Mem.addr GF ℓ') ρ₁) (ℓ := ℓ'))
            iapply (leS_pin (GF := GF) (Loc := Loc) (x := Mem.addr GF ℓ') (σ := ρ₁)); iempintro
          · iexact Hle'
        · iexact HR
      imod ih hno' hbox' $$ [Hx HO₁] with ⟨%C', %hEx, HS', HR'⟩
      · isplitl [Hx]; iexact Hx; iexact HO₁
      ihave ⟨%hlayC, HS'⟩ := satF_layout (GF := GF) (σ := C') (τ := τ₁) (ℓ := ℓ') (ℓ' := ℓ') $$ HS'
      have hlayEq' : C'.layout = (Share.pin (Mem.addr GF ℓ') X₀).layout :=
        hlayC.trans ((h'.layout_eq rfl).symm.trans (hlayRσ.symm.trans hlayX.symm))
      imodintro
      iexists .ptr b' (.pin (Mem.addr GF ℓ') C')
      isplit
      · ipureintro; exact fun a ha => .ptr (.pin (hEx a ha))
      isplitl [HS']
      · iapply (satF_ptr (GF := GF) (σ := C') (υ := τ₁) (b := b') (ℓ := ℓ) (ℓ' := ℓ') (fun _ => .inl hpin'))
        iexact HS'
      · iapply (rawI_ptr_pin (GF := GF) (σ := C') (b := b') (ℓ := ℓ) (ℓ' := ℓ') hlayEq'
          (fun h => by rw [hk] at h; cases h))
        iframe Hp Htk HR'
  | @tup p' i υs υs' σ₁ τ₁ hlen hi hσ hτ hother _ ih =>
    have hno' : p'.noEx = true := by simpa [SharePath.noEx] using hno
    have eσ : υs[i] = σ₁ := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hσ)
    have eτ : υs' = υs.set i τ₁ := by
      refine List.ext_getElem (by simp [hlen]) fun j h₁ h₂ => ?_
      have hj : j < υs.length := by simpa using h₂
      by_cases hj' : j = i
      · subst hj'
        rw [List.getElem_set_self]
        exact Option.some.inj ((List.getElem?_eq_getElem h₁).symm.trans hτ)
      · rw [List.getElem_set_ne (Ne.symm hj')]
        have he := hother j hj'
        rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem h₁] at he
        exact (Option.some.inj he).symm
    subst eτ
    have hbox' : BoxPath p' σ₁ := eσ ▸ hbox hi
    iintro ⟨Hx, HO⟩
    imod own_dnfP (GF := GF) (τ := .tuple υs) (ℓ := ℓ) $$ HO with ⟨%σ, %hp, Hs, #HD, HR⟩
    by_cases hv : σ.Void
    · iexfalso; iapply (rawI_void (GF := GF) (ℓ := ℓ) hv); iexact HR
    have hu0 : σ.unpin = σ := ResCore.unpin_of_not_pin hp
    have hW : dnfN σ ⊢@{T} whnfN σ := by
      have := dnfN_whnfN_unpin (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := σ) (by rwa [hu0])
      rwa [hu0] at this
    ihave #HW := hW $$ HD
    ihave ⟨%r, %Zs, %Ds, %hu, #HDs, #HE, #Hle, #Hr⟩ := satF_whnf_dnf (GF := GF) (σ := σ) (ℓ := ℓ) hp $$ [Hs]
    · isplitl [Hs]; iexact Hs; isplitl []; iexact HD; iexact HW
    ihave %hd := deaths_dnf (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := σ) (Ds := Ds) $$ [HDs]
    · isplitl []; iexact HDs; iexact HD
    obtain ⟨d, hD', hn⟩ := hd
    ihave %hc := leF_tuple_whnf (GF := GF) (σ := r) (τs := υs) (ℓ := ℓ) $$ [Hle Hr]
    · isplitl [] <;> iassumption
    rcases hc with hv' | ⟨ρs, e⟩
    · exact absurd (ResCore.ResLaws.void_dnf (R := ((r, ℓ) : LCode Loc K B)) hD' hp hn hu hv') hv
    obtain ⟨σs, rfl⟩ := ResCore.ResLaws.tuple_dnf (R := ((r, ℓ) : LCode Loc K B)) hD' hp hn hu e
    subst e
    obtain ⟨ρs', e', hlenρ, -⟩ := ResCore.ResLaws.inv_tuple hu
    cases e'
    ihave %hlenυ := leF_tuple_len (GF := GF) (σs := ρs) (τs := υs) (ℓ := ℓ) $$ Hle
    have hiσ : i < σs.length := by omega
    rw [rawI_tuple]
    icases HR with ⟨Hn, HR⟩
    have hs := rawsI_set (GF := GF) (f := Mem.field GF ℓ) (k := 0) hiσ
    simp only [Nat.zero_add] at hs
    ihave ⟨H1, Hback⟩ := hs $$ HR
    ihave HS₁ := satF_tuple_get (GF := GF) (σs := σs) (ρs := ρs) (τs := υs) (ℓ := ℓ) hiσ hi hu $$ []
    · isplitl []; iexact HE; iexact Hle
    ihave HO₁ : ownI (GF := GF) σ₁ (Mem.field GF ℓ i) $$ [HS₁ H1]
    · unfold ownI; iexists σs[i]; rw [← eσ]; isplitl [HS₁]; iexact HS₁; iexact H1
    imod ih hno' hbox' $$ [Hx HO₁] with ⟨%C', %hEx, HS', HR'⟩
    · isplitl [Hx]; iexact Hx; iexact HO₁
    imodintro
    iexists .tuple (σs.set i C')
    isplit
    · ipureintro
      have h' : i < (σs.set i C').length := by simpa using hiσ
      have hmem : C' ∈ σs.set i C' := by
        have hm := List.getElem_mem h'
        rwa [List.getElem_set_self h'] at hm
      exact fun a ha => .tuple hmem (hEx a ha)
    isplitl [HS']
    · iapply (satF_tuple_setU (GF := GF) (σs := σs) (ρs := ρs) (τs := υs) (σ' := C') (υ := τ₁) (ℓ := ℓ) (i := i) hu)
      isplitl []; iexact HE
      isplitl []; iexact Hle
      iexact HS'
    · rw [rawI_tuple, List.length_set]
      isplitl [Hn]; iexact Hn
      iapply Hback; iexact HR'
  | @con p' b' n' f υs υs' σ₁ τ₁ hlen hf hσ hτ hother _ ih =>
    have hno' : p'.noEx = true := by simpa [SharePath.noEx] using hno
    have eσ : υs[f] = σ₁ := Option.some.inj ((List.getElem?_eq_getElem hf).symm.trans hσ)
    have eτ : υs' = υs.set f τ₁ := by
      refine List.ext_getElem (by simp [hlen]) fun j h₁ h₂ => ?_
      have hj : j < υs.length := by simpa using h₂
      by_cases hj' : j = f
      · subst hj'
        rw [List.getElem_set_self]
        exact Option.some.inj ((List.getElem?_eq_getElem h₁).symm.trans hτ)
      · rw [List.getElem_set_ne (Ne.symm hj')]
        have he := hother j hj'
        rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem h₁] at he
        exact (Option.some.inj he).symm
    subst eτ
    have hbox' : BoxPath p' σ₁ := eσ ▸ hbox hf
    iintro ⟨Hx, HO⟩
    imod own_dnfP (GF := GF) (τ := .variant b' [(n', υs)]) (ℓ := ℓ) $$ HO with ⟨%σ, %hp, Hs, #HD, HR⟩
    by_cases hv : σ.Void
    · iexfalso; iapply (rawI_void (GF := GF) (ℓ := ℓ) hv); iexact HR
    have hu0 : σ.unpin = σ := ResCore.unpin_of_not_pin hp
    have hW : dnfN σ ⊢@{T} whnfN σ := by
      have := dnfN_whnfN_unpin (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := σ) (by rwa [hu0])
      rwa [hu0] at this
    ihave #HW := hW $$ HD
    ihave ⟨%r, %Zs, %Ds, %hu, #HDs, #HE, #Hle, #Hr⟩ := satF_whnf_dnf (GF := GF) (σ := σ) (ℓ := ℓ) hp $$ [Hs]
    · isplitl [Hs]; iexact Hs; isplitl []; iexact HD; iexact HW
    ihave %hd := deaths_dnf (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := σ) (Ds := Ds) $$ [HDs]
    · isplitl []; iexact HDs; iexact HD
    obtain ⟨d, hD', hn⟩ := hd
    ihave %hc := leF_variant_whnf (GF := GF) (σ := r) (b := b') (alts' := [(n', υs)]) (ℓ := ℓ) $$ [Hle Hr]
    · isplitl [] <;> iassumption
    rcases hc with hv' | ⟨alts, e⟩
    · exact absurd (ResCore.ResLaws.void_dnf (R := ((r, ℓ) : LCode Loc K B)) hD' hp hn hu hv') hv
    obtain ⟨alts', rfl⟩ := ResCore.ResLaws.variant_dnf (R := ((r, ℓ) : LCode Loc K B)) hD' hp hn hu e
    subst e
    rcases alts' with _ | ⟨⟨m', σs⟩, _ | ⟨_, _⟩⟩
    · iexfalso; rw [rawI, rawAltsI]; iexact HR
    · obtain ⟨ρs, e', hlenρ, hfs⟩ := ResCore.ResLaws.inv_con hu
      cases e'
      ihave ⟨%υs₀, %hmem, #Htup⟩ := leF_variant_alt (GF := GF) (b := b') (alts := [(m', ρs)]) (alts' := [(n', υs)])
        (n := m') (σs := ρs) (ℓ := ℓ) (ℓ' := ℓ) List.mem_cons_self $$ Hle
      rw [List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, eυ⟩ := hmem
      subst υs₀
      ihave %hlenυ := leF_tuple_len (GF := GF) (σs := ρs) (τs := υs) (ℓ := ℓ) $$ Htup
      have hfσ : f < σs.length := by omega
      rw [rawI, rawAltsI]
      icases HR with ⟨Hn, HR⟩
      have hs := rawsI_set (GF := GF) (f := Mem.cfield GF ℓ m') (k := 0) hfσ
      simp only [Nat.zero_add] at hs
      ihave ⟨H1, Hback⟩ := hs $$ HR
      have hfρ : f < ρs.length := by omega
      ihave HS₁ : SatF (GF := GF) ((σs[f], Mem.cfield GF ℓ m' f) : LCode Loc K B) (σ₁, Mem.cfield GF ℓ m' f) $$ []
      · unfold SatF
        iexists (ρs[f]'hfρ, Mem.cfield GF ℓ m' f), Zs, Ds
        isplit; ipureintro; exact hfs f hfσ hfρ
        isplitl []; iexact HE
        rw [← eσ]
        iapply (leF_tuple_get (GF := GF) (σs := ρs) (τs := υs) (i := f) (ℓ := ℓ) (ℓ' := Mem.cfield GF ℓ m' f) hfρ hf)
        iexact Htup
      ihave HO₁ : ownI (GF := GF) σ₁ (Mem.cfield GF ℓ m' f) $$ [HS₁ H1]
      · unfold ownI; iexists σs[f]; isplitl [HS₁]; iexact HS₁; iexact H1
      imod ih hno' hbox' $$ [Hx HO₁] with ⟨%C', %hEx, HS', HR'⟩
      · isplitl [Hx]; iexact Hx; iexact HO₁
      ihave ⟨%R', %Zs', %Ds', %hu', HE', #HF'⟩ := satF_openAt (GF := GF) (σ := C') (ℓ := Mem.cfield GF ℓ m' f)
        (p := ((τ₁, Mem.cfield GF ℓ m' f) : LCode Loc K B)) $$ HS'
      imodintro
      iexists .variant b' [(m', σs.set f C')]
      isplit
      · ipureintro
        have h' : f < (σs.set f C').length := by simpa using hfσ
        have hmem : C' ∈ σs.set f C' := by
          have hm := List.getElem_mem h'
          rwa [List.getElem_set_self h'] at hm
        exact fun a ha => .variant (List.mem_singleton_self _) hmem (hEx a ha)
      isplitl [HE']
      · unfold SatF
        iexists ((.variant b' [(m', ρs.set f R')], ℓ) : LCode Loc K B), Zs ++ Zs', Ds ++ Ds'
        isplit
        · ipureintro
          refine ResCore.ResLaws.con_con (by simpa using hlenρ) fun j h₁ h₂ => ?_
          by_cases e : f = j
          · subst e
            simpa using ResCore.ResLaws.mono finOf_right (fun _ ha => List.mem_append_right _ ha) hu'
          · simpa [List.getElem_set, e] using ResCore.ResLaws.mono finOf_left (fun _ ha => List.mem_append_left _ ha)
              (hfs j (by simpa using h₁) (by simpa using h₂))
        isplitl [HE']
        · iapply (evLog_app (GF := GF) (Zs₁ := Zs) (Zs₂ := Zs') (Ds₁ := Ds) (Ds₂ := Ds'))
          isplitl []; iexact HE; iexact HE'
        · iapply (leF_con_variant (GF := GF) (b := b') (alts' := [(m', υs.set f τ₁)]) (n := m')
            (σs := ρs.set f R') (τs := υs.set f τ₁) (ℓ := ℓ) (ℓ' := ℓ) (List.mem_singleton_self _))
          iapply (leF_trans (GF := GF) (c' := ((.tuple (ρs.set f τ₁), ℓ) : LCode Loc K B)))
          isplitl []
          · iapply (leF_tuple_set (GF := GF) (σs := ρs) (i := f) (ℓ := ℓ) (ℓ' := Mem.cfield GF ℓ m' f)); iexact HF'
          · iapply (leF_tuple_set₂ (GF := GF) (σs := ρs) (τs := υs) (i := f) (ℓ := ℓ)); iexact Htup
      · rw [rawI, rawAltsI, List.length_set]
        isplitl [Hn]; iexact Hn
        iapply Hback; iexact HR'
    · iexfalso; rw [rawI, rawAltsI]; iexact HR
  | ex _ _ => simp [SharePath.noEx] at hno

end General

variable {Loc : Type} [LocGeom Loc] [DecidableEq Loc] [Adts] {GF : BundledGFunctors} {Val : Type}
  [Mem GF Loc Val Shape] [IslandsTok GF (LCode Loc BCK Shape)] [IslandsIdxTok0 GF (LCode Loc BCK Shape)]
  [IslandsExTok GF] [IslandsTokBind GF (LCode Loc BCK Shape)] [LeafI GF BCK]
  [IslandsG GF (LCode Loc BCK Shape) interpI] [IslandsO GF (LCode Loc BCK Shape) interpI]
  [IslandsEx GF (LCode Loc BCK Shape) interpI]
  {D : DeclCtx} [AdtsDecls D] (hD : D.WellFormed) {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d)
  {αs : List (Option Lifetime)} {τs : List Ty} (hlen : τs.length = T_d.typeVars.length)
  {ι : Interp CAtom} {ℓ : Loc}

local notation "TP" => tProp GF (LCode Loc BCK Shape)

section Adt

include hD hd hlen

private theorem declInterpExists_zero_eq {n : Nat}
    (hex0 : T_d.ctorExists n = []) (hlen0 : ([] : List CAtom).length = (T_d.ctorExists n).length) :
    (T_d.ctor n).types.map
      (shareIn (declInterpExists ι T_d (T_d.ctor n) αs τs (fun i => ([] : List CAtom)[i.1]'(hlen0.symm ▸ i.2)))) =
    ((T_d.ctor n).types.map (Ty.subst (T_d.substParams αs τs))).map (shareIn ι) := by
  have h0 : (T_d.ctor n).exists.length = 0 := by simp [TypeDecl.ctorExists] at hex0; simp [hex0]
  rw [List.map_map]
  refine List.map_congr_left fun υ hυ => ?_
  rw [← declFieldExists_interp hD hd hlen _ hυ]
  have hzero : declLftExists T_d (T_d.ctor n) (ι.lft none)
      ((αs.map ι.lft ++ ι.argAtoms τs).take
        ((αs.map ι.lft ++ ι.argAtoms τs).length - declCodeLen (ι.argSks τs)))
      (fun i => ([] : List CAtom)[i.1]'(hlen0.symm ▸ i.2)) =
      declLft T_d (ι.lft none)
        ((αs.map ι.lft ++ ι.argAtoms τs).take
          ((αs.map ι.lft ++ ι.argAtoms τs).length - declCodeLen (ι.argSks τs))) :=
    funext fun x => declLftExists_zero T_d (T_d.ctor n) h0 _ _ _ x
  rw [hzero]
  exact declField_eq hD hd hlen hυ

/-- Narrow a place of any declared type (including existential and mixed ADTs) under the optional guard
    of an island to the constructor its tag cell names: exposes the tag cell, and on return yields
    the unpacked existential witness tokens `[∗list] a ∈ ats, liftI (ExAtom a.atom)` together with
    the place at the instantiated constructor type under enclosing binding `(ats.map (·.atom)).toFinset`
    (`ownCell_at`, converted to `ownO g` after `unhide` via `ownO_unbind_ex`). -/
theorem own_adt_narrowO_ex [IslandsFin GF (LCode Loc BCLeaf Shape) interpI] {g : Option ℚ} :
    ownO g (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)) ℓ ⊢@{TP} upd iprop(∃ (n : Nat) (m : Nat) (ats : List CAtom),
      ⌜n < T_d.constructors.length ∧ ats.length = (T_d.ctorExists n).length⌝ ∧
        (liftI (Mem.cnode ℓ (Shape.adt T (τs.map ι.shapeOf)) n m) ∗
          (liftI (Mem.cnode ℓ (Shape.adt T (τs.map ι.shapeOf)) n m) -∗
            ∀ (hlen_ats : ats.length = (T_d.ctorExists n).length),
              ([∗list] a ∈ ats, liftI (IslandsExTok.ExAtom a.atom)) ∗
                ownCell_at (ats.map (·.atom)).toFinset (.variant (.adt T (τs.map ι.shapeOf))
                  [(n, (T_d.ctor n).types.map
                    (shareIn (declInterpExists ι T_d (T_d.ctor n) αs τs
                      (fun i => ats[i.1]'(hlen_ats.symm ▸ i.2)))))]) ℓ))) := by
  iintro HO
  ihave HO := ownO_ownI (GF := GF) (g := g) (τ := shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)) (ℓ := ℓ) $$ HO
  imod own_dnfP (GF := GF) (τ := shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)) (ℓ := ℓ) $$ HO
    with ⟨%σ, %hp, Hs, #HD, HR⟩
  by_cases hv : σ.Void
  · iexfalso; iapply (rawI_void (GF := GF) (ℓ := ℓ) hv); iexact HR
  have hu0 : σ.unpin = σ := ResCore.unpin_of_not_pin hp
  have hW : dnfN σ ⊢@{TP} whnfN σ := by
    have := dnfN_whnfN_unpin (GF := GF) (Loc := Loc) (K := BCK) (B := Shape) (σ := σ) (by rwa [hu0])
    rwa [hu0] at this
  ihave #HW := hW $$ HD
  ihave ⟨%r, %Zs, %Ds, %hu, #HDs, HE, #Hle, #Hr⟩ := satF_whnf_dnf (GF := GF) (σ := σ) (ℓ := ℓ) hp $$ [Hs]
  · isplitl [Hs]; iexact Hs; isplitl []; iexact HD; iexact HW
  ihave %hd' := deaths_dnf (GF := GF) (Loc := Loc) (K := BCK) (B := Shape) (σ := σ) (Ds := Ds) $$ [HDs]
  · isplitl []; iexact HDs; iexact HD
  obtain ⟨d, hD', hn⟩ := hd'
  ihave %hc := leF_adt_whnf_ex (GF := GF) (σ := r) (ℓ := ℓ) (T := T) (αs := αs) (τs := τs) (ι := ι) $$ [Hle Hr]
  · isplitl [] <;> iassumption
  rcases hc with hv' | ⟨alts, e⟩ | ⟨ats, alts, e⟩
  · exact absurd (ResCore.ResLaws.void_dnf (R := ((r, ℓ) : LCode Loc BCK Shape)) hD' hp hn hu hv') hv
  · obtain ⟨alts', rfl⟩ := ResCore.ResLaws.variant_dnf (R := ((r, ℓ) : LCode Loc BCK Shape)) hD' hp hn hu e
    subst e
    rcases alts' with _ | ⟨⟨n, σs⟩, _ | ⟨_, _⟩⟩
    · iexfalso; rw [rawI, rawAltsI]; iexact HR
    · obtain ⟨ρs, e, -, -⟩ := ResCore.ResLaws.inv_con hu
      simp only [Prod.mk.injEq, Share.variant.injEq, true_and, and_true] at e
      subst e
      ihave ⟨%⟨hn', hex0⟩, #Hc⟩ := leF_con_adt0 (GF := GF) (n := n) (σs := ρs) (ℓ := ℓ) hD hd hlen $$ Hle
      rw [rawI, rawAltsI]
      icases HR with ⟨Hn, HF⟩
      imodintro
      iexists n, σs.length, []
      isplit
      · ipureintro; exact ⟨hn', by simp [hex0]⟩
      iframe Hn
      iintro Hn
      iintro %hlen0
      isplitl []
      · iapply (BigSepL.bigSepL_nil (Φ := fun _ (a : CAtom) => (liftI (IslandsExTok.ExAtom a.atom) : TP))).2
        iempintro
      · rw [declInterpExists_zero_eq hD hd hlen hex0 hlen0]
        unfold ownCell_at
        iexists .variant (.adt T (τs.map ι.shapeOf)) [(n, σs)]
        isplit; ipureintro; exact .variant _ _ _
        isplitl [HE]
        · unfold SatF
          iexists ((.variant (.adt T (τs.map ι.shapeOf)) [(n, ρs)], ℓ) : LCode Loc BCK Shape), Zs, Ds
          isplit; ipureintro; exact hu
          isplitl [HE]; iexact HE
          have hsc : shareIn ι (.cons T n τs ((T_d.ctor n).types.map (Ty.subst (T_d.substParams αs τs)))) =
              .variant (.adt T (τs.map ι.shapeOf))
                [(n, ((T_d.ctor n).types.map (Ty.subst (T_d.substParams αs τs))).map (shareIn ι))] :=
            shareIn_cons
          rw [← hsc]
          iexact Hc
        · simp only [List.map_nil, List.toFinset_nil, rawI_at_empty]
          iapply (rawI_con_intro (GF := GF) (σs := σs) (ℓ := ℓ)); iframe
    · iexfalso; rw [rawI, rawAltsI]; iexact HR
  · obtain ⟨alts', rfl⟩ := ResCore.ResLaws.ex_variant_dnf (R := ((r, ℓ) : LCode Loc BCK Shape)) hD' hp hn hu e
    subst e
    rcases alts' with _ | ⟨⟨n, σs⟩, _ | ⟨_, _⟩⟩
    · iexfalso; rw [rawI_ex_variant, rawAltsI_at]; icases HR with ⟨-, HF⟩; iexact HF
    · obtain ⟨ρs, e, hl, hfs⟩ := ResCore.ResLaws.inv_exCon hu
      cases e
      ihave ⟨%⟨hn', _, hlen_ats⟩, Hc⟩ := leF_ex_con_adt (GF := GF) (ats := ats) (n := n) (σs := ρs) (ℓ := ℓ)
        hD hd hlen $$ Hle
      rw [rawI_ex_variant, rawAltsI_at]
      icases HR with ⟨Hx, Hn, HF⟩
      imodintro
      iexists n, σs.length, ats
      isplit
      · ipureintro; exact ⟨hn', hlen_ats⟩
      iframe Hn
      iintro Hn
      iintro %hlen_ats'
      isplitl [Hx]; iexact Hx
      unfold ownCell_at
      iexists .variant (.adt T (τs.map ι.shapeOf)) [(n, σs)]
      isplit; ipureintro; exact .variant _ _ _
      isplitl [HE Hc]
      · unfold SatF
        iexists ((.variant (.adt T (τs.map ι.shapeOf)) [(n, ρs)], ℓ) : LCode Loc BCK Shape), Zs, Ds
        isplit; ipureintro; exact ResCore.ResLaws.con_con hl hfs
        isplitl [HE]; iexact HE
        iapply Hc
        exact hlen_ats'
      · iapply (rawI_at_con_intro (GF := GF) (B₀ := (ats.map (·.atom)).toFinset) (σs := σs) (ℓ := ℓ)); iframe
    · iexfalso; rw [rawI_ex_variant, rawAltsI_at]; icases HR with ⟨-, HF⟩; iexact HF

/-- Narrow a place of a non-existential declared type, under the optional guard of an island, to the
    constructor its tag cell names. -/
theorem own_adt_narrowO [IslandsFin GF (LCode Loc BCLeaf Shape) interpI]
    (hz : ∀ C ∈ T_d.constructors, C.exists = []) {g : Option ℚ} :
    ownO g (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)) ℓ ⊢@{TP} upd iprop(∃ n m, ⌜n < T_d.constructors.length⌝ ∧
      (liftI (Mem.cnode ℓ (Shape.adt T (τs.map ι.shapeOf)) n m) ∗
        (liftI (Mem.cnode ℓ (Shape.adt T (τs.map ι.shapeOf)) n m) -∗
          ownO g (shareIn ι (.cons T n τs ((T_d.ctor n).types.map (Ty.subst (T_d.substParams αs τs))))) ℓ))) := by
  iintro HO
  imod own_adt_narrowO_ex (GF := GF) (g := g) (ℓ := ℓ) hD hd hlen $$ HO with ⟨%n, %m, %ats, %⟨hn, hlen_ats⟩, Hn, Hcont⟩
  have hex0 : T_d.ctorExists n = [] := by
    simp only [TypeDecl.ctorExists, TypeDecl.ctor, List.getElem?_eq_getElem hn, Option.getD_some]
    exact hz _ (List.getElem_mem hn)
  have hats : ats = [] := List.eq_nil_of_length_eq_zero (by rw [hlen_ats, hex0]; rfl)
  subst hats
  imodintro
  iexists n, m
  isplit; ipureintro; exact hn
  iframe Hn
  iintro Hn
  ihave ⟨-, HO'⟩ := Hcont $$ Hn %hlen_ats
  rw [shareIn_cons, ← declInterpExists_zero_eq hD hd hlen hex0 hlen_ats]
  simp only [List.map_nil, List.toFinset_nil]
  iapply (ownCell_at_ownO (GF := GF) (Loc := Loc) (K := BCK) (B := Shape) (g := g)); iexact HO'

/-- Pack a concrete constructor place (with existential witness tokens `[∗list] a ∈ ats, liftI (ExAtom a.atom)`)
    into its ADT using a `leF` witness (e.g. from `Sound.fold_cons` / `leF_pack_ex_adt`). -/
theorem own_ex_pack [IslandsFin GF (LCode Loc BCLeaf Shape) interpI] {g : Option ℚ}
    {ats : List CAtom} {n : Nat} {αs' : List (Option Lifetime)} {τs' υs : List Ty} :
    leF (.ex ats (shareIn ι (.cons T n τs υs)), ℓ) (shareIn ι (.adt T (αs'.map LftVar.ofOpt) τs'), ℓ) ∗
      ([∗list] a ∈ ats, liftI (IslandsExTok.ExAtom a.atom)) ∗
      ownO g (shareIn ι (.cons T n τs υs)) ℓ ⊢@{TP}
      upd (ownO g (shareIn ι (.adt T (αs'.map LftVar.ofOpt) τs')) ℓ) := by
  rw [shareIn_cons]
  exact ownO_pack_ex (GF := GF)

/-- Pack a non-existential constructor place (`ats = []`) into its ADT via `leF`. -/
theorem own_ex_pack_nil {g : Option ℚ} {n : Nat} {αs' : List (Option Lifetime)} {τs' υs : List Ty} :
    leF (shareIn ι (.cons T n τs υs), ℓ) (shareIn ι (.adt T (αs'.map LftVar.ofOpt) τs'), ℓ) ∗
      ownO g (shareIn ι (.cons T n τs υs)) ℓ ⊢@{TP}
      ownO g (shareIn ι (.adt T (αs'.map LftVar.ofOpt) τs')) ℓ := by
  unfold ownO
  iintro ⟨#Hle, %σ, HS, HR⟩
  iexists σ
  isplitl [HS]
  · iapply (satF_mono (GF := GF) (c := (σ, ℓ)) (p := (shareIn ι (.cons T n τs υs), ℓ))
      (q := (shareIn ι (.adt T (αs'.map LftVar.ofOpt) τs'), ℓ)))
    isplitl [HS]; iexact HS; iexact Hle
  · iexact HR

end Adt

/-- Narrow a place of a set of variants, under the optional guard of an island, to the constructor its tag cell
    names: the cell at hand, and the place at that constructor's type once the constructor is rebuilt as a cell. -/
theorem own_variants_narrowO [IslandsFin GF (LCode Loc BCLeaf Shape) interpI]
    {V : List (Option (List Ty))} {g : Option ℚ} :
    ownO g (shareIn ι (.variants T τs V)) ℓ ⊢@{TP} upd iprop(∃ n m υs, ⌜Variants.lookup V n = some υs⌝ ∧
      (liftI (Mem.cnode ℓ (Shape.adt T (τs.map ι.shapeOf)) n m) ∗
        (liftI (Mem.cnode ℓ (Shape.adt T (τs.map ι.shapeOf)) n m) -∗
          ownO g (shareIn ι (.cons T n τs υs)) ℓ))) := by
  iintro HO
  ihave HO := ownO_ownI (GF := GF) (g := g) (τ := shareIn ι (.variants T τs V)) (ℓ := ℓ) $$ HO
  imod own_dnfP (GF := GF) (τ := shareIn ι (.variants T τs V)) (ℓ := ℓ) $$ HO
    with ⟨%σ, %hp, Hs, #HD, HR⟩
  by_cases hv : σ.Void
  · iexfalso; iapply (rawI_void (GF := GF) (ℓ := ℓ) hv); iexact HR
  have hu0 : σ.unpin = σ := ResCore.unpin_of_not_pin hp
  have hW : dnfN σ ⊢@{TP} whnfN σ := by
    have := dnfN_whnfN_unpin (GF := GF) (Loc := Loc) (K := BCK) (B := Shape) (σ := σ) (by rwa [hu0])
    rwa [hu0] at this
  ihave #HW := hW $$ HD
  ihave ⟨%r, %Zs, %Ds, %hu, #HDs, HE, #Hle, #Hr⟩ := satF_whnf_dnf (GF := GF) (σ := σ) (ℓ := ℓ) hp $$ [Hs]
  · isplitl [Hs]; iexact Hs; isplitl []; iexact HD; iexact HW
  ihave %hd := deaths_dnf (GF := GF) (Loc := Loc) (K := BCK) (B := Shape) (σ := σ) (Ds := Ds) $$ [HDs]
  · isplitl []; iexact HDs; iexact HD
  obtain ⟨d, hD', hn⟩ := hd
  ihave %hc := leF_variants_whnf (GF := GF) (σ := r) (ℓ := ℓ) (V := V) $$ [Hle Hr]
  · isplitl [] <;> iassumption
  rcases hc with hv' | ⟨alts, e⟩
  · exact absurd (ResCore.ResLaws.void_dnf (R := ((r, ℓ) : LCode Loc BCK Shape)) hD' hp hn hu hv') hv
  obtain ⟨alts', rfl⟩ := ResCore.ResLaws.variant_dnf (R := ((r, ℓ) : LCode Loc BCK Shape)) hD' hp hn hu e
  subst e
  rcases alts' with _ | ⟨⟨n, σs⟩, _ | ⟨_, _⟩⟩
  · iexfalso; rw [rawI, rawAltsI]; iexact HR
  · obtain ⟨ρs, e, -, -⟩ := ResCore.ResLaws.inv_con hu
    simp only [Prod.mk.injEq, Share.variant.injEq, true_and, and_true] at e
    subst e
    ihave ⟨%υs, %hlu, #Hc⟩ := leF_con_variants (GF := GF) (n := n) (σs := ρs) (ℓ := ℓ) (V := V) $$ Hle
    rw [rawI, rawAltsI]
    icases HR with ⟨Hn, HF⟩
    imodintro
    iexists n, σs.length, υs
    isplit
    · ipureintro; exact hlu
    iframe Hn
    iintro Hn
    iapply (ownO_cellS (GF := GF) (g := g) (σ := .variant (.adt T (τs.map ι.shapeOf)) [(n, σs)]) (ℓ := ℓ) (.variant _ _ _))
    isplitl [HE]
    · unfold SatF
      iexists ((.variant (.adt T (τs.map ι.shapeOf)) [(n, ρs)], ℓ) : LCode Loc BCK Shape), Zs, Ds
      isplit; ipureintro; exact hu
      isplitl [HE]; iexact HE; iexact Hc
    · iapply (rawI_con_intro (GF := GF) (σs := σs) (ℓ := ℓ)); iframe
  · iexfalso; rw [rawI, rawAltsI]; iexact HR

end BorrowCheck.BL.RawI
