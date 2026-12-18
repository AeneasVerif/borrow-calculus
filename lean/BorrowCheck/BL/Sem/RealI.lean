module

public import BorrowCheck.BL.Sem.StableI
public import BorrowCheck.BL.Sem.ValueLitI
public import BorrowCheck.BL.Sem.SeatLoc
public import BorrowCheck.BL.Logic.ModelHeadReq
public import BorrowCheck.BL.Logic.ModelLdBaseSeatReg
public import BorrowCheck.BL.Logic.IslandsModel
public import BorrowCheck.BL.Sem.Mem
public import BorrowCheck.BL.Sem.CodeLoc

@[expose] public noncomputable section

/-! L7 glue: what the model of the registry asks of the real reading `interpI = rawI` (`IReq`). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open Islands2 (Codes IReq)

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)]
  [IslandsExTok GF] [LeafI GF K]

local notation "T" => tProp GF (LCode Loc K B)

/-- The reading of a code does not depend on the time. -/
theorem interpI_mono (c : LCode Loc K B) {w v : World} (h : w ≤ v) (f : Finset (Islands2.End (LCode Loc K B))) :
    (interpI (GF := GF) c : T) w f ⊢ (interpI (GF := GF) c : T) v f :=
  (rawI_stable (GF := GF) c.1 c.2 w f).trans ((forall_elim v).trans (pure_imp_elim h))

variable (GF Loc K B) in
/-- The clause of `IReq` on footprints: the ends `rawI` holds fit the code. -/
def FitsI : Prop :=
  ∀ (c : LCode Loc K B) (w : World) f, (interpI (GF := GF) c : T) w f ⊢ ⌜Codes.fits (W := World) c f⌝

/-! ## The ends `rawI` holds -/

section Fits

open IslandsReal

theorem pure_sep_pure {φ ψ χ : Prop} (h : φ → ψ → χ) : (iprop(⌜φ⌝ ∗ ⌜ψ⌝) : IProp GF) ⊢ ⌜χ⌝ := by
  iintro ⟨%a, %b⟩
  ipureintro
  exact h a b

theorem liftI_at {X : IProp GF} {w : World} {f : Finset (Islands2.End (LCode Loc K B))} :
    (liftI X : T) w f ⊢ ⌜f = ∅⌝ := and_elim_l

theorem liftI_sep_at {X : IProp GF} {Q : T} {w : World} {f : Finset (Islands2.End (LCode Loc K B))} :
    (iprop(liftI X ∗ Q) : T) w f ⊢ Q w f :=
  Graded.sep_elim_at fun f₁ f₂ hf _ => by
    iintro ⟨H1, H2⟩
    icases (liftI_at (X := X) (w := w) (f := f₁)) $$ H1 with %h1
    subst h1 hf
    rw [Finset.empty_union]
    iexact H2

theorem affine_at {Q : T} [Affine Q] {w : World} {f : Finset (Islands2.End (LCode Loc K B))} :
    Q w f ⊢ ⌜f = ∅⌝ :=
  (at₂ (only_affine (P := Q) (φ := fun _ _ => False)) w f).trans
    (and_elim_l.trans (pure_mono fun h => Finset.eq_empty_of_forall_notMem fun e he => h e he))

theorem affine_sep_at {Q R : T} [Affine Q] {w : World} {f : Finset (Islands2.End (LCode Loc K B))} :
    (iprop(Q ∗ R) : T) w f ⊢ R w f :=
  Graded.sep_elim_at fun f₁ f₂ hf _ => by
    iintro ⟨H1, H2⟩
    icases (affine_at (Q := Q) (w := w) (f := f₁)) $$ H1 with %h1
    subst h1 hf
    rw [Finset.empty_union]
    iexact H2

/-! ### Exact: the ends `rawI` holds are the ends at the `TopX` positions (`FitsX`) -/

open ResCore (TopX SameX)

private theorem rawKeyIn_at {B₀ : Finset Atom} {s : Slot} {m : KMode} {c p : LCode Loc K B} {w : World}
    {f : Finset (Islands2.End (LCode Loc K B))} :
    (rawKeyIn (GF := GF) B₀ s m c p : T) w f ⊢ ⌜f = {keyEnd s m c p}⌝ := by
  unfold rawKeyIn; split_ifs <;> exact and_elim_l

private theorem rawKeyOIn_at {B₀ : Finset Atom} {s : Slot} {c p : LCode Loc K B} {w : World}
    {f : Finset (Islands2.End (LCode Loc K B))} :
    (rawKeyOIn (GF := GF) B₀ s c p : T) w f ⊢ ⌜f = {.key s .own c p}⌝ := by
  unfold rawKeyOIn; split_ifs <;> exact and_elim_l

private theorem rawClaimIn_at {B₀ : Finset Atom} {s : Slot} {p : LCode Loc K B} {w : World}
    {f : Finset (Islands2.End (LCode Loc K B))} :
    (rawClaimIn (GF := GF) B₀ s p : T) w f ⊢ ⌜f = {.claim s p}⌝ := by
  unfold rawClaimIn; split_ifs <;> exact and_elim_l

mutual
theorem rawI_at_fitsX : ∀ (B₀ : Finset Atom) (σ : Share CAtom K B) (ℓ : Loc) (w : World)
    (f : Finset (Islands2.End (LCode Loc K B))),
    (rawI_at (GF := GF) B₀ σ ℓ : T) w f ⊢ ⌜(∀ e ∈ f, TopX σ ℓ e) ∧ ∀ e, TopX σ ℓ e → ∃ e' ∈ f, SameX e' e⌝
  | _, .val k, ℓ, w, f => by
    rw [rawI_at]; exact liftI_at.trans (pure_mono fun hf => ⟨fun e he => by simp [hf] at he, fun e h => by cases h⟩)
  | _, .empty L, ℓ, w, f => by
    rw [rawI_at]; exact liftI_at.trans (pure_mono fun hf => ⟨fun e he => by simp [hf] at he, fun e h => by cases h⟩)
  | _, .none L, ℓ, w, f => by
    rw [rawI_at]
    exact and_elim_l.trans (pure_mono fun hf => ⟨fun e he => by simp [hf] at he, fun e h => by cases h⟩)
  | B₀, .tuple σs, ℓ, w, f => by
    rw [rawI_at]
    refine Graded.sep_elim_at (P := (liftI (Mem.node ℓ σs.length) : T) w)
      (Q := (rawsI_at B₀ σs (Mem.field GF ℓ) 0 : T) w) fun f₁ f₂ hf _ => ?_
    refine (sep_mono liftI_at (rawsI_at_fitsX B₀ σs _ 0 w f₂)).trans (pure_sep_pure fun h₁ ⟨hs, hc⟩ => ?_)
    subst h₁ hf
    rw [Finset.empty_union]
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · obtain ⟨i, σ, hi, ht⟩ := hs e he
      obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 hi
      rw [Nat.zero_add] at ht
      exact .tuple i h ht
    · cases he with
      | tuple i h ht => exact hc i _ (List.getElem?_eq_getElem h) e (by rw [Nat.zero_add]; exact ht)
  | B₀, .variant b alts, ℓ, w, f => by
    rw [rawI_at]
    exact rawAltsI_at_fitsX B₀ alts b ℓ w f
  | B₀, .ptr b σ, ℓ, w, f => by
    rw [rawI_at]
    refine exists_at₂.1.trans (exists_elim fun ℓ' => ?_)
    refine Graded.sep_elim_at (P := (liftI (Mem.ptr ℓ b ℓ' σ.layout) : T) w)
      (Q := (iprop(boxTok b ℓ' ∗ (⌜σ.pinOf = some (Mem.addr GF ℓ') ∧
      (Leaf.isRef (K := K) b = true → σ.RefPointee = true)⌝ ∧ rawI_at B₀ σ ℓ')) : T) w) fun f₁ f₂ hf _ => ?_
    refine (sep_mono liftI_at (affine_sep_at.trans ((and_mono .rfl (rawI_at_fitsX B₀ σ ℓ' w f₂)).trans pure_and.1))).trans
      (pure_sep_pure fun h₁ ⟨⟨hp, _⟩, hs, hc⟩ => ?_)
    subst h₁ hf
    rw [Finset.empty_union]
    cases σ with
    | pin x σ₀ =>
      have hx : x = Mem.addr GF ℓ' := Option.some.inj hp
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · cases hs e he with
        | pin ht => exact .ptr hx.symm ht
      · cases he with
        | ptr ha ht =>
          obtain rfl := Mem.addr_inj (GF := GF) (ha.trans hx)
          exact hc e (.pin ht)
    | _ => cases hp
  | B₀, .pin x σ, ℓ, w, f => by
    rw [rawI_at]
    refine and_elim_r.trans ((rawI_at_fitsX B₀ σ ℓ w f).trans (pure_mono fun ⟨hs, hc⟩ => ⟨fun e he => ?_, fun e he => ?_⟩))
    · exact .pin (hs e he)
    · cases he with
      | pin ht => exact hc e ht
  | B₀, .ex xs σ, ℓ, w, f => by
    cases σ with
    | variant b alts =>
      rw [rawI_at_ex_variant]
      refine Graded.sep_elim_at fun f₁ f₂ hf _ => ?_
      refine (sep_mono (affine_at (Q := (iprop([∗list] a ∈ xs, liftI (IslandsExTok.ExAtom a.atom)) : T)))
        (rawAltsI_at_fitsX (B₀ ∪ (xs.map (·.atom)).toFinset) alts b ℓ w f₂)).trans (pure_sep_pure fun h₁ ⟨hs, hc⟩ => ?_)
      subst h₁ hf
      rw [Finset.empty_union]
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · cases hs e he with
        | con i hi ht => exact .ex i hi ht
      · cases he with
        | ex i hi ht => exact hc e (.con i hi ht)
    | _ =>
      rw [rawI_at_ex_other (by intro _ _ e; cases e)]
      exact pure_mono False.elim
  | B₀, .life .none a P, ℓ, w, f => by
    rw [rawI_at]
    refine liftI_sep_at.trans (rawClaimIn_at.trans (pure_mono ?_))
    rintro rfl
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · rw [Finset.mem_singleton] at he
      subst he
      exact .claim
    · cases he with
      | claim => exact ⟨_, Finset.mem_singleton_self _, rfl, rfl⟩
  | B₀, .life (.edit C P) a σ, ℓ, w, f => by
    by_cases hn : ∃ L, σ = .none L
    · obtain ⟨L, rfl⟩ := hn
      rw [rawI_at]
      refine liftI_sep_at.trans (rawKeyIn_at.trans (pure_mono ?_))
      rintro rfl
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · rw [Finset.mem_singleton] at he
        subst he
        exact .key .edit (fun h => nomatch h)
      · cases he with
        | cont ht => cases ht
        | key m => exact ⟨_, Finset.mem_singleton_self _, rfl, rfl, rfl⟩
    rw [rawI_at_owner (fun L e => hn ⟨L, e⟩)]
    refine liftI_sep_at.trans ?_
    refine Graded.sep_elim_at fun f₁ f₂ hf _ => ?_
    refine (sep_mono rawKeyOIn_at ((ownerK_at_rawI (B₀ := B₀) (s := a) w f₂).trans (rawI_at_fitsX B₀ σ ℓ w f₂))).trans
      (pure_sep_pure fun h₁ ⟨hs₂, hc₂⟩ => ?_)
    subst h₁ hf
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · rcases Finset.mem_union.1 he with he | he
      · rw [Finset.mem_singleton] at he
        subst he
        exact .key .own (fun _ => isNone_eq_false fun L e => hn ⟨L, e⟩)
      · exact .cont (hs₂ e he)
    · cases he with
      | cont ht =>
        obtain ⟨e', h₁, h₂⟩ := hc₂ e ht
        exact ⟨e', Finset.mem_union_right _ h₁, h₂⟩
      | key m => exact ⟨_, Finset.mem_union_left _ (Finset.mem_singleton_self _), rfl, rfl, rfl⟩
  | B₀, .life .show a R, ℓ, w, f => by
    rw [rawI_at]
    refine exists_at₂.1.trans (exists_elim fun _ => rawKeyIn_at.trans (pure_mono ?_))
    rintro rfl
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · rw [Finset.mem_singleton] at he
      subst he
      exact .show
    · cases he with
      | «show» => exact ⟨_, Finset.mem_singleton_self _, rfl, rfl⟩
  | _, .life (.read U) a σ, ℓ, w, f => by
    cases σ with
    | none L =>
      rw [rawI_at]
      refine (affine_at (Q := iprop(†a.atom ∨ CertAt (GF := GF) {a.atom} ℓ U))).trans
        (pure_mono fun hf => ⟨fun e he => by simp [hf] at he, fun e h => by cases h⟩)
    | _ => rw [rawI_at]; exact pure_mono False.elim; intro _ e; cases e
  | _, .fn (.decl k) _ b, ℓ, w, f => by
    rw [rawI_at]; exact liftI_at.trans (pure_mono fun hf => ⟨fun e he => by simp [hf] at he, fun e h => by cases h⟩)
  | _, .nom _ _ _ _, _, _, _ | _, .fn (.ty _) _ _, _, _, _ => by rw [rawI_at]; exact pure_mono False.elim
termination_by _ σ _ _ _ => 3 * σ.size
decreasing_by all_goals simp only [Share.size, Access.size]; omega

theorem rawsI_at_fitsX : ∀ (B₀ : Finset Atom) (σs : List (Share CAtom K B)) (g : Nat → Loc) (k : Nat) (w : World)
    (f : Finset (Islands2.End (LCode Loc K B))),
    (rawsI_at (GF := GF) B₀ σs g k : T) w f ⊢
      ⌜(∀ e ∈ f, ∃ i σ, σs[i]? = some σ ∧ TopX σ (g (k + i)) e) ∧
        ∀ i σ, σs[i]? = some σ → ∀ e, TopX σ (g (k + i)) e → ∃ e' ∈ f, SameX e' e⌝
  | _, [], _, _, _, f => by
    rw [rawsI_at]
    exact and_elim_l.trans (pure_mono fun hf => ⟨fun e he => by simp [hf] at he, fun i σ h => by simp at h⟩)
  | B₀, σ :: σs, g, k, w, f => by
    rw [rawsI_at]
    refine Graded.sep_elim_at (P := (rawI_at B₀ σ (g k) : T) w) (Q := (rawsI_at B₀ σs g (k + 1) : T) w) fun f₁ f₂ hf _ => ?_
    refine (sep_mono (rawI_at_fitsX B₀ σ (g k) w f₁) (rawsI_at_fitsX B₀ σs g (k + 1) w f₂)).trans
      (pure_sep_pure fun ⟨hs₁, hc₁⟩ ⟨hs₂, hc₂⟩ => ?_)
    subst hf
    refine ⟨fun e he => ?_, fun i τ hi e he => ?_⟩
    · rcases Finset.mem_union.1 he with he | he
      · exact ⟨0, σ, rfl, hs₁ e he⟩
      · obtain ⟨i, τ, hi, ht⟩ := hs₂ e he
        exact ⟨i + 1, τ, by simpa using hi, by rw [show k + (i + 1) = k + 1 + i by omega]; exact ht⟩
    · cases i with
      | zero =>
        cases hi
        obtain ⟨e', h₁, h₂⟩ := hc₁ e he
        exact ⟨e', Finset.mem_union_left _ h₁, h₂⟩
      | succ i =>
        rw [show k + (i + 1) = k + 1 + i by omega] at he
        obtain ⟨e', h₁, h₂⟩ := hc₂ i τ (by simpa using hi) e he
        exact ⟨e', Finset.mem_union_right _ h₁, h₂⟩
termination_by _ σs _ _ _ _ => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega

theorem rawAltsI_at_fitsX : ∀ (B₀ : Finset Atom) (alts : List (Nat × List (Share CAtom K B))) (b : B) (ℓ : Loc) (w : World)
    (f : Finset (Islands2.End (LCode Loc K B))),
    (rawAltsI_at (GF := GF) B₀ alts b ℓ : T) w f ⊢
      ⌜(∀ e ∈ f, TopX (.variant b alts) ℓ e) ∧ ∀ e, TopX (.variant b alts) ℓ e → ∃ e' ∈ f, SameX e' e⌝
  | _, [], _, _, _, _ => by rw [rawAltsI_at]; exact pure_mono False.elim
  | B₀, [(n, σs)], b, ℓ, w, f => by
    rw [rawAltsI_at]
    refine Graded.sep_elim_at (P := (liftI (Mem.cnode ℓ b n σs.length) : T) w)
      (Q := (rawsI_at B₀ σs (Mem.cfield GF ℓ n) 0 : T) w) fun f₁ f₂ hf _ => ?_
    refine (sep_mono liftI_at (rawsI_at_fitsX B₀ σs _ 0 w f₂)).trans (pure_sep_pure fun h₁ ⟨hs, hc⟩ => ?_)
    subst h₁ hf
    rw [Finset.empty_union]
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · obtain ⟨i, σ, hi, ht⟩ := hs e he
      obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 hi
      rw [Nat.zero_add] at ht
      exact .con i h ht
    · cases he with
      | con i h ht => exact hc i _ (List.getElem?_eq_getElem h) e (by rw [Nat.zero_add]; exact ht)
  | _, _ :: _ :: _, _, _, _, _ => by rw [rawAltsI_at]; exact pure_mono False.elim
termination_by _ alts _ _ _ _ => 3 * Share.altsSize alts + 2
decreasing_by simp only [Share.altsSize]; omega
end

theorem rawI_fitsX (σ : Share CAtom K B) (ℓ : Loc) (w : World) (f : Finset (Islands2.End (LCode Loc K B))) :
    (rawI (GF := GF) σ ℓ : T) w f ⊢ ⌜(∀ e ∈ f, TopX σ ℓ e) ∧ ∀ e, TopX σ ℓ e → ∃ e' ∈ f, SameX e' e⌝ := by
  rw [← rawI_at_empty]; exact rawI_at_fitsX ∅ σ ℓ w f

/-- The ends `rawI` holds fit the code. -/
theorem fitsI : FitsI GF Loc K B := fun c w f => rawI_fitsX c.1 c.2 w f

/-! ### Located: every end `rawI` holds sits at the top of the share, at its own place (`TopL`) -/

end Fits

/-! ## The head end `rawI` holds -/

section Head

/-- The footprint of `rawI` holds one head end at most. -/
theorem rawI_headL {σ : Share CAtom K B} {ℓ : Loc} {e : Islands2.End (LCode Loc K B)} (h : HeadL σ ℓ e) :
    ∀ (w : World) (f : Finset (Islands2.End (LCode Loc K B))),
      (rawI (GF := GF) σ ℓ : T) w f ⊢ ⌜e ∈ f → ∀ e' ∈ f, HeadL σ ℓ e' → e' = e⌝ := by
  induction h with
  | @pin x σ ℓ e h ih =>
    intro w f
    rw [rawI]
    exact and_elim_r.trans ((ih w f).trans (pure_mono fun H he e' he' h' => H he e' he' (headL_pin_inv h')))
  | @owner C P σ a ℓ e h ih =>
    intro w f
    rw [rawI_owner (headL_not_none h)]
    refine liftI_sep_at.trans ?_
    refine Graded.sep_elim_at fun f₁ f₂ hf _ => ?_
    refine (sep_mono and_elim_l ((ownerK_rawI (s := a) w f₂).trans (ih w f₂))).trans (pure_sep_pure fun h₁ H => ?_)
    subst h₁ hf
    have hin : ∀ {e'}, HeadL σ ℓ e' → e' ∈ ({Islands2.End.key a .own (C, ℓ) (P, ℓ)} ∪ f₂ : Finset _) → e' ∈ f₂ :=
      fun {e'} he' hm => (Finset.mem_union.1 hm).resolve_left fun hk =>
        headL_not_key he' _ _ _ _ (Finset.mem_singleton.1 hk)
    intro he e' he' h'
    exact H (hin h he) e' (hin (headL_owner_inv h') he') (headL_owner_inv h')
  | @claim a T₀ ℓ =>
    intro w f
    rw [rawI]
    refine liftI_sep_at.trans (and_elim_l.trans (pure_mono ?_))
    rintro hf he e' he' -
    subst hf
    rw [Finset.mem_singleton] at he he'
    rw [he, he']
  | «show» =>
    intro w f
    rw [rawI]
    refine exists_at₂.1.trans (exists_elim fun _ => and_elim_l.trans (pure_mono ?_))
    rintro rfl he e' he' -
    rw [Finset.mem_singleton] at he he'
    rw [he, he']

/-- The real reading holds one head end at most. -/
theorem headReqI : HeadReq (GF := GF) (X := Loc) (interpI (GF := GF) (Loc := Loc) (K := K) (B := B)) := by
  intro c w f
  refine (forall_intro fun e => ?_).trans pure_forall.2
  by_cases h : HeadL c.1 c.2 e
  · exact (rawI_headL h w f).trans (pure_mono fun H he e' he' _ hh' => (H he e' he' hh').symm)
  · exact pure_intro fun _ _ _ hh _ => absurd hh h

end Head

variable [Islands2.RegG GF World (LCode Loc K B)]

/-- What the model asks of the real reading holds. -/
theorem ireqI : IReq (ii (interpI (GF := GF) (Loc := Loc) (K := K) (B := B))) where
  fits c w f := fitsI c w f
  mono hwv := interpI_mono _ hwv _

/-- Cells at a seat, decided classically (the model of the registry asks it). -/
@[instance_reducible] def cellAtDecI : ∀ (x : Loc) (c : LCode Loc K B), Decidable (Islands2.Seat.SeatCodes.cellAt x c) :=
  fun _ _ => Classical.dec _

/-- Existential atom ownership soundness for `interpI = rawI` (for `islandsExModelLR`). -/
theorem exInterpI : IslandsI.ExInterp (interpI (GF := GF) (Loc := Loc) (K := K) (B := B)) :=
  exInterp_rawI

/-- Existential binding soundness for `interpI = rawI` (for `islandsExModelLR`). -/
theorem exBindInterpI [IslandsTokBind GF (LCode Loc K B)] :
    IslandsI.ExBindInterp (interpI (GF := GF) (Loc := Loc) (K := K) (B := B)) :=
  exBindInterp_rawI

/-- Trivial edit-capability witness derived from `IslandsEx.openCapTriv`. -/
theorem islandsOpenTriv_of_ex [IslandsTokBind GF (LCode Loc K B)] [IslandsG GF (LCode Loc K B) interpI]
    [IslandsEx GF (LCode Loc K B) interpI] :
    IslandsOpenTriv GF (LCode Loc K B) interpI where
  has_triv := ⟨IslandsEx.openCapTriv (interp := interpI),
    IslandsEx.openR_openCapTriv (interp := interpI),
    IslandsEx.openOk_openCapTriv (interp := interpI)⟩

end BorrowCheck.BL.RawI
