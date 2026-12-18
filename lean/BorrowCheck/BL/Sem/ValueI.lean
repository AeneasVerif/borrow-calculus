module

public import BorrowCheck.BL.Sem.ForgetI
public import BorrowCheck.BL.Sem.PlainLoc
public import BorrowCheck.BL.Sem.ReadOrderLoc

@[expose] public noncomputable section

/-! L4: values. A value of a share owns what it owns beyond the cell it sits in (the pointee of a pointer
    with everything there). MOVE out of a place whose type is complete now (BC's `Movable`), and back; COPY
    of a value of a plain type; pointer values. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)]
  [IslandsExTok GF] [LeafI GF K]

local notation "T" => tProp GF (LCode Loc K B)

mutual
/-- `v` is a value of the share `σ`, under enclosing existential-atom set `B₀`. -/
def valI_at (B₀ : Finset Atom) : Share CAtom K B → Val → T
  | .val k, v => liftI (LeafI.interp Loc B k v)
  | .empty L, v => liftI iprop(⌜Mem.Fits (GF := GF) (Loc := Loc) v L⌝)
  | .tuple σs, v => iprop(∃ vs, ⌜v = Mem.tup GF vs⌝ ∧ valsI_at B₀ σs vs)
  | .variant b alts, v => valAltsI_at B₀ alts b v
  | .ptr b σ, v =>
      iprop(∃ ℓ', liftI iprop(⌜Mem.IsPtr (GF := GF) v b ℓ' σ.layout⌝ ∗ Mem.laid ℓ' σ.layout) ∗ boxTok b ℓ' ∗
        (⌜σ.pinOf = some (Mem.addr GF ℓ') ∧ (Leaf.isRef (K := K) b = true → σ.RefPointee = true)⌝ ∧ rawI_at B₀ σ ℓ'))
  | .none _, _ => iprop(False)
  | .life _ _ _, _ => iprop(False)
  | .pin _ _, _ => iprop(False)
  | .ex xs (.variant b alts), v =>
      iprop(([∗list] a ∈ xs, liftI (IslandsExTok.ExAtom a.atom)) ∗
        valAltsI_at (B₀ ∪ (xs.map (·.atom)).toFinset) alts b v)
  | .ex _ _, _ => iprop(False)
  | .fn (.decl k) _ b, v => liftI (LeafI.fnInterp Loc k b v)
  | .nom _ _ _ _, _ | .fn (.ty _) _ _, _ => iprop(False)
termination_by σ => 3 * σ.size
decreasing_by all_goals simp only [Share.size]; omega

def valsI_at (B₀ : Finset Atom) : List (Share CAtom K B) → List Val → T
  | [], [] => iprop(emp)
  | σ :: σs, v :: vs => iprop(valI_at B₀ σ v ∗ valsI_at B₀ σs vs)
  | _, _ => iprop(False)
termination_by σs => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega

def valAltsI_at (B₀ : Finset Atom) : List (Nat × List (Share CAtom K B)) → B → Val → T
  | [], _, _ => iprop(False)
  | [(n, σs)], b, v => iprop(∃ vs, ⌜Mem.IsCon (GF := GF) (Loc := Loc) v b n vs⌝ ∧ valsI_at B₀ σs vs)
  | _ :: _ :: _, _, _ => iprop(False)
termination_by alts => 3 * Share.altsSize alts + 2
decreasing_by simp only [Share.altsSize]; omega
end

mutual
/-- `v` is a value of the share `σ` (top-level `B₀ = ∅`, keeping `rw [valI]` definitional). -/
def valI : Share CAtom K B → Val → T
  | .val k, v => liftI (LeafI.interp Loc B k v)
  | .empty L, v => liftI iprop(⌜Mem.Fits (GF := GF) (Loc := Loc) v L⌝)
  | .tuple σs, v => iprop(∃ vs, ⌜v = Mem.tup GF vs⌝ ∧ valsI σs vs)
  | .variant b alts, v => valAltsI alts b v
  | .ptr b σ, v =>
      iprop(∃ ℓ', liftI iprop(⌜Mem.IsPtr (GF := GF) v b ℓ' σ.layout⌝ ∗ Mem.laid ℓ' σ.layout) ∗ boxTok b ℓ' ∗
        (⌜σ.pinOf = some (Mem.addr GF ℓ') ∧ (Leaf.isRef (K := K) b = true → σ.RefPointee = true)⌝ ∧ rawI σ ℓ'))
  | .none _, _ => iprop(False)
  | .life _ _ _, _ => iprop(False)
  | .pin _ _, _ => iprop(False)
  | .ex xs (.variant b alts), v =>
      iprop(([∗list] a ∈ xs, liftI (IslandsExTok.ExAtom a.atom)) ∗
        valAltsI_at (xs.map (·.atom)).toFinset alts b v)
  | .ex _ _, _ => iprop(False)
  | .fn (.decl k) _ b, v => liftI (LeafI.fnInterp Loc k b v)
  | .nom _ _ _ _, _ | .fn (.ty _) _ _, _ => iprop(False)
termination_by σ => 3 * σ.size
decreasing_by all_goals simp only [Share.size]; omega

def valsI : List (Share CAtom K B) → List Val → T
  | [], [] => iprop(emp)
  | σ :: σs, v :: vs => iprop(valI σ v ∗ valsI σs vs)
  | _, _ => iprop(False)
termination_by σs => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega

/-- A value of a variant is a value of exactly one alternative: the witness is exact. -/
def valAltsI : List (Nat × List (Share CAtom K B)) → B → Val → T
  | [], _, _ => iprop(False)
  | [(n, σs)], b, v => iprop(∃ vs, ⌜Mem.IsCon (GF := GF) (Loc := Loc) v b n vs⌝ ∧ valsI σs vs)
  | _ :: _ :: _, _, _ => iprop(False)
termination_by alts => 3 * Share.altsSize alts + 2
decreasing_by simp only [Share.altsSize]; omega
end

mutual
theorem valI_at_empty : ∀ (σ : Share CAtom K B) (v : Val), valI_at (GF := GF) ∅ σ v = valI σ v
  | .val _, _ => by rw [valI_at, valI]
  | .empty _, _ => by rw [valI_at, valI]
  | .tuple σs, v => by rw [valI_at, valI]; congr 1; funext vs; rw [valsI_at_empty]
  | .variant b alts, v => by rw [valI_at, valI, valAltsI_at_empty]
  | .ptr b σ, v => by rw [valI_at, valI]; congr 1; funext ℓ'; rw [rawI_at_empty]
  | .none _, _ => by rw [valI_at, valI]
  | .life _ _ _, _ => by rw [valI_at, valI]
  | .pin _ _, _ => by rw [valI_at, valI]
  | .ex xs σ, v => by
    by_cases h : ∃ b alts, σ = .variant b alts
    · obtain ⟨b, alts, rfl⟩ := h; rw [valI_at, valI, Finset.empty_union]
    · have hne : ∀ b alts, σ ≠ Share.variant b alts := fun b alts e => h ⟨b, alts, e⟩
      cases σ with
      | variant b alts => exact absurd rfl (hne b alts)
      | _ => rw [valI_at, valI] <;> exact hne
  | .fn (.decl _) _ _, _ => by rw [valI_at, valI]
  | .nom _ _ _ _, _ | .fn (.ty _) _ _, _ => by rw [valI_at, valI]
termination_by σ => 3 * σ.size
decreasing_by all_goals simp only [Share.size]; omega

theorem valsI_at_empty : ∀ (σs : List (Share CAtom K B)) (vs : List Val), valsI_at (GF := GF) ∅ σs vs = valsI σs vs
  | [], [] => by rw [valsI_at, valsI]
  | σ :: σs, v :: vs => by rw [valsI_at, valsI, valI_at_empty, valsI_at_empty]
  | [], _ :: _ => by rw [valsI_at, valsI] <;> simp
  | _ :: _, [] => by rw [valsI_at, valsI] <;> simp
termination_by σs => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega

theorem valAltsI_at_empty : ∀ (alts : List (Nat × List (Share CAtom K B))) (b : B) (v : Val),
    valAltsI_at (GF := GF) ∅ alts b v = valAltsI alts b v
  | [], _, _ => by rw [valAltsI_at, valAltsI]
  | [(n, σs)], b, v => by rw [valAltsI_at, valAltsI]; congr 1; funext vs; rw [valsI_at_empty]
  | _ :: _ :: _, _, _ => by rw [valAltsI_at, valAltsI]
termination_by alts => 3 * Share.altsSize alts + 2
decreasing_by simp only [Share.altsSize]; omega
end

/-- A value of type `τ`: a value of some share whose unfolding is below `τ`. -/
def ownVI (τ : Share CAtom K B) (v : Val) : T := iprop(∃ σ, SatV σ τ ∗ valI σ v)

/-- Fresh values of the fields `τs`. -/
def ownVsI (τs : List (Share CAtom K B)) (vs : List Val) : T :=
  iprop(∃ ρs, ([∗list] ρ;τ ∈ ρs;τs, SatV ρ τ) ∗ valsI ρs vs)

theorem ownVsI_of_le {τs : List (Share CAtom K B)} {vs : List Val} :
    (∃ ρs, leS (.tuple ρs) (.tuple τs) ∗ valsI ρs vs) ⊢@{T} ownVsI τs vs :=
  exists_mono fun _ => sep_mono_left <| leS_tuple_fields.1.trans (BigSepL2.bigSepL2_mono_of_forall leS_satV)

instance ownVsI_intoExists {τs : List (Share CAtom K B)} {vs : List Val} :
    Iris.ProofMode.IntoExists (ownVsI (GF := GF) τs vs)
      fun ρs => iprop(([∗list] ρ;τ ∈ ρs;τs, SatV ρ τ) ∗ valsI ρs vs) := ⟨.rfl⟩
instance ownVsI_fromExists {τs : List (Share CAtom K B)} {vs : List Val} :
    Iris.ProofMode.FromExists (ownVsI (GF := GF) τs vs) fun ρs => iprop(leS (.tuple ρs) (.tuple τs) ∗ valsI ρs vs) :=
  ⟨ownVsI_of_le⟩

theorem ownVI_mk {σ τ : Share CAtom K B} {v : Val} : SatV σ τ ∗ valI σ v ⊢@{T} ownVI τ v := by
  unfold ownVI; exact exists_intro (Ψ := fun σ => iprop(SatV σ τ ∗ valI σ v)) σ

theorem ownVsI_open {τs : List (Share CAtom K B)} {vs : List Val} :
    ownVsI τs vs ⊢@{T} ∃ ρs, ([∗list] ρ;τ ∈ ρs;τs, SatV ρ τ) ∗ valsI ρs vs := by
  unfold ownVsI; exact .rfl

theorem ownVsI_mk {ρs τs : List (Share CAtom K B)} {vs : List Val} :
    ([∗list] ρ;τ ∈ ρs;τs, SatV ρ τ) ∗ valsI ρs vs ⊢@{T} ownVsI τs vs := by
  unfold ownVsI; exact exists_intro (Ψ := fun ρs => iprop(([∗list] ρ;τ ∈ ρs;τs, SatV ρ τ) ∗ valsI ρs vs)) ρs

/-- Values sitting at `f k`, `f (k+1)`, …. -/
def ptsI : List Val → (Nat → Loc) → Nat → IProp GF
  | [], _, _ => iprop(emp)
  | v :: vs, f, k => iprop(Mem.pt (f k) v ∗ ptsI vs f (k + 1))

theorem ptsI_bigSepL : ∀ {vs : List Val} {f : Nat → Loc} {k : Nat},
    ptsI vs f k ⊣⊢ [∗list] i ↦ v ∈ vs, Mem.pt (GF := GF) (f (k + i)) v
  | [], _, _ => .rfl
  | v :: vs, f, k => by
    have ih := ptsI_bigSepL (vs := vs) (f := f) (k := k + 1)
    refine ⟨sep_mono_right (ih.1.trans (BigSepL.bigSepL_mono fun {i _} _ => by
        rw [show k + 1 + i = k + (i + 1) by omega])),
      sep_mono_right ((BigSepL.bigSepL_mono fun {i _} _ => by
        rw [show k + (i + 1) = k + 1 + i by omega]).trans ih.2)⟩

theorem ptsI_bigSepL₀ {vs : List Val} {f : Nat → Loc} :
    ptsI vs f 0 ⊣⊢ [∗list] i ↦ v ∈ vs, Mem.pt (GF := GF) (f i) v :=
  ⟨ptsI_bigSepL.1.trans (BigSepL.bigSepL_mono fun {i _} _ => by rw [Nat.zero_add]),
   (BigSepL.bigSepL_mono fun {i _} _ => by rw [Nat.zero_add]).trans ptsI_bigSepL.2⟩

theorem liftI_pure {φ : Prop} : liftI (iprop(⌜φ⌝) : IProp GF) ⊢@{T} ⌜φ⌝ :=
  (lift_mono Graded.embed_pure).trans lift_pure.1

theorem lift_exists {α : Type _} {Φ : α → IProp GF} : liftI iprop(∃ a, Φ a) ⊢@{T} ∃ a, liftI (Φ a) := liftI_exists.1
theorem lift_sep {X Y : IProp GF} : liftI iprop(X ∗ Y) ⊢@{T} liftI X ∗ liftI Y := liftI_sep.1

section Laws

variable [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]

/-! ## Back: a value put into a cell makes a place -/

mutual
theorem putW_at : ∀ (B₀ : Finset Atom) (σ : Share CAtom K B) (ℓ : Loc) (v : Val),
    liftI (Mem.pt ℓ v) ∗ valI_at B₀ σ v ⊢@{T} rawI_at B₀ σ ℓ
  | _, .val k, ℓ, v => by
    rw [valI_at, rawI_at]; unfold leafI
    exact liftI_sep.2.trans (liftI_mono (exists_intro (Ψ := fun v' => iprop(Mem.pt ℓ v' ∗ LeafI.interp Loc B k v')) v))
  | _, .empty L, ℓ, v => by
    rw [valI_at, rawI_at]; unfold Mem.cell
    exact liftI_sep.2.trans
      (liftI_mono (exists_intro (Ψ := fun v' => iprop(Mem.pt ℓ v' ∗ ⌜Mem.Fits (GF := GF) (Loc := Loc) v' L⌝)) v))
  | B₀, .tuple σs, ℓ, v => by
    rw [valI_at, rawI_at]
    iintro ⟨Hp, %vs, %e, HV⟩
    subst e
    ihave Hn := (liftI_mono (Mem.pt_tup (GF := GF) (ℓ := ℓ) (vs := vs)).1 : _ ⊢@{T} _) $$ Hp
    ihave ⟨Hn, Hs⟩ := lift_sep (GF := GF) (Loc := Loc) (K := K) (B := B) $$ Hn
    ihave Hs := (liftI_mono (ptsI_bigSepL₀ (GF := GF) (vs := vs) (f := Mem.field GF ℓ)).2 : _ ⊢@{T} _) $$ Hs
    ihave ⟨%hl, HR⟩ := putsW_at B₀ σs vs (Mem.field GF ℓ) 0 $$ [Hs HV]
    · isplitl [Hs] <;> iassumption
    rw [hl]
    isplitl [Hn] <;> iassumption
  | B₀, .variant b alts, ℓ, v => by rw [valI_at, rawI_at]; exact putAlts_at B₀ alts b ℓ v
  | B₀, .ptr b σ, ℓ, v => by
    rw [valI_at, rawI_at]; unfold Mem.ptr
    iintro ⟨Hp, %ℓ', HI, HR⟩
    iexists ℓ'
    isplitr [HR]
    · iapply (liftT_sep (GF := GF) (Loc := Loc) (K := K) (B := B)).trans
        (liftI_mono (exists_intro (Ψ := fun v' => iprop(Mem.pt ℓ v' ∗ (⌜Mem.IsPtr (GF := GF) v' b ℓ' σ.layout⌝ ∗
          Mem.laid ℓ' σ.layout))) v))
      isplitl [Hp] <;> iassumption
    · iexact HR
  | _, .none _, _, _ => by rw [valI_at]; exact sep_elim_right.trans false_elim
  | _, .life _ _ _, _, _ => by rw [valI_at]; exact sep_elim_right.trans false_elim
  | _, .pin _ _, _, _ => by rw [valI_at]; exact sep_elim_right.trans false_elim
  | B₀, .ex xs σ, ℓ, v => by
    cases σ with
    | variant b alts =>
      rw [valI_at, rawI_at_ex_variant]
      iintro ⟨Hp, Hx, HV⟩
      isplitl [Hx]; iexact Hx
      iapply (putAlts_at (B₀ ∪ (xs.map (·.atom)).toFinset) alts b ℓ v); isplitl [Hp] <;> iassumption
    | _ =>
      rw [valI_at]
      · exact sep_elim_right.trans false_elim
      · intro _ _ e; cases e
  | _, .fn (.decl k) _ b, ℓ, v => by
    rw [valI_at, rawI_at]; unfold fnCellI
    exact liftI_sep.2.trans (liftI_mono (exists_intro (Ψ := fun v' => iprop(Mem.pt ℓ v' ∗ LeafI.fnInterp Loc k b v')) v))
  | _, .nom _ _ _ _, _, _ | _, .fn (.ty _) _ _, _, _ => by rw [valI_at]; exact sep_elim_right.trans false_elim
termination_by _ σ _ _ => 3 * σ.size
decreasing_by all_goals simp only [Share.size]; omega

theorem putsW_at : ∀ (B₀ : Finset Atom) (σs : List (Share CAtom K B)) (vs : List Val) (f : Nat → Loc) (k : Nat),
    liftI (ptsI vs f k) ∗ valsI_at B₀ σs vs ⊢@{T} ⌜σs.length = vs.length⌝ ∧ rawsI_at B₀ σs f k
  | _, [], [], _, _ => by
    rw [valsI_at, rawsI_at]; iintro ⟨-, -⟩; isplit; ipureintro; rfl; iempintro
  | B₀, σ :: σs, v :: vs, f, k => by
    rw [valsI_at, rawsI_at]
    simp only [ptsI]
    iintro ⟨Hp, HV, HVs⟩
    ihave ⟨Hp, Hps⟩ := lift_sep (GF := GF) (Loc := Loc) (K := K) (B := B) $$ Hp
    ihave ⟨%hl, HRs⟩ := putsW_at B₀ σs vs f (k + 1) $$ [Hps HVs]
    · isplitl [Hps] <;> iassumption
    isplit
    · ipureintro; simp [hl]
    isplitl [Hp HV]
    · iapply (putW_at B₀ σ (f k) v); isplitl [Hp] <;> iassumption
    · iexact HRs
  | B₀, [], v :: vs, _, _ => by
    have e : valsI_at (GF := GF) B₀ ([] : List (Share CAtom K B)) (v :: vs) = iprop(False) := by rw [valsI_at] <;> simp
    rw [e]; exact sep_elim_right.trans false_elim
  | B₀, σ :: σs, [], _, _ => by
    have e : valsI_at (GF := GF) B₀ (σ :: σs) ([] : List Val) = iprop(False) := by rw [valsI_at] <;> simp
    rw [e]; exact sep_elim_right.trans false_elim
termination_by _ σs _ _ _ => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega

theorem putAlts_at : ∀ (B₀ : Finset Atom) (alts : List (Nat × List (Share CAtom K B))) (b : B) (ℓ : Loc) (v : Val),
    liftI (Mem.pt ℓ v) ∗ valAltsI_at B₀ alts b v ⊢@{T} rawAltsI_at B₀ alts b ℓ
  | _, [], _, _, _ => by rw [valAltsI_at]; exact sep_elim_right.trans false_elim
  | B₀, [(n, σs)], b, ℓ, v => by
    rw [valAltsI_at, rawAltsI_at]
    iintro ⟨Hp, ⟨%vs, %hc, HV⟩⟩
    ihave Hn := (liftI_mono (Mem.pt_con (GF := GF) (ℓ := ℓ) hc) : _ ⊢@{T} _) $$ Hp
    ihave ⟨Hn, Hs⟩ := lift_sep (GF := GF) (Loc := Loc) (K := K) (B := B) $$ Hn
    ihave Hs := (liftI_mono (ptsI_bigSepL₀ (GF := GF) (vs := vs) (f := Mem.cfield GF ℓ n)).2 : _ ⊢@{T} _) $$ Hs
    ihave ⟨%hl, HR⟩ := putsW_at B₀ σs vs (Mem.cfield GF ℓ n) 0 $$ [Hs HV]
    · isplitl [Hs] <;> iassumption
    rw [hl]
    isplitl [Hn] <;> iassumption
  | _, _ :: _ :: _, _, _, _ => by rw [valAltsI_at]; exact sep_elim_right.trans false_elim
termination_by _ alts _ _ _ => 3 * Share.altsSize alts + 2
decreasing_by simp only [Share.altsSize]; omega
end

theorem putW (σ : Share CAtom K B) (ℓ : Loc) (v : Val) : liftI (Mem.pt ℓ v) ∗ valI σ v ⊢@{T} rawI σ ℓ := by
  rw [← valI_at_empty, ← rawI_at_empty]; exact putW_at ∅ σ ℓ v

/-- A value of type `τ` put into a cell makes a place of type `τ`. -/
theorem own_put {τ : Share CAtom K B} {ℓ : Loc} {v : Val} : liftI (Mem.pt ℓ v) ∗ ownVI τ v ⊢@{T} ownI τ ℓ := by
  unfold ownVI ownI
  iintro ⟨Hp, %σ, Hle, HV⟩
  iexists σ
  isplitl [Hle]
  · iapply (satV_satF (GF := GF) (Loc := Loc) (σ := σ) (τ := τ) (ℓ := ℓ)); iexact Hle
  · iapply (putW σ ℓ v); isplitl [Hp] <;> iassumption

/-! ## Move: the value comes out of a place whose share is complete now -/

theorem fnCellI_split {ℓ : Loc} {k : K} {b : B} :
    liftI (fnCellI ℓ k b) ⊢@{T} ∃ v, liftI (Mem.pt ℓ v) ∗ liftI (LeafI.fnInterp Loc k b v) := by
  unfold fnCellI
  exact lift_exists.trans (exists_mono fun _ => lift_sep)

theorem leafI_split {ℓ : Loc} {k : K} :
    liftI (leafI ℓ k) ⊢@{T} ∃ v, liftI (Mem.pt ℓ v) ∗ liftI (LeafI.interp Loc B k v) := by
  unfold leafI
  exact lift_exists.trans (exists_mono fun _ => lift_sep)

theorem cell_split {ℓ : Loc} {L : Layout B} :
    liftI (Mem.cell ℓ L) ⊢@{T} ∃ v, liftI (Mem.pt ℓ v) ∗ liftI iprop(⌜Mem.Fits (GF := GF) (Loc := Loc) v L⌝) := by
  unfold Mem.cell
  exact lift_exists.trans (exists_mono fun _ => lift_sep)

theorem ptr_split {ℓ ℓ' : Loc} {b : B} {L : Layout B} :
    liftI (Mem.ptr ℓ b ℓ' L) ⊢@{T}
      ∃ v, liftI (Mem.pt ℓ v) ∗ liftI iprop(⌜Mem.IsPtr (GF := GF) v b ℓ' L⌝ ∗ Mem.laid ℓ' L) := by
  unfold Mem.ptr
  exact lift_exists.trans (exists_mono fun _ => lift_sep)

mutual
theorem moveW_at : ∀ (B₀ : Finset Atom) (σ : Share CAtom K B) (ℓ : Loc),
    dnfN σ ∗ completeN σ ∗ rawI_at B₀ σ ℓ ⊢@{T} upd iprop(∃ v σ', ⌜Moved σ' σ⌝ ∧ (liftI (Mem.pt ℓ v) ∗ valI_at B₀ σ' v))
  | _, .val k, ℓ => by
    rw [rawI_at]
    iintro ⟨-, -, HR⟩
    ihave ⟨%v, Hp, Hi⟩ := leafI_split (GF := GF) (Loc := Loc) (K := K) (B := B) $$ HR
    imodintro; iexists v, .val k
    isplit; ipureintro; exact .val k
    isplitl [Hp]; iexact Hp; rw [valI_at]; iexact Hi
  | _, .empty L, ℓ => by
    rw [rawI_at]
    iintro ⟨-, -, HR⟩
    ihave ⟨%v, Hp, Hi⟩ := cell_split (GF := GF) (Loc := Loc) (K := K) (B := B) $$ HR
    imodintro; iexists v, .empty L
    isplit; ipureintro; exact .empty L
    isplitl [Hp]; iexact Hp; rw [valI_at]; iexact Hi
  | _, .none _, _ => by
    rw [rawI_at]
    iintro ⟨-, #HC, -⟩
    ihave %h := completeN_none (GF := GF) (Loc := Loc) (K := K) $$ HC
    exact h.elim
  | B₀, .tuple σs, ℓ => by
    rw [rawI_at]
    iintro ⟨#IH, #HC, Hn, HR⟩
    ihave HM := movesW_at B₀ σs (Mem.field GF ℓ) 0 $$ [HR]
    · isplitl []; iapply (dnfN_tuple (GF := GF) (Loc := Loc) (K := K) (B := B)).1; iexact IH
      isplitl []; iexact HC; iexact HR
    imod HM with ⟨%vs, %σs', %hl, %hm, Hps, HV⟩
    imodintro
    iexists Mem.tup GF vs, .tuple σs'
    isplit; ipureintro; exact hm
    isplitl [Hn Hps]
    · iapply (liftI_mono (Mem.pt_tup (GF := GF) (ℓ := ℓ) (vs := vs)).2 : _ ⊢@{T} _)
      iapply (liftT_sep (GF := GF) (Loc := Loc) (K := K) (B := B))
      rw [hl]
      isplitl [Hn]; iexact Hn
      iapply (liftI_mono (ptsI_bigSepL₀ (GF := GF) (vs := vs) (f := Mem.field GF ℓ)).1 : _ ⊢@{T} _); iexact Hps
    · rw [valI_at]; iexists vs; isplit; ipureintro; rfl; iexact HV
  | B₀, .variant b alts, ℓ => by rw [rawI_at]; exact moveAlts_at B₀ alts b ℓ
  | B₀, .ptr b σ, ℓ => by
    rw [rawI_at]
    iintro ⟨-, -, %ℓ', Hp, HR⟩
    ihave ⟨%v, Hp, Hi⟩ := ptr_split (GF := GF) (Loc := Loc) (K := K) (B := B) $$ Hp
    imodintro; iexists v, .ptr b σ
    isplit; ipureintro; exact .ptr b σ
    isplitl [Hp]; iexact Hp
    rw [valI_at]; iexists ℓ'; isplitl [Hi]; iexact Hi; iexact HR
  | B₀, .pin x σ, ℓ => by
    rw [rawI_at]
    iintro ⟨#IH, #HC, %_, HR⟩
    ihave HM := moveW_at B₀ σ ℓ $$ [HR]
    · isplitl []; iapply (dnfN_pin (GF := GF) (Loc := Loc) (K := K) (B := B) (x := x)).1; iexact IH
      isplitl []
      · iapply (completeN_pin (GF := GF) (Loc := Loc) (x := x) (σ := σ)); iexact HC
      · iexact HR
    imod HM with ⟨%v, %σ', %hm, Hp, HV⟩
    imodintro; iexists v, σ'
    isplit; ipureintro; exact .pin hm
    isplitl [Hp] <;> iassumption
  | B₀, .ex xs σ, ℓ => by
    cases σ with
    | variant b alts =>
      cases alts with
      | nil => exact (sep_assoc.mpr).trans (void_at_elim (by simp [Share.Void]))
      | cons p rest =>
        cases rest with
        | cons _ _ =>
          rw [rawI_at_ex_variant, rawAltsI_at]
          exact sep_assoc.mpr.trans (sep_elim_right.trans (sep_elim_right.trans false_elim))
        | nil =>
          rcases p with ⟨n, σs⟩
          rw [rawI_at_ex_variant, rawAltsI_at]
          iintro ⟨#IH, #HC, Hx, Hn, HR⟩
          ihave HM := movesW_at (B₀ ∪ (xs.map (·.atom)).toFinset) σs (Mem.cfield GF ℓ n) 0 $$ [HR]
          · isplitl []
            · iapply (dnfN_variant1 (GF := GF) (Loc := Loc) (K := K) (B := B) (b := b) (n := n)).1
              iapply (dnfN_ex (GF := GF) (Loc := Loc) (K := K) (B := B)).1; iexact IH
            isplitl []
            · iapply (completeN_alts_head (GF := GF) (Loc := Loc) (b := b) (n := n) (σs := σs) (alts := []))
              iapply (completeN_ex (GF := GF) (Loc := Loc) (ats := xs) (b := b) (a := (n, σs)) (alts := [])); iexact HC
            · iexact HR
          imod HM with ⟨%vs, %σs', %hl, %hm, Hps, HV⟩
          ihave Hs := (liftI_mono (ptsI_bigSepL₀ (GF := GF) (vs := vs) (f := Mem.cfield GF ℓ n)).1 : _ ⊢@{T} _) $$ Hps
          rw [← hl]
          ihave Hc := (liftI_mono (Mem.con_pt (GF := GF) (ℓ := ℓ) (b := b) (n := n) (vs := vs)) : _ ⊢@{T} _) $$ [Hn Hs]
          · iapply (liftT_sep (GF := GF) (Loc := Loc) (K := K) (B := B)); isplitl [Hn] <;> iassumption
          ihave ⟨%v, Hc⟩ := lift_exists (GF := GF) (Loc := Loc) (K := K) (B := B) $$ Hc
          ihave ⟨Hi, Hp⟩ := lift_sep (GF := GF) (Loc := Loc) (K := K) (B := B) $$ Hc
          ihave %hc := (liftI_pure (GF := GF) (Loc := Loc) (K := K) (B := B)
            (φ := Mem.IsCon (GF := GF) (Loc := Loc) v b n vs)) $$ Hi
          imodintro; iexists v, .ex xs (.variant b [(n, σs')])
          isplit; ipureintro; exact hm.toEx
          isplitl [Hp]; iexact Hp
          rw [valI_at, valAltsI_at]; isplitl [Hx]; iexact Hx
          iexists vs; isplit; ipureintro; exact hc; iexact HV
    | _ => exact (sep_assoc.mpr).trans (void_at_elim (by simp [Share.Void]))
  | _, .life .none a P, _ => by
    iintro ⟨#IH, #HC, HR⟩
    ihave ⟨#Hd, -⟩ := completeN_loan (GF := GF) (Loc := Loc) (τ := P) $$ HC
    ihave %h := ((dnfN_loan_dead (GF := GF) (Loc := Loc) (K := K) (B := B) (P := P)).trans false_elim :
      _ ⊢@{T} ⌜False⌝) $$ [IH Hd]
    · isplitl [] <;> iassumption
    exact h.elim
  | _, .life (.edit C P) a σ', _ => by
    by_cases h : ∃ L, σ' = .none L
    · obtain ⟨L, rfl⟩ := h
      iintro ⟨-, #HC, HR⟩
      ihave %h := completeN_edit_none (GF := GF) (Loc := Loc) (C := C) (P := P) (a := a) (L := L) $$ HC
      exact h.elim
    iintro ⟨#IH, #HC, HR⟩
    ihave Hal := (Timed.dead_or_alive (a := a.atom) : emp ⊢@{T} _) $$ []
    · iempintro
    icases Hal with (#Ha | #Ha)
    · ihave %f := ((dnfN_edit_dead (GF := GF) (Loc := Loc) (C := C) (P := P) (a := a) (σ := σ')
        (fun L e => h ⟨L, e⟩)).trans false_elim : _ ⊢@{T} ⌜False⌝) $$ [IH Ha]
      · isplitl []; iexact IH; iexact Ha
      exact f.elim
    ihave #Hv := dnfN_edit_alive_vacant (GF := GF) (Loc := Loc) (C := C) (P := P) (a := a) (σ := σ')
      (fun L e => h ⟨L, e⟩) $$ IH
    ihave #Hs := completeN_edit_alive (GF := GF) (Loc := Loc) (C := C) (P := P) (a := a) (σ := σ') $$ [HC Ha]
    · isplitl []; iexact HC; iexact Ha
    ihave %f := ((full_vacant (GF := GF) (Loc := Loc) (σ := σ')).trans false_elim : _ ⊢@{T} ⌜False⌝) $$ [Hs Hv]
    · isplitl []; iexact Hs; iexact Hv
    exact f.elim
  | _, .life .show a P, _ => by
    iintro ⟨#IH, #HC, HR⟩
    ihave ⟨#Hd, -⟩ := completeN_show (GF := GF) (Loc := Loc) (τ := P) $$ HC
    ihave %h := ((dnfN_show_dead (GF := GF) (Loc := Loc) (K := K) (B := B) (P := P)).trans false_elim :
      _ ⊢@{T} ⌜False⌝) $$ [IH Hd]
    · isplitl [] <;> iassumption
    exact h.elim
  | _, .life (.read U) a σ', _ => by
    cases σ' with
    | none L =>
      rw [rawI_at]
      iintro ⟨-, #HC, -⟩
      ihave %h := completeN_read_none (GF := GF) (Loc := Loc) (U := U) (a := a) (L := L) $$ HC
      exact h.elim
    | _ => exact (sep_assoc.mpr).trans (void_at_elim (by simp [Share.Void]))
  | _, .nom _ _ _ _, _ => (sep_assoc.mpr).trans (void_at_elim trivial)
  | _, .fn (.decl k) ats b, ℓ => by
    rw [rawI_at]
    iintro ⟨-, -, HR⟩
    ihave ⟨%v, Hp, Hi⟩ := fnCellI_split (GF := GF) (Loc := Loc) (K := K) (B := B) $$ HR
    imodintro; iexists v, .fn (.decl k) ats b
    isplit; ipureintro; exact .fn (.decl k) ats b
    isplitl [Hp]; iexact Hp; rw [valI_at]; iexact Hi
  | _, .fn (.ty _) _ _, _ => (sep_assoc.mpr).trans (sep_elim_right.trans (rawI_at_fnTy.trans false_elim))
termination_by _ σ _ => 3 * σ.size
decreasing_by all_goals simp only [Share.size, Share.altsSize]; omega

theorem movesW_at : ∀ (B₀ : Finset Atom) (σs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat),
    dnfsN σs ∗ completeN (.tuple σs) ∗ rawsI_at B₀ σs f k ⊢@{T} upd iprop(∃ vs σs', ⌜vs.length = σs.length⌝ ∧
      ⌜Moved (.tuple σs') (.tuple σs)⌝ ∧ (liftI (ptsI vs f k) ∗ valsI_at B₀ σs' vs))
  | _, [], _, _ => by
    rw [rawsI_at]
    iintro ⟨-, -, -⟩
    imodintro; iexists [], []
    isplit; ipureintro; rfl
    isplit; ipureintro; exact Moved.nil
    isplitl []
    · simp only [ptsI]; iempintro
    · rw [valsI_at]; iempintro
  | B₀, σ :: σs, f, k => by
    rw [rawsI_at]
    iintro ⟨#IH, #HC, HR, HRs⟩
    ihave H₁ := moveW_at B₀ σ (f k) $$ [HR]
    · isplitl []; iapply (dnfsN_head (GF := GF) (Loc := Loc) (K := K) (B := B)); iexact IH; isplitl []
      · iapply (completeN_tuple_head (GF := GF) (Loc := Loc) (σ := σ) (σs := σs)); iexact HC
      · iexact HR
    ihave H₂ := movesW_at B₀ σs f (k + 1) $$ [HRs]
    · isplitl []; iapply (dnfsN_tail (GF := GF) (Loc := Loc) (K := K) (B := B)); iexact IH; isplitl []
      · iapply (completeN_tuple_tail (GF := GF) (Loc := Loc) (σ := σ) (σs := σs)); iexact HC
      · iexact HRs
    imod H₁ with ⟨%v, %σ', %h1, Hp, HV⟩
    imod H₂ with ⟨%vs, %σs', %hl, %h2, Hps, HVs⟩
    imodintro; iexists v :: vs, σ' :: σs'
    isplit; ipureintro; simp [hl]
    isplit; ipureintro; exact h1.cons h2
    isplitl [Hp Hps]
    · simp only [ptsI]
      iapply (liftT_sep (GF := GF) (Loc := Loc) (K := K) (B := B))
      isplitl [Hp] <;> iassumption
    · rw [valsI_at]; isplitl [HV] <;> iassumption
termination_by _ σs _ _ => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega

theorem moveAlts_at : ∀ (B₀ : Finset Atom) (alts : List (Nat × List (Share CAtom K B))) (b : B) (ℓ : Loc),
    dnfN (.variant b alts) ∗ completeN (.variant b alts) ∗ rawAltsI_at B₀ alts b ℓ ⊢@{T}
      upd iprop(∃ v σ', ⌜Moved σ' (.variant b alts)⌝ ∧ (liftI (Mem.pt ℓ v) ∗ valI_at B₀ σ' v))
  | _, [], _, _ => by rw [rawAltsI_at]; exact sep_assoc.mpr.trans (sep_elim_right.trans false_elim)
  | B₀, [(n, σs)], b, ℓ => by
    rw [rawAltsI_at]
    iintro ⟨#IH, #HC, ⟨Hn, HR⟩⟩
    ihave HM := movesW_at B₀ σs (Mem.cfield GF ℓ n) 0 $$ [HR]
    · isplitl []; iapply (dnfN_variant1 (GF := GF) (Loc := Loc) (K := K) (B := B) (b := b) (n := n)).1; iexact IH
      isplitl []
      · iapply (completeN_alts_head (GF := GF) (Loc := Loc) (b := b) (n := n) (σs := σs) (alts := [])); iexact HC
      · iexact HR
    imod HM with ⟨%vs, %σs', %hl, %hm, Hps, HV⟩
    ihave Hs := (liftI_mono (ptsI_bigSepL₀ (GF := GF) (vs := vs) (f := Mem.cfield GF ℓ n)).1 : _ ⊢@{T} _) $$ Hps
    rw [← hl]
    ihave Hc := (liftI_mono (Mem.con_pt (GF := GF) (ℓ := ℓ) (b := b) (n := n) (vs := vs)) : _ ⊢@{T} _) $$ [Hn Hs]
    · iapply (liftT_sep (GF := GF) (Loc := Loc) (K := K) (B := B)); isplitl [Hn] <;> iassumption
    ihave ⟨%v, Hc⟩ := lift_exists (GF := GF) (Loc := Loc) (K := K) (B := B) $$ Hc
    ihave ⟨Hi, Hp⟩ := lift_sep (GF := GF) (Loc := Loc) (K := K) (B := B) $$ Hc
    ihave %hc := (liftI_pure (GF := GF) (Loc := Loc) (K := K) (B := B)
      (φ := Mem.IsCon (GF := GF) (Loc := Loc) v b n vs)) $$ Hi
    imodintro; iexists v, .variant b [(n, σs')]
    isplit; ipureintro; exact hm.toCon
    isplitl [Hp]; iexact Hp
    rw [valI_at, valAltsI_at]; iexists vs; isplit; ipureintro; exact hc; iexact HV
  | _, _ :: _ :: _, _, _ => by rw [rawAltsI_at]; exact sep_assoc.mpr.trans (sep_elim_right.trans false_elim)
termination_by _ alts _ _ => 3 * Share.altsSize alts + 2
decreasing_by simp only [Share.altsSize]; omega
end

theorem moveW (σ : Share CAtom K B) (ℓ : Loc) :
    dnfN σ ∗ completeN σ ∗ rawI σ ℓ ⊢@{T} upd iprop(∃ v σ', ⌜Moved σ' σ⌝ ∧ (liftI (Mem.pt ℓ v) ∗ valI σ' v)) := by
  simp only [← rawI_at_empty, ← valI_at_empty]; exact moveW_at ∅ σ ℓ

/-- MOVE: out of a place whose type is complete now (BC's `Movable`, by `Share.Movable.complete`), its value
    comes out with the cell holding it. -/
theorem move [IslandsTokBind GF (LCode Loc K B)] [IslandsEx GF (LCode Loc K B) interpI]
    [IslandsFin GF (LCode Loc K B) interpI] {τ : Share CAtom K B} {ℓ : Loc} :
    completeN τ ∗ ownI τ ℓ ⊢@{T} upd iprop(∃ v, liftI (Mem.pt ℓ v) ∗ ownVI τ v) := by
  iintro ⟨#HC, HO⟩
  ihave HN := own_dnf (GF := GF) (τ := τ) (ℓ := ℓ) $$ HO
  imod HN with ⟨%σ, Hs, #IH, HR⟩
  ihave ⟨#Hc, Hs⟩ := satF_complete (GF := GF) (σ := σ) (τ := τ) (ℓ := ℓ) $$ [Hs]
  · isplitl [Hs]; iexact Hs; isplitl []; iexact IH; iexact HC
  ihave HM := moveW σ ℓ $$ [HR]
  · isplitl []; iexact IH; isplitl []; iexact Hc; iexact HR
  imod HM with ⟨%v, %σ', %hm, Hp, HV⟩
  ihave ⟨%r, %Zs, %Ds, %hu, HE, #Hle⟩ := satF_openAt (GF := GF) (σ := σ) (ℓ := ℓ) (p := ((τ, ℓ) : LCode Loc K B)) $$ Hs
  obtain ⟨R', hm', hu'⟩ := moved_unf hm hu
  imodintro; iexists v
  isplitl [Hp]; iexact Hp
  iapply (ownVI_mk (GF := GF) (σ := σ') (τ := τ) (v := v))
  isplitl [HE]
  · unfold SatV
    iexists R', Zs, Ds
    isplit; ipureintro; exact hu'
    isplitl [HE]; iexact HE
    iapply (leS_trans (GF := GF) (Loc := Loc) (τ := r)); isplitl []
    · iapply ((now_intro fun w => hm'.le w).trans (fact_of_stable fun _ _ hv h => leHf_mono h hv) :
        emp ⊢@{T} leS R' r); iempintro
    · iapply (leF_leS (GF := GF) (σ := r) (τ := τ) (ℓ := ℓ)); iexact Hle
  · iexact HV

/-! ## Pointer values -/

omit [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI] in
theorem valI_void {σ : Share CAtom K B} {v : Val} (h : σ.Void) : valI (GF := GF) σ v ⊢ False := by
  cases σ with
  | variant b alts => cases alts with
    | nil => rw [valI, valAltsI]
    | cons => exact h.elim
  | life => rw [valI]
  | nom => rw [valI]
  | ex xs σ' => cases σ' with
    | variant b alts => cases alts with
      | nil => rw [valI, valAltsI_at]; exact sep_elim_right
      | cons => exact h.elim
    | _ => rw [valI]; intro _ _ e; cases e
  | _ => exact h.elim

/-- A pointer to a place of an unpinned type is a value of the box type. -/
theorem ptr_val_intro {τ : Share CAtom K B} {b : B} {ℓ' : Loc} {v : Val} (hp : τ.pinOf = Option.none) :
    liftI iprop(⌜Mem.IsPtr (GF := GF) v b ℓ' τ.layout⌝ ∗ Mem.laid ℓ' τ.layout) ∗ boxTok b ℓ' ∗
      ownP (Leaf.isRef (K := K) b) τ ℓ' ⊢@{T} ownVI (.ptr b τ) v := by
  unfold ownP
  iintro ⟨Hi, Htk, %σ, %hr, Hle, HR⟩
  ihave ⟨%hl, Hle⟩ := (satF_layout (GF := GF) (σ := σ) (τ := τ) (ℓ := ℓ') (ℓ' := ℓ')) $$ Hle
  iapply (ownVI_mk (GF := GF) (σ := .ptr b (.pin (Mem.addr GF ℓ') σ)) (τ := .ptr b τ) (v := v))
  isplitl [Hle]
  · iapply (satF_mapV (GF := GF) (c := (σ, ℓ')) (p := (τ, ℓ')) (fun r => .ptr b (.pin (Mem.addr GF ℓ') r))
      (fun _ _ _ hu => ResCore.ResLaws.con_ptr hu rfl)
      (fun r => (leF_pin_l (GF := GF) (Loc := Loc) (x := Mem.addr GF ℓ') (σ₁ := r) (τ₁ := τ) (ℓ := ℓ')).trans
        (leF_ptr_leS (GF := GF) (Loc := Loc) (σ := .pin (Mem.addr GF ℓ') r) (τ := τ) (ℓ' := ℓ') (b := b) hp)))
    iexact Hle
  · rw [valI, Share.layout_pin, hl]; iexists ℓ'; isplitl [Hi]; iexact Hi; isplitl [Htk]; iexact Htk
    isplit; ipureintro; exact ⟨rfl, hr⟩; rw [rawI]; isplit; ipureintro; rfl; iexact HR

/-! ## Copy: a value of a plain type is duplicable -/

theorem valAltsI_intro {b : B} {v : Val} {n : Nat} {σs : List (Share CAtom K B)} {vs : List Val}
    (hc : Mem.IsCon (GF := GF) (Loc := Loc) v b n vs) : valsI σs vs ⊢@{T} valAltsI [(n, σs)] b v := by
  rw [valAltsI]
  exact (and_intro (pure_intro hc) .rfl).trans (exists_intro (Ψ := fun vs' =>
    iprop(⌜Mem.IsCon (GF := GF) (Loc := Loc) v b n vs'⌝ ∧ valsI σs vs')) vs)

section Helpers

variable {σ τ : Share CAtom K B} {σs : List (Share CAtom K B)} {v : Val} {vs : List Val} {b : B} {ℓ' : Loc}

theorem ownVI_intro : leS σ τ ∗ valI σ v ⊢@{T} ownVI τ v :=
  (sep_mono_left leS_satV).trans ownVI_mk

theorem ownVI_le {τ' : Share CAtom K B} : ownVI τ v ∗ leS τ τ' ⊢@{T} ownVI τ' v := by
  unfold ownVI
  iintro ⟨⟨%σ, H, HV⟩, #Hl⟩
  iexists σ
  isplitl [H]
  · iapply (satV_mono (GF := GF) (Loc := Loc) (σ := σ) (τ := τ) (τ' := τ')); isplitl [H]; iexact H; iexact Hl
  · iexact HV

theorem valI_tuple_intro (e : v = Mem.tup GF vs) : valsI σs vs ⊢@{T} valI (.tuple σs) v := by
  rw [valI]; iintro H; iexists vs; isplit; ipureintro; exact e; iexact H

theorem valI_con_intro {n : Nat} (hc : Mem.IsCon (GF := GF) (Loc := Loc) v b n vs) :
    valsI σs vs ⊢@{T} valI (.variant b [(n, σs)]) v := by
  rw [valI]; exact valAltsI_intro hc

theorem valI_ex_con {xs : List CAtom} {n : Nat} :
    valI (GF := GF) (.ex xs (.variant b [(n, σs)])) v =
      iprop(([∗list] a ∈ xs, liftI (IslandsExTok.ExAtom a.atom)) ∗
        valI_at (xs.map (·.atom)).toFinset (.variant b [(n, σs)]) v) := by
  rw [valI, valI_at]

theorem valI_ex_intro {xs : List CAtom} {n : Nat} (hc : Mem.IsCon (GF := GF) (Loc := Loc) v b n vs) :
    ([∗list] a ∈ xs, liftI (IslandsExTok.ExAtom a.atom)) ∗ valsI_at (xs.map (·.atom)).toFinset σs vs ⊢@{T}
      valI (.ex xs (.variant b [(n, σs)])) v := by
  rw [valI_ex_con, valI_at, valAltsI_at]
  refine sep_mono_right ((and_intro (pure_intro hc) .rfl).trans (exists_intro (Ψ := fun vs' =>
    iprop(⌜Mem.IsCon (GF := GF) (Loc := Loc) v b n vs'⌝ ∧ valsI_at (xs.map (·.atom)).toFinset σs vs')) vs))

theorem valI_ptr_intro {L : Layout B} (h : σ.layout = L) (hx : σ.pinOf = some (Mem.addr GF ℓ'))
    (hr : Leaf.isRef (K := K) b = true → σ.RefPointee = true) :
    liftI iprop(⌜Mem.IsPtr (GF := GF) v b ℓ' L⌝ ∗ Mem.laid ℓ' L) ∗ boxTok b ℓ' ∗ rawI σ ℓ' ⊢@{T}
      valI (.ptr b σ) v := by
  rw [valI, h]
  iintro ⟨Hi, Ht, HR⟩
  iexists ℓ'; iframe Hi Ht; isplit; ipureintro; exact ⟨hx, hr⟩; iexact HR

theorem valsI_nil : emp ⊢@{T} valsI ([] : List (Share CAtom K B)) ([] : List Val) := by rw [valsI]

theorem valsI_cons_intro : valI σ v ∗ valsI σs vs ⊢@{T} valsI (σ :: σs) (v :: vs) := by rw [valsI]

theorem ownVsI_of_cons : ownVI τ v ∗ ownVsI σs vs ⊢@{T} ownVsI (τ :: σs) (v :: vs) := by
  unfold ownVsI ownVI
  iintro ⟨⟨%σ', Hl, Hv⟩, ⟨%σs', Hls, Hvs⟩⟩
  iexists σ' :: σs'
  isplitl [Hl Hls]
  · iapply (BigSepL2.bigSepL2_cons (Φ := fun _ ρ τ => SatV (GF := GF) (Loc := Loc) ρ τ)).2
    isplitl [Hl] <;> iassumption
  · iapply (valsI_cons_intro (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := σ') (σs := σs')); isplitl [Hv] <;> iassumption

end Helpers

end Laws

end BorrowCheck.BL.RawI
