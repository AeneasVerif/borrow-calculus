module

public import BorrowCheck.BL.Spec.Her
public import BorrowCheck.BL.Spec.T12
public import BorrowCheck.BL.Spec.PromTests
public import BorrowCheck.BL.Spec.LenderLawTests
public import BorrowCheck.BL.Spec.PayOrder
public import BorrowCheck.BL.Spec.SettleOn

@[expose] public section

/-! T14: the candidate order (R2) of `stack-attack.md` §5, `LeHg`: T13's copy of `LeHf` with one more conjunct at two
    facing `edit` heads, the paying clause of the continuations `PayCl X v σ σ'`. Decider: `qNg` (`qNg_iff`);
    `t14_leHg_eq : LeHg = LeHf` (the tree's order). -/

namespace BorrowCheck.BL.PayTests.Prom.T14

universe u x w

variable {W : Type u} {A : Type} {K : Type x} {B : Type w} [Worlds W A]

open Worlds (dead)

section Defs
variable [Leaf K B] [LeafLe W K]
set_option linter.unusedSectionVars false

def MatchSg (X Y : Rel W A K B) (v : W) : Head A K B → Head A K B → Prop
  | .absurd L, h => h.layout = L
  | h, .absurd L => h.isAbsurd ∧ h.layout = L
  | .val k, .val k' => LeafLe.le v k k'
  | .tuple σs, .tuple τs => List.Forall₂ (Y v) σs τs
  | .variant b alts, .variant b' alts' =>
      b = b' ∧ ∀ a ∈ alts, ∃ a' ∈ alts', a.1 = a'.1 ∧ List.Forall₂ (Y v) a.2 a'.2
  | .ptr b σ, .ptr b' τ => b = b' ∧ (τ.pinOf = Option.none ∨ σ.pinOf = τ.pinOf) ∧
      (Y v σ τ ∨ (Leaf.isRef (K := K) b' = true ∧ τ.hollow (dead v) ∧ σ.layout = τ.layout))
  | .edit C P a σ L, .edit C' P' a' σ' L' =>
      L = L' ∧ Y v C C' ∧ P.layout = P'.layout ∧ X v P' P ∧ Y v σ σ' ∧ (∀ u, v ≤ u → dead u a → dead u a') ∧
        (∀ u, v ≤ u → dead u a → X u C C') ∧ PayCl X v σ σ'
  | .read T L, .read T' L' => L = L' ∧ LeR v T T'
  | .fn n as b, .fn n' as' b' => b = b' ∧ FnNode.Le v n as n' as'
  | .ex as b alts, .ex as' b' alts' =>
      b = b' ∧ AtomsEq v as as' ∧ ∀ a ∈ alts, ∃ a' ∈ alts', a.1 = a'.1 ∧ List.Forall₂ (Y v) a.2 a'.2
  | .ex as b alts, .nom b' nalts =>
      b = b' ∧ ∀ a ∈ alts, ∃ alt ∈ nalts, a.1 = alt.tag ∧ as.length = alt.exCount ∧ 0 < alt.exCount ∧
        ∃ γs : Fin alt.exCount → A, AtomsEq v as (List.ofFn γs) ∧ List.Forall₂ (Y v) a.2 (alt.inst γs)
  | .variant b alts, .nom b' nalts =>
      b = b' ∧ ∀ a ∈ alts, ∃ alt ∈ nalts, a.1 = alt.tag ∧ ∃ h0 : alt.exCount = 0,
        List.Forall₂ (Y v) a.2 (alt.inst0 h0)
  | .nom b nalts, .nom b' nalts' =>
      b = b' ∧ ∀ alt ∈ nalts, ∃ alt' ∈ nalts', alt.tag = alt'.tag ∧
        ∃ hm : alt.exCount = alt'.exCount, ∀ γs : Fin alt.exCount → A,
          List.Forall₂ (Y v) (alt.inst γs) (alt'.inst (hm ▸ γs))
  | _, _ => False

def MatchRg (X Y : Rel W A K B) (v : W) (h h' : Head A K B) : Prop :=
  (h'.hollow (dead v) ∧ h.layout = h'.layout) ∨ MatchSg X Y v h h'

theorem matchSg_imp_on {X₁ Y₁ X₂ Y₂ : Rel W A K B} {v : W} {h h' : Head A K B} (p : Share A K B → Prop)
    (h1 : ∀ x, h.Comp x → p x) (h2 : ∀ x, h'.Comp x → p x)
    (HX : ∀ u x y, p x → p y → X₁ u x y → X₂ u x y) (HY : ∀ x y, p x → p y → Y₁ v x y → Y₂ v x y)
    (HP : ∀ x y, p x → p y → PayCl X₁ v x y → PayCl X₂ v x y)
    (m : MatchSg X₁ Y₁ v h h') : MatchSg X₂ Y₂ v h h' := by
  cases h <;> cases h' <;> simp only [MatchSg] at m ⊢
  case tuple.tuple => exact forall₂_imp_mem m fun x hx y hy r => HY x y (h1 x hx) (h2 y hy) r
  case variant.variant =>
    exact ⟨m.1, fun a ha => (m.2 a ha).imp fun a' h => ⟨h.1, h.2.1,
      forall₂_imp_mem h.2.2 fun x hx y hy r => HY x y (h1 x ⟨a, ha, hx⟩) (h2 y ⟨a', h.1, hy⟩) r⟩⟩
  case ptr.ptr => exact ⟨m.1, m.2.1, m.2.2.imp_left (HY _ _ (h1 _ rfl) (h2 _ rfl))⟩
  case edit.edit =>
    exact ⟨m.1, HY _ _ (h1 _ (.inl rfl)) (h2 _ (.inl rfl)) m.2.1, m.2.2.1,
      HX _ _ _ (h2 _ (.inr (.inl rfl))) (h1 _ (.inr (.inl rfl))) m.2.2.2.1,
      HY _ _ (h1 _ (.inr (.inr rfl))) (h2 _ (.inr (.inr rfl))) m.2.2.2.2.1, m.2.2.2.2.2.1,
      fun u hu hd => HX _ _ _ (h1 _ (.inl rfl)) (h2 _ (.inl rfl)) (m.2.2.2.2.2.2.1 u hu hd),
      HP _ _ (h1 _ (.inr (.inr rfl))) (h2 _ (.inr (.inr rfl))) m.2.2.2.2.2.2.2⟩
  case ex.ex =>
    exact ⟨m.1, m.2.1, fun a ha => (m.2.2 a ha).imp fun a' h => ⟨h.1, h.2.1,
      forall₂_imp_mem h.2.2 fun x hx y hy r => HY x y (h1 x ⟨a, ha, hx⟩) (h2 y ⟨a', h.1, hy⟩) r⟩⟩
  case ex.nom =>
    exact ⟨m.1, fun a ha => (m.2 a ha).imp fun alt h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      h.2.2.2.2.imp fun γs g => ⟨g.1,
        forall₂_imp_mem g.2 fun x hx y hy r => HY x y (h1 x ⟨a, ha, hx⟩) (h2 y ⟨alt, h.1, γs, hy⟩) r⟩⟩⟩
  case variant.nom =>
    exact ⟨m.1, fun a ha => (m.2 a ha).imp fun alt h => ⟨h.1, h.2.1,
      h.2.2.imp fun h0 f =>
        forall₂_imp_mem f fun x hx y hy r => HY x y (h1 x ⟨a, ha, hx⟩) (h2 y ⟨alt, h.1, _, hy⟩) r⟩⟩
  case nom.nom =>
    exact ⟨m.1, fun alt ha => (m.2 alt ha).imp fun alt' h => ⟨h.1, h.2.1,
      h.2.2.imp fun hm f γs =>
        forall₂_imp_mem (f γs) fun x hx y hy r => HY x y (h1 x ⟨alt, ha, γs, hx⟩) (h2 y ⟨alt', h.1, hm ▸ γs, hy⟩) r⟩⟩
  all_goals exact m

theorem matchRg_imp_on {X₁ Y₁ X₂ Y₂ : Rel W A K B} {v : W} {h h' : Head A K B} (p : Share A K B → Prop)
    (h1 : ∀ x, h.Comp x → p x) (h2 : ∀ x, h'.Comp x → p x)
    (HX : ∀ u x y, p x → p y → X₁ u x y → X₂ u x y) (HY : ∀ x y, p x → p y → Y₁ v x y → Y₂ v x y)
    (HP : ∀ x y, p x → p y → PayCl X₁ v x y → PayCl X₂ v x y)
    (m : MatchRg X₁ Y₁ v h h') : MatchRg X₂ Y₂ v h h' :=
  m.imp_right (matchSg_imp_on p h1 h2 HX HY HP)

theorem matchRg_mono {X₁ Y₁ X₂ Y₂ : Rel W A K B} (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) {v : W} {h h' : Head A K B}
    (m : MatchRg X₁ Y₁ v h h') : MatchRg X₂ Y₂ v h h' :=
  matchRg_imp_on (fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial) (fun u x y _ _ r => hX u x y r)
    (fun x y _ _ r => hY v x y r) (fun _ _ _ _ r => r.mono hX) m

def StepFg (X Y : Rel W A K B) : Rel W A K B := fun w σ τ =>
  ∀ v, w ≤ v → MatchRg X Y v (σ.hdR (dead v)) (τ.hdR (dead v))

theorem stepFg_mono {X₁ Y₁ X₂ Y₂ : Rel W A K B} (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) : StepFg X₁ Y₁ ≤ StepFg X₂ Y₂ :=
  fun _ _ _ h v hv => matchRg_mono hX hY (h v hv)

def LeFg (X : Rel W A K B) : Rel W A K B := OrderHom.gfp ⟨StepFg X, fun _ _ h => stepFg_mono le_rfl h⟩

theorem leFg_iff {X : Rel W A K B} {w : W} {σ τ : Share A K B} : LeFg X w σ τ ↔ StepFg X (LeFg X) w σ τ :=
  Iff.of_eq (congrFun (congrFun (congrFun
    (OrderHom.map_gfp (⟨StepFg X, fun _ _ h => stepFg_mono le_rfl h⟩ : Rel W A K B →o Rel W A K B)).symm w) σ) τ)

theorem leFg_mono {X₁ X₂ : Rel W A K B} (hX : X₁ ≤ X₂) : LeFg X₁ ≤ LeFg X₂ :=
  OrderHom.le_gfp (⟨StepFg X₂, fun _ _ h => stepFg_mono le_rfl h⟩ : Rel W A K B →o Rel W A K B)
    (fun w σ τ h => stepFg_mono hX le_rfl w σ τ (leFg_iff.1 h))

def StepHYg (X Y : Rel W A K B) : Rel W A K B := fun w σ τ =>
  (∀ v, w ≤ v → (σ.hd (dead v)).Match X v (τ.hd (dead v)) ∧ MatchRg X Y v (σ.hdR (dead v)) (τ.hdR (dead v))) ∧
    PayCl X w σ τ

theorem stepHYg_mono {X₁ Y₁ X₂ Y₂ : Rel W A K B} (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) :
    StepHYg X₁ Y₁ ≤ StepHYg X₂ Y₂ :=
  fun _ _ _ h => ⟨fun v hv => ⟨Head.match_mono (fun v x y h => hX v x y h) (h.1 v hv).1,
    matchRg_mono hX hY (h.1 v hv).2⟩, h.2.mono hX⟩

def StepHg (X : Rel W A K B) : Rel W A K B := StepHYg X (LeFg X)

theorem StepHg.mono : Monotone (StepHg (W := W) (A := A) (K := K) (B := B)) :=
  fun _ _ h => stepHYg_mono h (leFg_mono h)

def LeHg : Rel W A K B := OrderHom.gfp ⟨StepHg, StepHg.mono⟩

theorem leHg_iff {w : W} {σ τ : Share A K B} : LeHg w σ τ ↔ StepHg LeHg w σ τ :=
  Iff.of_eq (congrFun (congrFun (congrFun
    (OrderHom.map_gfp (⟨StepHg, StepHg.mono⟩ : Rel W A K B →o Rel W A K B)).symm w) σ) τ)

/-! `LeHg ⊆ LeHf`. -/

theorem matchSg_iff {X Y : Rel W A K B} {v : W} {h h' : Head A K B} : MatchSg X Y v h h' ↔ h.MatchSf X Y v h' := by
  cases h <;> cases h' <;> simp only [MatchSg, Head.MatchSfQ]
  exact ⟨fun ⟨a, b, c, d, e, f, g, p⟩ => ⟨a, b, c, e, f, d, g, p⟩, fun ⟨a, b, c, e, f, d, g, p⟩ => ⟨a, b, c, d, e, f, g, p⟩⟩

theorem stepFg_iff {X Y : Rel W A K B} {w : W} {σ τ : Share A K B} : StepFg X Y w σ τ ↔ StepF X Y w σ τ :=
  forall_congr' fun _ => imp_congr_right fun _ => or_congr Iff.rfl matchSg_iff

theorem stepHYg_iff {X Y : Rel W A K B} {w : W} {σ τ : Share A K B} : StepHYg X Y w σ τ ↔ StepHY X Y w σ τ :=
  and_congr (forall_congr' fun _ => imp_congr_right fun _ => and_congr Iff.rfl (or_congr Iff.rfl matchSg_iff)) Iff.rfl

theorem t14_leFg_iff (X : Rel W A K B) {w : W} {σ τ : Share A K B} : LeFg X w σ τ ↔ LeF X w σ τ :=
  ⟨fun h => leF_coind (LeFg X) (fun _ _ _ g => stepFg_iff.1 (leFg_iff.1 g)) h,
   fun h => OrderHom.le_gfp (⟨StepFg X, fun _ _ g => stepFg_mono le_rfl g⟩ : Rel W A K B →o Rel W A K B)
    (a := LeF X) (fun _ _ _ g => stepFg_iff.2 (leF_iff.1 g)) w σ τ h⟩

theorem t14_leHg_iff {w : W} {σ τ : Share A K B} : LeHg w σ τ ↔ LeHf w σ τ := by
  refine ⟨fun h => (leHf_coind₂ (X := LeHg) (Y := LeFg LeHg)
      (fun _ _ _ g => stepHYg_iff.1 (leHg_iff.1 g))
      (fun _ _ _ g => stepFg_iff.1 (leFg_iff.1 g))).1 w σ τ h, fun h => ?_⟩
  exact OrderHom.le_gfp (⟨StepHg, StepHg.mono⟩ : Rel W A K B →o Rel W A K B) (a := LeHf)
    (fun _ _ _ g => stepHYg_mono le_rfl (fun _ _ _ f => (t14_leFg_iff LeHf).2 f) _ _ _
      (stepHYg_iff.2 (leHf_iff.1 g))) w σ τ h

theorem t14_leHg_eq : (LeHg : Rel W A K B) = LeHf :=
  funext fun _ => funext fun _ => funext fun _ => propext t14_leHg_iff

/-! The fuelled forms. -/

def qNg : ℕ → Bool → Rel W A K B
  | 0, _ => fun _ _ _ => False
  | n + 1, true => StepHYg (qNg n true) (qNg n false)
  | n + 1, false => StepFg (qNg n true) (qNg n false)

theorem payCl_congr_le {n : ℕ} {X Y : Rel W A K B} {w : W} {σ τ : Share A K B} (h : max σ.size τ.size ≤ n)
    (hσ : σ.NomFree) (hτ : τ.NomFree)
    (H : ∀ v x y, x.NomFree → y.NomFree → max x.size y.size ≤ n → (X v x y ↔ Y v x y)) :
    PayCl X w σ τ ↔ PayCl Y w σ τ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by
    have := σ.one_le_size; have : σ.size ≤ max σ.size τ.size := le_max_left _ _; omega⟩
  exact payCl_congr h hσ hτ fun v x y hx hy hs => H v x y hx hy (by omega)

theorem matchRg_congr {n : ℕ} {X₁ Y₁ X₂ Y₂ : Rel W A K B} {v : W} {σ τ : Share A K B}
    (h : max σ.size τ.size ≤ n + 1) (hσ : σ.NomFree) (hτ : τ.NomFree)
    (HX : ∀ v x y, x.NomFree → y.NomFree → max x.size y.size ≤ n → (X₁ v x y ↔ X₂ v x y))
    (HY : ∀ v x y, x.NomFree → y.NomFree → max x.size y.size ≤ n → (Y₁ v x y ↔ Y₂ v x y)) :
    MatchRg X₁ Y₁ v (σ.hdR (dead v)) (τ.hdR (dead v)) ↔ MatchRg X₂ Y₂ v (σ.hdR (dead v)) (τ.hdR (dead v)) := by
  have hσ' : σ.size ≤ n + 1 := (le_max_left _ _).trans h
  have hτ' : τ.size ≤ n + 1 := (le_max_right _ _).trans h
  let p : Share A K B → Prop := fun x => x.NomFree ∧ x.size ≤ n
  have h1 : ∀ x, (σ.hdR (dead v)).Comp x → p x := fun x hx => ⟨σ.comp_hdR _ hσ x hx, by
    have := Head.size_comp hx; have := σ.size_hdR (dead v) hσ; omega⟩
  have h2 : ∀ x, (τ.hdR (dead v)).Comp x → p x := fun x hx => ⟨τ.comp_hdR _ hτ x hx, by
    have := Head.size_comp hx; have := τ.size_hdR (dead v) hτ; omega⟩
  have HP : ∀ x y, p x → p y → (PayCl X₁ v x y ↔ PayCl X₂ v x y) := fun x y hx hy =>
    payCl_congr_le (max_le hx.2 hy.2) hx.1 hy.1 HX
  exact ⟨matchRg_imp_on p h1 h2 (fun u x y hx hy => (HX u x y hx.1 hy.1 (max_le hx.2 hy.2)).1)
      (fun x y hx hy => (HY v x y hx.1 hy.1 (max_le hx.2 hy.2)).1) (fun x y hx hy => (HP x y hx hy).1),
    matchRg_imp_on p h1 h2 (fun u x y hx hy => (HX u x y hx.1 hy.1 (max_le hx.2 hy.2)).2)
      (fun x y hx hy => (HY v x y hx.1 hy.1 (max_le hx.2 hy.2)).2) (fun x y hx hy => (HP x y hx hy).2)⟩

theorem qNg_iff {n : ℕ} {w : W} {σ τ : Share A K B} (h : max σ.size τ.size ≤ n) (hσ : σ.NomFree)
    (hτ : τ.NomFree) : (qNg n true w σ τ ↔ LeHg w σ τ) ∧ (qNg n false w σ τ ↔ LeFg LeHg w σ τ) := by
  induction n generalizing w σ τ with
  | zero => have := σ.one_le_size; have : σ.size ≤ max σ.size τ.size := le_max_left _ _; omega
  | succ n ih =>
    have HX : ∀ v x y, x.NomFree → y.NomFree → max x.size y.size ≤ n → (qNg n true v x y ↔ LeHg v x y) :=
      fun _ _ _ hx hy hs => (ih hs hx hy).1
    have HY : ∀ v x y, x.NomFree → y.NomFree → max x.size y.size ≤ n →
        (qNg n false v x y ↔ LeFg LeHg v x y) := fun _ _ _ hx hy hs => (ih hs hx hy).2
    constructor
    · rw [leHg_iff]
      refine and_congr (forall_congr' fun v => imp_congr_right fun _ => and_congr ?_ ?_) (payCl_congr h hσ hτ HX)
      · exact T12.match_congr h hσ hτ HX
      · exact matchRg_congr h hσ hτ HX HY
    · rw [leFg_iff]
      exact forall_congr' fun v => imp_congr_right fun _ => matchRg_congr h hσ hτ HX HY

end Defs

section Decidable
variable [Leaf K B] [LeafLe W K]
set_option linter.unusedSectionVars false
variable [DecidableEq B] [DecidableEq K] [∀ (v : W) (k k' : K), Decidable (LeafLe.le v k k')]
variable [Fintype W] [DecidableLE W]

noncomputable instance decPayCl (X : Rel W A K B) [∀ w σ τ, Decidable (X w σ τ)] (v : W) (σ τ : Share A K B) :
    Decidable (PayCl X v σ τ) :=
  if h : σ.NomFree ∧ τ.NomFree then decidable_of_iff _ (payCl_iff_paysAt h.1 h.2).symm else Classical.dec _

noncomputable instance decMatchRg (X Y : Rel W A K B) [∀ w σ τ, Decidable (X w σ τ)] [∀ w σ τ, Decidable (Y w σ τ)]
    (v : W) (h h' : Head A K B) : Decidable (MatchRg X Y v h h') :=
  Classical.dec _

noncomputable instance decQNg : ∀ n b w σ τ, Decidable (qNg (W := W) (A := A) (K := K) (B := B) n b w σ τ)
  | 0, _, _, _, _ => instDecidableFalse
  | n + 1, true, w, σ, τ =>
    have := decQNg n
    if h : σ.NomFree ∧ τ.NomFree then
      decidable_of_iff ((∀ v, w ≤ v → (σ.hd (dead v)).Match (qNg n true) v (τ.hd (dead v)) ∧
          MatchRg (qNg n true) (qNg n false) v (σ.hdR (dead v)) (τ.hdR (dead v))) ∧
          ∀ v, w ≤ v → PaysAt (qNg n true) v σ τ)
        (and_congr Iff.rfl (payCl_iff_paysAt h.1 h.2).symm)
    else Classical.dec _
  | n + 1, false, w, σ, τ =>
    have := decQNg n
    decidable_of_iff (∀ v, w ≤ v → MatchRg (qNg n true) (qNg n false) v (σ.hdR (dead v)) (τ.hdR (dead v))) Iff.rfl

noncomputable instance decLeHg (w : W) (σ τ : Share A K B) : Decidable (LeHg w σ τ) :=
  if h : σ.NomFree ∧ τ.NomFree then decidable_of_iff _ (qNg_iff le_rfl h.1 h.2).1 else Classical.dec _

end Decidable

end BorrowCheck.BL.PayTests.Prom.T14

/-! T13's facts restated at the tree's order, decided at `LeHg`. -/

