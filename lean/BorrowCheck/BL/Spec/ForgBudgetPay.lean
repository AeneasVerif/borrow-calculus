module

public import BorrowCheck.BL.Spec.ForgBudget
public import BorrowCheck.BL.Spec.PayGuard

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! Positional dues with a budget. `PaysN`: each due of the left at budget `n` pays itself or is paid by the right's
    due at its position and kind at the same budget. Positional implies chained (`PaysN.simN`). -/

namespace BorrowCheck.BL

variable {A : Type} {K B : Type*} [Leaf K B]

/-- The dues of a share with position, kind and budget: `DueP` with `DueN`'s budget (one more at `variant` and at
    `nom`). -/
inductive Share.DuePN (d : A → Bool) : Nat → Share A K B → List PStep × DKind × (Share A K B × Share A K B) → Prop
  | tuple {n : Nat} {σs : List (Share A K B)} {i : Nat} {σ π k o} : σs[i]? = some σ → DuePN d n σ (π, k, o) →
      DuePN d n (.tuple σs) (.tup i :: π, k, o)
  | variant {n : Nat} {b : B} {alts : List (Nat × List (Share A K B))} {m : Nat} {σs : List (Share A K B)} {j : Nat}
      {σ π k o} : (m, σs) ∈ alts → σs[j]? = some σ → DuePN d n σ (π, k, o) →
      DuePN d (n + 1) (.variant b alts) (.alt m j :: π, k, o)
  | ptr {n : Nat} {b : B} {σ π k o} : DuePN d n σ (π, k, o) → DuePN d n (.ptr b σ) (.ptr :: π, k, o)
  | pin {n : Nat} {y : Nat} {σ x} : DuePN d n σ x → DuePN d n (.pin y σ) x
  | cont {n : Nat} {acc : Access A K B} {a : A} {σ x} : DuePN d n σ x → DuePN d n (.life acc a σ) x
  | here {n : Nat} {C P : Share A K B} {a : A} {σ} : d a → DuePN d n (.life (.edit C P) a σ) ([], .here, (C, P))
  | hereTop {n : Nat} {C P : Share A K B} {a : A} {σ} : d a → σ.isNone = false →
      DuePN d n (.life (.edit C P) a σ) ([], .top, (C, .none C.layout))
  | content {n : Nat} {C P : Share A K B} {a : A} {σ π k o} : DuePN d n C (π, k, o) →
      DuePN d n (.life (.edit C P) a σ) (.content :: π, k, o)
  | ex {n : Nat} {as : List A} {σ π k o} : DuePN d n σ (π, k, o) →
      DuePN d n (.ex as σ) (.ex (as.all fun a => !d a) :: π, k, o)
  | nom0 {n : Nat} {b : B} {kc : K} {as : List A} {ts : List (Share A K B)} {alt : NomAlt A K B}
      {j : Nat} {σ π k o} :
      alt ∈ Leaf.unfoldEx b kc as ts → (h0 : alt.exCount = 0) → (alt.inst0 h0)[j]? = some σ →
      DuePN d n σ (π, k, o) → DuePN d (n + 1) (.nom b kc as ts) (.alt alt.tag j :: π, k, o)
  | nomEx {n : Nat} {b : B} {kc : K} {as : List A} {ts : List (Share A K B)} {alt : NomAlt A K B}
      {γs : Fin alt.exCount → A} {j : Nat} {σ π k o} :
      alt ∈ Leaf.unfoldEx b kc as ts → 0 < alt.exCount → (alt.inst γs)[j]? = some σ →
      DuePN d n σ (π, k, o) →
      DuePN d (n + 1) (.nom b kc as ts) (.ex ((List.ofFn γs).all fun a => !d a) :: .alt alt.tag j :: π, k, o)

def Share.duesPN (d : A → Bool) (n : Nat) (σ : Share A K B) :
    Set (List PStep × DKind × (Share A K B × Share A K B)) :=
  {x | σ.DuePN d n x}

namespace Share.DuePN
variable {d : A → Bool} {n m : Nat} {σ : Share A K B} {x : List PStep × DKind × (Share A K B × Share A K B)}

theorem mono (h : σ.DuePN d n x) (hnm : n ≤ m) : σ.DuePN d m x := by
  induction h generalizing m with
  | tuple hi _ ih => exact .tuple hi (ih hnm)
  | variant ha hj _ ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact .variant ha hj (ih (by omega))
  | ptr _ ih => exact .ptr (ih hnm)
  | pin _ ih => exact .pin (ih hnm)
  | cont _ ih => exact .cont (ih hnm)
  | here hd => exact .here hd
  | hereTop hd hn => exact .hereTop hd hn
  | content _ ih => exact .content (ih hnm)
  | ex _ ih => exact .ex (ih hnm)
  | nom0 ha h0 hj _ ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact .nom0 ha h0 hj (ih (by omega))
  | nomEx ha hpos hj _ ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact .nomEx ha hpos hj (ih (by omega))

theorem toDueP (h : σ.DuePN d n x) : σ.DueP d x := by
  induction h with
  | tuple hi _ ih => exact .tuple hi ih
  | variant ha hj _ ih => exact .variant ha hj ih
  | ptr _ ih => exact .ptr ih
  | pin _ ih => exact .pin ih
  | cont _ ih => exact .cont ih
  | here hd => exact .here hd
  | hereTop hd hn => exact .hereTop hd hn
  | content _ ih => exact .content ih
  | ex _ ih => exact .ex ih
  | nom0 ha h0 hj _ ih => exact .nom0 ha h0 hj ih
  | nomEx ha hpos hj _ ih => exact .nomEx ha hpos hj ih

theorem toDueN (h : σ.DuePN d n x) : σ.DueN d n x.2.2 := by
  induction h with
  | tuple hi _ ih => exact .tuple (List.mem_of_getElem? hi) ih
  | variant ha hj _ ih => exact .variant ha (List.mem_of_getElem? hj) ih
  | ptr _ ih => exact .ptr ih
  | pin _ ih => exact .pin ih
  | cont _ ih => exact .cont ih
  | here hd => exact .here hd
  | hereTop hd hn => exact .hereTop hd hn
  | content _ ih => exact .content ih
  | ex _ ih => exact .ex ih
  | nom0 ha h0 hj _ ih =>
    exact .nom ha (γs := fun i => (h0 ▸ i).elim0) (by rw [NomAlt.inst_zero h0]; exact List.mem_of_getElem? hj) ih
  | nomEx ha _ hj _ ih => exact .nom ha (List.mem_of_getElem? hj) ih

theorem dueGN (h : σ.DuePN d n x) : σ.DueGN d n (guardOf x.1, x.2.2) := by
  induction h with
  | tuple hi _ ih => exact .tuple hi ih
  | variant ha hj _ ih => exact .variant ha hj ih
  | ptr _ ih => exact .ptr ih
  | pin _ ih => exact .pin ih
  | cont _ ih => exact .cont ih
  | here hd => exact .here hd
  | hereTop hd hn => exact .hereTop hd hn
  | content _ ih => exact .content ih
  | ex _ ih => exact .ex ih
  | nom0 ha h0 hj _ ih =>
    exact .nom ha (γs := fun i => (h0 ▸ i).elim0) (by rwa [NomAlt.inst_zero h0]) ih
  | nomEx ha _ hj _ ih => exact .nom ha hj ih

end Share.DuePN

theorem Share.DueGN.exists_duePN {d : A → Bool} {n : Nat} {σ : Share A K B} {g : Guard}
    {o : Share A K B × Share A K B} (h : σ.DueGN d n (g, o)) : ∃ π k, guardOf π = g ∧ σ.DuePN d n (π, k, o) := by
  generalize e : (g, o) = x at h
  induction h generalizing g o with
  | tuple hi _ ih => cases e; obtain ⟨π, k, rfl, h⟩ := ih rfl; exact ⟨_, k, rfl, .tuple hi h⟩
  | variant ha hj _ ih => cases e; obtain ⟨π, k, rfl, h⟩ := ih rfl; exact ⟨_, k, rfl, .variant ha hj h⟩
  | ex _ ih => subst e; obtain ⟨π, k, e, h⟩ := ih rfl; exact ⟨.ex _ :: π, k, e, .ex h⟩
  | @nom _ _ _ _ _ alt γs _ _ _ _ ha hj _ ih =>
    cases e
    obtain ⟨π, k, rfl, h⟩ := ih rfl
    rcases Nat.eq_zero_or_pos alt.exCount with h0 | hpos
    · rw [NomAlt.inst_zero h0] at hj
      exact ⟨_, k, rfl, .nom0 ha h0 hj h⟩
    · exact ⟨_, k, rfl, .nomEx ha hpos hj h⟩
  | ptr _ ih => subst e; obtain ⟨π, k, e, h⟩ := ih rfl; exact ⟨.ptr :: π, k, e, .ptr h⟩
  | pin _ ih => subst e; obtain ⟨π, k, e, h⟩ := ih rfl; exact ⟨π, k, e, .pin h⟩
  | cont _ ih => subst e; obtain ⟨π, k, e, h⟩ := ih rfl; exact ⟨π, k, e, .cont h⟩
  | here h => cases e; exact ⟨[], .here, rfl, .here h⟩
  | hereTop h hn => cases e; exact ⟨[], .top, rfl, .hereTop h hn⟩
  | content _ ih => cases e; obtain ⟨π, k, rfl, h⟩ := ih rfl; exact ⟨_, k, rfl, .content h⟩

theorem Share.DueN.exists_duePN {d : A → Bool} {n : Nat} {σ : Share A K B} {o : Share A K B × Share A K B}
    (h : σ.DueN d n o) : ∃ π k, σ.DuePN d n (π, k, o) :=
  let ⟨_, h⟩ := h.exists_dueGN
  let ⟨π, k, _, h⟩ := h.exists_duePN
  ⟨π, k, h⟩

theorem Share.DueP.exists_duePN {d : A → Bool} {σ : Share A K B}
    {x : List PStep × DKind × (Share A K B × Share A K B)} (h : σ.DueP d x) : ∃ n, σ.DuePN d n x := by
  induction h with
  | tuple hi _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n, .tuple hi h⟩
  | variant ha hj _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n + 1, .variant ha hj h⟩
  | ptr _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n, .ptr h⟩
  | pin _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n, .pin h⟩
  | cont _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n, .cont h⟩
  | here hd => exact ⟨0, .here hd⟩
  | hereTop hd hn => exact ⟨0, .hereTop hd hn⟩
  | content _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n, .content h⟩
  | ex _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n, .ex h⟩
  | nom0 ha h0 hj _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n + 1, .nom0 ha h0 hj h⟩
  | nomEx ha hpos hj _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n + 1, .nomEx ha hpos hj h⟩

/-- Each due of `x` at budget `n` pays itself in `R` or is paid by the due of `y` at its position and kind, at the
    same budget. -/
def PaysN (R : Share A K B → Share A K B → Prop) (d : A → Bool) (n : Nat) (x y : Share A K B) : Prop :=
  ∀ π k C P, (π, k, (C, P)) ∈ x.duesPN d n → R C P ∨ ∃ C' P', (π, k, (C', P')) ∈ y.duesPN d n ∧ R C C' ∧ R P' P

section Pays
variable {R R' : Share A K B → Share A K B → Prop} {d : A → Bool} {n : Nat} {x y z : Share A K B}

theorem PaysN.refl (hR : ∀ x, R x x) : PaysN R d n x x := fun _ _ C P h => .inr ⟨C, P, h, hR C, hR P⟩

theorem PaysN.trans (hR : ∀ x y z, R x y → R y z → R x z) (h₁ : PaysN R d n x y) (h₂ : PaysN R d n y z) :
    PaysN R d n x z := by
  intro π k C P hm
  rcases h₁ π k C P hm with hCP | ⟨C', P', hm', hCC, hPP⟩
  · exact .inl hCP
  rcases h₂ π k C' P' hm' with h' | ⟨C'', P'', hm'', h1, h2⟩
  · exact .inl (hR _ _ _ (hR _ _ _ hCC h') hPP)
  · exact .inr ⟨C'', P'', hm'', hR _ _ _ hCC h1, hR _ _ _ h2 hPP⟩

theorem PaysN.mono_rel (hRR : ∀ x y, R x y → R' x y) (h : PaysN R d n x y) : PaysN R' d n x y :=
  fun π k C P hm => (h π k C P hm).imp (hRR _ _) fun ⟨C', P', hm', h1, h2⟩ => ⟨C', P', hm', hRR _ _ h1, hRR _ _ h2⟩

/-- **Positional implies chained**: a position names its guard. -/
theorem PaysN.simN (h : PaysN R d n x y) : SimN R d n x y := by
  rintro ⟨g, C, P⟩ hx
  obtain ⟨π, k, rfl, hm⟩ := Share.DueGN.exists_duePN hx
  rcases h π k C P hm with h | ⟨C', P', hm', h1, h2⟩
  · exact .base h
  · exact .step h1 ⟨_, List.Subset.refl _, Share.DuePN.dueGN hm'⟩ (.base h2)

theorem PayN.of_paysN (hR : ∀ x y z, R x y → R y z → R x z) (h : PaysN R d n x y) (hp : PayN R d n y) :
    PayN R d n x := fun ⟨C, P⟩ ho => by
  obtain ⟨π, k, hm⟩ := Share.DueN.exists_duePN ho
  rcases h π k C P hm with h | ⟨C', P', hm', h1, h2⟩
  · exact h
  · exact hR _ _ _ (hR _ _ _ h1 (hp _ (Share.DuePN.toDueN hm'))) h2

end Pays

section Congr
variable {R : Share A K B → Share A K B → Prop} {d : A → Bool} {n : Nat}
  {σ σ' τ C C' P P' : Share A K B} {σs τs : List (Share A K B)} {a a' : A} {t t' : B}

theorem paysN_of_payN (h : PayN R d n σ) : PaysN R d n σ τ :=
  fun _ _ _ _ hm => .inl (h _ (Share.DuePN.toDueN hm))

theorem paysN_tuple (h : List.Forall₂ (PaysN R d n) σs τs) : PaysN R d n (.tuple σs) (.tuple τs) := by
  intro π k C₀ P₀ ho
  cases ho with
  | tuple hi hd =>
    obtain ⟨τ, hτ, g⟩ := forall₂_getElem? h hi
    exact (g _ _ _ _ hd).imp id fun ⟨C₁, P₁, hm, h1, h2⟩ => ⟨C₁, P₁, .tuple hτ hm, h1, h2⟩

theorem paysN_variant {alts alts' : List (Nat × List (Share A K B))}
    (h : ∀ x ∈ alts, ∃ x' ∈ alts', x.1 = x'.1 ∧ List.Forall₂ (fun σ τ => ∀ k, k < n → PaysN R d k σ τ) x.2 x'.2) :
    PaysN R d n (.variant t alts) (.variant t' alts') := by
  intro π k C₀ P₀ ho
  cases ho with
  | @variant l _ _ m σs j σ _ _ _ hx hj hd =>
    obtain ⟨⟨m', τs'⟩, hx', e, hf⟩ := h _ hx
    simp only at e; subst e
    obtain ⟨τ, hτ, g⟩ := forall₂_getElem? hf hj
    exact (g l (by omega) _ _ _ _ hd).imp id fun ⟨C₁, P₁, hm, h1, h2⟩ => ⟨C₁, P₁, .variant hx' hτ hm, h1, h2⟩

/-- **Fold**: one nominal crossing on each side (works even on mixed enums at `exCount = 0`). -/
theorem paysN_variant_nom {kc : K} {t b : B} {alts : List (Nat × List (Share A K B))} {as : List A}
    {τs : List (Share A K B)}
    (h : ∀ a ∈ alts, ∃ alt ∈ Leaf.unfoldEx b kc as τs, ∃ h0 : alt.exCount = 0,
      a.1 = alt.tag ∧ List.Forall₂ (fun σ τ => ∀ k, k < n → PaysN R d k σ τ) a.2 (alt.inst0 h0)) :
    PaysN R d n (.variant t alts) (.nom b kc as τs) := by
  intro π k C₀ P₀ ho
  cases ho with
  | @variant l _ _ m σs j σ _ _ _ hx hj hd =>
    obtain ⟨alt, halt, h0, e, hf⟩ := h _ hx
    simp only at e; subst e
    obtain ⟨τ, hτ, g⟩ := forall₂_getElem? hf hj
    exact (g l (by omega) _ _ _ _ hd).imp id fun ⟨C₁, P₁, hm, h1, h2⟩ => ⟨C₁, P₁, .nom0 halt h0 hτ hm, h1, h2⟩

/-- **Unfold**: the reverse crossing (requires all constructors to have zero existential lifetimes). -/
theorem paysN_nom_variant {kc : K} {t b : B} {alts : List (Nat × List (Share A K B))} {as : List A}
    {σs : List (Share A K B)}
    (hz : NomAlt.allZero (Leaf.unfoldEx b kc as σs) = true)
    (h : ∀ a ∈ Leaf.unfold b kc as σs, ∃ a' ∈ alts,
      a.1 = a'.1 ∧ List.Forall₂ (fun σ τ => ∀ k, k < n → PaysN R d k σ τ) a.2 a'.2) :
    PaysN R d n (.nom b kc as σs) (.variant t alts) := by
  intro π k C₀ P₀ ho
  cases ho with
  | @nom0 l _ _ _ _ alt j σ _ _ _ hx h0 hj hd =>
    obtain ⟨⟨m', τs'⟩, hx', e, hf⟩ := h _ (NomAlt.mem_toPlain_iff.2 ⟨alt, hx, h0, rfl⟩)
    simp only at e; subst e
    obtain ⟨τ, hτ, g⟩ := forall₂_getElem? hf hj
    exact (g l (by omega) _ _ _ _ hd).imp id fun ⟨C₁, P₁, hm, h1, h2⟩ => ⟨C₁, P₁, .variant hx' hτ hm, h1, h2⟩
  | nomEx hx hpos => exact absurd (NomAlt.allZero_iff.1 hz _ hx) (Nat.ne_of_gt hpos)

theorem paysN_ptr (h : PaysN R d n σ τ) : PaysN R d n (.ptr t σ) (.ptr t' τ) := by
  intro π k C₀ P₀ ho
  cases ho with
  | ptr hd => exact (h _ _ _ _ hd).imp id fun ⟨C₁, P₁, hm, h1, h2⟩ => ⟨C₁, P₁, .ptr hm, h1, h2⟩

theorem paysN_cont_left {acc : Access A K B} (hacc : ∀ C P, acc ≠ .edit C P) (h : PaysN R d n σ τ) :
    PaysN R d n (.life acc a σ) τ := by
  intro π k C₀ P₀ ho
  cases ho with
  | cont hd => exact h _ _ _ _ hd
  | here => exact absurd rfl (hacc _ _)
  | hereTop => exact absurd rfl (hacc _ _)
  | content => exact absurd rfl (hacc _ _)

theorem paysN_cont_right {acc : Access A K B} (h : PaysN R d n σ τ) : PaysN R d n σ (.life acc a τ) :=
  fun π k C P hm => (h π k C P hm).imp id fun ⟨C₁, P₁, hm, h1, h2⟩ => ⟨C₁, P₁, .cont hm, h1, h2⟩

theorem paysN_loan {acc : Access A K B} (hacc : ∀ C P, acc ≠ .edit C P) (h : PaysN R d n σ τ) :
    PaysN R d n (.life acc a σ) (.life acc a' τ) :=
  paysN_cont_left hacc (paysN_cont_right h)

/-- A borrow cell: the due by its content and promise edges at the head, the content at `content`, the continuation
    at its own positions. -/
theorem paysN_edit (hC : PaysN R d n C C') (hCo : d a = true → R C C') (hPo : d a = true → R P' P)
    (hσ : PaysN R d n σ σ') (hab : d a = true → d a' = true) (hn : σ'.isNone = true → σ.isNone = true)
    (hT : d a = true → σ.isNone = false → R (.none C'.layout) (.none C.layout)) :
    PaysN R d n (.life (.edit C P) a σ) (.life (.edit C' P') a' σ') := by
  intro π k C₀ P₀ ho
  cases ho with
  | here hd => exact .inr ⟨_, _, .here (hab hd), hCo hd, hPo hd⟩
  | hereTop hd hnσ =>
    have hn' : σ'.isNone = false := by
      cases e : σ'.isNone
      · rfl
      · rw [hn e] at hnσ; cases hnσ
    exact .inr ⟨_, _, .hereTop (hab hd) hn', hCo hd, hT hd hnσ⟩
  | content hd => exact (hC _ _ _ _ hd).imp id fun ⟨C₁, P₁, hm, h1, h2⟩ => ⟨C₁, P₁, .content hm, h1, h2⟩
  | cont hd => exact (hσ _ _ _ _ hd).imp id fun ⟨C₁, P₁, hm, h1, h2⟩ => ⟨C₁, P₁, .cont hm, h1, h2⟩

/-- A borrow cell whose due and whose content's dues pay themselves stands for its continuation. -/
theorem paysN_edit_dead (hCP : R C P) (hCT : R C (.none C.layout)) (hC : PayN R d n C) (hσ : PaysN R d n σ τ) :
    PaysN R d n (.life (.edit C P) a σ) τ := by
  intro π k C₀ P₀ ho
  cases ho with
  | here _ => exact .inl hCP
  | hereTop _ _ => exact .inl hCT
  | content hd => exact .inl (hC _ (Share.DuePN.toDueN hd))
  | cont hd => exact hσ _ _ _ _ hd

end Congr

/-- The number of alternatives a position passes: the least budget of a due at it. -/
def PStep.alts : List PStep → Nat
  | [] => 0
  | .alt _ _ :: π => PStep.alts π + 1
  | .tup _ :: π => PStep.alts π
  | .ptr :: π => PStep.alts π
  | .content :: π => PStep.alts π
  | .ex _ :: π => PStep.alts π

theorem Share.DueP.duePN_alts {d : A → Bool} {σ : Share A K B} {π : List PStep} {k : DKind}
    {o : Share A K B × Share A K B} (h : σ.DueP d (π, k, o)) : σ.DuePN d (PStep.alts π) (π, k, o) := by
  generalize e : (π, k, o) = x at h
  induction h generalizing π k o with
  | tuple hi _ ih => cases e; have := ih rfl; exact .tuple hi this
  | variant ha hj _ ih => cases e; exact .variant ha hj (ih rfl)
  | ex _ ih => cases e; have := ih rfl; exact .ex this
  | nom0 ha h0 hj _ ih => cases e; exact .nom0 ha h0 hj (ih rfl)
  | nomEx ha hpos hj _ ih => cases e; exact .nomEx ha hpos hj (ih rfl)
  | ptr _ ih => cases e; have := ih rfl; exact .ptr this
  | pin _ ih => subst e; exact .pin (ih rfl)
  | cont _ ih => subst e; exact .cont (ih rfl)
  | here h => cases e; exact .here h
  | hereTop h hn => cases e; exact .hereTop h hn
  | content _ ih => cases e; have := ih rfl; exact .content this

theorem Share.DuePN.alts_le {d : A → Bool} {n : Nat} {σ : Share A K B} {π : List PStep} {k : DKind}
    {o : Share A K B × Share A K B} (h : σ.DuePN d n (π, k, o)) : PStep.alts π ≤ n := by
  generalize e : (π, k, o) = x at h
  induction h generalizing π k o with
  | tuple _ _ ih => cases e; have := ih rfl; exact this
  | variant _ _ _ ih => cases e; have := ih rfl; simp only [PStep.alts]; omega
  | ex _ ih => cases e; have := ih rfl; exact this
  | nom0 _ _ _ _ ih => cases e; have := ih rfl; simp only [PStep.alts]; omega
  | nomEx _ _ _ _ ih => cases e; have := ih rfl; simp only [PStep.alts]; omega
  | ptr _ ih => cases e; have := ih rfl; exact this
  | pin _ ih => subst e; exact ih rfl
  | cont _ ih => subst e; exact ih rfl
  | here => cases e; exact Nat.zero_le _
  | hereTop => cases e; exact Nat.zero_le _
  | content _ ih => cases e; have := ih rfl; exact this

section PayCl
variable {W : Type*} [Worlds W A] {X : Rel W A K B} {w v : W} {σ τ : Share A K B}

open Worlds (dead)

/-- The positional clause pays at every budget. -/
theorem PayCl.paysN (h : PayCl X w σ τ) (hv : w ≤ v) (n : Nat) : PaysN (X v) (dead v) n σ τ :=
  fun π k C P hm => (h v hv π k C P (Share.DuePN.toDueP hm)).imp id fun ⟨C', P', hm', h1, h2⟩ =>
    ⟨C', P', (Share.DueP.duePN_alts hm').mono (Share.DuePN.alts_le hm), h1, h2⟩

theorem PayCl.of_paysN (h : ∀ v, w ≤ v → ∀ n, PaysN (X v) (dead v) n σ τ) : PayCl X w σ τ := by
  intro v hv π k C P hm
  obtain ⟨n, hn⟩ := Share.DueP.exists_duePN hm
  exact (h v hv n π k C P hn).imp id fun ⟨C', P', hm', h1, h2⟩ => ⟨C', P', Share.DuePN.toDueP hm', h1, h2⟩

end PayCl

end BorrowCheck.BL

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share

variable [Adts] {A : Type} {ι : Interp A} {D : DeclCtx} [AdtsDecls D] (hD : D.WellFormed)
  {R : Share A BCLeaf Shape → Share A BCLeaf Shape → Prop} {d : A → Bool}
include hD

/-- **Bounded fold** (`Subtype-ConsAdt`), positional. -/
theorem paysN_consAdt {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {n k : Nat}
    {αs' : List (Option Lifetime)} {τs τs' υs : List Ty} (hτd : τs'.length = T_d.typeVars.length)
    (hk : k < T_d.constructors.length) (hex0 : T_d.ctorExists k = [])
    (hlenυ : υs.length = (T_d.ctor k).fields.length)
    (h : ∀ i (hi : i < υs.length), ∀ m, m < n → PaysN R d m (shareIn ι υs[i])
      (shareIn ι (Ty.subst (T_d.substParams αs' τs') (T_d.ctor k).fields[i]))) :
    PaysN R d n (shareIn ι (.cons T k τs υs)) (shareIn ι (.adt T (αs'.map LftVar.ofOpt) τs')) := by
  rw [shareIn_cons, shareIn_adt', Share.con]
  refine paysN_variant_nom fun a ha => ?_
  rw [List.mem_singleton] at ha; subst ha
  obtain ⟨alt, h0, halt, htag, hinst⟩ := unfoldEx_shareIn_adt_inst0 hD hd hk hτd hex0
  refine ⟨alt, halt, h0, htag.symm, ?_⟩
  rw [hinst]
  exact forall₂_fields (g := fun υ => shareIn ι (υ.subst (T_d.substParams αs' τs'))) hlenυ fun i hi m hm => h i hi m hm

/-- **Bounded fold** (`Subtype-VariantsAdt`), positional. -/
theorem paysN_variantsAdt {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {n : Nat}
    {αs' : List (Option Lifetime)} {τs τs' : List Ty} {V : List (Option (List Ty))}
    (hτd : τs'.length = T_d.typeVars.length) (hVlen : V.length = T_d.constructors.length)
    (hex0 : ∀ m υs, Variants.lookup V m = some υs → T_d.ctorExists m = [])
    (hlenυ : ∀ m υs, Variants.lookup V m = some υs → υs.length = (T_d.ctor m).fields.length)
    (h : ∀ m υs, Variants.lookup V m = some υs → ∀ i (hi : i < υs.length) (hi' : i < (T_d.ctor m).fields.length),
      ∀ k, k < n → PaysN R d k (shareIn ι υs[i])
        (shareIn ι (Ty.subst (T_d.substParams αs' τs') (T_d.ctor m).fields[i]))) :
    PaysN R d n (shareIn ι (.variants T τs V)) (shareIn ι (.adt T (αs'.map LftVar.ofOpt) τs')) := by
  rw [shareIn_variants, shareIn_adt']
  refine paysN_variant_nom fun a ha => ?_
  obtain ⟨υs, hlu, heq⟩ := mem_shareVariants_iff.mp ha
  change a.2 = υs.map (shareIn ι) at heq
  have hmlt : a.1 < T_d.constructors.length := hVlen ▸ Variants.lt_length_of_lookup hlu
  obtain ⟨alt, h0, halt, htag, hinst⟩ := unfoldEx_shareIn_adt_inst0 hD hd hmlt hτd (hex0 a.1 υs hlu)
  refine ⟨alt, halt, h0, htag.symm, ?_⟩
  rw [heq, hinst]
  exact forall₂_fields (g := fun υ => shareIn ι (υ.subst (T_d.substParams αs' τs')))
    (hlenυ a.1 υs hlu) fun i hi k hk => h a.1 υs hlu i hi ((hlenυ a.1 υs hlu) ▸ hi) k hk

/-- **Bounded unfold** (`Subtype-AdtStruct`), positional. -/
theorem paysN_adtStruct {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {n : Nat}
    {αs : List (Option Lifetime)} {τs τs' υs : List Ty} (hτd : τs.length = T_d.typeVars.length)
    (h1 : T_d.constructors.length = 1) (hex0 : T_d.ctorExists 0 = []) (hlenυ : υs.length = (T_d.ctor 0).fields.length)
    (h : ∀ i (hi : i < υs.length), ∀ m, m < n →
      PaysN R d m (shareIn ι (Ty.subst (T_d.substParams αs τs) (T_d.ctor 0).fields[i])) (shareIn ι υs[i])) :
    PaysN R d n (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)) (shareIn ι (.cons T 0 τs' υs)) := by
  have hz := allZero_of_struct h1 hex0
  rw [shareIn_cons, shareIn_adt', Share.con]
  refine paysN_nom_variant (by rw [unfoldEx_shareIn_adt hd, declAltsEx_allZero_iff]; exact hz) fun a ha => ?_
  rw [unfold_shareIn_adt_inst hD hd hτd hz, instAlts_struct h1, List.mem_singleton] at ha; subst ha
  exact ⟨_, List.mem_singleton_self _, rfl, forall₂_fields' (g := fun υ => shareIn ι (υ.subst (T_d.substParams αs τs)))
    hlenυ fun i hi m hm => h i hi m hm⟩

end BorrowCheck.BL.Sound

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable {A W : Type} [Worlds W A] [Adts]

section PaysZ
variable {D : DeclCtx} [AdtsDecls D] (hD : D.WellFormed) {Z bs : Rel W A BCLeaf Shape}
  (hZ : ∀ w v x y, w ≤ v → Cg D bs w x y → Z v x y) (hZr : ∀ v x, Z v x x)
  (hlay : ∀ w x y, bs w x y → x.layout = y.layout)
include hD hZ hZr hlay

/-- **The positional dues of `Cg` at a budget**: each due of the left share at budget `n ≤ N` pays itself or is paid
    by the right share's due at its position at the same budget, in any relation `Z` containing `Cg` at later worlds,
    as soon as the leaves do so at every budget up to `N`. -/
theorem Cg.paysZN {N : Nat}
    (hbS : ∀ w x y, bs w x y → ∀ v, w ≤ v → ∀ k, k ≤ N → PaysN (Z v) (dead v) k x y)
    {w v : W} (hv : w ≤ v) {n : Nat} {x : Sh A} {π : List PStep} {k : DKind} {C P : Sh A}
    (ho : x.DuePN (dead v) n (π, k, (C, P))) (hn : n ≤ N) : ∀ {y : Sh A}, Cg D bs w x y →
      Z v C P ∨ ∃ C' P', (π, k, (C', P')) ∈ y.duesPN (dead v) n ∧ Z v C C' ∧ Z v P' P := by
  have rf : ∀ z : Sh A, Z v z z := fun z => hZr v z
  have hE : ∀ {n : Nat} {x : Sh A} {π k C P}, x.DuePN (dead v) n (π, k, (C, P)) →
      Z v C P ∨ ∃ C' P', (π, k, (C', P')) ∈ x.duesPN (dead v) n ∧ Z v C C' ∧ Z v P' P :=
    fun ho => .inr ⟨_, _, ho, rf _, rf _⟩
  have lift : ∀ {n n' : Nat} {y y' : Sh A} {s : List PStep} {π k} {C P : Sh A},
      (∀ {π' k' C' P'}, y.DuePN (dead v) n (π', k', (C', P')) → y'.DuePN (dead v) n' (s ++ π', k', (C', P'))) →
      (Z v C P ∨ ∃ C' P', (π, k, (C', P')) ∈ y.duesPN (dead v) n ∧ Z v C C' ∧ Z v P' P) →
      Z v C P ∨ ∃ C' P', (s ++ π, k, (C', P')) ∈ y'.duesPN (dead v) n' ∧ Z v C C' ∧ Z v P' P :=
    fun f r => r.imp id fun ⟨C', P', hm, h1, h2⟩ => ⟨C', P', f hm, h1, h2⟩
  generalize e : (π, k, (C, P)) = o at ho
  induction ho generalizing π k C P with
  | tuple hi hd ih =>
    cases e
    intro y h
    cases h with
    | base g => exact hbS _ _ _ g v hv _ hn _ _ _ _ (.tuple hi hd)
    | eq => exact hE (.tuple hi hd)
    | tuple hlen hc =>
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hi
      exact lift (s := [_]) (fun hm => .tuple (List.getElem?_eq_getElem (hlen ▸ hlt)) hm)
        (ih hn rfl (hc _ hlt (hlen ▸ hlt)))
  | variant ha hj hd ih =>
    cases e
    intro y h
    cases h with
    | base g => exact hbS _ _ _ g v hv _ hn _ _ _ _ (.variant ha hj hd)
    | eq => exact hE (.variant ha hj hd)
    | con hlen hc =>
      rw [List.mem_singleton] at ha
      cases ha
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hj
      exact lift (s := [_]) (fun hm => .variant (List.mem_singleton_self _) (List.getElem?_eq_getElem (hlen ▸ hlt)) hm)
        (ih (by omega) rfl (hc _ hlt (hlen ▸ hlt)))
  | ptr hd ih =>
    cases e
    intro y h
    cases h with
    | base g => exact hbS _ _ _ g v hv _ hn _ _ _ _ (.ptr hd)
    | eq => exact hE (.ptr hd)
    | ptr hc _ => exact lift (s := [.ptr]) (fun hm => .ptr hm) (ih hn rfl hc)
  | pin hd ih =>
    subst e
    intro y h
    cases h with
    | base g => exact hbS _ _ _ g v hv _ hn _ _ _ _ (.pin hd)
    | eq => exact hE (.pin hd)
  | cont hd ih =>
    subst e
    intro y h
    cases h with
    | base g => exact hbS _ _ _ g v hv _ hn _ _ _ _ (.cont hd)
    | eq => exact hE (.cont hd)
    | loan _ hc => exact lift (s := []) (fun hm => .cont hm) (ih hn rfl hc)
    | «show» _ hc => exact lift (s := []) (fun hm => .cont hm) (ih hn rfl hc)
    | edit => cases hd
    | reserve _ _ _ hσ _ => exact lift (s := []) (fun hm => .cont hm) (ih hn rfl hσ)
    | read => cases hd
  | here hda =>
    cases e
    intro y h
    cases h with
    | base g => exact hbS _ _ _ g v hv _ hn _ _ _ _ (.here hda)
    | eq => exact hE (.here hda)
    | edit ha hC hP =>
      exact .inr ⟨_, _, .here (ha v hv hda), hZ _ _ _ _ hv hC, hZ _ _ _ _ hv hP⟩
    | reserve ha hC hP _ _ =>
      exact .inr ⟨_, _, .here (ha v hv hda), hZ _ _ _ _ hv hC, hZ _ _ _ _ hv hP⟩
  | hereTop hda hnσ =>
    cases e
    intro y h
    cases h with
    | base g => exact hbS _ _ _ g v hv _ hn _ _ _ _ (.hereTop hda hnσ)
    | eq => exact hE (.hereTop hda hnσ)
    | edit => simp at hnσ
    | @reserve _ _ _ _ _ _ _ σ' ha hC _ _ _ hn' =>
      have hn'' : σ'.isNone = false := by
        cases e : σ'.isNone
        · rfl
        · rw [hn' e] at hnσ; cases hnσ
      refine .inr ⟨_, _, .hereTop (ha v hv hda) hn'', hZ _ _ _ _ hv hC, ?_⟩
      rw [hC.layout_eq (hlay w)]; exact rf _
  | content hd ih =>
    cases e
    intro y h
    cases h with
    | base g => exact hbS _ _ _ g v hv _ hn _ _ _ _ (.content hd)
    | eq => exact hE (.content hd)
    | edit _ hC _ => exact lift (s := [.content]) (fun hm => .content hm) (ih hn rfl hC)
    | reserve _ hC _ _ _ => exact lift (s := [.content]) (fun hm => .content hm) (ih hn rfl hC)
  | ex hd _ =>
    cases e
    intro y h
    cases h with
    | base g => exact hbS _ _ _ g v hv _ hn _ _ _ _ (.ex hd)
    | eq => exact hE (.ex hd)
  | nom0 ha h0 hj hd ih =>
    cases e
    intro y h
    cases h with
    | base g => exact hbS _ _ _ g v hv _ hn _ _ _ _ (.nom0 ha h0 hj hd)
    | eq => exact hE (.nom0 ha h0 hj hd)
    | nil h₁ _ => rw [h₁] at ha; cases ha
    | nomV hU hc hc' hlα hlσ hα hf hb hp hp' hFf hFb =>
      rw [unfoldEx_adt hU] at ha
      obtain ⟨kk, hk⟩ := List.mem_iff_getElem?.1 ha
      obtain ⟨alt', hk', etag, hm, hfa⟩ :=
        forall₂_getElem? (fieldsVEx hD hU hc hc' hlα hlσ hα hf hb hp hp' hFf hFb) hk
      have h0' : alt'.exCount = 0 := hm.symm.trans h0
      have hfa0 := hfa (fun i => (h0 ▸ i).elim0)
      rw [NomAlt.inst_zero h0, NomAlt.inst_zero h0'] at hfa0
      obtain ⟨σ', hσ', hc⟩ := forall₂_getElem? hfa0 hj
      exact lift (s := [_]) (fun hm' => by
        rw [etag]
        exact .nom0 (by rw [unfoldEx_adt hU]; exact List.mem_of_getElem? hk') h0' hσ' hm') (ih (by omega) rfl hc)
    | nomT hU hsil hhol hc hc' hlα hlσ hα hf hb hp hp' hFf hFb =>
      rw [unfoldEx_adt hU] at ha
      obtain ⟨kk, hk⟩ := List.mem_iff_getElem?.1 ha
      obtain ⟨alt', hk', etag, hm, hfa⟩ :=
        forall₂_getElem? (fieldsTEx hD hsil hhol hU hc hc' hlα hlσ hα hf hb hp hp' hFf hFb) hk
      have h0' : alt'.exCount = 0 := hm.symm.trans h0
      have hfa0 := hfa (fun i => (h0 ▸ i).elim0)
      rw [NomAlt.inst_zero h0, NomAlt.inst_zero h0'] at hfa0
      obtain ⟨σ', hσ', hc⟩ := forall₂_getElem? hfa0 hj
      exact lift (s := [_]) (fun hm' => by
        rw [etag]
        exact .nom0 (by rw [unfoldEx_adt hU]; exact List.mem_of_getElem? hk') h0' hσ' hm') (ih (by omega) rfl hc)
  | @nomEx _ _ _ _ _ alt γs _ _ _ _ _ ha hpos hj hd ih =>
    cases e
    intro y h
    cases h with
    | base g => exact hbS _ _ _ g v hv _ hn _ _ _ _ (.nomEx ha hpos hj hd)
    | eq => exact hE (.nomEx ha hpos hj hd)
    | nil h₁ _ => rw [h₁] at ha; cases ha
    | nomV hU hc hc' hlα hlσ hα hf hb hp hp' hFf hFb =>
      rw [unfoldEx_adt hU] at ha
      obtain ⟨kk, hk⟩ := List.mem_iff_getElem?.1 ha
      obtain ⟨alt', hk', etag, hm, hfa⟩ :=
        forall₂_getElem? (fieldsVEx hD hU hc hc' hlα hlσ hα hf hb hp hp' hFf hFb) hk
      have hpos' : 0 < alt'.exCount := hm ▸ hpos
      obtain ⟨σ', hσ', hc⟩ := forall₂_getElem? (hfa γs) hj
      have hof : List.ofFn (hm ▸ γs) = List.ofFn γs := List.ofFn_cast hm γs
      exact lift (s := [.ex ((List.ofFn γs).all fun a => !dead v a), .alt alt.tag _]) (fun hm' => by
        rw [etag, ← hof]
        exact .nomEx (by rw [unfoldEx_adt hU]; exact List.mem_of_getElem? hk') hpos' (γs := hm ▸ γs) hσ' hm')
        (ih (by omega) rfl hc)
    | nomT hU hsil hhol hc hc' hlα hlσ hα hf hb hp hp' hFf hFb =>
      rw [unfoldEx_adt hU] at ha
      obtain ⟨kk, hk⟩ := List.mem_iff_getElem?.1 ha
      obtain ⟨alt', hk', etag, hm, hfa⟩ :=
        forall₂_getElem? (fieldsTEx hD hsil hhol hU hc hc' hlα hlσ hα hf hb hp hp' hFf hFb) hk
      have hpos' : 0 < alt'.exCount := hm ▸ hpos
      obtain ⟨σ', hσ', hc⟩ := forall₂_getElem? (hfa γs) hj
      have hof : List.ofFn (hm ▸ γs) = List.ofFn γs := List.ofFn_cast hm γs
      exact lift (s := [.ex ((List.ofFn γs).all fun a => !dead v a), .alt alt.tag _]) (fun hm' => by
        rw [etag, ← hof]
        exact .nomEx (by rw [unfoldEx_adt hU]; exact List.mem_of_getElem? hk') hpos' (γs := hm ▸ γs) hσ' hm')
        (ih (by omega) rfl hc)

end PaysZ

section PaysX
variable {D : DeclCtx} [AdtsDecls D] (hD : D.WellFormed) {X bs : Rel W A BCLeaf Shape}
  (hX : ∀ w x y, Cg D bs w x y → X w x y) (hmono : ∀ w v x y, w ≤ v → bs w x y → bs v x y)
  (hlay : ∀ w x y, bs w x y → x.layout = y.layout)
  (hbH : ∀ w x y, bs w x y → HeadStep (Upto X) w x y)
include hD hX hmono hlay hbH

theorem Cg.paysXN {N : Nat}
    (hbS : ∀ w x y, bs w x y → ∀ v, w ≤ v → ∀ k, k ≤ N → PaysN (Upto X v) (dead v) k x y)
    {w v : W} (hv : w ≤ v) {n : Nat} {x : Sh A} {π : List PStep} {k : DKind} {C P : Sh A}
    (ho : x.DuePN (dead v) n (π, k, (C, P))) (hn : n ≤ N) {y : Sh A} (h : Cg D bs w x y) :
      Upto X v C P ∨ ∃ C' P', (π, k, (C', P')) ∈ y.duesPN (dead v) n ∧ Upto X v C C' ∧ Upto X v P' P :=
  Cg.paysZN hD (fun _ _ _ _ hv g => g.upX hD hX hmono hlay hbH hv) (fun _ _ => .single (.inr (le_refl _ _))) hlay hbS
    hv ho hn h

end PaysX

end BorrowCheck.BL.Sound
