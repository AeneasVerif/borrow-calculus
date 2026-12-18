module

public import BorrowCheck.BL.Sem.ResCoreLoc
public import BorrowCheck.BL.Spec.Props

@[expose] public noncomputable section

/-! L4: (E1) — the reader's order is blind to lender nodes: `w ⊩ σ ≤ʳ σ.er` and `w ⊩ σ.er ≤ʳ σ` (`lodger-r12.md` §3),
    by coinduction on `{(a, b) | a.er = b.er}`. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL

section E1

variable {W A K B : Type} [Worlds W A] [Leaf K B] [LeafLe W K]

def Share.erP : Share A K B → Share A K B
  | .pin x σ => .pin x σ.er
  | σ => σ

def Head.er : Head A K B → Head A K B
  | .tuple σs => .tuple (σs.map Share.er)
  | .variant b alts => .variant b (alts.map fun p => (p.1, p.2.map Share.er))
  | .ptr b σ => .ptr b σ.erP
  | .edit C P a σ L => .edit C.er P a σ.er L
  | .ex ats b alts => .ex ats b (alts.map fun p => (p.1, p.2.map Share.er))
  | h => h

theorem Share.er_ptr_erP (b : B) (σ : Share A K B) : (Share.ptr b σ).er = .ptr b σ.erP := by
  by_cases h : ∃ x τ, σ = .pin x τ
  · obtain ⟨x, τ, rfl⟩ := h; simp [Share.erP]
  · rw [Share.er_ptr fun x τ e => h ⟨x, τ, e⟩]
    cases σ <;> simp_all [Share.erP]

theorem Share.erP_erP (σ : Share A K B) : σ.erP.erP = σ.erP := by
  cases σ <;> simp [Share.erP, Share.er_er]

theorem Share.erP_inj {σ τ : Share A K B} (h : σ.erP = τ.erP) : σ.pinOf = τ.pinOf ∧ σ.er = τ.er := by
  cases σ <;> cases τ <;> simp_all [Share.erP, Share.pinOf]

theorem Share.layout_er : ∀ σ : Share A K B, σ.er.layout = σ.layout
  | .life .show _ σ => by simpa [Share.layout] using Share.layout_er σ
  | .life (.edit C P) a σ => by simp [Share.layout, Share.layout_er σ]
  | .life .none _ _ => by simp
  | .life (.read _) _ _ => by simp
  | .tuple σs => by
    simp only [Share.er_tuple, Share.layout_tuple, List.map_map, Layout.tuple.injEq]
    exact List.map_congr_left fun x hx => Share.layout_er x
  | .variant b alts => by simp
  | .pin x σ => by simp [Share.layout, Share.layout_er σ]
  | .ptr b σ => by
    by_cases h : ∃ x τ, σ = .pin x τ
    · obtain ⟨x, τ, rfl⟩ := h; simp [Share.layout, Share.layout_er τ]
    · rw [Share.er_ptr fun x τ e => h ⟨x, τ, e⟩]
  | .val _ => by simp
  | .empty _ => by simp
  | .none _ => by simp
  | .nom .. => by simp
  | .fn .. => by simp
  | .ex ats σ => by
    by_cases h : ∃ b alts, σ = .variant b alts
    · obtain ⟨b, alts, rfl⟩ := h; simp
    · rw [Share.er_ex_other fun b alts e => h ⟨b, alts, e⟩]
termination_by σ => σ
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem hx; omega)
    | (subst_vars; simp; omega)

theorem Share.hollow_er (d : A → Bool) : ∀ σ : Share A K B, σ.er.hollow d = σ.hollow d
  | .life .show _ σ => by simpa [Share.hollow] using Share.hollow_er d σ
  | .life (.edit C P) a σ => by simp [Share.hollow, Share.hollow_er d σ]
  | .life .none _ _ => by simp
  | .life (.read _) _ _ => by simp
  | .tuple σs => by simp [Share.hollow]
  | .variant b alts => by simp [Share.hollow]
  | .pin x σ => by simp [Share.hollow, Share.hollow_er d σ]
  | .ptr b σ => by
    by_cases h : ∃ x τ, σ = .pin x τ
    · obtain ⟨x, τ, rfl⟩ := h; simp [Share.hollow, Share.pinOf]
    · rw [Share.er_ptr fun x τ e => h ⟨x, τ, e⟩]
  | .val _ => by simp
  | .empty _ => by simp
  | .none _ => by simp
  | .nom .. => by simp
  | .fn .. => by simp
  | .ex ats σ => by
    by_cases h : ∃ b alts, σ = .variant b alts
    · obtain ⟨b, alts, rfl⟩ := h; simp [Share.hollow]
    · rw [Share.er_ex_other fun b alts e => h ⟨b, alts, e⟩]
termination_by σ => σ
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem Head.ofEx_er (ats : List A) {h₁ h₂ : Head A K B}
    (he : h₁.er = h₂.er) (hl : h₁.layout = h₂.layout) :
    (Head.ofEx ats h₁).er = (Head.ofEx ats h₂).er := by
  cases h₁ with
  | variant b₁ alts₁ =>
    cases h₂ with
    | variant b₂ alts₂ =>
      simp only [Head.er, Head.variant.injEq] at he
      simp only [Head.ofEx, Head.er, he.1, he.2]
    | _ => simp [Head.er] at he
  | _ =>
    cases h₂ with
    | variant b₂ alts₂ => simp [Head.er] at he
    | _ => simp only [Head.ofEx, Head.er, hl]

theorem Share.hdR_er (d : A → Bool) : ∀ σ : Share A K B, (σ.er.hdR d).er = (σ.hdR d).er
  | .life .show _ σ => by simpa using Share.hdR_er d σ
  | .life (.edit C P) a σ => by
    rw [Share.er_edit, Share.hdR_life (by simp), Share.hdR_life (by simp)]
    by_cases h : d a = true
    · simpa [h] using Share.hdR_er d σ
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Access.headR, Share.hollow_er, Share.layout_er]
      split_ifs <;> simp [Head.er, Share.er_er]
  | .life .none _ _ => by simp
  | .life (.read _) _ _ => by simp
  | .tuple σs => by
    simp [Share.hdR, Head.er, List.map_map, Function.comp_def, Share.er_er]
  | .variant b alts => by
    cases alts with
    | nil => simp [Share.hdR]
    | cons p alts => simp [Share.hdR, Head.er, List.map_map, Function.comp_def, Share.er_er]
  | .pin x σ => by simpa using Share.hdR_er d σ
  | .ptr b σ => by
    rw [Share.er_ptr_erP]; simp [Share.hdR, Head.er, Share.erP_erP]
  | .val _ => by simp
  | .empty _ => by simp
  | .none _ => by simp
  | .nom .. => by simp
  | .fn .. => by simp
  | .ex ats σ => by
    by_cases h : ∃ b alts, σ = .variant b alts
    · obtain ⟨b, alts, rfl⟩ := h
      cases alts with
      | nil => simp [Share.hdR, Head.ofEx]
      | cons p alts =>
        simp [Share.hdR, Head.ofEx, Head.er, List.map_map, Function.comp_def, Share.er_er]
    · rw [Share.er_ex_other fun b alts e => h ⟨b, alts, e⟩]
termination_by σ => σ
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem forall₂_of_map_eq {α β : Type} {f : α → β} :
    ∀ {l₁ l₂ : List α}, l₁.map f = l₂.map f → List.Forall₂ (fun x y => f x = f y) l₁ l₂
  | [], [], _ => .nil
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact .cons h.1 (forall₂_of_map_eq h.2)

theorem forall₂_exists_mem {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ a ∈ l₁, ∃ b ∈ l₂, R a b
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons r t, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self .., r⟩
    · obtain ⟨b, hb, r'⟩ := forall₂_exists_mem t a h
      exact ⟨b, List.mem_cons_of_mem _ hb, r'⟩

theorem Head.matchR_of_er (v : W) {h h' : Head A K B} (hs : ∀ T L, h ≠ .show T L) (he : h.er = h'.er) :
    h.MatchR (fun _ x y => x.er = y.er) v h' := by
  cases h <;> cases h' <;> simp only [Head.er, reduceCtorEq] at he
  case show.show => exact (hs _ _ rfl).elim
  case val.val => cases he; exact Head.matchR_refl hs fun _ _ => rfl
  case empty.empty => cases he; exact Head.matchR_refl hs fun _ _ => rfl
  case none.none => cases he; exact Head.matchR_refl hs fun _ _ => rfl
  case absurd.absurd => cases he; exact Head.matchR_refl hs fun _ _ => rfl
  case read.read => cases he; exact Head.matchR_refl hs fun _ _ => rfl
  case fn.fn => cases he; exact Head.matchR_refl hs fun _ _ => rfl
  case tuple.tuple σs τs =>
    simp only [Head.tuple.injEq] at he
    exact .inr (forall₂_of_map_eq he)
  case variant.variant b alts b' alts' =>
    simp only [Head.variant.injEq] at he
    obtain ⟨rfl, he⟩ := he
    refine .inr ⟨rfl, fun a ha => ?_⟩
    obtain ⟨a', ha', e⟩ := forall₂_exists_mem (forall₂_of_map_eq he) a ha
    simp only [Prod.mk.injEq] at e
    exact ⟨a', ha', e.1, forall₂_of_map_eq e.2⟩
  case ptr.ptr b σ b' τ =>
    simp only [Head.ptr.injEq] at he
    obtain ⟨rfl, he⟩ := he
    obtain ⟨hp, hr⟩ := Share.erP_inj he
    exact .inr ⟨rfl, .inr hp, .inl hr⟩
  case edit.edit C P a σ L C' P' a' σ' L' =>
    simp only [Head.edit.injEq] at he
    obtain ⟨hC, rfl, rfl, hσ, rfl⟩ := he
    exact .inr ⟨rfl, hC, rfl, hσ, fun _ _ h => h⟩
  case ex.ex ats b alts ats' b' alts' =>
    simp only [Head.ex.injEq] at he
    obtain ⟨rfl, rfl, he⟩ := he
    refine .inr ⟨rfl, AtomsEq.refl v ats, fun a ha => ?_⟩
    obtain ⟨a', ha', e⟩ := forall₂_exists_mem (forall₂_of_map_eq he) a ha
    simp only [Prod.mk.injEq] at e
    exact ⟨a', ha', e.1, forall₂_of_map_eq e.2⟩
  case nom.nom => cases he; exact Head.matchR_refl hs fun _ _ => rfl

/-- Two codes with the same erasure are read-equivalent. -/
theorem leR_of_er_eq {w : W} {σ τ : Share A K B} (h : σ.er = τ.er) : w ⊩ σ ≤ʳ τ :=
  LeR.coind (fun _ x y => x.er = y.er)
    (fun _ x y hxy v _ => Head.matchR_of_er v (Share.hdR_ne_show _ x) (by
      rw [← Share.hdR_er, hxy, Share.hdR_er])) h

end E1

end BorrowCheck.BL
